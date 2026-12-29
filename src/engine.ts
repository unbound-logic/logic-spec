/**
 * Dual-polarity semantics, Inference Quarantine, Scoped Cut, vertical inquiry
 * transitions (Observe/Retract/RefineBoundary/Constrain/WitnessCover/CloseDomain/CloseSlot),
 * and M1/M2 anti-immunization laws for UL-Core.
 *
 * Implements spec/core.md §2 item 7 and §3 items 8-12 as a projection of the
 * evaluation program Π(Σ) of §5 item 14: ground records, collisions, obstruction
 * and transmission authority are read from the well-founded model of Π(Σ)
 * (Van Gelder, Ross and Schlipf, 1991), computed by the alternating fixpoint.
 * Provenance entries are finite derivations that witness the true atoms of that
 * model; they explain records and never decide them.
 */

import { BOT_BOUNDARY, BoundarySystem, isAdmissibleTerm, TOP_BOUNDARY, type MeetStatus, type RegistryState } from "./boundary.ts";
import {
  CONTESTS,
  isEvidenceAct,
  least,
  loggedKind,
  namesAny,
  NO_PROGRAM,
  programsOf,
  reflectionValues,
  scopeOf,
  SETTLES,
  SPEAKS,
  targetWithParents,
  theoremInstances,
  type Act,
  type Judged,
  type Programs,
  type Rows,
  type Scope,
} from "./gate.ts";
import type { TransitionKind, TransitionLogEntry } from "./transitions.ts";
import {
  and,
  atom,
  bottom,
  collectBoundaryRefs,
  collectHandles,
  collectRelations,
  computeItemLevel,
  congruenceKey,
  equiv,
  forall,
  alphaKey,
  implies,
  itemKey,
  nameKey,
  or,
  reflectionLevelsAreNatural,
  signedLiterals,
  snapshotItem,
  substituteHandle,
  type Item,
  type Polarity,
} from "./syntax.ts";
import { GuardError, guardError, refused, relayed, relayedError, type Refused } from "./guards.ts";

export type LocalStatus = "Open" | "Grounded" | "Excluded" | "Collision";

/** Authority of a present record (spec/core.md §5 item 14, Reporting). */
export type Authority = "Live" | "Undetermined" | "Quarantined";

/** The conflict a slot in Collision holds (spec/core.md §5 item 14, Reporting). */
export type Conflict = "settled" | "possible";

type StructuralRule = "bottom-excl" | "struct-imposs" | "refl-eval" | "equiv-refl";

/**
 * Every rule of Π(Σ) that an instance or an entry names (core.md §5 item 14). A table over this type
 * has an entry for each rule or does not compile, which is how the test of CORE-22 item 4 keeps its
 * list complete (test/m1-links.test.ts).
 */
export type RuleName =
  | StructuralRule
  | "base"
  | "theorem"
  | "down"
  | "flip"
  | "flip-elim"
  | "and-intro"
  | "and-elim-l"
  | "and-elim-r"
  | "and-excl-l"
  | "and-excl-r"
  | "or-cover"
  | "or-excl"
  | "or-elim"
  | "mp"
  | "counter-implies"
  | "imposs-excl"
  | "forall-elim"
  | "forall-counter"
  | "forall-generic"
  | "exists-intro"
  | "exists-excl"
  | "incompat"
  | "equiv-sym"
  | "equiv-trans"
  | "congruence"
  | "cover-glue";

/** A rule instance of Π(Σ) that fires: its conclusion is a record, and `premises` are those that hold. */
export type RuleInstance = {
  readonly rule: RuleName;
  readonly conclusion: GroundDependency;
  readonly premises: readonly GroundDependency[];
};

/** A rule instance as the gate reads it (core.md §2 item 7, CORE-23), whether or not it fires. */
export type GradedRule = {
  readonly rule: RuleName;
  /** How many of the programs EV ⊆ Π′ ⊆ ALL hold it: 3 for all of them, 2 for the last two, 1 for ALL alone. */
  readonly programs: Programs;
  readonly conclusion: GroundDependency;
  /** The premises it must have. */
  readonly premises: readonly GroundDependency[];
  /** Its choices of premises: one alternative of each must hold. */
  readonly choices: readonly (readonly (readonly GroundDependency[])[])[];
};

export type Provenance =
  | { readonly kind: "base"; readonly baseId: string }
  | { readonly kind: "structural"; readonly rule: StructuralRule }
  | {
      readonly kind: "derived";
      readonly rule: RuleName;
      readonly depEntryIds: readonly string[];
      readonly baseLeaves: readonly string[];
      readonly coverCells?: readonly string[];
    };

export type GroundEntry = {
  readonly entryId: string;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
  readonly key: string;
  readonly provenance: Provenance;
};

export type HandleAuth = {
  readonly handle: string;
  readonly criterion: string;
};

/** The kernel's own copy of a handle authentication, each field read once. */
function snapshotHandleAuth(auth: HandleAuth | undefined): HandleAuth | undefined {
  return auth === undefined ? undefined : { handle: auth.handle, criterion: auth.criterion };
}

/** A registered incompatibility A ⊥_B C, with the identifier Withdraw names it by. */
export type IncompatibilityConstraint = {
  readonly id: string;
  readonly boundary: string;
  readonly left: Item;
  readonly right: Item;
};

export type M1RefinementRequest = {
  readonly fromBoundary: string;
  readonly toBoundary: string;
  readonly originalUniversal: Item;
  readonly targetRelation: string;
  readonly criterionItem: Item;
  readonly criterionVariable?: string;
};

/**
 * The kernel's own frozen copy of a refinement request, each field read once and its items copied
 * by snapshotItem. refineBoundary reads only this copy, in its guards and in what it records, so a
 * request whose fields answer a second read differently is checked and recorded as one request.
 */
export function snapshotRefinementRequest(req: M1RefinementRequest): M1RefinementRequest {
  const { fromBoundary, toBoundary, originalUniversal, targetRelation, criterionItem, criterionVariable } = req;
  return Object.freeze({
    fromBoundary,
    toBoundary,
    originalUniversal: snapshotItem(originalUniversal),
    targetRelation,
    criterionItem: snapshotItem(criterionItem),
    ...(criterionVariable === undefined ? {} : { criterionVariable }),
  });
}

/** The refusal codes `refineBoundary` returns (core.md §2 item 7, M1, M2 and the sort of the universal). */
export type M1Violation =
  | "M1-circular"
  | "M1-contingent-excision"
  | "M1-foreign-handle"
  | "M1-unwitnessed-proxy"
  | "M1-unbound-criterion"
  | "M1-target-absent"
  | "M1-empty-excision"
  | "M2-out-of-sort"
  | "M2-not-refuted";

export type M1Result =
  | {
      readonly ok: true;
      readonly fromBoundary: string;
      readonly toBoundary: string;
      /**
       * The status the universal is reported with on `fromBoundary` before the refinement; it can differ
       * after. It counts the universal's own word, which M2 leaves out.
       */
      readonly originalStatusBefore: LocalStatus;
      /**
       * Present when M2 found the universal refuted only by leaving its own word out: its status was
       * neither `Excluded` nor `Collision`, yet what else is recorded refutes it (core.md §2 item 7, CORE-23).
       */
      readonly refutedWithoutItsOwnWord?: true;
    }
  | Refused<{
      readonly ok: false;
      readonly violation: M1Violation;
      readonly reason: string;
    }>;

/**
 * The refusals before M2 that `refineBoundary` throws rather than returns: the target is not a
 * non-empty sub-boundary of the original boundary, a handle lies in no domain of 𝔅(Σ), a boundary
 * lies outside 𝔅(Σ), a refinement target has more than one parent (core.md §2 item 7). A standing
 * verdict reports them as values.
 */
export type RefinementPreCheckCode =
  | "pre-not-sub-boundary"
  | "pre-outside-domains"
  | "pre-undeclared-boundary"
  | "pre-target-parents";

/**
 * The code of a standing refinement obligation: every refusal the admission of a refinement can
 * give, and `evaluation-error` when an evaluation the checks need throws (Lean's
 * `Refusal.evalError`).
 */
export type StandingRefusalCode = M1Violation | RefinementPreCheckCode | "evaluation-error";

/**
 * A standing refinement obligation `(r, c)` (core.md §2 item 7, standing admissibility): the
 * recorded request `r` would now be refused with `c` by the checks that admit a refinement, read on
 * `Σ ∖ r`. It is keyed by the request, not by its position in the record.
 */
export type StandingRefinementObligation = {
  readonly fromBoundary: string;
  readonly toBoundary: string;
  readonly request: M1RefinementRequest;
  readonly code: StandingRefusalCode;
  readonly message: string;
};

/**
 * One record of a refinement whose provenance slot `(B', u[B'])` is the slot asked about
 * (core.md §5 item 14): its request, its standing refinement obligations and the M1(iv) revision
 * obligations against this record.
 */
export type NarrowingProvenanceEntry = {
  readonly request: M1RefinementRequest;
  readonly standing: readonly StandingRefinementObligation[];
  readonly kept: readonly RefinementObligation[];
  /**
   * Present when the checks admit the request here, and M2 finds its universal refuted only by leaving
   * its own word out (CORE-23): the status of the universal is then neither `Excluded` nor `Collision`.
   */
  readonly refutedWithoutItsOwnWord?: true;
};

/**
 * OverlapUnknown(B₁, B₂, A) (core.md §5 item 14): `A` has a present `+` record on one of two boundaries
 * and a present `-` record on the other, and nothing registered settles whether they overlap.
 */
export type OverlapObligation = {
  readonly left: string;
  readonly right: string;
  readonly itemKey: string;
};

/** The kinds of constraint in C_B that Withdraw removes (core.md §2 item 7). */
export type ConstraintKind = "incompatibility" | "collapse" | "cover" | "closure" | "slot-closure";

/**
 * A revision obligation against a registered cover that is not valid (core.md §2 item 5): invalid
 * when some witness B' ⊑ B is disjoint from every cell, unverified when a witness is known to
 * overlap no cell and has an unknown overlap with some cell.
 */
export type CoverObligation = {
  readonly coverId: string;
  readonly target: string;
  readonly cells: readonly string[];
  readonly validity: "invalid" | "unverified";
  readonly witnesses: readonly string[];
};

/**
 * The obligations an evaluation reports besides Rev(B, A). Those of the records of refinements, the
 * revision and the standing ones, and the narrowing provenance are computed only when read, so an
 * evaluation pays nothing for them.
 */
type SnapshotObligations = {
  /** The M1(iv) obligations of one record of refinements. */
  readonly kept?: (r: RecordedRefinement) => readonly RefinementObligation[];
  readonly overlap?: readonly OverlapObligation[];
  readonly cover?: readonly CoverObligation[];
  readonly refinements?: readonly RecordedRefinement[];
  readonly standing?: (r: RecordedRefinement) => readonly StandingRefinementObligation[];
  /** Whether the checks admit one record's request, its universal refuted only without its own word. */
  readonly ownWordAside?: (r: RecordedRefinement) => boolean;
};

/**
 * An admitted RefineBoundary transition, kept in Σ so later evidence can be checked against it and
 * its checks can be read again (core.md §2 item 7): the whole request, with the criterion variable
 * as `refineBoundary` resolved it.
 */
export type RecordedRefinement = {
  readonly fromBoundary: string;
  readonly toBoundary: string;
  readonly originalUniversal: Item;
  readonly targetRelation: string;
  readonly criterionItem: Item;
  readonly criterionVariable: string;
};

/**
 * A revision obligation against an admitted refinement (core.md §2 item 7, M1): for a handle kept in
 * the refined boundary, `Live -δ(handle)` is now possible on the original boundary (CORE-23).
 */
export type RefinementObligation = {
  readonly fromBoundary: string;
  readonly toBoundary: string;
  readonly handle: string;
  readonly criterionKey: string;
};

/** A cover a recorded theorem's derivation uses: the theorem holds only while it is witnessed. */
export type CoverDependency = {
  readonly boundary: string;
  readonly cells: readonly string[];
};

/** The kernel's own frozen copy of a cover dependency, each field read once (see snapshotItem). */
export function snapshotCoverDependency(dep: CoverDependency): CoverDependency {
  const { boundary, cells } = dep;
  return Object.freeze({ boundary, cells: Object.freeze([...cells]) });
}

export type GroundDependency = {
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
};

/** The kernel's own frozen copy of a ground dependency, each field read once (see snapshotItem). */
export function snapshotGroundDependency(dep: GroundDependency): GroundDependency {
  const { boundary, polarity, item } = dep;
  return Object.freeze({ boundary, polarity, item: snapshotItem(item) });
}

/**
 * A reflection or an identity `t ≈_B t` that a derivation introduces (core.md §2 item 7, CORE-23). An
 * identity over a variable in scope names that variable with its domain, and counts once for each handle
 * that the variable stands for.
 */
export type IntroducedGround = GroundDependency & {
  readonly over?: { readonly variable: string; readonly domain: string };
};

/** The kernel's own frozen copy of an introduced ground, each field read once (see snapshotItem). */
function snapshotIntroducedGround(dep: IntroducedGround): IntroducedGround {
  const { boundary, polarity, item, over } = dep;
  const ground = snapshotGroundDependency({ boundary, polarity, item });
  if (over === undefined) {
    return ground;
  }
  const { variable, domain } = over;
  return Object.freeze({ ...ground, over: Object.freeze({ variable, domain }) });
}

export type RevisionObligation = {
  readonly boundary: string;
  readonly itemKey: string;
};

export type EngineOptions = {
  readonly monotoneOnly?: boolean;
};

/**
 * Verify well-foundedness (acyclicity) of an explicit provenance adjacency graph.
 * Cycles grant zero grounding per spec/core.md §3 item 8.
 */
export function isWellFoundedGraph(
  adjacency: ReadonlyMap<string, readonly string[]>,
  activeLeaves: ReadonlySet<string>,
  startNode: string,
): boolean {
  const visiting = new Set<string>();
  const verified = new Set<string>();

  function dfs(node: string): boolean {
    if (verified.has(node)) {
      return true;
    }
    if (visiting.has(node)) {
      return false;
    }
    const deps = adjacency.get(node);
    if (deps === undefined || deps.length === 0) {
      return activeLeaves.has(node);
    }
    visiting.add(node);
    for (const dep of deps) {
      if (!dfs(dep)) {
        return false;
      }
    }
    // mutation-equivalent next-line CallExpression `visiting.delete(node);` -> `;`: a node leaves visiting only after its dependencies all hold, and then enters verified, which dfs checks first, so leaving it in visiting changes no result.
    visiting.delete(node);
    verified.add(node);
    return true;
  }

  return dfs(startNode);
}

/** Truth codes stored per slot: 0 = false, 1 = undefined, 2 = true. */
const FALSE = 0;
const UNDEFINED = 1;
const TRUE = 2;

/** Polarity index used in flat slot arrays. */
function polIndex(p: Polarity): 0 | 1 {
  return p === "+" ? 0 : 1;
}

/** The well-founded model of Π(Σ) over 𝔅(Σ) × U(Σ, Q), with its witnessing entries. */
type PiReport = {
  readonly boundaries: readonly string[];
  readonly universe: readonly Item[];
  /** rec(B, p, A) per polarity index, one code per slot (b * |U| + a). */
  readonly rec: readonly [Uint8Array, Uint8Array];
  /** live(B, p, A) per polarity index. */
  readonly live: readonly [Uint8Array, Uint8Array];
  readonly coll: Uint8Array;
  readonly obs: Uint8Array;
  readonly entries: readonly GroundEntry[];
  readonly liveEntryIds: ReadonlySet<string>;
};

/**
 * Snapshot of the well-founded model of Π(Σ) (spec/core.md §5 item 14) at the current Σ
 * and query set Q. Slots outside 𝔅(Σ) × U(Σ, Q) have no atoms: they read as `Open`, with
 * no records and no authority.
 */
export class EvaluationSnapshot {
  readonly #boundaries: readonly string[];
  readonly #boundaryIndex: ReadonlyMap<string, number>;
  readonly #universe: readonly Item[];
  readonly #itemIndex: ReadonlyMap<string, number>;
  readonly #rec: readonly [Uint8Array, Uint8Array];
  readonly #live: readonly [Uint8Array, Uint8Array];
  readonly #coll: Uint8Array;
  readonly #obs: Uint8Array;
  readonly #entriesById = new Map<string, GroundEntry>();
  readonly #bySlot = new Map<number, GroundEntry[]>();
  readonly #liveIds: ReadonlySet<string>;
  readonly #overlapObligations: readonly OverlapObligation[];
  readonly #coverObligations: readonly CoverObligation[];
  readonly #refinements: readonly RecordedRefinement[];
  readonly #keptOf: (r: RecordedRefinement) => readonly RefinementObligation[];
  readonly #keptCache = new Map<RecordedRefinement, readonly RefinementObligation[]>();
  readonly #standingOf: (r: RecordedRefinement) => readonly StandingRefinementObligation[];
  readonly #standingCache = new Map<RecordedRefinement, readonly StandingRefinementObligation[]>();
  readonly #ownWordAsideOf: (r: RecordedRefinement) => boolean;

  constructor(report: PiReport, obligations: SnapshotObligations = {}) {
    this.#overlapObligations = obligations.overlap ?? [];
    this.#coverObligations = obligations.cover ?? [];
    this.#refinements = obligations.refinements ?? [];
    this.#keptOf = obligations.kept ?? (() => []);
    this.#standingOf = obligations.standing ?? (() => []);
    // mutation-equivalent next-line ArrowFunction `() => false` -> `() => undefined`: #ownWordAsideOf is read in one place, narrowingProvenanceOf, which asks only whether the answer is truthy.
    this.#ownWordAsideOf = obligations.ownWordAside ?? (() => false);
    this.#boundaries = report.boundaries;
    this.#boundaryIndex = new Map(report.boundaries.map((b, i) => [b, i] as const));
    this.#universe = report.universe;
    // An item is read through alphaKey, so every spelling of its bound variables finds its slot.
    this.#itemIndex = new Map(report.universe.map((it, i) => [alphaKey(it), i] as const));
    this.#rec = report.rec;
    this.#live = report.live;
    this.#coll = report.coll;
    this.#obs = report.obs;
    this.#liveIds = report.liveEntryIds;
    for (const e of report.entries) {
      this.#entriesById.set(e.entryId, e);
      const s = this.#slot(e.boundary, e.item);
      // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: an entry off the report's slots would be filed under the key NaN, which no query reads, since allGrounds returns early for a slot it cannot find.
      // mutation-equivalent next-line ConditionalExpression `s === undefined` -> `false`: an entry off the report's slots would be filed under the key NaN, which no query reads, since allGrounds returns early for a slot it cannot find.
      if (s === undefined) {
        continue;
      }
      const k = s * 2 + polIndex(e.polarity);
      const list = this.#bySlot.get(k) ?? [];
      list.push(e);
      this.#bySlot.set(k, list);
    }
  }

  #slot(boundary: string, item: Item): number | undefined {
    const b = this.#boundaryIndex.get(boundary);
    if (b === undefined) {
      return undefined;
    }
    const a = this.#itemIndex.get(alphaKey(item));
    if (a === undefined) {
      return undefined;
    }
    return b * this.#universe.length + a;
  }

  /** U(Σ, Q): the items that carry atoms in this snapshot. */
  universe(): readonly Item[] {
    return this.#universe;
  }

  /**
   * Local status of (boundary, item) under item 14: `Collision` when coll(B, A) is true or
   * undefined; otherwise `Grounded`, `Excluded` or `Open` by its present (true) records.
   */
  localStatus(boundary: string, item: Item): LocalStatus {
    const s = this.#slot(boundary, item);
    if (s === undefined) {
      return "Open";
    }
    if (this.#coll[s] !== FALSE) {
      return "Collision";
    }
    if (this.#rec[0][s] === TRUE) {
      return "Grounded";
    }
    if (this.#rec[1][s] === TRUE) {
      return "Excluded";
    }
    return "Open";
  }

  /**
   * Authority of the record (boundary, polarity, item): `Live` when live(B, p, A) is true,
   * `Undetermined` when it is undefined, `Quarantined` when it is false; null when the record
   * is absent (its rec atom is not true).
   */
  authorityOf(boundary: string, polarity: Polarity, item: Item): Authority | null {
    const s = this.#slot(boundary, item);
    const pi = polIndex(polarity);
    // mutation-equivalent next-line ConditionalExpression `s === undefined` -> `false`: an undefined slot indexes no element, so this.#rec[pi][s] is undefined and the second disjunct returns null as well.
    if (s === undefined || this.#rec[pi][s] !== TRUE) {
      return null;
    }
    const live = this.#live[pi][s];
    return live === TRUE ? "Live" : live === UNDEFINED ? "Undetermined" : "Quarantined";
  }

  /** Witnessing entries of a present record (Live or not) for (boundary, polarity, item). */
  allGrounds(boundary: string, polarity: Polarity, item: Item): readonly GroundEntry[] {
    const s = this.#slot(boundary, item);
    // mutation-equivalent next-line BlockStatement `{ return []; }` -> `{}`: for an undefined slot the key is NaN, which #bySlot never holds, so the lookup falls back to the same empty list.
    // mutation-equivalent next-line ConditionalExpression `s === undefined` -> `false`: for an undefined slot the key is NaN, which #bySlot never holds, so the lookup falls back to the same empty list.
    if (s === undefined) {
      return [];
    }
    return this.#bySlot.get(s * 2 + polIndex(polarity)) ?? [];
  }

  /** Witnessing entries whose premises are all Live on an unobstructed slot. */
  liveGrounds(boundary: string, polarity: Polarity, item: Item): readonly GroundEntry[] {
    return this.allGrounds(boundary, polarity, item).filter((e) => this.#liveIds.has(e.entryId));
  }

  /** True iff the authority of (boundary, polarity, item) is `Live`. */
  isLive(boundary: string, polarity: Polarity, item: Item): boolean {
    const s = this.#slot(boundary, item);
    // mutation-equivalent next-line ConditionalExpression `s !== undefined` -> `true`: an undefined slot indexes no element, so the comparison with TRUE is false as well.
    return s !== undefined && this.#live[polIndex(polarity)][s] === TRUE;
  }

  /** Return true iff a specific entryId is a Live derivation. */
  isEntryLive(entryId: string): boolean {
    return this.#liveIds.has(entryId);
  }

  /** True iff (boundary, item) is in Collision (coll true or undefined). */
  isCollided(boundary: string, item: Item): boolean {
    const s = this.#slot(boundary, item);
    return s !== undefined && this.#coll[s] !== FALSE;
  }

  /**
   * The conflict (boundary, item) holds (spec/core.md §5 item 14, Reporting): settled when
   * coll(B, A) is true, possible when it is undefined, null when (B, A) is not in Collision.
   */
  conflictOf(boundary: string, item: Item): Conflict | null {
    if (!this.isCollided(boundary, item)) {
      return null;
    }
    return this.#coll[this.#slot(boundary, item)!] === TRUE ? "settled" : "possible";
  }

  /**
   * True iff (boundary, item) is obstructed: obs(B, A) is true or undefined, that is, some
   * sub-boundary B' ⊑ B (B itself included) is in Collision.
   */
  isObstructed(boundary: string, item: Item): boolean {
    const s = this.#slot(boundary, item);
    return s !== undefined && this.#obs[s] !== FALSE;
  }

  /** Rev(B, A) for every (B, A) in Collision. */
  revisionObligations(): readonly RevisionObligation[] {
    const out: RevisionObligation[] = [];
    const nu = this.#universe.length;
    this.#boundaries.forEach((boundary, b) => {
      this.#universe.forEach((item, a) => {
        if (this.#coll[b * nu + a] !== FALSE) {
          out.push({ boundary, itemKey: itemKey(item) });
        }
      });
    });
    return out;
  }

  /**
   * Revision obligations against admitted refinements: each handle kept in a refined boundary for
   * which `Live -δ(handle)` is now possible on the original boundary (core.md §2 item 7, M1; CORE-23), in
   * record order. A refinement tracks nothing (CORE-18), so each record's are read with the items item 7
   * reads of it queried, whatever this snapshot queried. Computed when first read.
   */
  refinementObligations(): readonly RefinementObligation[] {
    return this.#refinements.flatMap((r) => this.#kept(r));
  }

  #kept(r: RecordedRefinement): readonly RefinementObligation[] {
    const cached = this.#keptCache.get(r);
    if (cached !== undefined) {
      return cached;
    }
    const found = this.#keptOf(r);
    this.#keptCache.set(r, found);
    return found;
  }

  /**
   * Standing refinement obligations (core.md §2 item 7, standing admissibility): for each record of
   * an admitted refinement, in record order, the refusal its request would now get from the checks
   * that admit a refinement, read on the state with every record of that request erased. Computed
   * when first read; evaluation and the checks themselves never read it.
   */
  standingObligations(): readonly StandingRefinementObligation[] {
    return this.#refinements.flatMap((r) => this.#standing(r));
  }

  #standing(r: RecordedRefinement): readonly StandingRefinementObligation[] {
    // Keyed by the record itself: two records of one request get the same verdict, but each list
    // names its own record's request, as it is spelled.
    const cached = this.#standingCache.get(r);
    if (cached !== undefined) {
      return cached;
    }
    const found = this.#standingOf(r);
    this.#standingCache.set(r, found);
    return found;
  }

  /**
   * The narrowing provenance of a slot (core.md §5 item 14): one entry for every record of a
   * refinement `B → B'` with universal `u` whose provenance slot `(B', u[B'])` is (boundary, item),
   * items compared up to the names of bound variables; in record order, duplicates kept. Each entry
   * carries the record's standing refinement obligations and its M1(iv) revision obligations. It
   * changes no status, and the slot need not be in the evaluated universe.
   */
  narrowingProvenanceOf(boundary: string, item: Item): readonly NarrowingProvenanceEntry[] {
    const asked = alphaKey(item);
    const out: NarrowingProvenanceEntry[] = [];
    for (const r of this.#refinements) {
      if (r.toBoundary === boundary && alphaKey(withDomain(r.originalUniversal, r.toBoundary)) === asked) {
        out.push({
          request: requestOf(r),
          standing: this.#standing(r),
          kept: this.#kept(r),
          ...(this.#ownWordAsideOf(r) ? { refutedWithoutItsOwnWord: true } : {}),
        });
      }
    }
    return out;
  }

  /**
   * OverlapUnknown obligations (core.md §5 item 14): opposite present records of an item on two
   * boundaries whose overlap is unknown.
   */
  overlapObligations(): readonly OverlapObligation[] {
    return this.#overlapObligations;
  }

  /** Revision obligations against registered covers that are invalid or unverified (item 5). */
  coverObligations(): readonly CoverObligation[] {
    return this.#coverObligations;
  }

  /** True iff a record of (boundary, polarity, item) is present: its rec atom is true. */
  hasRecord(boundary: string, polarity: Polarity, item: Item): boolean {
    const s = this.#slot(boundary, item);
    // mutation-equivalent next-line ConditionalExpression `s !== undefined` -> `true`: an undefined slot indexes no element, so the comparison with TRUE is false as well.
    return s !== undefined && this.#rec[polIndex(polarity)][s] === TRUE;
  }

  /** True iff No-Gluts holds: no (B, A) is in Collision. */
  isCollisionFree(): boolean {
    return this.#coll.every((c) => c === FALSE);
  }

  /** Retrieve an entry by ID. */
  entryById(entryId: string): GroundEntry | undefined {
    return this.#entriesById.get(entryId);
  }
}

type BaseObservation = {
  readonly baseId: string;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
  readonly key: string;
};

type RecordedTheorem = {
  readonly theoremId: string;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
  readonly requiredBaseIds: readonly string[];
  readonly requiredGrounds: readonly GroundDependency[];
  readonly requiredCovers: readonly CoverDependency[];
  /** The reflections and the identities its derivation introduced: no grounds in Π(Σ), and read by the gate only (src/gate.ts). */
  readonly introducedGrounds: readonly IntroducedGround[];
};

type StructuralCollapse = { readonly id: string; readonly boundary: string; readonly item: Item };

/**
 * What #refusalOf finds: admission, with the resolved criterion variable, the status of the universal, and
 * whether that status counts the universal's own word where M2 does not; or a refusal.
 */
type GuardVerdict =
  | { readonly ok: true; readonly bindVar: string; readonly statusBefore: LocalStatus; readonly ownWordAside: boolean }
  | Refused<{ readonly ok: false; readonly code: M1Violation | RefinementPreCheckCode; readonly message: string }>
  | Refused<{
      readonly ok: false;
      readonly code: "evaluation-error";
      readonly message: string;
      readonly cause: { readonly error: unknown };
    }>;

/** The refusal of a check that reads the refinement target `target`, which has more than one parent (CORE-23). */
function parentsMessage(target: string): string {
  return `The refinement target "${target}" has more than one parent, so nothing can be read beside it (core.md §2 item 7, CORE-23).`;
}

/** The template variable of a request's criterion: the one it names, else that of its universal. */
function criterionVariableOf(req: M1RefinementRequest): string {
  return req.criterionVariable ?? (req.originalUniversal.kind === "forall" ? req.originalUniversal.variable : "x");
}

/** What M1(i) and the domain binding of M1 query for a request: its universal and δ(h) for each h of Dom(B). */
function queriedBy(bounds: BoundarySystem, req: M1RefinementRequest): readonly Item[] {
  const instance = (h: string): Item => substituteHandle(req.criterionItem, criterionVariableOf(req), h);
  return [req.originalUniversal, ...bounds.handlesOf(req.fromBoundary).map((h) => instance(h.id))];
}

/** The request a record of a refinement keeps, its criterion variable resolved. */
function requestOf(r: RecordedRefinement): M1RefinementRequest {
  return {
    fromBoundary: r.fromBoundary,
    toBoundary: r.toBoundary,
    originalUniversal: r.originalUniversal,
    targetRelation: r.targetRelation,
    criterionItem: r.criterionItem,
    criterionVariable: r.criterionVariable,
  };
}

/** The standing refinement obligation of the record `r` whose request gets `verdict`: the refusal, or none. */
function standingObligations(r: RecordedRefinement, verdict: GuardVerdict): readonly StandingRefinementObligation[] {
  if (verdict.ok) {
    return [];
  }
  const { code, message } = verdict;
  return [{ fromBoundary: r.fromBoundary, toBoundary: r.toBoundary, request: requestOf(r), code, message }];
}

/**
 * The key of a recorded request: two records are of the same request exactly when their keys are
 * equal. Items are compared up to the names of bound variables (core.md §1 item 2), as Lean's
 * `Refinement.sameRequest` compares them: the universal by its alphaKey, and the criterion with its
 * variable bound, as `∀(x : B) δ(x)`, so a criterion read under another variable name is the same.
 * alphaKey also reads an atom's roles in any order, which Lean's record keeps (request-identity-role-order).
 */
// mutation-equivalent next-line BlockStatement `{ return JSON.stringify([…]); }` -> `{}`: recordedRequestKey only chooses the records #standingVerdict erases; a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever are erased.
function recordedRequestKey(r: RecordedRefinement): string {
  // mutation-equivalent next-line ArrayDeclaration `[…]` -> `[]`: recordedRequestKey only chooses the records #standingVerdict erases; a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever are erased.
  return JSON.stringify([
    r.fromBoundary,
    r.toBoundary,
    alphaKey(r.originalUniversal),
    r.targetRelation,
    alphaKey(forall(r.criterionVariable, r.fromBoundary, r.criterionItem)),
  ]);
}

/** `u[B']`: a ∀ with its domain replaced by `domain`, body and domain constraint kept; any other item as it is. */
function withDomain(item: Item, domain: string): Item {
  return item.kind === "forall" ? { ...item, domain } : item;
}

type StageRecord = {
  readonly stage: number;
  readonly baseObservations: ReadonlyMap<string, BaseObservation>;
  readonly theorems: ReadonlyMap<string, RecordedTheorem>;
  readonly incompatibilities: readonly IncompatibilityConstraint[];
  readonly structuralCollapses: readonly StructuralCollapse[];
  readonly closedDomains: ReadonlySet<string>;
  /** The alphaKeys of the universals of the slot closures in force. */
  readonly closedSlots: ReadonlySet<string>;
  readonly refinements: readonly RecordedRefinement[];
  /**
   * The items tracked by Σ (item 14): ⊥ and every item named by a transition in the history of Σ,
   * retracted ones included: the items of base observations and recorded theorems (the conclusion
   * and the grounds it cites), both sides of each incompatibility, and both A and A → ⊥ for each
   * structural collapse B ⊓ [A] = ⊥_B. A recorded refinement adds nothing (CORE-18).
   */
  readonly trackedItems: ReadonlyMap<string, Item>;
  /**
   * For each tracked item, by its itemKey, the boundaries on which an observation, an incompatibility
   * or a collapse has named it. An item that only theorems named has no entry, and neither has ⊥.
   */
  readonly namedOn: ReadonlyMap<string, ReadonlySet<string>>;
  /** The acts of the transition that made the stage, none for the first one (src/gate.ts). */
  readonly acts: readonly Act[];
  readonly boundarySnapshot: BoundarySystem;
};

/**
 * Stateful vertical inquiry engine managing Σ = (G+, G-, C_B, O_rev) and
 * evaluating Π(Σ) for the current or an archived stage.
 */
/** The kind of a Withdraw, by the kind of the constraint it removes. */
export const WITHDRAW_KIND: Readonly<Record<ConstraintKind, TransitionKind>> = {
  incompatibility: "withdraw-incompatibility",
  collapse: "withdraw-collapse",
  cover: "withdraw-cover",
  closure: "withdraw-closure",
  "slot-closure": "withdraw-closure",
};

export class InquiryEngine {
  readonly boundaries: BoundarySystem;
  readonly monotoneOnly: boolean;
  readonly #baseObservations = new Map<string, BaseObservation>();
  readonly #theorems = new Map<string, RecordedTheorem>();
  readonly #incompatibilities: IncompatibilityConstraint[] = [];
  readonly #structuralCollapses: StructuralCollapse[] = [];
  /**
   * CloseDomain closures in C_B: constraint identifier to the domain and the handle set of Dom(D)
   * the closure witnessed. A closure gates enumeration only while Dom(D) equals that set.
   */
  readonly #closures = new Map<string, { readonly domain: string; readonly handles: string }>();
  /**
   * CloseSlot slot closures in C_B: constraint identifier to the domain, the universal, its alphaKey
   * and the handle set of Dom(D) the slot closure witnessed. A slot closure gates the enumeration of
   * its own universal alone, and only while Dom(D) equals that set. It is kept apart from #closures,
   * so that no reader of the closed domains takes it for a closure of the whole domain.
   */
  readonly #slotClosures = new Map<string, { readonly domain: string; readonly item: Item; readonly key: string; readonly handles: string }>();
  /** Every constraint of C_B in force, by identifier. */
  readonly #constraintKinds = new Map<string, ConstraintKind>();
  /** Identifiers ever given to a constraint; Withdraw does not free them for reuse. */
  readonly #usedConstraintIds = new Set<string>();
  /** Identifiers ever given to a base observation or a theorem; Retract does not free them. */
  readonly #usedBaseIds = new Set<string>();
  readonly #usedTheoremIds = new Set<string>();
  #constraintCounter = 0;
  /** The state of the boundary system that the current stage read. */
  #boundaryState: RegistryState;
  readonly #refinements: RecordedRefinement[] = [];
  readonly #trackedItems = new Map<string, Item>();
  /** The boundaries on which the evidence has named each tracked item, as a stage record keeps them. */
  readonly #namedOn = new Map<string, ReadonlySet<string>>();
  readonly #stageArchive = new Map<number, StageRecord>();
  readonly #history: TransitionLogEntry[] = [];
  #stage = 0;

  constructor(boundaries: BoundarySystem, options: EngineOptions = {}) {
    this.boundaries = boundaries;
    this.#boundaryState = boundaries.state;
    this.monotoneOnly = options.monotoneOnly ?? false;
    this.#track(bottom());
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: only #closedByEvidence reads the acts of a stage, and it starts at the stage after a closed one, so it never reads those of stage 0.
    this.#captureStage([]);
  }

  get stage(): number {
    this.#syncBoundaries();
    return this.#stage;
  }

  get transitionLog(): readonly string[] {
    this.#syncBoundaries();
    return this.#history.map((entry) => entry.text);
  }

  /** The transition log with each entry's kinds and modes (src/transitions.ts). */
  get transitionEntries(): readonly TransitionLogEntry[] {
    this.#syncBoundaries();
    return [...this.#history];
  }

  /** Enter the stage that a transition with these acts makes: log it, and archive the state it leaves. */
  #enterStage(text: string, acts: readonly [Act, ...Act[]]): void {
    this.#stage += 1;
    const [first, ...rest] = acts;
    const kind = loggedKind(first);
    const others = new Set(rest.map(loggedKind));
    others.delete(kind);
    this.#history.push({ text: `Σ${this.#stage}:${text}`, kinds: [kind, ...others], modes: this.monotoneOnly ? ["monotone-only"] : [] });
    this.#captureStage(acts);
  }

  /**
   * Declare (core.md §2 item 7): a change of the boundary system made outside an inquiry transition
   * becomes a stage of its own before the next transition or evaluation, so evaluate() and
   * evaluateAtStage at the current stage agree. A cover registered directly on the boundary system
   * becomes a constraint that Withdraw can name; one withdrawn there leaves the constraints. Under
   * monotoneOnly a Declare may only add to Σ: edits that revoke a constraint are refused, and stay
   * refused until the boundary system restores it. A boundary system put back behind the state the
   * current stage read is no Declare: it is refused (G72) before anything here changes, whatever
   * edits follow, until it is at that state again or at one made from it.
   *
   * Every public method of the engine calls it first, reads included, so each answers as of the
   * stage a syncing call would record and none flips with whether another call has synced
   * (audit-boundary-sync-reads). The only public reads that skip it are the readonly fields
   * `boundaries`, the registry itself, and `monotoneOnly`, an option fixed at construction.
   */
  #syncBoundaries(): void {
    const [first, ...rest] = this.boundaries.namedEditsSince(this.#boundaryState);
    if (first === undefined) {
      return;
    }
    if (this.monotoneOnly) {
      const revoked = this.#revocation();
      if (revoked !== undefined) {
        throw guardError("G30", `Declare is forbidden when monotoneOnly is enabled: the boundary edits since stage ${this.#stage} ${revoked} (core.md §2 item 7). Restore it on the boundary system before the next transition or evaluation.`,
        );
      }
    }
    // A cover registered directly takes an identifier this inquiry has never used: one held by a
    // constraint in force, of any kind but a cover, or by a withdrawn one is refused, and the
    // earlier constraint keeps its kind (audit-cover-id-reuse). Every new identifier is checked
    // before any is recorded, so a refused Declare claims none.
    const registered = new Set(this.boundaries.registeredCovers().map((c) => c.id));
    const fresh = [...registered].filter((id) => this.#constraintKinds.get(id) !== "cover");
    const reused = fresh.find((id) => this.#usedConstraintIds.has(id));
    if (reused !== undefined) {
      throw guardError("G03", `The cover "${reused}" registered on the boundary system reuses a constraint identifier of this inquiry.`);
    }
    for (const id of fresh) {
      this.#recordConstraintId(id, "cover");
    }
    for (const [id, kind] of this.#constraintKinds) {
      if (kind === "cover" && !registered.has(id)) {
        this.#constraintKinds.delete(id);
      }
    }
    this.#enterStage("Declare(boundaries)", [first, ...rest]);
  }

  /**
   * The first constraint of C_B that the boundary edits since the current stage revoke, or
   * undefined (audit-declare-monotone-revocation): a registered cover they withdraw, a cover
   * witnessed at the current stage that they leave unwitnessed, or a closure or a slot closure they
   * invalidate by changing the domain it witnessed. A new Collision revokes nothing; No-Gluts
   * governs it.
   */
  #revocation(): string | undefined {
    // mutation-equivalent next-line OptionalChaining `this.#stageArchive.get(this.#stage)?.boundarySnapshot` -> `this.#stageArchive.get(this.#stage).boundarySnapshot`: the stage archive always holds the current stage, so the chain never short-circuits.
    const before = this.#stageArchive.get(this.#stage)?.boundarySnapshot;
    // mutation-equivalent next-line BlockStatement `{ return undefined; }` -> `{}`: the stage archive always holds the current stage, so this branch is never taken.
    // mutation-equivalent next-line ConditionalExpression `before === undefined` -> `false`: the stage archive always holds the current stage, so before is never undefined.
    if (before === undefined) {
      return undefined;
    }
    const now = this.boundaries;
    // A cell set's JSON keeps any two cell sets apart (audit-composite-key-collision).
    const sig = (cells: readonly string[]): string => JSON.stringify([...cells].sort());
    const current = new Map(now.registeredCovers().map((c) => [c.id, c]));
    for (const c of before.registeredCovers()) {
      const after = current.get(c.id);
      if (after === undefined || after.target !== c.target || sig(after.cells) !== sig(c.cells)) {
        return `withdraw the cover "${c.id}"`;
      }
    }
    for (const target of before.nonEmptyBoundaries()) {
      let witnessed: readonly (readonly string[])[];
      try {
        witnessed = before.witnessedCoversOf(target);
      } catch {
        continue; // the current stage could not judge these covers, so none of them grounds anything
      }
      let kept: Set<string>;
      try {
        kept = new Set(now.witnessedCoversOf(target).map(sig));
      } catch (err) {
        return `leave the covers of "${target}" unjudged: ${(err as Error).message}`;
      }
      const lost = witnessed.find((cells) => !kept.has(sig(cells)));
      if (lost !== undefined) {
        return `leave the cover {${lost.join(", ")}} ▷ ${target} unwitnessed`;
      }
    }
    for (const [id, closure] of this.#closures) {
      // mutation-equivalent next-line ConditionalExpression `closure.handles === handleSignature(before, closure.domain)` -> `true`: #revocation runs only under monotoneOnly, where a Declare that would invalidate a closure is refused, so every closure still witnesses its domain at the current stage.
      const witnessedBefore = closure.handles === handleSignature(before, closure.domain);
      if (witnessedBefore && closure.handles !== handleSignature(now, closure.domain)) {
        return `change Dom("${closure.domain}"), which invalidates the closure "${id}"`;
      }
    }
    for (const [id, slot] of this.#slotClosures) {
      // mutation-equivalent next-line ConditionalExpression `slot.handles === handleSignature(before, slot.domain)` -> `true`: #revocation runs only under monotoneOnly, where a Declare that would invalidate a slot closure is refused, so every slot closure still witnesses its domain at the current stage.
      const witnessedBefore = slot.handles === handleSignature(before, slot.domain);
      if (witnessedBefore && slot.handles !== handleSignature(now, slot.domain)) {
        return `change Dom("${slot.domain}"), which invalidates the slot closure "${id}"`;
      }
    }
    return undefined;
  }

  /** Add a base positive witness G+ on non-empty boundary B != ⊥_B. */
  observePositive(
    boundary: string,
    item: Item,
    baseId: string,
    handleAuth?: HandleAuth,
  ): void {
    const observed = snapshotItem(item);
    const auth = snapshotHandleAuth(handleAuth);
    this.#syncBoundaries();
    if (boundary === BOT_BOUNDARY) {
      throw guardError("G04", `Non-Witnessing Law violation: impossible boundary "${BOT_BOUNDARY}" cannot supply a positive witness.`,
      );
    }
    if (observed.kind === "bottom") {
      throw guardError("G07", `Unsatisfiable item "⊥" admits no positive witness on non-empty boundary "${boundary}".`,
      );
    }
    this.#addBaseObservation(boundary, "+", observed, baseId, auth);
  }

  /** Add a base negative exclusion G- on non-empty boundary B != ⊥_B. */
  observeNegative(
    boundary: string,
    item: Item,
    baseId: string,
    handleAuth?: HandleAuth,
  ): void {
    const observed = snapshotItem(item);
    const auth = snapshotHandleAuth(handleAuth);
    this.#syncBoundaries();
    if (boundary === BOT_BOUNDARY) {
      throw guardError("G04", `Cannot record base observation on "${BOT_BOUNDARY}".`);
    }
    this.#addBaseObservation(boundary, "-", observed, baseId, auth);
  }

  /**
   * Record an externally verified natural-deduction theorem back into Σ
   * anchored to any underlying base leaf IDs so Quarantine and Retract propagate cleanly.
   * `introducedGrounds` are the reflections and the identities its derivation introduced; no status reads them.
   */
  recordTheorem(
    boundary: string,
    polarity: Polarity,
    item: Item,
    theoremId: string,
    requiredBaseIds: readonly string[] = [],
    requiredGrounds: readonly GroundDependency[] = [],
    requiredCovers: readonly CoverDependency[] = [],
    introducedGrounds: readonly IntroducedGround[] = [],
  ): void {
    // The kernel's own copies, each read once: what #checkTheorem checks is what the record keeps.
    const theorem = snapshotItem(item);
    const baseIds = Object.freeze([...requiredBaseIds]);
    const grounds = Object.freeze(Array.from(requiredGrounds, snapshotGroundDependency));
    const covers = Object.freeze(Array.from(requiredCovers, snapshotCoverDependency));
    const introduced = Object.freeze(Array.from(introducedGrounds, snapshotIntroducedGround));
    this.#syncBoundaries();
    this.#checkTheorem(boundary, polarity, theorem, theoremId, grounds, covers, introduced);
    this.#usedTheoremIds.add(theoremId);
    this.#track(theorem);
    for (const dep of grounds) {
      this.#track(dep.item);
    }
    this.#theorems.set(theoremId, {
      theoremId,
      boundary,
      polarity,
      item: theorem,
      requiredBaseIds: baseIds,
      requiredGrounds: grounds,
      requiredCovers: covers,
      introducedGrounds: introduced,
    });
    this.#enterStage(`Theorem${polarity}(${boundary}, ${itemKey(theorem)}, ${theoremId})`, [{ kind: "record-theorem" }]);
  }

  /**
   * Why `recordTheorem` would refuse this theorem, or `undefined` if it would record it: the
   * message it would throw, read without recording anything. Admission returns this refusal instead
   * of throwing it (core.md §3 item 12). An item of unknown kind is refused before that, by a throw
   * (G74), as at every entry.
   */
  theoremRefusal(
    boundary: string,
    polarity: Polarity,
    item: Item,
    theoremId: string,
    requiredGrounds: readonly GroundDependency[] = [],
    requiredCovers: readonly CoverDependency[] = [],
    introducedGrounds: readonly IntroducedGround[] = [],
  ): string | undefined {
    // The same copies recordTheorem checks, so the verdict is the one it would reach.
    const theorem = snapshotItem(item);
    const grounds = Array.from(requiredGrounds, snapshotGroundDependency);
    const covers = Array.from(requiredCovers, snapshotCoverDependency);
    const introduced = Array.from(introducedGrounds, snapshotIntroducedGround);
    this.#syncBoundaries();
    try {
      this.#checkTheorem(boundary, polarity, theorem, theoremId, grounds, covers, introduced);
    } catch (error) {
      // Every refusal #checkTheorem throws is a GuardError, so the reason returned is a guard's
      // message; anything else is a kernel fault and propagates.
      if (error instanceof GuardError) {
        return error.message;
      }
      throw error;
    }
    return undefined;
  }

  /** Throws the first reason `recordTheorem` refuses a theorem for; records nothing. */
  #checkTheorem(
    boundary: string,
    polarity: Polarity,
    item: Item,
    theoremId: string,
    requiredGrounds: readonly GroundDependency[],
    requiredCovers: readonly CoverDependency[],
    introducedGrounds: readonly IntroducedGround[],
  ): void {
    if (boundary === BOT_BOUNDARY) {
      throw guardError("G35", polarity === "+"
          ? `Non-Witnessing Law violation: impossible boundary "${BOT_BOUNDARY}" cannot supply a positive theorem.`
          : `Cannot record theorem on "${BOT_BOUNDARY}".`,
      );
    }
    if (polarity === "+" && item.kind === "bottom") {
      throw guardError("G33", `Unsatisfiable item "⊥" admits no positive witness on non-empty boundary "${boundary}".`,
      );
    }
    this.boundaries.nonEmptySubBoundaries(boundary);
    const foreign = this.handleOutsideEveryDomain(item, requiredGrounds);
    if (foreign !== undefined) {
      throw guardError("G32", `Theorem "${theoremId}" names "${foreign.handle}" in ${itemKey(foreign.item)}, a handle in no domain of 𝔅(Σ) (core.md §3 item 12).`,
      );
    }
    this.#refuseUndeclaredBoundary(`Theorem "${theoremId}"`, [
      item,
      ...requiredGrounds.map((dep) => dep.item),
      // An identity over a variable names the domain that a quantifier over the variable does.
      ...introducedGrounds.map((dep) => (dep.over === undefined ? dep.item : forall(dep.over.variable, dep.over.domain, dep.item))),
    ]);
    // A caller that records without a derivation is held to what one introduces.
    const alien = introducedGrounds.find((dep) => !this.#isIntroducible(dep));
    if (alien !== undefined) {
      const over = alien.over === undefined ? "" : ` over ${alien.over.variable} : ${alien.over.domain}`;
      throw guardError("G32", `Theorem "${theoremId}" introduces ${alien.boundary} ⊩${alien.polarity} ${itemKey(alien.item)}${over}, which no derivation introduces (core.md §2 item 7).`,
      );
    }
    // So do the covers it requires, target and cells, which every evaluation judges.
    const declared = new Set(this.boundaries.nonEmptyBoundaries());
    for (const cover of requiredCovers) {
      const undeclared = [cover.boundary, ...cover.cells].find((b) => !declared.has(b));
      if (undeclared !== undefined) {
        throw guardError("G02", `Theorem "${theoremId}" names the boundary "${undeclared}" in a cover of "${cover.boundary}" it requires, which 𝔅(Σ) does not declare (core.md §2 item 7).`,
        );
      }
    }
    if (this.#usedTheoremIds.has(theoremId)) {
      throw guardError("G03", `Theorem identifier "${theoremId}" is already used in this inquiry.`);
    }
  }

  /**
   * Whether a derivation can introduce `dep`: a reflection, which may judge an item of any handle, or an
   * identity `t ≈_B t` on `B` of a term that equiv-refl takes there. An item of a kind without a case here
   * is introduced by none.
   */
  #isIntroducible({ boundary, polarity, item, over }: IntroducedGround): boolean {
    if (!this.#isDefinedNonEmptyBoundary(this.boundaries, boundary)) {
      return false;
    }
    switch (item.kind) {
      case "refl":
        return over === undefined;
      case "equiv": {
        const scope = new Map(over === undefined ? [] : [[over.variable, over.domain]]);
        return (
          polarity === "+" &&
          item.boundary === boundary &&
          item.left === item.right &&
          (over === undefined || over.variable === item.left) &&
          isAdmissibleTerm(this.boundaries, item.left, boundary, scope)
        );
      }
    }
    return false;
  }

  /**
   * The first handle that a theorem's item, or the item of a ground it requires, names outside every
   * domain of 𝔅(Σ), that is outside Dom(⊤_B), if any. No eigenvariable, witness variable or handle
   * outside every domain enters Σ through a recorded theorem (core.md §3 item 12): an eigenvariable
   * is fresh against every handle a domain registers, so it lies outside Dom(⊤_B) too.
   */
  handleOutsideEveryDomain(
    item: Item,
    requiredGrounds: readonly GroundDependency[],
  ): { readonly handle: string; readonly item: Item } | undefined {
    const items = [item, ...[...requiredGrounds].map((dep) => dep.item)].map((i) => snapshotItem(i));
    this.#syncBoundaries();
    return this.#foreignHandle(items);
  }

  /**
   * The first boundary that one of `items` names outside 𝔅(Σ), the non-empty boundaries Σ declares,
   * with its item, if any: the boundary of a congruence, the domain of a quantifier or the boundary
   * of a reflection, at any depth, the items of a reflection's judgment included (core.md §2 item 7,
   * audit-undeclared-boundary-references). The proof checker asks it of the items a derivation
   * introduces (core.md §3 item 12).
   */
  undeclaredBoundary(items: readonly Item[]): { readonly boundary: string; readonly item: Item } | undefined {
    const own = [...items].map((i) => snapshotItem(i));
    this.#syncBoundaries();
    return this.#undeclaredBoundary(own);
  }

  /**
   * The walk behind every refusal of an undeclared boundary: the first boundary that one of `items`
   * names outside `declared`, which is 𝔅(Σ) for the transitions and the proof checker; an
   * evaluation passes 𝔅(Σ) of the stage it reads, with ⊥_B (core.md §5 item 14).
   */
  #undeclaredBoundary(
    items: readonly Item[],
    declared: ReadonlySet<string> = new Set(this.boundaries.nonEmptyBoundaries()),
  ): { readonly boundary: string; readonly item: Item } | undefined {
    for (const entry of items) {
      const boundary = [...collectBoundaryRefs(entry)].find((b) => !declared.has(b));
      if (boundary !== undefined) {
        return { boundary, item: entry };
      }
    }
    return undefined;
  }

  /** Refuse the transition `what` when one of `items` names a boundary outside 𝔅(Σ). */
  #refuseUndeclaredBoundary(what: string, items: readonly Item[]): void {
    const undeclared = this.#undeclaredBoundary(items);
    if (undeclared !== undefined) {
      throw guardError("G01", `${what} names the boundary "${undeclared.boundary}" in ${itemKey(undeclared.item)}, which 𝔅(Σ) does not declare (core.md §2 item 7).`,
      );
    }
  }

  /** The first handle that one of `items` names outside Dom(⊤_B), with its item, if any. */
  #foreignHandle(items: readonly Item[]): { readonly handle: string; readonly item: Item } | undefined {
    const declared = new Set(this.boundaries.handlesOf(TOP_BOUNDARY).map((h) => h.id));
    for (const entry of items) {
      const handle = [...collectHandles(entry)].find((h) => !declared.has(h));
      if (handle !== undefined) {
        return { handle, item: entry };
      }
    }
    return undefined;
  }

  /**
   * Collect every handle identifier mentioned anywhere in Σ or registered boundaries, including
   * those named only by items Σ still tracks: retracted observations and withdrawn constraints
   * (core.md §5 item 14).
   */
  mentionedHandles(): ReadonlySet<string> {
    this.#syncBoundaries();
    const out = new Set<string>();
    // mutation-equivalent next-line BlockStatement `{ for (const h of collectHandles(item)) { out.add(h); } }` -> `{}`: every handle a tracked item names lies in Dom(⊤_B), since Observe± holds an item to Dom(B), theorem admission and Constrain hold theirs to Dom(⊤_B) and no declared domain shrinks, so the loop over the boundaries below adds this handle too.
    for (const item of this.#trackedItems.values()) {
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: every handle a tracked item names lies in Dom(⊤_B), since Observe± holds an item to Dom(B), theorem admission and Constrain hold theirs to Dom(⊤_B) and no declared domain shrinks, so the loop over the boundaries below adds this handle too.
      for (const h of collectHandles(item)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: every handle a tracked item names lies in Dom(⊤_B), since Observe± holds an item to Dom(B), theorem admission and Constrain hold theirs to Dom(⊤_B) and no declared domain shrinks, so the loop over the boundaries below adds this handle too.
        out.add(h);
      }
    }
    // mutation-equivalent next-line BlockStatement `{ for (const h of collectHandles(obs.item)) { out.add(h); } }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
    for (const obs of this.#baseObservations.values()) {
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
      for (const h of collectHandles(obs.item)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
        out.add(h);
      }
    }
    // mutation-equivalent next-line BlockStatement `{ for (const h of collectHandles(thm.item)) { out.add(h); } }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
    for (const thm of this.#theorems.values()) {
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
      for (const h of collectHandles(thm.item)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
        out.add(h);
      }
    }
    // mutation-equivalent next-line BlockStatement `{ for (const h of collectHandles(inc.left)) { out.add(h); } for (const h of collectHandles(inc.right)) { out.add(h); } }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
    for (const inc of this.#incompatibilities) {
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
      for (const h of collectHandles(inc.left)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
        out.add(h);
      }
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
      for (const h of collectHandles(inc.right)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
        out.add(h);
      }
    }
    // mutation-equivalent next-line BlockStatement `{ for (const h of collectHandles(sc.item)) { out.add(h); } }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
    for (const sc of this.#structuralCollapses) {
      // mutation-equivalent next-line BlockStatement `{ out.add(h); }` -> `{}`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
      for (const h of collectHandles(sc.item)) {
        // mutation-equivalent next-line CallExpression `out.add(h);` -> `;`: trackedItems already holds every item a base observation, theorem, incompatibility or collapse names, since each transition tracks them and Retract and Withdraw untrack nothing, so the first loop adds this handle already.
        out.add(h);
      }
    }
    for (const b of this.boundaries.nonEmptyBoundaries()) {
      for (const h of this.boundaries.handlesOf(b)) {
        out.add(h.id);
      }
    }
    return out;
  }

  /**
   * Pure Cancellation / Retraction (Sanskrit prasajya-pratisedha, core.md §2 item 7): remove a
   * specific base leaf, adding nothing to Σ. When no stage-indexed reflection reads the current
   * stage, it reveals records that a conflict suppressed, of either polarity, and creates none
   * (MT-6 (1)); otherwise a reflection can take its first value.
   */
  retract(baseId: string): boolean {
    this.#syncBoundaries();
    if (this.monotoneOnly) {
      throw guardError("G58", "Retract is forbidden when monotoneOnly is enabled.");
    }
    const deleted = this.#baseObservations.delete(baseId);
    if (deleted) {
      this.#enterStage(`Retract(${baseId})`, [{ kind: "retract" }]);
    }
    return deleted;
  }

  /**
   * Register material incompatibility constraint A ⊥_B C in C_B under `constraintId` (a fresh one
   * when omitted), and return the identifier. Both sides name only handles of Dom(⊤_B)
   * (core.md §2 item 7, audit-constraint-foreign-handles).
   */
  addIncompatibility(boundary: string, leftItem: Item, rightItem: Item, constraintId?: string): string {
    // The kernel's own copies, read once: the constraint checked is the constraint stored.
    const left = snapshotItem(leftItem);
    const right = snapshotItem(rightItem);
    this.#syncBoundaries();
    if (boundary === BOT_BOUNDARY) {
      throw guardError("G59", `Cannot add material incompatibility on "${BOT_BOUNDARY}".`);
    }
    this.boundaries.nonEmptySubBoundaries(boundary);
    const foreign = this.#foreignHandle([left, right]);
    if (foreign !== undefined) {
      throw guardError("G19", `Incompatibility names "${foreign.handle}" in ${itemKey(foreign.item)}, a handle in no domain of 𝔅(Σ) (core.md §2 item 7).`,
      );
    }
    this.#refuseUndeclaredBoundary("Incompatibility", [left, right]);
    const id = this.#claimConstraintId(constraintId, "incompatibility");
    this.#track(left, boundary);
    this.#track(right, boundary);
    this.#incompatibilities.push({ id, boundary, left, right });
    this.#enterStage(`Constrain(${itemKey(left)} ⊥_${boundary} ${itemKey(right)})`, [{ kind: "constrain-incompatibility" }]);
    return id;
  }

  /**
   * Register structural boundary collapse B ⊓ [A] = ⊥_B, inducing +(A → ⊥) and -A, under
   * `constraintId` (a fresh one when omitted), and return the identifier. A names only handles of
   * Dom(⊤_B) (core.md §2 item 7, audit-constraint-foreign-handles).
   */
  addStructuralCollapse(boundary: string, collapsed: Item, constraintId?: string): string {
    // The kernel's own copy, read once: the constraint checked is the constraint stored.
    const item = snapshotItem(collapsed);
    this.#syncBoundaries();
    if (boundary === BOT_BOUNDARY) {
      throw guardError("G59", `Cannot add structural collapse on "${BOT_BOUNDARY}".`);
    }
    this.boundaries.nonEmptySubBoundaries(boundary);
    const foreign = this.#foreignHandle([item]);
    if (foreign !== undefined) {
      throw guardError("G19", `Structural collapse names "${foreign.handle}" in ${itemKey(foreign.item)}, a handle in no domain of 𝔅(Σ) (core.md §2 item 7).`,
      );
    }
    this.#refuseUndeclaredBoundary("Structural collapse", [item]);
    const id = this.#claimConstraintId(constraintId, "collapse");
    this.#track(item, boundary);
    this.#track(implies(item, bottom()), boundary);
    this.#structuralCollapses.push({ id, boundary, item });
    this.#enterStage(`Collapse(${boundary} ⊓ [${itemKey(item)}] = ⊥_B)`, [{ kind: "constrain-collapse" }]);
    return id;
  }

  /**
   * Register a witnessed finite exhaustive cover {B_i} ▷ B as an ordered inquiry transition under
   * `constraintId` (a fresh one when omitted), and return the identifier. Later boundary changes
   * may make the cover invalid or unverified (core.md §2 item 5); coverObligations reports it.
   */
  witnessCover(target: string, cells: readonly string[], constraintId?: string): string {
    // The kernel's own copy, read once: the log names the cells the registry checked.
    const cellList = [...cells];
    this.#syncBoundaries();
    const id = this.#nextConstraintId(constraintId);
    this.boundaries.registerCover(target, cellList, id);
    this.#recordConstraintId(id, "cover");
    this.#enterStage(`WitnessCover({${cellList.join(", ")}} ▷ ${target})`, [{ kind: "witness-cover", names: [target, ...cellList] }]);
    return id;
  }

  /**
   * CloseDomain(D) (spec/core.md §2 item 7): register in C_B, for a boundary D ≠ ⊥_B, that the
   * handles of Dom(D) exhaust D. A closed domain licenses the enumerative rules `∀`
   * generic and `∃` exclusion of item 14 for every quantifier over it, and a slot closure `∀`
   * generic for its own universal alone; the closure applies to D itself, never to its
   * sub-boundaries.
   */
  closeDomain(domain: string, constraintId?: string): string {
    this.#syncBoundaries();
    if (domain === BOT_BOUNDARY) {
      throw guardError("G22", `CloseDomain requires a boundary D ≠ "${BOT_BOUNDARY}".`);
    }
    const handles = handleSignature(this.boundaries, domain);
    const id = this.#claimConstraintId(constraintId, "closure");
    this.#closures.set(id, { domain, handles });
    this.#enterStage(`CloseDomain(${domain})`, [{ kind: "close-domain", names: [domain] }]);
    return id;
  }

  /**
   * CloseSlot(D, u) (spec/core.md §2 item 7): register in C_B, for a declared boundary D ≠ ⊥_B and
   * a universal u = ∀(x : D) A(x), with its domain constraint if any, that the handles of Dom(D)
   * exhaust D for u alone, under `constraintId` (a fresh one when omitted), and return the
   * identifier. It licenses the enumerative rule `∀` generic of item 14 for u, up to the names of
   * bound variables, and for no other item: not `∃` exclusion, not another universal over D, not a
   * sub-boundary of D. It gates only while Dom(D) keeps the handle set it witnessed, and u is the key
   * of its gate, not an item Σ tracks. Every refusal comes before the identifier is spent.
   */
  closeSlot(domain: string, universal: Item, constraintId?: string): string {
    // The kernel's own copy, read once: the slot checked is the slot stored.
    const item = snapshotItem(universal);
    this.#syncBoundaries();
    if (!this.boundaries.nonEmptyBoundaries().includes(domain)) {
      throw guardError("G67", `CloseSlot requires a declared boundary D ≠ "${BOT_BOUNDARY}"; "${domain}" is not one (core.md §2 item 7).`);
    }
    if (item.kind !== "forall" || item.domain !== domain) {
      throw guardError("G68", `CloseSlot(${domain}, u) requires u to be a ∀ over "${domain}"; ${itemKey(item)} is not (core.md §2 item 7).`);
    }
    const undeclared = this.#undeclaredBoundary([item]);
    if (undeclared !== undefined) {
      throw guardError("G69", `CloseSlot names the boundary "${undeclared.boundary}" in ${itemKey(item)}, which 𝔅(Σ) does not declare (core.md §2 item 7).`);
    }
    const handles = handleSignature(this.boundaries, domain);
    const id = this.#claimConstraintId(constraintId, "slot-closure");
    this.#slotClosures.set(id, { domain, item, key: alphaKey(item), handles });
    this.#enterStage(`CloseSlot(${domain}, ${itemKey(item)})`, [{ kind: "close-slot" }]);
    return id;
  }

  /**
   * True iff a closure of domain is in force at the current stage: registered in C_B and still
   * witnessing Dom(domain), which only a Declare that widens Dom(⊤_B) changes (core.md §2 item 7).
   */
  isDomainClosed(domain: string): boolean {
    this.#syncBoundaries();
    return this.#closedDomains(this.boundaries).has(domain);
  }

  /** The domains whose closure in C_B witnesses their current handle set in `bounds`. */
  #closedDomains(bounds: BoundarySystem): Set<string> {
    return new Set(
      [...this.#closures.values()]
        .filter((c) => c.handles === handleSignature(bounds, c.domain))
        .map((c) => c.domain),
    );
  }

  /** The alphaKeys of the universals whose slot closure in C_B witnesses its domain's current handle set in `bounds`. */
  #closedSlots(bounds: BoundarySystem): Set<string> {
    return new Set(
      [...this.#slotClosures.values()]
        .filter((s) => s.handles === handleSignature(bounds, s.domain))
        .map((s) => s.key),
    );
  }

  /** The incompatibilities A ⊥_B C in force in C_B. */
  incompatibilitiesInForce(): readonly IncompatibilityConstraint[] {
    this.#syncBoundaries();
    return [...this.#incompatibilities];
  }

  /** The structural collapses B ⊓ [A] = ⊥_B in force in C_B. */
  collapsesInForce(): readonly { readonly id: string; readonly boundary: string; readonly item: Item }[] {
    this.#syncBoundaries();
    return [...this.#structuralCollapses];
  }

  /** The kind of the constraint `constraintId` in force in C_B, or undefined. */
  constraintKind(constraintId: string): ConstraintKind | undefined {
    this.#syncBoundaries();
    return this.#constraintKinds.get(constraintId);
  }

  /**
   * Withdraw(c) (Pure Cancellation, core.md §2 item 7): remove the constraint `constraintId` (an
   * incompatibility, structural collapse, cover, closure or slot closure) from C_B without adding anything to
   * Σ. The items it named stay tracked. Returns false when no such constraint is in force.
   */
  withdraw(constraintId: string): boolean {
    this.#syncBoundaries();
    if (this.monotoneOnly) {
      throw guardError("G58", "Withdraw is forbidden when monotoneOnly is enabled.");
    }
    const kind = this.#constraintKinds.get(constraintId);
    if (kind === undefined) {
      return false;
    }
    let act: Act = { kind: WITHDRAW_KIND[kind] };
    switch (kind) {
      case "incompatibility": {
        const i = this.#incompatibilities.findIndex((c) => c.id === constraintId);
        this.#incompatibilities.splice(i, 1);
        break;
      }
      case "collapse": {
        const i = this.#structuralCollapses.findIndex((c) => c.id === constraintId);
        this.#structuralCollapses.splice(i, 1);
        break;
      }
      case "closure":
        act = { ...act, names: [this.#closures.get(constraintId)!.domain] };
        this.#closures.delete(constraintId);
        break;
      case "slot-closure":
        act = { kind: "withdraw-slot-closure" };
        this.#slotClosures.delete(constraintId);
        break;
      case "cover": {
        const cover = this.boundaries.registeredCovers().find((c) => c.id === constraintId)!;
        act = { ...act, names: [cover.target, ...cover.cells] };
        this.boundaries.withdrawCover(constraintId);
        break;
      }
      // mutation-equivalent next-line ConditionalExpression `default: {…}` -> `default:`: unreachable, since only #recordConstraintId writes #constraintKinds, from a parameter typed ConstraintKind, and tsc refuses this switch unless a case above takes each ConstraintKind.
      // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: unreachable, since only #recordConstraintId writes #constraintKinds, from a parameter typed ConstraintKind, and tsc refuses this switch unless a case above takes each ConstraintKind.
      default: {
        // A constraint kind with no case above fails to compile here, so Withdraw removes every kind of constraint it can find.
        const never: never = kind;
        // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: unreachable, since only #recordConstraintId writes #constraintKinds, from a parameter typed ConstraintKind, and tsc refuses this switch unless a case above takes each ConstraintKind.
        // mutation-equivalent next-line StringLiteral `` `Internal error: Withdraw has no case for the constraint kind ${JSON.stringify(never)}.` `` -> ``` `` ```: unreachable, since only #recordConstraintId writes #constraintKinds, from a parameter typed ConstraintKind, and tsc refuses this switch unless a case above takes each ConstraintKind.
        throw guardError("G54", `Internal error: Withdraw has no case for the constraint kind ${JSON.stringify(never)}.`);
      }
    }
    this.#constraintKinds.delete(constraintId);
    this.#enterStage(`Withdraw(${constraintId})`, [act]);
    return true;
  }

  /** The identifier for a new constraint: `requested`, refused if ever used, or a fresh one. */
  #nextConstraintId(requested: string | undefined): string {
    if (requested !== undefined) {
      if (this.#usedConstraintIds.has(requested)) {
        throw guardError("G03", `Constraint identifier "${requested}" is already used in this inquiry.`);
      }
      return requested;
    }
    let id: string;
    do {
      this.#constraintCounter += 1;
      id = `c${this.#constraintCounter}`;
    } while (this.#usedConstraintIds.has(id));
    return id;
  }

  #recordConstraintId(id: string, kind: ConstraintKind): void {
    this.#usedConstraintIds.add(id);
    this.#constraintKinds.set(id, kind);
  }

  #claimConstraintId(requested: string | undefined, kind: ConstraintKind): string {
    const id = this.#nextConstraintId(requested);
    this.#recordConstraintId(id, kind);
    return id;
  }

  /** Verify that targetBoundary and all boundaries referenced inside targetItem existed as non-empty at `stage`. */
  isReflectionWellScopedAtStage(
    stage: number,
    targetBoundary: string,
    targetItem: Item,
  ): boolean {
    const item = snapshotItem(targetItem);
    this.#syncBoundaries();
    return this.#reflectionWellScoped(stage, targetBoundary, item);
  }

  /** isReflectionWellScopedAtStage without #syncBoundaries, for the readers of a frozen stage. */
  #reflectionWellScoped(stage: number, targetBoundary: string, targetItem: Item): boolean {
    // mutation-equivalent next-line LogicalOperator `!Number.isInteger(stage) || stage < 0` -> `!Number.isInteger(stage) && stage < 0`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line LogicalOperator `!Number.isInteger(stage) || stage < 0 || stage > this.#stage` -> `(!Number.isInteger(stage) || stage < 0) && stage > this.#stage`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line BlockStatement `{ return false; }` -> `{}`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line ConditionalExpression `!Number.isInteger(stage) || stage < 0 || stage > this.#stage` -> `false`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line ConditionalExpression `!Number.isInteger(stage) || stage < 0` -> `false`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line ConditionalExpression `stage < 0` -> `false`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    // mutation-equivalent next-line ConditionalExpression `stage > this.#stage` -> `false`: the archive holds exactly the stages from 0 to the current one, so for any other stage the lookup below finds no record and the method returns false as well.
    if (!Number.isInteger(stage) || stage < 0 || stage > this.#stage) {
      return false;
    }
    const priorRecord = this.#stageArchive.get(stage);
    // mutation-equivalent next-line BlockStatement `{ return false; }` -> `{}`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
    // mutation-equivalent next-line ConditionalExpression `priorRecord === undefined` -> `false`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
    if (priorRecord === undefined) {
      // mutation-equivalent next-line BooleanLiteral `false` -> `true`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
      return false;
    }
    const priorBounds = priorRecord.boundarySnapshot;
    if (!this.#isDefinedNonEmptyBoundary(priorBounds, targetBoundary)) {
      return false;
    }
    for (const bRef of collectBoundaryRefs(targetItem)) {
      if (!this.#isDefinedNonEmptyBoundary(priorBounds, bRef)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Attempt RefineBoundary(fromBoundary -> toBoundary) obeying M1 + M2.
   * Rejects circular predicates (M1(i)) and bare contingent handle excisions (M1(ii)),
   * and refuses a universal that no certain record on fromBoundary refutes once its own word is left out
   * (M2, CORE-23). It reads no status after the refinement, and it erases no refutation: a refinement tracks
   * nothing (CORE-18).
   * The checks are those of #refusalOf, read on the current Σ. A refusal by a pre-check that finds
   * the request ill-formed is thrown, and so is an error an evaluation of the chain throws, as before
   * the guard was split out; any other refusal is returned.
   */
  refineBoundary(req: M1RefinementRequest): M1Result {
    // The kernel's own copy, read once: the guards check what the record keeps and the log names.
    const request = snapshotRefinementRequest(req);
    this.#syncBoundaries();
    const verdict = this.#refusalOf(this.#currentView(), request);
    if (!verdict.ok) {
      if (verdict.code === "evaluation-error") {
        throw verdict.cause.error;
      }
      if (
        verdict.code === "pre-not-sub-boundary" ||
        verdict.code === "pre-outside-domains" ||
        verdict.code === "pre-undeclared-boundary" ||
        verdict.code === "pre-target-parents"
      ) {
        throw relayedError(verdict, verdict.message);
      }
      return relayed(verdict, { ok: false, violation: verdict.code, reason: verdict.message });
    }
    // The record keeps the whole request, with the criterion variable resolved; it tracks nothing
    // (CORE-18).
    this.#refinements.push({
      fromBoundary: request.fromBoundary,
      toBoundary: request.toBoundary,
      originalUniversal: request.originalUniversal,
      targetRelation: request.targetRelation,
      criterionItem: request.criterionItem,
      criterionVariable: verdict.bindVar,
    });
    this.#enterStage(`RefineBoundary(${request.fromBoundary} → ${request.toBoundary})`, [{ kind: "refine-boundary" }]);
    return {
      ok: true,
      fromBoundary: request.fromBoundary,
      toBoundary: request.toBoundary,
      originalStatusBefore: verdict.statusBefore,
      ...(verdict.ownWordAside ? { refutedWithoutItsOwnWord: true } : {}),
    };
  }

  /**
   * The current stage as a guard view: its archived record with the live registry, which equals the
   * archived one once #syncBoundaries has run.
   */
  #currentView(): StageRecord {
    const currentRecord = this.#stageArchive.get(this.#stage);
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
    // mutation-equivalent next-line ConditionalExpression `currentRecord === undefined` -> `false`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
    if (currentRecord === undefined) {
      // mutation-equivalent next-line StringLiteral `` `Missing archived inquiry stage ${this.#stage}.` `` -> ``` `` ```: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
      throw guardError("G54", `Missing archived inquiry stage ${this.#stage}.`);
    }
    return { ...currentRecord, boundarySnapshot: this.boundaries };
  }

  /**
   * The refusal a refinement request gets from the checks that admit it, read on `view`: a stage
   * record with a frozen registry (core.md §2 item 7). It changes nothing and never calls
   * #syncBoundaries, so the standing verdict can replay it on any stage. Every refusal is a value,
   * the pre-checks' included; an error an evaluation throws is the refusal `evaluation-error`.
   */
  #refusalOf(view: StageRecord, req: M1RefinementRequest): GuardVerdict {
    try {
      return this.#guardChain(view, req);
    } catch (error) {
      const message = error instanceof Error ? error.message : String(error);
      // A guard's error keeps its guard; an error no guard threw is a kernel fault (G54).
      return error instanceof GuardError
        ? relayed(error, { ok: false, code: "evaluation-error", message, cause: { error } })
        : refused("G54", { ok: false, code: "evaluation-error", message, cause: { error } });
    }
  }

  #guardChain(view: StageRecord, req: M1RefinementRequest): GuardVerdict {
    const bounds = view.boundarySnapshot;
    if (
      req.toBoundary === BOT_BOUNDARY ||
      !bounds.refines(req.toBoundary, req.fromBoundary)
    ) {
      return refused("G46", {
        ok: false,
        code: "pre-not-sub-boundary",
        message: `Invalid refinement: "${req.toBoundary}" must be a non-empty sub-boundary of "${req.fromBoundary}".`,
      });
    }

    // The universal and the criterion name, besides the variables their own quantifiers bind and the
    // criterion's template variable, only handles of Dom(⊤_B): a request that names another handle is
    // refused before M2 evaluates the universal and before anything is recorded, so it leaves Σ as it
    // was (core.md §2 item 7, audit-refinement-foreign-handles). A handle of another
    // boundary's domain passes here; M1(ii) below holds the criterion to Dom(B).
    const bindVar = criterionVariableOf(req);
    const criterionHandles = collectHandles(req.criterionItem);
    criterionHandles.delete(bindVar);
    const domains = new Set(bounds.handlesOf(TOP_BOUNDARY).map((h) => h.id));
    const named = [
      ["universal", collectHandles(req.originalUniversal)],
      ["criterion", criterionHandles],
    ] as const;
    for (const [part, handles] of named) {
      const foreign = [...handles].find((h) => !domains.has(h));
      if (foreign !== undefined) {
        return refused("G08", {
          ok: false,
          code: "pre-outside-domains",
          message: `The ${part} of RefineBoundary names "${foreign}", a handle in no domain of 𝔅(Σ) (core.md §2 item 7).`,
        });
      }
    }
    // Both name only boundaries of 𝔅(Σ), so M2 never evaluates a domain that Σ does not declare
    // (audit-undeclared-boundary-references).
    const undeclared = this.#undeclaredBoundary(
      [req.originalUniversal, req.criterionItem],
      new Set(bounds.nonEmptyBoundaries()),
    );
    if (undeclared !== undefined) {
      return refused("G63", {
        ok: false,
        code: "pre-undeclared-boundary",
        message: `RefineBoundary names the boundary "${undeclared.boundary}" in ${itemKey(undeclared.item)}, which 𝔅(Σ) does not declare (core.md §2 item 7).`,
      });
    }

    // The request must name a relation of the universal, and the refinement must excise a handle:
    // RefineBoundary narrows the regime past a counterexample (core.md §2 item 7).
    // collectRelations writes each relation as nameKey does (audit-item-key-injectivity).
    if (!collectRelations(req.originalUniversal).has(nameKey(req.targetRelation))) {
      return refused("G09", {
        ok: false,
        code: "M1-target-absent",
        message: `The target relation "${req.targetRelation}" does not occur in the universal ${itemKey(req.originalUniversal)}.`,
      });
    }
    const keptHandles = new Set(bounds.handlesOf(req.toBoundary).map((h) => h.id));
    if (bounds.handlesOf(req.fromBoundary).every((h) => keptHandles.has(h.id))) {
      return refused("G10", {
        ok: false,
        code: "M1-empty-excision",
        message: `RefineBoundary(${req.fromBoundary} → ${req.toBoundary}) excises no handle of Dom(${req.fromBoundary}).`,
      });
    }
    // The sort of the universal: item 7 narrows B past a counterexample to a ∀ over B, so the
    // universal is a ∀ whose domain is B, with or without a domain constraint (core.md §2 item 7).
    const universal = req.originalUniversal;
    if (universal.kind !== "forall" || universal.domain !== req.fromBoundary) {
      return refused("G61", {
        ok: false,
        code: "M2-out-of-sort",
        message: `The universal ${itemKey(universal)} of RefineBoundary is no ∀ over "${req.fromBoundary}" (core.md §2 item 7).`,
      });
    }

    // From here on the checks read by CORE-23: only the evidence settles a conflict, and the claimant's
    // own acts speak and contest. One check reads each state once for all of them.
    const check: Check = { scope: scopeOf(bounds, req.fromBoundary, req.toBoundary), stages: new Map() };
    const doubled = targetWithParents(bounds, check.scope);
    if (doubled !== undefined) {
      return refused("G75", { ok: false, code: "pre-target-parents", message: parentsMessage(doubled) });
    }

    // M2: with the claim's own word left out, a certain record refutes it. The status it is reported with
    // counts that word, and a state without an evaluation admits nothing.
    const statusBefore = this.#evaluateRecord(view, [universal]).localStatus(req.fromBoundary, universal);
    const claimed = this.#readFor(check, view, [universal]);
    const unclaimed = setsOf(claimed.input, claimed.program, universal);
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
    if (!unclaimed.certain.hasRecord(req.fromBoundary, "-", universal)) {
      // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
      const contested = unclaimed.possible.hasRecord(req.fromBoundary, "-", universal);
      return refused("G45", {
        ok: false,
        code: "M2-not-refuted",
        message: `Original claim on "${req.fromBoundary}", reported as "${statusBefore}", is not refuted: with its own word left out, ${
          contested
            ? `what speaks against it is possible and not certain.${doubtOf(claimed, unclaimed, { boundary: req.fromBoundary, polarity: "-", item: universal })}`
            : "nothing possible speaks against it."
        }`,
      });
    }

    // M1(i) Non-Circularity: δ cannot reference targetRelation.
    const criterionRels = collectRelations(req.criterionItem);
    if (criterionRels.has(nameKey(req.targetRelation))) {
      return refused("G13", {
        ok: false,
        code: "M1-circular",
        message: `M1(i) Non-Circularity violation: splitting criterion references target relation "${req.targetRelation}".`,
      });
    }

    // M1(i), indirect reference: no literal of the universal on B' is reached from a literal of δ
    // along the links of Σ (CORE-22). The check queries the universal and δ(h) for each h of Dom(B),
    // as the domain binding below does.
    const queried = queriedBy(bounds, req);
    const binding = this.#readFor(check, view, queried);
    const linked = this.#linkedLiteral(check, view, binding.sets.possible, queried, req.criterionItem, universal, req.toBoundary);
    if (linked !== undefined) {
      return refused("G14", {
        ok: false,
        code: "M1-circular",
        message: `M1(i) Non-Circularity violation: the links of Σ lead from the splitting criterion to the literal ${linked} of the universal on "${req.toBoundary}" (core.md §2, CORE-22).`,
      });
    }

    // M1(ii) Non-Contingent Structural Definability: every handle δ names, besides its template
    // variable and the variables its own quantifiers bind, lies in Dom(B) and is not contingent
    // there (core.md §2 item 7). No occurrence of the template variable denotes a handle.
    for (const h of criterionHandles) {
      const spec = bounds.getHandle(req.fromBoundary, h);
      if (spec === undefined) {
        return refused("G16", {
          ok: false,
          code: "M1-foreign-handle",
          message: `M1(ii) violation: splitting criterion names handle "${h}", which is not in Dom("${req.fromBoundary}").`,
        });
      }
      if (spec.kind === "contingent") {
        return refused("G16k", {
          ok: false,
          code: "M1-contingent-excision",
          message: `M1(ii) violation: splitting criterion excises contingent handle "${h}".`,
        });
      }
    }

    // M1(iii) Independent Excess-Content Witness (Anti-Proxy Guard):
    // When contingent handles are excised, reject vacuous sub-boundaries and require at least one
    // surviving handle u in toBoundary where δ(u) certainly carries a Live (+) witness and nothing
    // possible speaks against the universal (and no surviving handle possibly witnesses Live (-)). The
    // universal is a ∀ over B, so the evaluation already holds its instance on every surviving handle
    // of Dom(B).
    const fromHandles = bounds.handlesOf(req.fromBoundary);
    const toHandleIds = new Set(bounds.handlesOf(req.toBoundary).map((h) => h.id));
    const instanceOf = (h: string): Item => substituteHandle(req.criterionItem, bindVar, h);
    // For the message of a refusal: what keeps a possible record on B from being certain.
    const doubt = (read: GateRead, polarity: Polarity, item: Item): string =>
      doubtOf(read, read.sets, { boundary: req.fromBoundary, polarity, item });
    const removedContingent = fromHandles.filter(
      (h) => h.kind === "contingent" && !toHandleIds.has(h.id),
    );
    if (removedContingent.length > 0) {
      if (toHandleIds.size === 0) {
        return refused("G17b", {
          ok: false,
          code: "M1-unwitnessed-proxy",
          message: `M1(iii) violation: target boundary "${req.toBoundary}" has no surviving handles (vacuous excision).`,
        });
      }
      const survivingHandles = fromHandles.filter((h) => toHandleIds.has(h.id));
      const probeItems = survivingHandles.map((h) => instanceOf(h.id));
      const witnessing = this.#readFor(check, view, [universal, ...probeItems]);
      const { certain, possible } = witnessing.sets;
      const inconsistentSurvivor = survivingHandles.find((h) =>
        // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
        possible.isLive(req.fromBoundary, "-", instanceOf(h.id)),
      );
      if (inconsistentSurvivor !== undefined) {
        return refused("G17c", {
          ok: false,
          code: "M1-unwitnessed-proxy",
          message: `M1(iii) violation: surviving handle "${inconsistentSurvivor.id}" in "${req.toBoundary}" possibly witnesses negation of splitting criterion δ on "${req.fromBoundary}".${doubt(witnessing, "-", instanceOf(inconsistentSurvivor.id))}`,
        });
      }
      const claimAt = (h: string): Item => substituteHandle(universal.body, universal.variable, h);
      const hasIndependentLiveWitness = survivingHandles.some(
        (h) =>
          // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
          !possible.hasRecord(req.fromBoundary, "-", claimAt(h.id)) &&
          !possible.isObstructed(req.fromBoundary, claimAt(h.id)) &&
          certain.isLive(req.fromBoundary, "+", instanceOf(h.id)),
      );
      if (!hasIndependentLiveWitness) {
        const missing = whyNoWitness(witnessing, req.fromBoundary, survivingHandles.map((h) => ({ handle: h.id, criterion: instanceOf(h.id), claim: claimAt(h.id) })));
        return refused("G17b", {
          ok: false,
          code: "M1-unwitnessed-proxy",
          message: `M1(iii) violation: splitting criterion lacks an independent Live positive witness (+δ), certain, on a non-refuted surviving handle of "${req.toBoundary}".${missing}`,
        });
      }
    }

    // M1, domain binding: Live -δ(h) on B is certain for every excised handle and not possible for a kept
    // one. A handle whose δ is Open stays in B', and one whose exclusion is possible and not certain can be
    // neither kept nor excised.
    for (const h of fromHandles) {
      // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
      if (!toHandleIds.has(h.id) && !binding.sets.certain.isLive(req.fromBoundary, "-", instanceOf(h.id))) {
        return refused("G18", {
          ok: false,
          code: "M1-unbound-criterion",
          message: `M1 domain binding violation: handle "${h.id}" is excised from "${req.fromBoundary}" without a certain Live exclusion of the splitting criterion δ(${h.id}).${doubt(binding, "-", instanceOf(h.id))}`,
        });
      }
      // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
      if (toHandleIds.has(h.id) && binding.sets.possible.isLive(req.fromBoundary, "-", instanceOf(h.id))) {
        return refused("G18", {
          ok: false,
          code: "M1-unbound-criterion",
          message: `M1 domain binding violation: handle "${h.id}" is kept in "${req.toBoundary}" although a Live exclusion of δ(${h.id}) is possible on "${req.fromBoundary}".${doubt(binding, "-", instanceOf(h.id))}`,
        });
      }
    }
    return { ok: true, bindVar, statusBefore, ownWordAside: statusBefore !== "Excluded" && statusBefore !== "Collision" };
  }

  /**
   * The standing verdict of the record `r` on the stage `record`: what its request gets from
   * #refusalOf on the stage with every record of that request erased (σ ∖ r) (core.md §2 item 7,
   * standing admissibility). A refinement tracks nothing (CORE-18), so it is the verdict #refusalOf
   * gives on `record` itself.
   */
  #standingVerdict(record: StageRecord, r: RecordedRefinement): GuardVerdict {
    const key = recordedRequestKey(r);
    return this.#refusalOf(
      // mutation-equivalent next-line MethodExpression `record.refinements.filter((x) => recordedRequestKey(x) !== key)` -> `record.refinements`: a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever records the stage keeps.
      // mutation-equivalent next-line ArrowFunction `(x) => recordedRequestKey(x) !== key` -> `() => undefined`: a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever records the stage keeps.
      // mutation-equivalent next-line ConditionalExpression `recordedRequestKey(x) !== key` -> `true`: a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever records the stage keeps.
      // mutation-equivalent next-line ConditionalExpression `recordedRequestKey(x) !== key` -> `false`: a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever records the stage keeps.
      // mutation-equivalent next-line EqualityOperator `recordedRequestKey(x) !== key` -> `recordedRequestKey(x) === key`: a refinement tracks nothing (CORE-18) and #refusalOf reads no record of refinements, so the refusal is the same whichever records the stage keeps.
      { ...record, refinements: record.refinements.filter((x) => recordedRequestKey(x) !== key) },
      requestOf(r),
    );
  }

  /** Evaluate Π(Σ) for the current Σ with the query set Q = extraItems. */
  evaluate(extraItems: readonly Item[] = []): EvaluationSnapshot {
    // The kernel's own copies of the query, read once: the walk that refuses an undeclared boundary
    // reads the items the evaluation judges.
    const query = Array.from(extraItems, snapshotItem);
    this.#syncBoundaries();
    const currentRecord = this.#stageArchive.get(this.#stage);
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
    // mutation-equivalent next-line ConditionalExpression `currentRecord === undefined` -> `false`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
    if (currentRecord === undefined) {
      // mutation-equivalent next-line StringLiteral `` `Missing archived inquiry stage ${this.#stage}.` `` -> ``` `` ```: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: #captureStage archives every stage the inquiry reaches, the current one included, so the record is always found.
      throw guardError("G54", `Missing archived inquiry stage ${this.#stage}.`);
    }
    // The lazy readers of the snapshot read the archived record: its registry is the live one,
    // frozen, since #syncBoundaries has just archived any pending Declare.
    return this.#evaluateRecord({ ...currentRecord, boundarySnapshot: this.boundaries }, query, currentRecord);
  }

  /** Evaluate the frozen historical inquiry state at `stage` (0 <= stage <= current stage). */
  evaluateAtStage(stage: number, extraItems: readonly Item[] = []): EvaluationSnapshot {
    // As in evaluate, the kernel's own copies of the query, read once.
    const query = Array.from(extraItems, snapshotItem);
    this.#syncBoundaries();
    if (!Number.isInteger(stage) || stage < 0 || stage > this.#stage) {
      throw guardError("G60", `Invalid stage ${stage}; expected integer in [0, ${this.#stage}].`);
    }
    const record = this.#stageArchive.get(stage);
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
    // mutation-equivalent next-line ConditionalExpression `record === undefined` -> `false`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
    if (record === undefined) {
      // mutation-equivalent next-line StringLiteral `` `Missing archived inquiry stage ${stage}.` `` -> ``` `` ```: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: the check above admits only an integer stage from 0 to the current one, and #captureStage archives every such stage, so the record is always found.
      throw guardError("G54", `Missing archived inquiry stage ${stage}.`);
    }
    return this.#evaluateRecord(record, query);
  }

  /** The well-founded model of Π(Σ) at the stage of `record` with `extraItems` as Q. */
  #report(record: StageRecord, extraItems: readonly Item[]): ReturnType<typeof evaluatePi> {
    return evaluatePi(this.#input(record, extraItems));
  }

  /** What `check` reads of the stage of `record` with `query` as Q (CORE-23). */
  #readFor(check: Check, record: StageRecord, query: readonly Item[]): GateRead {
    const input = this.#input(record, query, check);
    const program = groundProgram(input);
    return { input, program, sets: setsOf(input, program) };
  }

  /**
   * What is settled, certain and possible at the closed stage of `record` with `query` as Q, for a check
   * that has reached it through a reflection (CORE-23). It is worked out once in a check.
   */
  #setsAt(check: Check, record: StageRecord, query: readonly Item[]): EvidenceSets {
    const { sets } = stageReading(check, record);
    const key = JSON.stringify(query.map((it) => alphaKey(it)));
    const made = sets.get(key) ?? this.#readFor(check, record, query).sets;
    sets.set(key, made);
    return made;
  }

  /**
   * Whether the evidence has closed `stage` for the state of `record`: one of its acts came at that stage
   * or later, and before that state (CORE-23). A stage holds the acts that made it.
   */
  #closedByEvidence(stage: number, record: StageRecord, targets: ReadonlySet<string>): boolean {
    for (let at = stage + 1; at <= record.stage; at++) {
      if (this.#stageArchive.get(at)!.acts.some((act) => isEvidenceAct(act, targets))) {
        return true;
      }
    }
    return false;
  }

  /** The input of Π(Σ) at the stage of `record` with `extraItems` as Q, for `check` with what the gate asks of it. */
  #input(record: StageRecord, extraItems: readonly Item[], check?: Check): PiInput {
    const bounds = record.boundarySnapshot;
    const boundaries = bounds.nonEmptyBoundaries();
    // An evaluation is an entry point like the transitions: it refuses a query member that names a
    // boundary outside 𝔅(Σ) of the stage it reads, other than ⊥_B, at any depth (core.md §5 item 14,
    // audit-undeclared-boundary-queries). The items of Σ passed the same walk when their
    // transitions admitted them, and boundaries are never undefined, so only Q needs it.
    const undeclared = this.#undeclaredBoundary(extraItems, new Set([...boundaries, BOT_BOUNDARY]));
    if (undeclared !== undefined) {
      throw guardError("G01", `The query names the boundary "${undeclared.boundary}" in ${itemKey(undeclared.item)}, which 𝔅(Σ) does not declare at stage ${record.stage} (core.md §5 item 14).`,
      );
    }
    const tracked = check === undefined ? [...record.trackedItems.values()] : trackedForGate(record);
    const universe = buildUniverse(bounds, boundaries, [...tracked, ...extraItems]);

    // Structural reflection values (item 3): a stage-indexed reflection on a frozen earlier
    // stage receives the value its target judgment has there; other reflections receive none.
    const values: PiInput["reflectionValues"][number][] = [];
    for (const it of universe) {
      // mutation-equivalent next-line LogicalOperator `it.kind !== "refl" || it.targetStage === undefined` -> `it.kind !== "refl" && it.targetStage === undefined`: the next check skips the same items: an item without a stage, as every item other than a reflection is, fails Number.isInteger(it.targetStage).
      // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: the next check skips the same items: an item without a stage, as every item other than a reflection is, fails Number.isInteger(it.targetStage).
      // mutation-equivalent next-line ConditionalExpression `it.kind !== "refl" || it.targetStage === undefined` -> `false`: the next check skips the same items: an item without a stage, as every item other than a reflection is, fails Number.isInteger(it.targetStage).
      // mutation-equivalent next-line ConditionalExpression `it.kind !== "refl"` -> `false`: only a reflection has a targetStage, so any other item meets the second disjunct with an undefined stage and is skipped as well.
      // mutation-equivalent next-line ConditionalExpression `it.targetStage === undefined` -> `false`: a reflection without a stage fails Number.isInteger(it.targetStage) on the next line and is skipped there.
      if (it.kind !== "refl" || it.targetStage === undefined) {
        continue;
      }
      // mutation-equivalent next-line ConditionalExpression `!Number.isInteger(it.targetStage) || it.targetStage < 0` -> `false`: isReflectionWellScopedAtStage refuses a non-integer or negative stage on its own, so such a reflection still receives no value.
      // mutation-equivalent next-line ConditionalExpression `it.targetStage < 0` -> `false`: isReflectionWellScopedAtStage refuses a negative stage on its own, so such a reflection still receives no value.
      // mutation-equivalent next-line LogicalOperator `!Number.isInteger(it.targetStage) || it.targetStage < 0` -> `!Number.isInteger(it.targetStage) && it.targetStage < 0`: isReflectionWellScopedAtStage refuses a non-integer or negative stage on its own, so such a reflection still receives no value.
      if (!Number.isInteger(it.targetStage) || it.targetStage < 0 || it.targetStage >= record.stage) {
        continue;
      }
      // A level outside ℕ, of this reflection or of one within it, makes the comparison below false.
      if (!reflectionLevelsAreNatural(it) || it.reflectedLevel < computeItemLevel(it.targetItem)) {
        continue;
      }
      if (!this.#reflectionWellScoped(it.targetStage, it.targetBoundary, it.targetItem)) {
        continue;
      }
      const priorRecord = this.#stageArchive.get(it.targetStage);
      // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: isReflectionWellScopedAtStage has just found the archived record of this stage, so the lookup always succeeds.
      // mutation-equivalent next-line ConditionalExpression `priorRecord === undefined` -> `false`: isReflectionWellScopedAtStage has just found the archived record of this stage, so the lookup always succeeds.
      if (priorRecord === undefined) {
        continue;
      }
      if (check !== undefined) {
        // The gate reads the judgment in what is settled, certain and possible at the stage (CORE-23).
        const { settled, certain, possible } = this.#setsAt(check, priorRecord, [it.targetItem]);
        const read = { settled: judgedIn(settled, it), certain: judgedIn(certain, it), possible: judgedIn(possible, it) };
        const closed = this.#closedByEvidence(it.targetStage, record, check.scope.targets);
        values.push(...reflectionValues(it.targetStatus, read, closed).map((value) => ({ item: it, ...value })));
        continue;
      }
      const priorSnap = this.#evaluateRecord(priorRecord, [it.targetItem]);
      // A record whose authority is Undetermined at its stage gives the reflection no value, so the
      // reflection stays Open (core.md §1 item 3; audit-reflection-authority-flattening).
      if (
        it.targetStatus === undefined &&
        priorSnap.authorityOf(it.targetBoundary, it.targetPolarity, it.targetItem) === "Undetermined"
      ) {
        continue;
      }
      const holds =
        it.targetStatus !== undefined
          ? priorSnap.localStatus(it.targetBoundary, it.targetItem) === it.targetStatus
          : priorSnap.isLive(it.targetBoundary, it.targetPolarity, it.targetItem);
      values.push({ item: it, polarity: holds ? "+" : "-" });
    }

    return {
      bounds,
      boundaries,
      universe,
      // Stratified queries (item 14, Atoms): U(Σ, ∅) of the stage evaluated.
      lowerKeys: new Set(buildUniverse(bounds, boundaries, tracked).map(alphaKey)),
      observations: [...record.baseObservations.values()],
      baseObservations: record.baseObservations,
      theorems: [...record.theorems.values()],
      incompatibilities: record.incompatibilities,
      collapses: record.structuralCollapses,
      closedDomains: record.closedDomains,
      closedSlots: record.closedSlots,
      reflectionValues: values,
      gate: check === undefined ? undefined : gateReading(check, record, extraItems),
    };
  }

  #evaluateRecord(
    record: StageRecord,
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: every call of #evaluateRecord passes extraItems, so the default is never used.
    extraItems: readonly Item[] = [],
    frozen: StageRecord = record,
  ): EvaluationSnapshot {
    const bounds = record.boundarySnapshot;
    const report = this.#report(record, extraItems);
    const { boundaries } = report;
    const probe = new EvaluationSnapshot(report);
    const overlapObligations: OverlapObligation[] = [];
    for (const { left, right, items } of crossedPairs(probe, boundaries)) {
      if (bounds.meetStatus(left, right).kind === "unknown") {
        overlapObligations.push(...items.map((item) => ({ left, right, itemKey: itemKey(item) })));
      }
    }
    const coverObligations: CoverObligation[] = [];
    for (const c of bounds.registeredCovers()) {
      const validity = bounds.coverValidity(c.id);
      if (validity.kind !== "valid") {
        coverObligations.push({
          coverId: c.id,
          target: c.target,
          cells: c.cells,
          validity: validity.kind,
          witnesses: validity.witnesses,
        });
      }
    }
    // The verdict on a record is taken once, whatever is read of it.
    const verdicts = new Map<RecordedRefinement, GuardVerdict>();
    const verdictOn = (r: RecordedRefinement): GuardVerdict => {
      const verdict = verdicts.get(r) ?? this.#standingVerdict(frozen, r);
      // mutation-equivalent next-line CallExpression `verdicts.set(r, verdict);` -> `;`: the map only saves work. #standingVerdict reads the archived record, its frozen registry and earlier archived stages, none of which changes, so it gives the same verdict each time.
      verdicts.set(r, verdict);
      return verdict;
    };
    return new EvaluationSnapshot(report, {
      overlap: overlapObligations,
      cover: coverObligations,
      refinements: frozen.refinements,
      // The obligations of a record are computed only when read, on the frozen stage (core.md §2 item 7).
      kept: (r) => this.#keptOf(frozen, r),
      standing: (r) => standingObligations(r, verdictOn(r)),
      ownWordAside: (r) => {
        const verdict = verdictOn(r);
        return verdict.ok && verdict.ownWordAside;
      },
    });
  }

  /**
   * The revision obligations of the record `r` (core.md §2 item 7, M1(iv)): the kept handles for which
   * `Live -δ(h)` is possible on B (CORE-23), read on `record` with the universal of `r` and δ(h) for every
   * h in the current Dom(B) queried, since a refinement tracks nothing (CORE-18). While a refinement
   * target has more than one parent there is nothing to read them by, and the read is refused.
   */
  #keptOf(record: StageRecord, r: RecordedRefinement): readonly RefinementObligation[] {
    const bounds = record.boundarySnapshot;
    const instance = (h: string): Item => substituteHandle(r.criterionItem, r.criterionVariable, h);
    const check: Check = { scope: scopeOf(bounds, r.fromBoundary, r.toBoundary), stages: new Map() };
    const doubled = targetWithParents(bounds, check.scope);
    if (doubled !== undefined) {
      throw guardError("G75", parentsMessage(doubled));
    }
    const { possible } = this.#readFor(check, record, queriedBy(bounds, requestOf(r))).sets;
    return bounds
      .handlesOf(r.toBoundary)
      // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
      .filter((h) => possible.isLive(r.fromBoundary, "-", instance(h.id)))
      .map((h) => ({
        fromBoundary: r.fromBoundary,
        toBoundary: r.toBoundary,
        handle: h.id,
        criterionKey: itemKey(instance(h.id)),
      }));
  }

  /**
   * M1(i), indirect reference (core.md §2 item 7, CORE-22): a signed literal of `universal` that the
   * moves and links of `record` reach on `target` from a literal of `criterion` on any boundary, or
   * undefined when they reach none. `snap` is what `check` finds possible there with `queried` (CORE-23).
   */
  #linkedLiteral(
    check: Check,
    record: StageRecord,
    snap: EvaluationSnapshot,
    queried: readonly Item[],
    criterion: Item,
    universal: Item,
    target: string,
  ): string | undefined {
    const bounds = record.boundarySnapshot;
    const all = bounds.nonEmptyBoundaries();
    const start = signedLiterals(criterion, "+");
    const { links, linked } = this.#touchedBy(check, record, snap, queried, start);
    // What a path starts from: δ, and either sign of each reflection item that δ is linked to.
    const seeds = [...start, ...linked.flatMap((r) => [...signedLiterals(r, "+"), ...signedLiterals(r, "-")])];
    // Moves: down to every boundary below, and from a cell to the boundary it covers, over every cover
    // that is witnessed and every one that still stands (CORE-23).
    const registries = [bounds, stageReading(check, record).standing];
    const covers = new Map(all.map((b) => [b, registries.flatMap((x) => x.witnessedCoversOf(b))] as const));
    const moves = new Map(
      all.map((b) => [b, all.filter((c) => bounds.refines(c, b) || covers.get(c)!.some((cells) => cells.includes(b)))] as const),
    );
    const reached = reachable(
      all.flatMap((b) => seeds.map((l) => linkNode(b, l))),
      (node) => {
        const [b, l] = JSON.parse(node) as [string, string];
        return [
          ...moves.get(b)!.map((c) => linkNode(c, l)),
          ...links
            .filter(({ from }) => from.boundary === b && from.literals.has(l))
            .flatMap(({ to }) => [...to.literals].map((k) => linkNode(to.boundary, k))),
        ];
      },
    );
    return [...signedLiterals(universal, "+")].find((l) => reached.has(linkNode(target, l)));
  }

  /**
   * What the literals `start` touch at the stage of `record` (CORE-22 item 3), as literals without
   * their signs; the reflection items linked with that; and the links read on the way. `snap` is what
   * `check` finds possible at `record` with `queried`. A reflection of a closed stage is linked by what
   * `start` touched at that stage, any other one with a stage by what `start` touches here, and so is one
   * whose stage the evidence has not closed (CORE-23).
   */
  #touchedBy(
    check: Check,
    record: StageRecord,
    snap: EvaluationSnapshot,
    queried: readonly Item[],
    start: ReadonlySet<string>,
  ): { readonly links: readonly Link[]; readonly touched: ReadonlySet<string>; readonly linked: readonly Item[] } {
    const links = linksOf(record, snap, stageReading(check, record).standing);
    const { reflections, closed, ahead } = this.#reflectionsOf(record, snap);
    const linkedThen = this.#touchedThen(check, closed, start);
    const here = [...ahead, ...closed.filter((r) => !this.#closedByEvidence(r.targetStage, record, check.scope.targets))];
    // Each step leads from any literal of its first set to every literal of its second.
    const steps = [
      ...links.map(({ from, to }) => [unsigned(from.literals), unsigned(to.literals)] as const),
      ...[...trackedForGate(record), ...queried].map((it) => [literalNames(it), literalNames(it)] as const),
      ...reflections.map((r) => [literalNames(r.targetItem), literalNames(r)] as const),
    ];
    const touched = reachable([...unsigned(start), ...linkedThen.flatMap((r) => [...literalNames(r)])], (l) =>
      steps.filter(([from]) => from.has(l)).flatMap(([, to]) => [...to]),
    );
    return { links, touched, linked: [...linkedThen, ...here.filter((r) => meets(touched, r.targetItem))] };
  }

  /** The reflections of `closed` that judge an item with a literal that `start` touched at their stage. */
  #touchedThen(check: Check, closed: readonly StagedReflection[], start: ReadonlySet<string>): readonly StagedReflection[] {
    return [...new Set(closed.map((r) => r.targetStage))].flatMap((stage) => {
      const then = this.#stageArchive.get(stage)!;
      const read = closed.filter((r) => r.targetStage === stage);
      // An item that names a boundary its stage did not declare cannot be queried there.
      const asked = read
        .filter((r) => this.#reflectionWellScoped(stage, r.targetBoundary, r.targetItem))
        .map((r) => r.targetItem);
      const { possible } = this.#setsAt(check, then, asked);
      const { touched } = this.#touchedBy(check, then, possible, read.map((r) => r.targetItem), start);
      return read.filter((r) => meets(touched, r.targetItem));
    });
  }

  /**
   * The reflection items of `snap`, an evaluation of `record`: all of them, those whose stage had
   * closed by then, and the others with a stage, which lies ahead or is no stage of an inquiry.
   */
  #reflectionsOf(
    record: StageRecord,
    snap: EvaluationSnapshot,
  ): {
    readonly reflections: readonly ReflectionItem[];
    readonly closed: readonly StagedReflection[];
    readonly ahead: readonly StagedReflection[];
  } {
    const reflections = snap.universe().filter((it) => it.kind === "refl");
    const staged = reflections.filter((r): r is StagedReflection => r.targetStage !== undefined);
    const hasClosed = (r: StagedReflection): boolean =>
      r.targetStage < record.stage && this.#stageArchive.has(r.targetStage);
    return { reflections, closed: staged.filter(hasClosed), ahead: staged.filter((r) => !hasClosed(r)) };
  }

  /**
   * For each reflection item of a closed stage in U(Σ, Q), the signed literals of δ that touched at
   * that stage a literal of the item it judges (CORE-22 item 3), where Q is what M1(i) queries for
   * `req`. No guard reads it: the Lean model of M1(i) takes these links as data, and the comparison
   * with the kernel asks for them here.
   */
  closedReflectionLinks(
    req: M1RefinementRequest,
  ): readonly { readonly reflection: Item; readonly literals: readonly string[] }[] {
    const { criterion, view, check, read } = this.#askedNow(req);
    const { closed } = this.#reflectionsOf(view, read.sets.possible);
    const links = [...signedLiterals(criterion, "+")].map(
      (l) => [l, this.#touchedThen(check, closed, new Set([l]))] as const,
    );
    return closed.map((reflection) => ({
      reflection,
      literals: links.filter(([, linked]) => linked.includes(reflection)).map(([l]) => l),
    }));
  }

  /**
   * The rule instances that fire in what M1(i) finds possible for `req` (CORE-23), and the links it reads
   * there but those into a reflection item, which no rule instance follows. No guard reads this: the
   * test of CORE-22 item 4 compares the two (test/m1-links.test.ts).
   */
  firedInstancesAndLinks(
    req: M1RefinementRequest,
  ): { readonly fired: readonly RuleInstance[]; readonly links: readonly Link[] } {
    const { view, check, read } = this.#askedNow(req);
    const { possible } = read.sets;
    return { fired: firedInstances(read, possible), links: linksOf(view, possible, stageReading(check, view).standing) };
  }

  /**
   * The current state as CORE-23 reads it for `req` (core.md §2 item 7): the rule instances, each with the
   * programs that hold it, and what they settle, make certain and leave possible; `unclaimed` is the same
   * without the rules that conclude a `+` record of the universal of `req`. No guard reads this: it is there
   * for the tests of that claim.
   */
  evidenceReading(
    req: M1RefinementRequest,
  ): { readonly rules: readonly GradedRule[]; readonly sets: EvidenceSets; readonly unclaimed: EvidenceSets } {
    const { request, read } = this.#askedNow(req);
    const { input, program, sets } = read;
    return {
      rules: program.instances.map((inst) => gradedRule(input, inst)),
      sets,
      unclaimed: setsOf(input, program, request.originalUniversal),
    };
  }

  /** What M1(i) reads for `req`: the request, its criterion, the current state, its check, and what that finds there. */
  #askedNow(req: M1RefinementRequest): {
    readonly request: M1RefinementRequest;
    readonly criterion: Item;
    readonly view: StageRecord;
    readonly check: Check;
    readonly read: GateRead;
  } {
    const request = snapshotRefinementRequest(req);
    this.#syncBoundaries();
    const view = this.#currentView();
    const check: Check = { scope: scopeOf(this.boundaries, request.fromBoundary, request.toBoundary), stages: new Map() };
    const read = this.#readFor(check, view, queriedBy(this.boundaries, request));
    return { request, criterion: request.criterionItem, view, check, read };
  }

  /** Both callers pass the kernel's own copies of the item and of the authentication, made before the sync. */
  #addBaseObservation(
    boundary: string,
    polarity: Polarity,
    item: Item,
    baseId: string,
    handleAuth?: HandleAuth,
  ): void {
    this.boundaries.nonEmptySubBoundaries(boundary);
    if (this.#usedBaseIds.has(baseId)) {
      throw guardError("G03", `Base identifier "${baseId}" is already used in this inquiry; identifiers name one observation for the life of the inquiry, also after Retract.`,
      );
    }
    if (handleAuth !== undefined) {
      const { handle, criterion } = handleAuth;
      if (!this.boundaries.isAdmissibleHandle(boundary, handle, criterion)) {
        throw guardError("G06", `Anti-Equivocation violation: handle "${handle}" with criterion "${criterion}" is not admissible in "${boundary}".`,
        );
      }
    }
    // Observe± is many-sorted (core.md §2 item 6): every handle the item names belongs to Dom(B),
    // where Dom(⊤_B) is the union of the domains of the declared boundaries.
    const domain = new Set(this.boundaries.handlesOf(boundary).map((h) => h.id));
    const foreign = [...collectHandles(item)].find((h) => !domain.has(h));
    if (foreign !== undefined) {
      throw guardError("G05", `Many-sorted observation: handle "${foreign}" of ${itemKey(item)} is not in Dom("${boundary}") (core.md §2 item 6).`,
      );
    }
    this.#refuseUndeclaredBoundary("Observation", [item]);
    this.#track(item, boundary);
    const key = itemKey(item);
    this.#usedBaseIds.add(baseId);
    this.#baseObservations.set(baseId, { baseId, boundary, polarity, item, key });
    this.#enterStage(`Observe${polarity}(${boundary}, ${key}, ${baseId})`, [{ kind: polarity === "+" ? "observe-positive" : "observe-negative" }]);
  }

  #isDefinedNonEmptyBoundary(bounds: BoundarySystem, boundary: string): boolean {
    if (boundary === BOT_BOUNDARY) {
      return false;
    }
    try {
      return bounds.refines(boundary, boundary);
      // mutation-equivalent next-line BlockStatement `{ return false; }` -> `{}`: an emptied catch block returns undefined, which every caller of #isDefinedNonEmptyBoundary negates as it negates false.
    } catch {
      return false;
    }
  }

  #captureStage(acts: readonly Act[]): void {
    this.#stageArchive.set(this.#stage, {
      stage: this.#stage,
      baseObservations: new Map(this.#baseObservations),
      theorems: new Map(this.#theorems),
      incompatibilities: [...this.#incompatibilities],
      structuralCollapses: [...this.#structuralCollapses],
      closedDomains: this.#closedDomains(this.boundaries),
      closedSlots: this.#closedSlots(this.boundaries),
      refinements: [...this.#refinements],
      trackedItems: new Map(this.#trackedItems),
      namedOn: new Map(this.#namedOn),
      acts,
      boundarySnapshot: this.boundaries.clone(),
    });
    this.#boundaryState = this.boundaries.state;
  }

  /**
   * Track an item named by a transition; it stays tracked after a Retract (item 14). `boundary` is the
   * one on which an observation, an incompatibility or a collapse names it; a theorem gives none.
   */
  #track(item: Item, boundary?: string): void {
    const key = itemKey(item);
    // mutation-equivalent next-line ConditionalExpression `!this.#trackedItems.has(key)` -> `true`: setting a key the map already holds keeps its position, and items with one key are the same item, so the map lists the same items in the same order.
    if (!this.#trackedItems.has(key)) {
      this.#trackedItems.set(key, item);
    }
    if (boundary !== undefined) {
      this.#namedOn.set(key, new Set([...(this.#namedOn.get(key) ?? []), boundary]));
    }
  }
}

/** The handle set of Dom(domain) in `bounds`, as a signature a closure anchors. */
function handleSignature(bounds: BoundarySystem, domain: string): string {
  // mutation-equivalent next-line MethodExpression `bounds.handlesOf(domain).map((h) => h.id).sort()` -> `bounds.handlesOf(domain).map(h => h.id)`: a domain's handles only grow, appended after those it had, so the unsorted list changes exactly when the set does.
  const ids = bounds
    .handlesOf(domain)
    // mutation-equivalent next-line ArrowFunction `(h) => h.id` -> `() => undefined`: a domain's handles only grow, so their count alone tells whether the set changed.
    .map((h) => h.id)
    .sort();
  // The ids' JSON keeps any two handle sets apart (audit-composite-key-collision).
  return JSON.stringify(ids);
}

/**
 * U(Σ, Q) (item 14): the tracked and queried items, closed under direct sub-items, under
 * quantifier instances A(w) and δ(w) for w ∈ Dom(D) (a quantifier contributes its instances,
 * not its open body), and under congruence rewrites that replace the handle at one position
 * of a relational atom or of an `≈` item by a handle of a boundary in 𝔅(Σ). A polarity flip
 * belongs to U(Σ, Q) exactly when it arises in this way; no member is ever prefixed with `~`.
 * Reflections and named references have no direct sub-items.
 */
function buildUniverse(
  bounds: BoundarySystem,
  boundaries: readonly string[],
  roots: readonly Item[],
): Item[] {
  const handleSet = new Set<string>();
  for (const b of boundaries) {
    for (const h of bounds.handlesOf(b)) {
      handleSet.add(h.id);
    }
  }
  const handles = [...handleSet].sort();

  const items: Item[] = [];
  const seen = new Set<string>();
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the seeded string is popped last, after the closure is complete, and matches no case of the switch, so it adds no item.
  const work: Item[] = [];
  const add = (item: Item): void => {
    const key = itemKey(item);
    if (!seen.has(key)) {
      seen.add(key);
      items.push(item);
      work.push(item);
    }
  };
  for (const root of roots) {
    add(root);
  }
  for (let item = work.pop(); item !== undefined; item = work.pop()) {
    switch (item.kind) {
      case "flip":
        add(item.inner);
        break;
      case "and":
      case "or":
        add(item.left);
        add(item.right);
        break;
      case "implies":
        add(item.antecedent);
        add(item.consequent);
        break;
      case "forall":
      case "exists":
        for (const h of bounds.handlesOf(item.domain)) {
          add(substituteHandle(item.body, item.variable, h.id));
          if (item.domainConstraint !== undefined) {
            add(substituteHandle(item.domainConstraint, item.variable, h.id));
          }
        }
        break;
      case "atom": {
        const { relation, roles } = item;
        // mutation-equivalent next-line EqualityOperator `position < roles.length` -> `position <= roles.length`: at position roles.length no role is replaced, so the rewrite is the atom itself, already in the universe.
        for (let position = 0; position < roles.length; position++) {
          for (const u of handles) {
            add(
              atom(
                relation,
                roles.map((r, j) => (j === position ? { role: r.role, handle: u } : r)),
              ),
            );
          }
        }
        break;
      }
      case "equiv":
        for (const u of handles) {
          add(equiv(item.boundary, u, item.right));
          add(equiv(item.boundary, item.left, u));
        }
        break;
      // mutation-equivalent next-line StringLiteral `"bottom"` -> `""`: ⊥, reflections and named references have no direct sub-items, and a kind that no case matches adds nothing, as these cases do.
      case "bottom":
      // mutation-equivalent next-line StringLiteral `"refl"` -> `""`: ⊥, reflections and named references have no direct sub-items, and a kind that no case matches adds nothing, as these cases do.
      case "refl":
      // mutation-equivalent next-line StringLiteral `"ref"` -> `""`: ⊥, reflections and named references have no direct sub-items, and a kind that no case matches adds nothing, as these cases do.
      // mutation-equivalent next-line ConditionalExpression `case "ref": break;` -> `case "ref":`: this is the last case of the switch, so dropping its break changes nothing.
      case "ref":
        break;
    }
  }
  // Items that differ only in the names of their bound variables are one item (core.md §1 item 2).
  // The closure above keeps every spelling it meets and expands each, so it reaches the same
  // spellings in any order; each class is shown by the spelling whose itemKey is least in code-unit
  // order, which is then independent of that order too (audit-alpha-equivalent-items).
  const classes = new Map<string, Item>();
  for (const item of items) {
    const key = alphaKey(item);
    const shown = classes.get(key);
    // mutation-equivalent next-line EqualityOperator `itemKey(item) < itemKey(shown)` -> `itemKey(item) <= itemKey(shown)`: the closure keeps one item per itemKey, so two spellings of a class never have equal keys.
    if (shown === undefined || itemKey(item) < itemKey(shown)) {
      classes.set(key, item);
    }
  }
  return [...classes.values()];
}

/** Inputs of Π(Σ) for one inquiry state and query set. */
type PiInput = {
  readonly bounds: BoundarySystem;
  /** 𝔅(Σ): the non-empty boundaries declared in Σ, ⊤_B included. */
  readonly boundaries: readonly string[];
  /** U(Σ, Q). */
  readonly universe: readonly Item[];
  /** The alphaKeys of U(Σ, ∅), the items Σ tracks and their closure, without the queried items. */
  readonly lowerKeys: ReadonlySet<string>;
  readonly observations: readonly BaseObservation[];
  readonly baseObservations: ReadonlyMap<string, BaseObservation>;
  readonly theorems: readonly RecordedTheorem[];
  readonly incompatibilities: readonly IncompatibilityConstraint[];
  readonly collapses: readonly StructuralCollapse[];
  readonly closedDomains: ReadonlySet<string>;
  /** The alphaKeys of the universals of the slot closures in force. */
  readonly closedSlots: ReadonlySet<string>;
  /** The values of the reflections, each with the programs of CORE-23 that hold it when the gate reads them. */
  readonly reflectionValues: readonly { readonly item: Item; readonly polarity: Polarity; readonly programs?: Programs }[];
  /** What the gate asks beside Π(Σ, Q); without it every rule instance is one of Π(Σ, Q). */
  readonly gate?: GateReading | undefined;
};

/** The registries and the items by which CORE-23 places the rule instances of one stage (src/gate.ts). */
type GateReading = {
  readonly targets: Scope["targets"];
  /** The targets left out that the stage declares. */
  readonly leftOut: Scope["leftOut"];
  /** The registry of the stage without them, the same object when there are none. */
  readonly without: BoundarySystem;
  /** The registry of the stage, in which every cover stands that no boundary but a target refutes. */
  readonly standing: BoundarySystem;
  /** The alphaKeys of the items of the evidence. */
  readonly evidenceKeys: ReadonlySet<string>;
  /** The alphaKeys of the items that EV may read. */
  readonly readableKeys: ReadonlySet<string>;
};

/** What a check of a request keeps of one stage: its registries, and the sets of each query asked of it. */
type StageReading = Pick<GateReading, "leftOut" | "without" | "standing"> & { readonly sets: Map<string, EvidenceSets> };

/**
 * One check of a request (CORE-23): its refinement targets, and what it has read of each stage. No stage
 * changes while it runs, so each is read once.
 */
type Check = { readonly scope: Scope; readonly stages: Map<StageRecord, StageReading> };

/** One reading of a state by a check: the program with its input, and what is settled, certain and possible. */
type GateRead = { readonly input: PiInput; readonly program: GroundProgram; readonly sets: EvidenceSets };

/**
 * The reflections and the identities that the derivation of `theorem` introduced, an identity over a variable
 * once for each handle that `bounds` has in the domain of the variable (CORE-23).
 */
function introducedBy(theorem: RecordedTheorem, bounds: BoundarySystem): readonly GroundDependency[] {
  return theorem.introducedGrounds.flatMap(({ boundary, polarity, item, over }) =>
    over === undefined
      ? [{ boundary, polarity, item }]
      : bounds.handlesOf(over.domain).map(({ id }) => ({ boundary, polarity, item: substituteHandle(item, over.variable, id) })),
  );
}

/**
 * The items that Σ tracks, as the gate counts them: a recorded theorem also tracks the reflections and the
 * identities that its derivation introduced (CORE-23).
 */
function trackedForGate(record: StageRecord): readonly Item[] {
  const introduced = [...record.theorems.values()].flatMap((t) => introducedBy(t, record.boundarySnapshot));
  return [...record.trackedItems.values(), ...introduced.map(({ item }) => item)];
}

/**
 * The programs that the covers of a recorded theorem leave its instance: all it could have while `bounds`
 * witnesses each, ALL alone while each is witnessed or stands in `standing`, and none otherwise (CORE-23).
 */
function programsOfCovers(
  covers: RecordedTheorem["requiredCovers"],
  bounds: BoundarySystem,
  standing: BoundarySystem | undefined,
): Programs {
  return covers
    .map((c) =>
      bounds.isWitnessedCover(c.boundary, c.cells) ? SETTLES : standing?.isWitnessedCover(c.boundary, c.cells) ? CONTESTS : NO_PROGRAM,
    )
    .reduce(least, SETTLES);
}

/** What `check` keeps of the stage of `record`, made when it is first asked. */
function stageReading({ scope, stages }: Check, record: StageRecord): StageReading {
  const kept = stages.get(record);
  if (kept !== undefined) {
    return kept;
  }
  const bounds = record.boundarySnapshot;
  // A target that the stage does not declare yet is left out of nothing there.
  const leftOut = new Set(bounds.nonEmptyBoundaries().filter((b) => scope.leftOut.has(b)));
  const made: StageReading = {
    leftOut,
    // mutation-equivalent next-line ConditionalExpression `leftOut.size === 0` -> `false`: with nothing left out, withoutBoundaries drops nothing: every registered meet still refines its pair and every cell its target, as registration asked, and no edit takes an order away. So it holds what bounds holds and answers alike; a closure of the covers that throws there, which coversForEvidence catches, is then asked of bounds as well and throws.
    without: leftOut.size === 0 ? bounds : bounds.withoutBoundaries(leftOut),
    standing: bounds.withCoversStanding(scope.targets),
    sets: new Map(),
  };
  stages.set(record, made);
  return made;
}

/** What CORE-23 asks of the registry and the items of `record` when `check` reads it with `query`. */
function gateReading(check: Check, record: StageRecord, query: readonly Item[]): GateReading {
  const { leftOut, without, standing } = stageReading(check, record);
  const bounds = record.boundarySnapshot;
  const keysOf = (roots: readonly Item[]): ReadonlySet<string> =>
    new Set(buildUniverse(bounds, bounds.nonEmptyBoundaries(), roots).map((it) => alphaKey(it)));
  // An item of the evidence: one that an observation, an incompatibility or a collapse has named on a
  // boundary that is not left out, when it names no such boundary itself; its parts, and ⊥.
  const evidence: Item[] = [bottom()];
  const others: Item[] = [];
  for (const [key, on] of record.namedOn) {
    const item = record.trackedItems.get(key)!;
    (namesAny(item, leftOut) || [...on].every((b) => leftOut.has(b)) ? others : evidence).push(item);
  }
  const evidenceKeys = keysOf(evidence);
  // EV may also read what the query asks, unless an act has tracked it that gives no evidence.
  const otherKeys = keysOf(others);
  const asked = [...keysOf(query.filter((it) => !namesAny(it, leftOut)))].filter((key) => !otherKeys.has(key));
  return { targets: check.scope.targets, leftOut, without, standing, evidenceKeys, readableKeys: new Set([...evidenceKeys, ...asked]) };
}

/** The records of a reflection's judgment in one reading of its stage. */
function judgedIn(snap: EvaluationSnapshot, { targetBoundary, targetPolarity, targetItem }: ReflectionItem): Judged {
  return {
    plus: snap.hasRecord(targetBoundary, "+", targetItem),
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: polIndex reads every polarity other than "+" as "-", so "" asks the same question.
    minus: snap.hasRecord(targetBoundary, "-", targetItem),
    live: snap.isLive(targetBoundary, targetPolarity, targetItem),
  };
}

/**
 * A premise of a rule instance. `live` marks a `Live` premise (live atom); otherwise it is a
 * record premise (rec atom). `baseId` pins the witnessing entry of a Theorem's base premise.
 */
type Prem = {
  readonly slot: number;
  readonly p: Polarity;
  readonly live: boolean;
  readonly baseId: string | null;
};

/** A ground rule instance of Π(Σ) with conclusion (slot, p). */
type Instance = {
  readonly slot: number;
  readonly p: Polarity;
  /** Premises that must all hold. */
  readonly prems: readonly Prem[];
  /** Requirements met by any one of their alternatives, each a conjunction of premises. */
  readonly choices: readonly (readonly (readonly Prem[])[])[];
  readonly rule: RuleName;
  readonly origin: "base" | "structural" | "derived";
  readonly baseId: string | null;
  readonly structural: StructuralRule | null;
  /** Extra provenance leaf (incompatibility, theorem or domain closure). */
  readonly tag: string | null;
  readonly coverCells: readonly string[] | null;
  /** Witness enumeration takes one derivation per instance instead of every combination. */
  readonly firstOnly: boolean;
  /** The programs of CORE-23 that hold the instance; an instance of Π(Σ, Q) alone is in all of them. */
  readonly programs: Programs;
};

type ReflectionItem = Extract<Item, { kind: "refl" }>;
type StagedReflection = ReflectionItem & { readonly targetStage: number };

/**
 * A link of CORE-22 (core.md §2 item 7): from each literal of `from` on its boundary to each literal
 * of `to` on its own.
 */
export type Link = { readonly from: LinkEnd; readonly to: LinkEnd };
export type LinkEnd = { readonly boundary: string; readonly literals: ReadonlySet<string> };

/** A literal on a boundary, a node of the graph of CORE-22, as one string. */
const linkNode = (boundary: string, literal: string): string => JSON.stringify([boundary, literal]);

/** Literals without their signs. */
const unsigned = (literals: Iterable<string>): ReadonlySet<string> =>
  new Set([...literals].map((l) => l.slice(1)));

/** The literals of an item without their signs, the same ones whichever polarity it is read with. */
const literalNames = (item: Item): ReadonlySet<string> => unsigned(signedLiterals(item, "+"));

/** Whether an item has a literal among `touched`. */
const meets = (touched: ReadonlySet<string>, item: Item): boolean =>
  [...literalNames(item)].some((l) => touched.has(l));

/** `seeds` and everything that `next` leads to from there. */
function reachable(seeds: Iterable<string>, next: (x: string) => Iterable<string>): ReadonlySet<string> {
  const seen = new Set(seeds);
  // The iteration of a set also visits the members that are added while it runs.
  for (const x of seen) {
    for (const y of next(x)) {
      seen.add(y);
    }
  }
  return seen;
}

/**
 * The links of a stage but those into a reflection item, which #touchedBy reads (core.md §2 item 7,
 * CORE-22 items 2 and 3): those of its incompatibilities, of its recorded theorems that may contest and
 * of the items of `snap`, what is possible at `record`, that are `Live` there. `standing` is its registry
 * in which every cover stands that only a target refutes (CORE-23).
 */
function linksOf(record: StageRecord, snap: EvaluationSnapshot, standing: BoundarySystem): readonly Link[] {
  const bounds = record.boundarySnapshot;
  const all = bounds.nonEmptyBoundaries();
  const end = (boundary: string, polarity: Polarity, item: Item): LinkEnd => ({
    boundary,
    literals: signedLiterals(item, polarity),
  });
  const links: Link[] = [];
  for (const b of all) {
    for (const { boundary, left, right } of record.incompatibilities) {
      if (bounds.refines(b, boundary)) {
        links.push(
          { from: end(b, "+", left), to: end(b, "-", right) },
          { from: end(b, "+", right), to: end(b, "-", left) },
        );
      }
    }
    for (const it of snap.universe()) {
      if (it.kind === "implies" && snap.isLive(b, "+", it)) {
        links.push({ from: end(b, "+", it.antecedent), to: end(b, "+", it.consequent) });
      }
      if (it.kind === "forall" && it.domainConstraint !== undefined && snap.isLive(b, "+", it)) {
        links.push({ from: end(b, "+", it.domainConstraint), to: end(b, "+", it.body) });
      }
      // mutation-equivalent next-line ConditionalExpression `it.kind === "atom"` -> `true`: an item of another kind carries no relation, and `undefined` is native to no boundary, so no link comes of it.
      if (it.kind === "atom") {
        const native = all.filter((e) => bounds.refines(b, e) && bounds.hasNativeRelation(e, it.relation));
        for (const p of (["+", "-"] as const).filter((sign) => snap.isLive(b, sign, it))) {
          for (const e of native) {
            links.push({ from: { boundary: b, literals: new Set([`+${congruenceKey(e)}`]) }, to: end(b, p, it) });
          }
        }
      }
    }
  }
  for (const thm of record.theorems.values()) {
    const named = thm.requiredBaseIds.map((id) => record.baseObservations.get(id));
    if (
      named.every((o) => o !== undefined) &&
      programsOfCovers(thm.requiredCovers, bounds, standing) !== NO_PROGRAM
    ) {
      // An identity `t ≈_B t` that a derivation introduces gives no link: every state grounds it without a record.
      // It introduces no other equality (#isIntroducible).
      const introduced = introducedBy(thm, bounds).filter(({ item }) => item.kind !== "equiv");
      for (const premise of [...named, ...thm.requiredGrounds, ...introduced]) {
        links.push({
          from: end(premise.boundary, premise.polarity, premise.item),
          to: end(thm.boundary, thm.polarity, thm.item),
        });
      }
    }
  }
  return links;
}

/** Hard bound on witnessing entries; exceeding it is reported, never truncated (G6). */
const MAX_PROVENANCE_ENTRIES = 250_000;

/** The meet of two declared boundaries as the Scoped Cut reads it, or the message of its ambiguity. */
function meetIn(bounds: BoundarySystem, b1: string, b2: string): MeetStatus | { readonly kind: "ambiguous"; readonly message: string } {
  try {
    return bounds.meetStatus(b1, b2);
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    // mutation-equivalent next-line StringLiteral `"Ambiguous meet"` -> `""`: meetStatus throws for two defined non-empty boundaries only when their meet is ambiguous (boundary.ts), so every error caught here starts with "Ambiguous meet".
    // mutation-equivalent next-line BlockStatement `{ throw error; }` -> `{}`: meetStatus throws for two defined non-empty boundaries only when their meet is ambiguous (boundary.ts), so every error caught here starts with "Ambiguous meet".
    // mutation-equivalent next-line ConditionalExpression `!message.startsWith("Ambiguous meet")` -> `false`: meetStatus throws for two defined non-empty boundaries only when their meet is ambiguous (boundary.ts), so every error caught here starts with "Ambiguous meet".
    if (!message.startsWith("Ambiguous meet")) {
      throw error;
    }
    return { kind: "ambiguous", message };
  }
}

/**
 * The covers of each of `boundaries` that EV may glue over in `bounds`, the registry without the
 * targets left out. An ambiguous meet there licenses nothing in EV (CORE-23), whether a registered cover
 * (G21) or a base change (G43) needs it. A cover above the limit on cells (G53) and a closure that breaks
 * Axiom 5 (G54) are caught as well. In each case every boundary has its identity cover alone. That is the
 * safe side: EV has fewer rules then, so less is settled, more is possible and less is certain, and a
 * request can only be refused for it. The covers of ALL are read without this catch, so the same error
 * there refuses the request.
 */
function coversForEvidence(
  bounds: BoundarySystem,
  boundaries: readonly string[],
): ReadonlyMap<string, readonly (readonly string[])[]> {
  try {
    return new Map(boundaries.map((b) => [b, bounds.witnessedCoversOf(b)] as const));
  } catch (error) {
    if (!(error instanceof GuardError)) {
      throw error;
    }
    return new Map(boundaries.map((b) => [b, [[b]]] as const));
  }
}

/** A two-valued reading of a program's atoms, with the conflicts and the obstructed slots it gives. */
type Interpretation = {
  readonly truth: Uint8Array;
  readonly coll: Uint8Array;
  readonly obs: Uint8Array;
};

/** What groundProgram makes: the instances, the numbering of the slots and of the atoms, and Γ. */
type GroundProgram = ReturnType<typeof groundProgram>;

/**
 * Ground Π(Σ) over 𝔅(Σ) × U(Σ, Q) (spec/core.md §5 item 14): its rule instances as clauses, and Γ over
 * them. For the gate it grounds ALL of CORE-23, each instance with the programs that hold it.
 */
function groundProgram(input: PiInput) {
  const { bounds, boundaries, universe, gate } = input;
  const nb = boundaries.length;
  const nu = universe.length;
  const nS = nb * nu;
  const bIndex = new Map(boundaries.map((b, i) => [b, i] as const));
  const uIndex = new Map(universe.map((it, i) => [alphaKey(it), i] as const));
  const idx = (item: Item): number | undefined => uIndex.get(alphaKey(item));
  const slotOf = (b: number, a: number): number => b * nu + a;
  // Stratified queries (item 14, Atoms): the rows of U(Σ, ∅); every other row is a queried item's.
  const lower = universe.map((it) => input.lowerKeys.has(alphaKey(it)));
  const lowerItem = (a: number | undefined): boolean => lower[a ?? nu] === true;
  /**
   * Whether an instance that concludes item `a` from premises on `slots` concludes over U(Σ, ∅)
   * from a queried premise: such an instance does not exist (item 14, Atoms), so a queried item
   * reads the records of Σ and supplies none to its items.
   */
  const feedsBack = (a: number | undefined, slots: readonly number[]): boolean =>
    lowerItem(a) && slots.some((s) => !lowerItem(s % nu));

  // ------------------------------------------------------------ what the gate reads of a rule (CORE-23)
  const isLeftOut = (name: string): boolean => gate !== undefined && gate.leftOut.has(name);
  const rows: Rows | undefined =
    gate === undefined
      ? undefined
      : {
          leftOut: boundaries.map(isLeftOut),
          evidence: universe.map((it) => gate.evidenceKeys.has(alphaKey(it))),
          readable: universe.map((it) => gate.readableKeys.has(alphaKey(it))),
          tracked: lower,
        };
  // What a rule rests on in the registry counts in EV when it holds without the targets left out too.
  const without = gate?.without ?? bounds;
  /** The programs in which `sub ⊑ sup`, an order of 𝔅(Σ), licenses a rule. */
  const orderCounts = (sub: string, sup: string): Programs =>
    // mutation-equivalent next-line ConditionalExpression `without === bounds` -> `false`: when without is bounds, no boundary is left out, and every caller asks about an order that holds in bounds (each sub comes from subsOf), so the second disjunct is true.
    without === bounds || (!isLeftOut(sub) && !isLeftOut(sup) && without.refines(sub, sup)) ? SETTLES : SPEAKS;
  /** The programs in which `meet`, the meet of a pair in 𝔅(Σ), licenses a rule. */
  const meetCounts = (b1: string, b2: string, meet: string): Programs => {
    // mutation-equivalent next-line ConditionalExpression `without === bounds` -> `false`: when without is bounds, no boundary is left out, and the one caller passes the meet that meetIn has just found for the pair in bounds, so meetIn finds the same meet below.
    // mutation-equivalent next-line BlockStatement `{ return SETTLES; }` -> `{}`: when without is bounds, no boundary is left out, and the one caller passes the meet that meetIn has just found for the pair in bounds, so meetIn finds the same meet below.
    if (without === bounds) {
      return SETTLES;
    }
    const there = isLeftOut(b1) || isLeftOut(b2) ? undefined : meetIn(without, b1, b2);
    return there?.kind === "overlap" && there.meet === meet ? SETTLES : SPEAKS;
  };
  const boundaryOf = (s: number): string => boundaries[Math.floor(s / nu)] ?? BOT_BOUNDARY;
  const itemOf = (s: number): Item => {
    const it = universe[s % nu];
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: every slot read here lies below nS, so s % nu always indexes an item of the universe.
    // mutation-equivalent next-line ConditionalExpression `it === undefined` -> `false`: every slot read here lies below nS, so s % nu always indexes an item of the universe.
    if (it === undefined) {
      // mutation-equivalent next-line StringLiteral `` `Π(Σ): internal error, slot ${s} out of range.` `` -> ``` `` ```: every slot read here lies below nS, so s % nu always indexes an item of the universe.
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: every slot read here lies below nS, so s % nu always indexes an item of the universe.
      throw guardError("G54", `Π(Σ): internal error, slot ${s} out of range.`);
    }
    return it;
  };

  // ------------------------------------------------------------ boundary algebra over 𝔅(Σ)
  const subsOf: number[][] = boundaries.map((sup) => {
    const subs: number[] = [];
    boundaries.forEach((sub, j) => {
      if (bounds.refines(sub, sup)) {
        subs.push(j);
      }
    });
    return subs;
  });
  const subsOfName = (name: string): readonly number[] => {
    const i = bIndex.get(name);
    // mutation-equivalent next-line ConditionalExpression `i !== undefined` -> `true`: for a name outside 𝔅(Σ) subsOf[undefined] is undefined, and the fallback returns the same empty list.
    if (i !== undefined) {
      // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: subsOf holds a list for every index of 𝔅(Σ), so the fallback is never used.
      return subsOf[i] ?? [];
    }
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: subsOfName receives only the boundary of a registered incompatibility, which addIncompatibility found defined and not ⊥_B, and the boundary system never undefines a boundary (boundary.ts), so the name is always in 𝔅(Σ).
    return [];
  };

  const MEET_BOTTOM = -1;
  const MEET_AMBIGUOUS = -2;
  // An unknown overlap (core.md §2 item 4) licenses no Scoped Cut.
  const MEET_UNKNOWN = -3;
  const meetTable = new Int32Array(nb * nb);
  const meetPrograms = new Map<number, Programs>();
  const meetErrors = new Map<number, string>();
  // Scoped Cut instances over an ambiguous pair, left out of the program until shown needed.
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: a seeded string names no antecedent or conditional slot, so the check of the ambiguous cuts reads undefined atoms and throws for none of them.
  const ambiguousCuts: { readonly key: number; readonly antecedent: number; readonly conditional: number }[] = [];
  // mutation-equivalent next-line EqualityOperator `b1 < nb` -> `b1 <= nb`: the extra row meets ⊥_B with every boundary, which is disjoint and never ambiguous, and writes past the end of meetTable, which a typed array ignores.
  for (let b1 = 0; b1 < nb; b1++) {
    // mutation-equivalent next-line EqualityOperator `b2 < nb` -> `b2 <= nb`: the extra column meets a boundary with ⊥_B, which is disjoint and never ambiguous, and writes the next row's first cell, which that row then overwrites, or past the end of meetTable.
    for (let b2 = 0; b2 < nb; b2++) {
      const n1 = boundaries[b1] ?? BOT_BOUNDARY;
      const n2 = boundaries[b2] ?? BOT_BOUNDARY;
      const status = meetIn(bounds, n1, n2);
      if (status.kind === "ambiguous") {
        meetTable[b1 * nb + b2] = MEET_AMBIGUOUS;
        meetErrors.set(b1 * nb + b2, status.message);
        continue;
      }
      // mutation-equivalent next-line ConditionalExpression `status.kind === "overlap"` -> `true`: meetPrograms is read only by the Scoped Cut, after it has skipped the pairs that are disjoint or unknown, so an entry for such a pair is never read; meetCounts changes nothing, and meetIn answers for every declared pair.
      if (status.kind === "overlap") {
        meetPrograms.set(b1 * nb + b2, meetCounts(n1, n2, status.meet));
      }
      meetTable[b1 * nb + b2] =
        // mutation-equivalent next-line ConditionalExpression `status.kind === "overlap"` -> `true`: a disjoint or unknown status has no meet, so bIndex.get(undefined) falls back to MEET_BOTTOM, which the Scoped Cut skips exactly as it skips MEET_UNKNOWN.
        status.kind === "overlap"
          ? (bIndex.get(status.meet) ?? MEET_BOTTOM)
          // mutation-equivalent next-line ConditionalExpression `status.kind === "unknown"` -> `true`: MEET_UNKNOWN and MEET_BOTTOM are read only by the Scoped Cut, which skips both alike, so telling them apart changes no instance.
          // mutation-equivalent next-line ConditionalExpression `status.kind === "unknown"` -> `false`: MEET_UNKNOWN and MEET_BOTTOM are read only by the Scoped Cut, which skips both alike, so telling them apart changes no instance.
          // mutation-equivalent next-line EqualityOperator `status.kind === "unknown"` -> `status.kind !== "unknown"`: MEET_UNKNOWN and MEET_BOTTOM are read only by the Scoped Cut, which skips both alike, so telling them apart changes no instance.
          // mutation-equivalent next-line StringLiteral `"unknown"` -> `""`: MEET_UNKNOWN and MEET_BOTTOM are read only by the Scoped Cut, which skips both alike, so telling them apart changes no instance.
          : status.kind === "unknown"
            ? MEET_UNKNOWN
            : MEET_BOTTOM;
    }
  }

  // The witnessed covers of item 5. For the gate they are followed by the covers that stand while no
  // boundary but a target refutes them, which only contest (CORE-23).
  const cellsKey = (names: readonly string[]): string => JSON.stringify([...names].sort());
  const evidenceCovers =
    // mutation-equivalent next-line ConditionalExpression `without === bounds` -> `false`: when without is bounds, evidenceCovers then holds the witnessed covers of bounds for every boundary, so settling equals known. A closure that throws is caught here, but gradedCoversOf asks bounds for it again and throws.
    without === bounds ? undefined : coversForEvidence(without, boundaries.filter((b) => !isLeftOut(b)));
  const gradedCoversOf = (b: string): { readonly names: readonly string[]; readonly programs: Programs }[] => {
    const witnessed = bounds.witnessedCoversOf(b);
    const known = new Set(witnessed.map((names) => cellsKey(names)));
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: evidenceCovers has an entry for every boundary that is not left out. A rule over a cover of one left out concludes there, and programsOf never gives such an instance more than SPEAKS, whether its cover settles or speaks.
    const settling = evidenceCovers === undefined ? known : new Set((evidenceCovers.get(b) ?? []).map((names) => cellsKey(names)));
    const standing = (gate?.standing.witnessedCoversOf(b) ?? []).filter((names) => !known.has(cellsKey(names)));
    return [
      ...witnessed.map((names) => ({ names, programs: settling.has(cellsKey(names)) ? SETTLES : SPEAKS } as const)),
      ...standing.map((names) => ({ names, programs: CONTESTS } as const)),
    ];
  };
  const coversOf: { readonly names: readonly string[]; readonly cells: readonly number[]; readonly programs: Programs }[][] =
    boundaries.map((b) =>
      gradedCoversOf(b).map(({ names, programs }) => ({
        names,
        programs,
        cells: names.map((c) => {
          const i = bIndex.get(c);
          // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: witnessedCoversOf returns only covers whose cells are defined non-empty boundaries (boundary.ts), all of them in 𝔅(Σ), so the cell always has an index.
          // mutation-equivalent next-line ConditionalExpression `i === undefined` -> `false`: witnessedCoversOf returns only covers whose cells are defined non-empty boundaries (boundary.ts), all of them in 𝔅(Σ), so the cell always has an index.
          if (i === undefined) {
            // mutation-equivalent next-line StringLiteral `` `Π(Σ): cover cell "${c}" of "${b}" is not a non-empty boundary.` `` -> ``` `` ```: witnessedCoversOf returns only covers whose cells are defined non-empty boundaries (boundary.ts), all of them in 𝔅(Σ), so the cell always has an index.
            // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: witnessedCoversOf returns only covers whose cells are defined non-empty boundaries (boundary.ts), all of them in 𝔅(Σ), so the cell always has an index.
            throw guardError("G54", `Π(Σ): cover cell "${c}" of "${b}" is not a non-empty boundary.`);
          }
          return i;
        }),
      })),
    );

  // ------------------------------------------------------------ ground rule instances
  const instances: Instance[] = [];
  const rec = (b: number, p: Polarity, a: number | undefined): Prem | undefined =>
    // mutation-equivalent next-line ConditionalExpression `a === undefined` -> `false`: every item a rule names as a premise is a sub-item, instance, delta or rewrite of a universe item, all of which buildUniverse adds to U(Σ, Q), so it always has an index.
    a === undefined ? undefined : { slot: slotOf(b, a), p, live: false, baseId: null };
  const lv = (b: number, p: Polarity, a: number | undefined): Prem | undefined =>
    // mutation-equivalent next-line ConditionalExpression `a === undefined` -> `false`: every item a rule names as a premise is a sub-item, instance, delta or rewrite of a universe item, all of which buildUniverse adds to U(Σ, Q), so it always has an index.
    a === undefined ? undefined : { slot: slotOf(b, a), p, live: true, baseId: null };

  type InstanceSpec = {
    readonly rule: RuleName;
    readonly origin?: "base" | "structural";
    readonly baseId?: string;
    readonly structural?: StructuralRule;
    readonly tag?: string;
    readonly coverCells?: readonly string[];
    readonly firstOnly?: boolean;
    readonly choices?: readonly (readonly (readonly (Prem | undefined)[])[])[];
    /** The programs of CORE-23 in which what the rule rests on beside its premises counts, for a rule that rests on something. */
    readonly basis?: Programs | undefined;
  };

  /**
   * The programs that hold an instance of `rule` that concludes on slot `to`. Π(Σ, Q) has it unless it
   * feeds a queried item back; the gate reads the table of CORE-23.
   */
  const programsWith = (
    rule: RuleName,
    { basis, choices = [] }: Pick<InstanceSpec, "basis" | "choices">,
    to: number,
    premises: readonly number[],
  ): Programs =>
    rows === undefined
      ? feedsBack(to % nu, premises)
        ? NO_PROGRAM
        : SETTLES
      // mutation-equivalent next-line OptionalChaining `pr?.slot` -> `pr.slot`: every premise of a choice names a universe item (an instance or delta that buildUniverse adds, or a side of the disjunction), so none is undefined; the chain only narrows the type.
      : programsOf(rows, rule, basis, to, premises, choices.flat(2).map((pr) => pr?.slot));

  /**
   * Add one instance with conclusion (b, p, a). A conclusion or a premise outside U(Σ, Q) has
   * no atom: the instance does not exist, and an alternative naming such a premise is dropped.
   */
  const emit = (
    b: number | undefined,
    p: Polarity,
    a: number | undefined,
    prems: readonly (Prem | undefined)[],
    spec: InstanceSpec,
  ): void => {
    // mutation-equivalent next-line ConditionalExpression `b === undefined` -> `false`: every boundary given to emit lies in 𝔅(Σ): an index from allB, subsOf or meetTable, dIndex once checked, or the boundary of an observation, theorem or collapse, which its transition found defined and not ⊥_B.
    if (b === undefined || a === undefined) {
      return;
    }
    const concrete: Prem[] = [];
    for (const pr of prems) {
      if (pr === undefined) {
        return;
      }
      concrete.push(pr);
    }
    // The premises of a choice (the disjuncts on the cells of ∨ by cover, the instances of ∀ generic
    // and ∃ exclusion) are sub-items or instances of the conclusion, which U(Σ, ∅) holds with it.
    const programs = programsWith(spec.rule, spec, slotOf(b, a), concrete.map((pr) => pr.slot));
    if (programs === NO_PROGRAM) {
      return;
    }
    const choices: (readonly Prem[])[][] = [];
    for (const req of spec.choices ?? []) {
      const alternatives: (readonly Prem[])[] = [];
      for (const alt of req) {
        // mutation-equivalent next-line MethodExpression `alt.every((pr) => pr !== undefined)` -> `alt.some(pr => pr !== undefined)`: every premise of a choice names a universe item (an instance or delta that buildUniverse adds, or a side of the disjunction), so no alternative is dropped.
        // mutation-equivalent next-line ConditionalExpression `alt.every((pr) => pr !== undefined)` -> `true`: every premise of a choice names a universe item (an instance or delta that buildUniverse adds, or a side of the disjunction), so no alternative is dropped.
        // mutation-equivalent next-line ConditionalExpression `pr !== undefined` -> `true`: every premise of a choice names a universe item (an instance or delta that buildUniverse adds, or a side of the disjunction), so no alternative is dropped.
        if (alt.every((pr) => pr !== undefined)) {
          alternatives.push(alt as readonly Prem[]);
        }
      }
      // mutation-equivalent next-line BlockStatement `{ return; }` -> `{}`: no alternative is ever dropped, since each names universe items, and every requirement has one or two, so the list is never empty.
      // mutation-equivalent next-line ConditionalExpression `alternatives.length === 0` -> `false`: no alternative is ever dropped, since each names universe items, and every requirement has one or two, so the list is never empty.
      if (alternatives.length === 0) {
        return;
      }
      if (alternatives.length === 1) {
        // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the branch runs only when alternatives has one element, so the fallback is never used.
        concrete.push(...(alternatives[0] ?? []));
      } else {
        choices.push(alternatives);
      }
    }
    instances.push({
      slot: slotOf(b, a),
      p,
      prems: concrete,
      choices,
      rule: spec.rule,
      // mutation-equivalent next-line StringLiteral `"derived"` -> `""`: origin is compared only with "base" and "structural", so "" is read as "derived".
      origin: spec.origin ?? "derived",
      baseId: spec.baseId ?? null,
      structural: spec.structural ?? null,
      tag: spec.tag ?? null,
      coverCells: spec.coverCells ?? null,
      firstOnly: spec.firstOnly ?? false,
      programs,
    });
  };
  const allB = boundaries.map((_, i) => i);
  const POLARITIES: readonly Polarity[] = ["+", "-"];
  const opposite = (p: Polarity): Polarity => (p === "+" ? "-" : "+");

  // Base: Observe±(B, A, w) in G±.
  for (const o of input.observations) {
    emit(bIndex.get(o.boundary), o.polarity, idx(o.item), [], {
      rule: "base",
      origin: "base",
      baseId: o.baseId,
    });
  }

  // Theorem: record premises are the base records it requires, Live premises the grounds; it fires
  // only while every cover its derivation used is witnessed (core.md §5 item 14). For the gate it may
  // contest while every one of them stands (CORE-23).
  for (const thm of input.theorems) {
    const covered = programsOfCovers(thm.requiredCovers, bounds, gate?.standing);
    if (covered === NO_PROGRAM) {
      continue;
    }
    const prems: (Prem | undefined)[] = [];
    let complete = true;
    for (const baseId of thm.requiredBaseIds) {
      const base = input.baseObservations.get(baseId);
      const bb = base !== undefined ? bIndex.get(base.boundary) : undefined;
      const ba = base !== undefined ? idx(base.item) : undefined;
      // mutation-equivalent next-line LogicalOperator `base === undefined || bb === undefined` -> `base === undefined && bb === undefined`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      // mutation-equivalent next-line LogicalOperator `base === undefined || bb === undefined || ba === undefined` -> `(base === undefined || bb === undefined) && ba === undefined`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      // mutation-equivalent next-line ConditionalExpression `base === undefined || bb === undefined` -> `false`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      // mutation-equivalent next-line ConditionalExpression `base === undefined` -> `false`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      // mutation-equivalent next-line ConditionalExpression `bb === undefined` -> `false`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      // mutation-equivalent next-line ConditionalExpression `ba === undefined` -> `false`: base.boundary was defined and not ⊥_B when observed, and the boundary system never undefines a boundary (boundary.ts), so it is in 𝔅(Σ); base.item is tracked; so bb and ba are undefined exactly when base is, and any of the three tests decides alike.
      if (base === undefined || bb === undefined || ba === undefined) {
        complete = false;
        break;
      }
      prems.push({ slot: slotOf(bb, ba), p: base.polarity, live: false, baseId });
    }
    if (!complete) {
      continue;
    }
    // A ground on a boundary outside 𝔅(Σ) has no atom, so the instance does not exist.
    const ground = (dep: GroundDependency): Prem | undefined => {
      const db = bIndex.get(dep.boundary);
      return db === undefined ? undefined : lv(db, dep.polarity, idx(dep.item));
    };
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: without a gate the seeded string only adds an instance whose ground names no boundary, which emit drops, and lowers the basis of the first one, which programsWith does not read without a gate.
    const introduced = gate === undefined ? [] : introducedBy(thm, bounds);
    for (const { grounds, basis } of theoremInstances(thm.requiredGrounds, introduced)) {
      emit(bIndex.get(thm.boundary), thm.polarity, idx(thm.item), [...prems, ...grounds.map(ground)], {
        rule: "theorem",
        tag: `@thm:${thm.theoremId}`,
        basis: least(basis, covered),
      });
    }
  }

  // Structural: (B, -, ⊥) on every B; a collapse on its own B; t ≈_B t; reflection values.
  const bottomIdx = idx(bottom());
  for (const b of allB) {
    emit(b, "-", bottomIdx, [], {
      rule: "bottom-excl",
      origin: "structural",
      structural: "bottom-excl",
    });
  }
  for (const c of input.collapses) {
    const b = bIndex.get(c.boundary);
    const spec: InstanceSpec = {
      rule: "struct-imposs",
      origin: "structural",
      structural: "struct-imposs",
    };
    emit(b, "+", idx(implies(c.item, bottom())), [], spec);
    emit(b, "-", idx(c.item), [], spec);
  }
  for (const rv of input.reflectionValues) {
    for (const b of allB) {
      emit(b, rv.polarity, idx(rv.item), [], {
        rule: "refl-eval",
        origin: "structural",
        structural: "refl-eval",
        basis: rv.programs,
      });
    }
  }

  // Downward heredity: (B', p, A) from the record (B, p, A), B' ⊑ B.
  for (const b of allB) {
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: subsOf holds a list for every index of 𝔅(Σ), so the fallback is never used.
    for (const sub of subsOf[b] ?? []) {
      if (sub === b) {
        continue;
      }
      const basis = orderCounts(boundaries[sub]!, boundaries[b]!);
      for (let a = 0; a < nu; a++) {
        for (const p of POLARITIES) {
          emit(sub, p, a, [rec(b, p, a)], { rule: "down", basis });
        }
      }
    }
  }

  // Indexes for the item-shape rules.
  type EquivItem = Extract<Item, { kind: "equiv" }>;
  type AtomItem = Extract<Item, { kind: "atom" }>;
  const equivs: { readonly item: EquivItem; readonly a: number }[] = [];
  const atomsByHandle = new Map<string, { readonly item: AtomItem; readonly a: number }[]>();
  const implicationsByAntecedent = new Map<string, Map<string, number>>();
  universe.forEach((item, a) => {
    if (item.kind === "equiv") {
      equivs.push({ item, a });
    } else if (item.kind === "atom") {
      for (const h of new Set(item.roles.map((r) => r.handle))) {
        const list = atomsByHandle.get(h) ?? [];
        list.push({ item, a });
        atomsByHandle.set(h, list);
      }
    } else if (item.kind === "implies") {
      const key = alphaKey(item.antecedent);
      const byConsequent = implicationsByAntecedent.get(key) ?? new Map<string, number>();
      byConsequent.set(alphaKey(item.consequent), a);
      implicationsByAntecedent.set(key, byConsequent);
    }
  });

  universe.forEach((item, a) => {
    switch (item.kind) {
      case "flip": {
        const inner = idx(item.inner);
        for (const b of allB) {
          for (const p of POLARITIES) {
            emit(b, opposite(p), a, [rec(b, p, inner)], { rule: "flip" });
            emit(b, opposite(p), inner, [rec(b, p, a)], { rule: "flip-elim" });
          }
        }
        break;
      }
      case "and": {
        const left = idx(item.left);
        const right = idx(item.right);
        for (const b of allB) {
          emit(b, "+", a, [lv(b, "+", left), lv(b, "+", right)], { rule: "and-intro" });
          emit(b, "+", left, [lv(b, "+", a)], { rule: "and-elim-l" });
          emit(b, "+", right, [lv(b, "+", a)], { rule: "and-elim-r" });
          emit(
            b,
            "-",
            a,
            // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only by recAtom, liveAtom and polIndex, which read every value but "+" as "-".
            [rec(b, "-", left)],
            { rule: "and-excl-l" },
          );
          emit(
            b,
            "-",
            a,
            // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only by recAtom, liveAtom and polIndex, which read every value but "+" as "-".
            [rec(b, "-", right)],
            { rule: "and-excl-r" },
          );
        }
        break;
      }
      case "or": {
        const left = idx(item.left);
        const right = idx(item.right);
        for (const b of allB) {
          // ∨ by cover, the identity cover {B} included.
          // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: coversOf holds a list for every index of 𝔅(Σ), so the fallback is never used.
          for (const cover of coversOf[b] ?? []) {
            emit(b, "+", a, [], {
              rule: "or-cover",
              basis: cover.programs,
              coverCells: cover.names,
              firstOnly: true,
              choices: cover.cells.map((c) =>
                left === right ? [[lv(c, "+", left)]] : [[lv(c, "+", left)], [lv(c, "+", right)]],
              ),
            });
          }
          emit(
            b,
            "-",
            a,
            // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only by recAtom, liveAtom and polIndex, which read every value but "+" as "-".
            [rec(b, "-", left), rec(b, "-", right)],
            { rule: "or-excl" },
          );
        }
        // ∨E for every E with A → E and C → E in U(Σ, Q).
        const fromLeft = implicationsByAntecedent.get(alphaKey(item.left));
        const fromRight = implicationsByAntecedent.get(alphaKey(item.right));
        if (fromLeft !== undefined && fromRight !== undefined) {
          for (const [eKey, leftImpl] of fromLeft) {
            const rightImpl = fromRight.get(eKey);
            // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: without rightImpl the instance's third premise is undefined, so emit drops it, as continue does.
            // mutation-equivalent next-line ConditionalExpression `rightImpl === undefined` -> `false`: without rightImpl the instance's third premise is undefined, so emit drops it, as continue does.
            if (rightImpl === undefined) {
              continue;
            }
            const e = uIndex.get(eKey);
            for (const b of allB) {
              emit(b, "+", e, [lv(b, "+", a), lv(b, "+", leftImpl), lv(b, "+", rightImpl)], {
                rule: "or-elim",
              });
            }
          }
        }
        break;
      }
      case "implies": {
        const antecedent = idx(item.antecedent);
        const consequent = idx(item.consequent);
        // Scoped Cut: (B₁ ⊓ B₂, +, C) from Live (B₁, +, A) and Live (B₂, +, A → C).
        for (const b1 of allB) {
          for (const b2 of allB) {
            const m = meetTable[b1 * nb + b2] ?? MEET_BOTTOM;
            if (m === MEET_BOTTOM || m === MEET_UNKNOWN) {
              continue;
            }
            if (m === MEET_AMBIGUOUS) {
              // An instance that would conclude over U(Σ, ∅) from a queried conditional does not exist,
              // so it needs no meet (item 14, Atoms).
              // The boundary of its conclusion is not known and settles nothing about whether it exists.
              if (
                // mutation-equivalent next-line ConditionalExpression `antecedent !== undefined` -> `true`: the antecedent of a universe conditional is a direct sub-item, which buildUniverse adds, so it always has an index.
                // mutation-equivalent next-line ConditionalExpression `antecedent !== undefined && consequent !== undefined` -> `true`: both are direct sub-items of a universe conditional, which buildUniverse adds, so both always have an index.
                // mutation-equivalent next-line LogicalOperator `antecedent !== undefined && consequent !== undefined` -> `antecedent !== undefined || consequent !== undefined`: both are direct sub-items of a universe conditional, which buildUniverse adds, so both always have an index.
                antecedent !== undefined &&
                // mutation-equivalent next-line ConditionalExpression `consequent !== undefined` -> `true`: the consequent of a universe conditional is a direct sub-item, which buildUniverse adds, so it always has an index.
                consequent !== undefined &&
                // mutation-equivalent next-line StringLiteral `"mp"` -> `""`: no basis is given here, so mostOf answers CONTESTS for "mp" and for a kind outside its table alike, and nothing else of programsOf reads the rule; without a gate programsWith does not read it.
                programsWith("mp", {}, slotOf(b1, consequent), [slotOf(b1, antecedent), slotOf(b2, a)]) !== NO_PROGRAM
              ) {
                ambiguousCuts.push({
                  key: b1 * nb + b2,
                  antecedent: slotOf(b1, antecedent),
                  conditional: slotOf(b2, a),
                });
              }
              continue;
            }
            emit(m, "+", consequent, [lv(b1, "+", antecedent), lv(b2, "+", a)], { rule: "mp", basis: meetPrograms.get(b1 * nb + b2) });
          }
        }
        for (const b of allB) {
          // Counterexample: record (B, -, C) with Live (B, +, A).
          emit(
            b,
            "-",
            a,
            // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only by recAtom, liveAtom and polIndex, which read every value but "+" as "-".
            [rec(b, "-", consequent), lv(b, "+", antecedent)],
            { rule: "counter-implies" },
          );
          // imposs-excl: Live (B, +, A → ⊥) gives (B, -, A).
          if (item.consequent.kind === "bottom") {
            emit(b, "-", antecedent, [lv(b, "+", a)], { rule: "imposs-excl" });
          }
        }
        break;
      }
      case "forall":
      case "exists": {
        const constraint = item.domainConstraint;
        // The handles that EV sees in the domain: those it has without the targets left out.
        // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the list is used only for a domain left out, which is one of the gate's targets (scopeOf), so enumeration is SPEAKS whatever seen holds; and the seeded string has no id, so seen holds no handle of the domain either way.
        const seen = new Set((isLeftOut(item.domain) ? [] : without.handlesOf(item.domain)).map((h) => h.id));
        const handleCounts = (h: string): Programs => (seen.has(h) ? SETTLES : SPEAKS);
        const instancesOf = bounds.handlesOf(item.domain).map((h) => ({
          basis: handleCounts(h.id),
          body: idx(substituteHandle(item.body, item.variable, h.id)),
          delta:
            constraint !== undefined
              ? idx(substituteHandle(constraint, item.variable, h.id))
              : undefined,
        }));
        // Enumeration needs D ≠ ⊥_B and CloseDomain(D) in C_B, or for +∀ a CloseSlot(D, u) whose u is this item up to bound names; an empty closed Dom(D) is vacuous.
        // mutation-equivalent next-line ConditionalExpression `item.domain !== BOT_BOUNDARY` -> `true`: closeDomain refuses ⊥_B (G22, test_close_domain_gates_enumerative_quantifiers) and closeSlot refuses it (G67, test_close_slot_refuses_ill_formed_input_at_entry), so ⊥_B is never among the closed domains or slots.
        const closed = item.domain !== BOT_BOUNDARY && input.closedDomains.has(item.domain);
        // mutation-equivalent next-line ConditionalExpression `item.domain !== BOT_BOUNDARY` -> `true`: as above, ⊥_B is never among the closed domains or slots.
        const closedAll = item.domain !== BOT_BOUNDARY && (input.closedDomains.has(item.domain) || input.closedSlots.has(alphaKey(item)));
        // The provenance names the closure of the domain when there is one, else the slot closure of this universal.
        const closureTag = closed ? `@closure:${item.domain}` : `@slot-closure:${alphaKey(item)}`;
        // In EV only the closure of the whole domain enumerates it, and none of a target's (CORE-23).
        const enumeration = closed && gate?.targets.has(item.domain) !== true && seen.size === instancesOf.length ? SETTLES : SPEAKS;
        for (const b of allB) {
          const plusDelta = (delta: number | undefined): (Prem | undefined)[] =>
            constraint !== undefined ? [lv(b, "+", delta)] : [];
          if (item.kind === "forall") {
            for (const { body, delta, basis } of instancesOf) {
              emit(b, "+", body, [lv(b, "+", a), ...plusDelta(delta)], { rule: "forall-elim", basis });
              emit(
                b,
                "-",
                a,
                // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only by recAtom, liveAtom and polIndex, which read every value but "+" as "-".
                [rec(b, "-", body), ...plusDelta(delta)],
                { rule: "forall-counter", basis },
              );
            }
            if (closedAll) {
              emit(b, "+", a, [], {
                rule: "forall-generic",
                basis: enumeration,
                tag: closureTag,
                firstOnly: true,
                choices: instancesOf.map(({ body, delta }) =>
                  constraint !== undefined
                    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only through recAtom, liveAtom and polIndex, which read every polarity other than "+" as "-".
                    ? [[lv(b, "-", delta)], [lv(b, "+", body), lv(b, "+", delta)]]
                    : [[lv(b, "+", body)]],
                ),
              });
            }
          } else {
            for (const { body, delta, basis } of instancesOf) {
              emit(b, "+", a, [lv(b, "+", body), ...plusDelta(delta)], { rule: "exists-intro", basis });
            }
            if (closed) {
              emit(b, "-", a, [], {
                rule: "exists-excl",
                basis: enumeration,
                tag: closureTag,
                firstOnly: true,
                choices: instancesOf.map(({ body, delta }) =>
                  constraint !== undefined
                    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only through recAtom, liveAtom and polIndex, which read every polarity other than "+" as "-".
                    ? [[rec(b, "-", body)], [lv(b, "-", delta)]]
                    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: a premise's polarity is read only through recAtom, liveAtom and polIndex, which read every polarity other than "+" as "-".
                    : [[rec(b, "-", body)]],
                ),
              });
            }
          }
        }
        break;
      }
      // mutation-equivalent next-line StringLiteral `"atom"` -> `""`: atoms, ⊥, congruence items, reflections and named references fire no item-shape rule, and a kind that no case matches fires none either.
      case "atom":
      // mutation-equivalent next-line StringLiteral `"bottom"` -> `""`: atoms, ⊥, congruence items, reflections and named references fire no item-shape rule, and a kind that no case matches fires none either.
      case "bottom":
      // mutation-equivalent next-line StringLiteral `"equiv"` -> `""`: atoms, ⊥, congruence items, reflections and named references fire no item-shape rule, and a kind that no case matches fires none either.
      case "equiv":
      // mutation-equivalent next-line StringLiteral `"refl"` -> `""`: atoms, ⊥, congruence items, reflections and named references fire no item-shape rule, and a kind that no case matches fires none either.
      case "refl":
      // mutation-equivalent next-line StringLiteral `"ref"` -> `""`: atoms, ⊥, congruence items, reflections and named references fire no item-shape rule, and a kind that no case matches fires none either.
      // mutation-equivalent next-line ConditionalExpression `case "ref": break;` -> `case "ref":`: this is the last case of the switch, so dropping its break changes nothing.
      case "ref":
        break;
    }
  });

  // Incompatibility A ⊥_B C on every B' ⊑ B, in both directions.
  for (const c of input.incompatibilities) {
    const left = idx(c.left);
    const right = idx(c.right);
    const tag = `@incompat:${itemKey(c.left)}⊥${itemKey(c.right)}`;
    for (const sub of subsOfName(c.boundary)) {
      const basis = orderCounts(boundaries[sub]!, c.boundary);
      emit(sub, "-", right, [lv(sub, "+", left)], { rule: "incompat", tag, basis });
      emit(sub, "-", left, [lv(sub, "+", right)], { rule: "incompat", tag, basis });
    }
  }

  // Congruence items: reflexivity, ≈ symmetry and transitivity, Congruence.
  const equivsByLeft = new Map<string, { readonly item: EquivItem; readonly a: number }[]>();
  for (const e of equivs) {
    // JSON keeps two (boundary, handle) pairs apart whatever characters they hold (audit-composite-key-collision).
    const key = JSON.stringify([e.item.boundary, e.item.left]);
    const list = equivsByLeft.get(key) ?? [];
    list.push(e);
    equivsByLeft.set(key, list);
  }
  for (const { item, a } of equivs) {
    const d = item.boundary;
    const dIndex = bIndex.get(d);
    // Structural: (B, +, t ≈_B t) for t ∈ Dom(B), on its own boundary.
    // mutation-equivalent next-line ConditionalExpression `dIndex !== undefined` -> `true`: every entry point refuses an undeclared boundary and an evaluation admits ⊥_B alone besides 𝔅(Σ) (item 14), so dIndex is undefined only for ⊥_B, whose Dom is empty: isAdmissibleHandle(⊥_B, t) is false.
    if (item.left === item.right && dIndex !== undefined && bounds.isAdmissibleHandle(d, item.left)) {
      emit(dIndex, "+", a, [], {
        rule: "equiv-refl",
        origin: "structural",
        structural: "equiv-refl",
        basis: !isLeftOut(d) && without.isAdmissibleHandle(d, item.left) ? SETTLES : SPEAKS,
      });
    }
    if (item.left !== item.right) {
      const swapped = idx(equiv(d, item.right, item.left));
      for (const b of allB) {
        emit(b, "+", swapped, [lv(b, "+", a)], { rule: "equiv-sym" });
      }
    }
    for (const next of equivsByLeft.get(JSON.stringify([d, item.right])) ?? []) {
      const target = idx(equiv(d, item.left, next.item.right));
      if (target === a || target === next.a) {
        continue; // the conclusion is one of its own premises
      }
      for (const b of allB) {
        emit(b, "+", target, [lv(b, "+", a), lv(b, "+", next.a)], { rule: "equiv-trans" });
      }
    }
    // Congruence: one occurrence of t in a relational atom native to D, on every B ⊑ D.
    // mutation-equivalent next-line ConditionalExpression `dIndex === undefined` -> `false`: dIndex is undefined only for ⊥_B (item 14, as above); then subs below is empty, idx only looks up, and the loop emits no instance.
    if (item.left === item.right || dIndex === undefined) {
      continue;
    }
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: subsOf holds a list for every index of 𝔅(Σ), so the fallback is never used.
    const subs = subsOf[dIndex] ?? [];
    for (const r of atomsByHandle.get(item.left) ?? []) {
      if (!bounds.hasNativeRelation(d, r.item.relation)) {
        continue;
      }
      const native = !isLeftOut(d) && without.hasNativeRelation(d, r.item.relation) ? SETTLES : SPEAKS;
      r.item.roles.forEach((role, position) => {
        if (role.handle !== item.left) {
          return;
        }
        const target = idx(
          atom(
            r.item.relation,
            r.item.roles.map((other, j) =>
              j === position ? { role: other.role, handle: item.right } : other,
            ),
          ),
        );
        for (const b of subs) {
          const basis = least(native, orderCounts(boundaries[b]!, d));
          for (const p of POLARITIES) {
            emit(b, p, target, [lv(b, "+", a), lv(b, p, r.a)], { rule: "congruence", basis });
          }
        }
      });
    }
  }

  // Cover-Gluing: (B, p, A) from Live (Bᵢ, p, A) on every cell of {Bᵢ} ▷ B other than {B}.
  for (const b of allB) {
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: coversOf holds a list for every index of 𝔅(Σ), so the fallback is never used.
    for (const cover of coversOf[b] ?? []) {
      if (cover.cells.length === 1 && cover.cells[0] === b) {
        continue;
      }
      for (let a = 0; a < nu; a++) {
        for (const p of POLARITIES) {
          emit(
            b,
            p,
            a,
            cover.cells.map((c) => lv(c, p, a)),
            { rule: "cover-glue", basis: cover.programs, coverCells: cover.names, firstOnly: true },
          );
        }
      }
    }
  }

  // ------------------------------------------------------------ the ground program
  // Atoms: rec(+) [0, nS), rec(-) [nS, 2nS), live(+) [2nS, 3nS), live(-) [3nS, 4nS), then
  // auxiliary atoms for requirements with several alternatives (positive clauses only, which
  // leaves the well-founded model of the original atoms unchanged).
  // mutation-equivalent next-line EqualityOperator `p === "+"` -> `p !== "+"`: swapping the + and - ranges of the rec atoms relabels them consistently: every clause and every read goes through recAtom, and coll reads the two ranges alike.
  const recAtom = (p: Polarity, s: number): number => (p === "+" ? 0 : nS) + s;
  // mutation-equivalent next-line EqualityOperator `p === "+"` -> `p !== "+"`: swapping the + and - ranges of the live atoms relabels them consistently: every clause and every read goes through liveAtom.
  const liveAtom = (p: Polarity, s: number): number => 2 * nS + (p === "+" ? 0 : nS) + s;
  const premRecAtom = (pr: Prem): number => (pr.live ? liveAtom(pr.p, pr.slot) : recAtom(pr.p, pr.slot));
  const premLiveAtom = (pr: Prem): number => liveAtom(pr.p, pr.slot);

  let atomCount = 4 * nS;
  const heads: number[] = [];
  const guards: number[] = [];
  const bodyStart: number[] = [0];
  const bodyAtoms: number[] = [];
  // For each clause the programs that hold its instance, and the item of a `+` conclusion, else -1.
  const held: number[] = [];
  const claims: number[] = [];
  const addClause = ({ programs, p, slot }: Instance, head: number, body: readonly number[], guard: number): void => {
    heads.push(head);
    guards.push(guard);
    held.push(programs);
    claims.push(p === "+" ? slot % nu : -1);
    for (const x of body) {
      bodyAtoms.push(x);
    }
    bodyStart.push(bodyAtoms.length);
  };
  for (const inst of instances) {
    const recBody = inst.prems.map(premRecAtom);
    const liveBody = inst.prems.map(premLiveAtom);
    for (const alternatives of inst.choices) {
      const auxRec = atomCount++;
      const auxLive = atomCount++;
      for (const alt of alternatives) {
        addClause(inst, auxRec, alt.map(premRecAtom), -1);
        addClause(inst, auxLive, alt.map(premLiveAtom), -1);
      }
      recBody.push(auxRec);
      liveBody.push(auxLive);
    }
    // rec(B, p, A) ← rec(P) for P ∈ R, live(P) for P ∈ L
    addClause(inst, recAtom(inst.p, inst.slot), recBody, -1);
    // live(B, p, A) ← live(P) for P ∈ R ∪ L, not obs(B, A)
    addClause(inst, liveAtom(inst.p, inst.slot), liveBody, inst.slot);
  }

  const nClauses = heads.length;
  const headArr = Int32Array.from(heads);
  const guardArr = Int32Array.from(guards);
  const heldArr = Uint8Array.from(held);
  const claimArr = Int32Array.from(claims);
  const startArr = Int32Array.from(bodyStart);
  const bodyArr = Int32Array.from(bodyAtoms);
  // Occurrence lists (compressed): the clauses in whose body each atom appears.
  const occStart = new Int32Array(atomCount + 1);
  for (const x of bodyArr) {
    occStart[x + 1] = (occStart[x + 1] ?? 0) + 1;
  }
  // mutation-equivalent next-line EqualityOperator `x < atomCount` -> `x <= atomCount`: the extra pass writes occStart[atomCount + 1], past the end of the typed array, which ignores it.
  for (let x = 0; x < atomCount; x++) {
    occStart[x + 1] = (occStart[x + 1] ?? 0) + (occStart[x] ?? 0);
  }
  const occClauses = new Int32Array(bodyArr.length);
  const fill = occStart.slice(0, atomCount);
  // mutation-equivalent next-line EqualityOperator `c < nClauses` -> `c <= nClauses`: for c = nClauses the inner loop runs from the body length to the missing end, 0, and makes no pass.
  for (let c = 0; c < nClauses; c++) {
    for (let k = startArr[c] ?? 0; k < (startArr[c + 1] ?? 0); k++) {
      const x = bodyArr[k] ?? 0;
      const pos = fill[x] ?? 0;
      occClauses[pos] = c;
      fill[x] = pos + 1;
    }
  }

  /**
   * Least model of the program with each `not obs(s)` read as false where assumedObs[s] = 1, by the
   * instances that `from` programs or more hold and that conclude no `+` record of the item `muted`.
   */
  const leastModel = (assumedObs: Uint8Array, from: Programs, muted: number | undefined): Uint8Array => {
    const truth = new Uint8Array(atomCount);
    const remaining = new Int32Array(nClauses);
    const stack = new Int32Array(atomCount);
    let sp = 0;
    const fire = (x: number): void => {
      if (truth[x] !== 1) {
        truth[x] = 1;
        stack[sp++] = x;
      }
    };
    for (let c = 0; c < nClauses; c++) {
      // mutation-equivalent next-line UnaryOperator `-1` -> `+1`: c stays below nClauses, so guardArr[c] is always defined and the fallback is never used.
      const guard = guardArr[c] ?? -1;
      // mutation-equivalent next-line ConditionalExpression `guard >= 0` -> `true`: a clause without a guard has -1, and assumedObs[-1] is undefined, never 1.
      if (guard >= 0 && assumedObs[guard] === 1) {
        remaining[c] = -1;
        continue;
      }
      if (heldArr[c]! < from || claimArr[c] === muted) {
        remaining[c] = -1;
        continue;
      }
      const length = (startArr[c + 1] ?? 0) - (startArr[c] ?? 0);
      remaining[c] = length;
      if (length === 0) {
        fire(headArr[c] ?? 0);
      }
    }
    while (sp > 0) {
      const x = stack[--sp] ?? 0;
      for (let k = occStart[x] ?? 0; k < (occStart[x + 1] ?? 0); k++) {
        const c = occClauses[k] ?? 0;
        const left = remaining[c] ?? 0;
        // mutation-equivalent next-line ConditionalExpression `left > 0` -> `true`: a blocked clause holds -1 and a satisfied one 0, and decrementing either never meets left === 1, so no head fires.
        // mutation-equivalent next-line EqualityOperator `left > 0` -> `left >= 0`: a satisfied clause holds 0, and decrementing it never meets left === 1, so no head fires.
        if (left > 0) {
          remaining[c] = left - 1;
          if (left === 1) {
            fire(headArr[c] ?? 0);
          }
        }
      }
    }
    return truth;
  };

  // A conflict obstructs in EV along the orders that hold without the targets left out (CORE-23).
  const settledSubsOf =
    // mutation-equivalent next-line ConditionalExpression `without === bounds` -> `false`: when without is bounds, orderCounts answers SETTLES for every order of subsOf, so the filter keeps each list as it is.
    without === bounds
      ? subsOf
      : subsOf.map((subs, b) => subs.filter((sub) => orderCounts(boundaries[sub]!, boundaries[b]!) === SETTLES));

  /**
   * Γ(J): the least model under J's obs atoms, extended with its coll and obs atoms, of the program that
   * `from` names (CONTESTS for ALL, SPEAKS for Π′, SETTLES for EV), without the rules that conclude a
   * `+` record of the item `muted` when there is one. Without a gate the three are Π(Σ, Q).
   */
  const gamma = (assumedObs: Uint8Array, from: Programs, muted?: number): Interpretation => {
    const truth = leastModel(assumedObs, from, muted);
    const coll = new Uint8Array(nS);
    // mutation-equivalent next-line EqualityOperator `s < nS` -> `s <= nS`: the extra pass writes coll[nS], past the end of the typed array, which ignores it.
    for (let s = 0; s < nS; s++) {
      coll[s] = truth[s] === 1 && truth[nS + s] === 1 ? 1 : 0;
    }
    // obs(B, A) ← coll(B', A) for every B' ∈ 𝔅(Σ) with B' ⊑ B (⊑ reflexive).
    const obs = new Uint8Array(nS);
    const below = from === SETTLES ? settledSubsOf : subsOf;
    // mutation-equivalent next-line EqualityOperator `b < nb` -> `b <= nb`: below[nb] is undefined, so the extra pass iterates the empty fallback.
    for (let b = 0; b < nb; b++) {
      // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: below holds a list for every index of 𝔅(Σ), so the fallback is never used.
      for (const sub of below[b] ?? []) {
        for (let a = 0; a < nu; a++) {
          if (coll[sub * nu + a] === 1) {
            obs[b * nu + a] = 1;
          }
        }
      }
    }
    return { truth, coll, obs };
  };

  /**
   * A Scoped Cut instance over an ambiguous pair needs the meet when its Live premises are true in
   * `most`, the least model read with every obs atom false and without such instances (item 14, Role):
   * otherwise it can never fire, and its conclusion boundary decides nothing.
   */
  const refuseAmbiguousCuts = (most: Interpretation): void => {
    for (const cut of ambiguousCuts) {
      if (
        most.truth[liveAtom("+", cut.antecedent)] === 1 &&
        most.truth[liveAtom("+", cut.conditional)] === 1
      ) {
        // mutation-equivalent next-line StringLiteral `"ambiguous meet"` -> `""`: every ambiguous cut's key was stored in meetErrors when its meet threw, so the fallback is never used.
        throw guardError("G43", `Π(Σ): Scoped Cut needs the meet of "${boundaryOf(cut.antecedent)}" and "${boundaryOf(cut.conditional)}", which is ambiguous (${meetErrors.get(cut.key) ?? "ambiguous meet"}).`,
        );
      }
    }
  };

  return { instances, nS, boundaryOf, itemOf, idx, atomCount, recAtom, liveAtom, gamma, refuseAmbiguousCuts };
}

/** The codes of a program's atoms: true in `under`, undefined in `over` alone, false in neither. */
function codesOf(
  { nS, recAtom, liveAtom }: GroundProgram,
  under: Interpretation,
  over: Interpretation,
): Pick<PiReport, "rec" | "live" | "coll" | "obs"> {
  const code = (u: Uint8Array, o: Uint8Array, i: number): number =>
    u[i] === 1 ? TRUE : o[i] === 1 ? UNDEFINED : FALSE;
  const recCodes: [Uint8Array, Uint8Array] = [new Uint8Array(nS), new Uint8Array(nS)];
  const liveCodes: [Uint8Array, Uint8Array] = [new Uint8Array(nS), new Uint8Array(nS)];
  const collCodes = new Uint8Array(nS);
  const obsCodes = new Uint8Array(nS);
  // mutation-equivalent next-line EqualityOperator `s < nS` -> `s <= nS`: the extra pass writes index nS of each code array, past its end, which a typed array ignores.
  for (let s = 0; s < nS; s++) {
    recCodes[0][s] = code(under.truth, over.truth, recAtom("+", s));
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: recAtom reads every polarity other than "+" as "-".
    recCodes[1][s] = code(under.truth, over.truth, recAtom("-", s));
    liveCodes[0][s] = code(under.truth, over.truth, liveAtom("+", s));
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: liveAtom reads every polarity other than "+" as "-".
    liveCodes[1][s] = code(under.truth, over.truth, liveAtom("-", s));
    collCodes[s] = code(under.coll, over.coll, s);
    obsCodes[s] = code(under.obs, over.obs, s);
  }

  return { rec: recCodes, live: liveCodes, coll: collCodes, obs: obsCodes };
}

/**
 * The well-founded model of Π(Σ) over 𝔅(Σ) × U(Σ, Q), with the entries that witness its true atoms
 * (spec/core.md §5 item 14). No snapshot keeps the instances.
 */
function evaluatePi(input: PiInput): PiReport & { readonly instances: readonly Instance[] } {
  const program = groundProgram(input);
  const { nS, atomCount, gamma } = program;

  // Alternating fixpoint: under rises from ∅ to the true atoms, over = Γ(under) falls to the
  // atoms that are true or undefined.
  let under: Interpretation = {
    truth: new Uint8Array(atomCount),
    coll: new Uint8Array(nS),
    obs: new Uint8Array(nS),
  };
  let over = gamma(under.obs, CONTESTS);
  program.refuseAmbiguousCuts(over);

  const sameTruth = (x: Uint8Array, y: Uint8Array): boolean => {
    // mutation-equivalent next-line EqualityOperator `i < x.length` -> `i <= x.length`: both arrays have the same length, so x[length] and y[length] are both undefined and equal.
    for (let i = 0; i < x.length; i++) {
      if (x[i] !== y[i]) {
        return false;
      }
    }
    return true;
  };
  // mutation-equivalent next-line ArithmeticOperator `2 * atomCount + 4` -> `2 * atomCount - 4`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, which never exceeds 2 · atomCount − 4 for the four or more atoms of every program.
  const maxRounds = 2 * atomCount + 4;
  // mutation-equivalent next-line UpdateOperator `round++` -> `round--`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
  for (let round = 0; ; round++) {
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
    // mutation-equivalent next-line ConditionalExpression `round > maxRounds` -> `false`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
    // mutation-equivalent next-line EqualityOperator `round > maxRounds` -> `round >= maxRounds`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
    if (round > maxRounds) {
      // mutation-equivalent next-line StringLiteral `` `Π(Σ): the alternating fixpoint did not converge within ${maxRounds} rounds.` `` -> ``` `` ```: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
      // mutation-equivalent next-line StringLiteral `"G53"` -> `""`: each round before the fixpoint adds an atom to under, so the loop stops within atomCount + 1 rounds, below the bound, which therefore never throws.
      throw guardError("G53", `Π(Σ): the alternating fixpoint did not converge within ${maxRounds} rounds.`);
    }
    const next = gamma(over.obs, CONTESTS);
    if (sameTruth(next.truth, under.truth)) {
      break;
    }
    under = next;
    over = gamma(under.obs, CONTESTS);
  }
  // mutation-equivalent next-line ConditionalExpression `x < atomCount` -> `false`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
  // mutation-equivalent next-line EqualityOperator `x < atomCount` -> `x <= atomCount`: the extra pass reads past the end of both truth arrays, where under.truth[x] === 1 fails, and below it the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
  // mutation-equivalent next-line EqualityOperator `x < atomCount` -> `x >= atomCount`: 𝔅(Σ) always holds ⊤_B and U(Σ, Q) always holds ⊥, which the engine tracks from its start, so atomCount is above 0 and the loop never runs, while the alternating fixpoint keeps under within over, since Γ is antitone, so the check never finds an atom to report either.
  // mutation-equivalent next-line BlockStatement `{ if (under.truth[x] === 1 && over.truth[x] !== 1) {…} }` -> `{}`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
  for (let x = 0; x < atomCount; x++) {
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
    // mutation-equivalent next-line ConditionalExpression `under.truth[x] === 1 && over.truth[x] !== 1` -> `false`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
    if (under.truth[x] === 1 && over.truth[x] !== 1) {
      // mutation-equivalent next-line StringLiteral `"Π(Σ): internal error, a true atom is missing from Γ(true)."` -> `""`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: the alternating fixpoint keeps under within over, since Γ is antitone, so this internal check never finds an atom to report.
      throw guardError("G54", "Π(Σ): internal error, a true atom is missing from Γ(true).");
    }
  }

  const codes = codesOf(program, under, over);
  return {
    instances: program.instances,
    boundaries: input.boundaries,
    universe: input.universe,
    ...codes,
    ...witnessingEntries(program, codes.rec, codes.live, codes.obs),
  };
}

/** What the gate reads of a state (core.md §2 item 7, CORE-23): the records that are settled, certain and possible. */
export type EvidenceSets = {
  readonly settled: EvaluationSnapshot;
  readonly certain: EvaluationSnapshot;
  readonly possible: EvaluationSnapshot;
};

/**
 * The three sets of CORE-23 over `program`, made from `input`. K, what is settled, is the least fixpoint
 * of K ↦ Γ_EV(Γ_ALL(K)), U = Γ_ALL(K) is what is possible, and C = Γ_Π′(U) what is certain. The meets that
 * the request needs are asked with every rule of ALL, and one that is ambiguous throws. With `muted`, an
 * item of the universe, the sets are those without the rules that conclude a `+` record of it.
 */
function setsOf({ bounds, boundaries, universe }: PiInput, program: GroundProgram, muted?: Item): EvidenceSets {
  const { nS, gamma } = program;
  const claim = muted === undefined ? undefined : program.idx(muted);
  let conflicts: Uint8Array = new Uint8Array(nS);
  let possible = gamma(conflicts, CONTESTS, claim);
  // mutation-equivalent next-line ConditionalExpression `muted === undefined` -> `true`: every caller that mutes an item has read the same program without muted first (#readFor). Under the same obs atoms the muted least model lies within that one, so a cut that is needed here was needed there, and that read threw.
  if (muted === undefined) {
    program.refuseAmbiguousCuts(possible);
  }
  let settled = gamma(possible.obs, SETTLES, claim);
  // Γ is antitone, so a round, which applies it twice, only adds: each round obstructs a slot more, and there are nS slots.
  while (settled.obs.some((x, s) => x !== conflicts[s])) {
    conflicts = settled.obs;
    possible = gamma(conflicts, CONTESTS, claim);
    settled = gamma(possible.obs, SETTLES, claim);
  }
  const read = (set: Interpretation): EvaluationSnapshot =>
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the seeded string has no boundary, so the constructor files it under no slot, and its entryId is undefined, which entryById, asked with a string, never looks up.
    new EvaluationSnapshot({ boundaries, universe, ...codesOf(program, set, set), entries: [], liveEntryIds: new Set() });
  const sets = { settled: read(settled), certain: read(gamma(possible.obs, SPEAKS, claim)), possible: read(possible) };
  if (muted === undefined) {
    for (const { left, right } of crossedPairs(sets.possible, boundaries)) {
      bounds.meetStatus(left, right);
    }
  }
  return sets;
}

/**
 * The pairs of boundaries that hold opposite present records in `snap`, each with the items they hold them
 * on. The overlap of a pair is needed only then (core.md §5 item 14).
 */
function crossedPairs(
  snap: EvaluationSnapshot,
  boundaries: readonly string[],
): readonly { readonly left: string; readonly right: string; readonly items: readonly Item[] }[] {
  const universe = snap.universe();
  const pairs: { readonly left: string; readonly right: string; readonly items: readonly Item[] }[] = [];
  // mutation-equivalent next-line EqualityOperator `i < boundaries.length` -> `i <= boundaries.length`: with i at the length, the inner loop starts past the end and runs no pass.
  for (let i = 0; i < boundaries.length; i++) {
    // mutation-equivalent next-line EqualityOperator `j < boundaries.length` -> `j <= boundaries.length`: with j at the length, right is undefined, which has no records, so the pair crosses no item and is skipped.
    for (let j = i + 1; j < boundaries.length; j++) {
      const left = boundaries[i] as string;
      const right = boundaries[j] as string;
      const crossed = universe.filter(
        (item) =>
          // mutation-equivalent next-line StringLiteral `"-"` -> `""`: hasRecord reads every polarity other than "+" as "-", so "" asks the same question.
          (snap.hasRecord(left, "+", item) && snap.hasRecord(right, "-", item)) ||
          // mutation-equivalent next-line StringLiteral `"-"` -> `""`: hasRecord reads every polarity other than "+" as "-", so "" asks the same question.
          (snap.hasRecord(left, "-", item) && snap.hasRecord(right, "+", item)),
      );
      if (crossed.length > 0) {
        pairs.push({ left, right, items: crossed });
      }
    }
  }
  return pairs;
}

/** The entries that witness the true atoms of `program`, read by the codes of its rec, live and obs atoms. */
function witnessingEntries(
  { instances, nS, boundaryOf, itemOf }: GroundProgram,
  recCodes: PiReport["rec"],
  liveCodes: PiReport["live"],
  obsCodes: PiReport["obs"],
): Pick<PiReport, "entries" | "liveEntryIds"> {
  const entries: GroundEntry[] = [];
  const entryLeaves: (readonly string[])[] = [];
  const entryLive: boolean[] = [];
  // mutation-equivalent next-line ArrayDeclaration `new Array<number[] | undefined>(2 * nS)` -> `new Array()`: an array without a preset length grows as its elements are assigned, so the lookups read the same values.
  const allByKey: (number[] | undefined)[] = new Array<number[] | undefined>(2 * nS);
  // mutation-equivalent next-line ArrayDeclaration `new Array<number[] | undefined>(2 * nS)` -> `new Array()`: an array without a preset length grows as its elements are assigned, so the lookups read the same values.
  const liveByKey: (number[] | undefined)[] = new Array<number[] | undefined>(2 * nS);
  const dedup = new Set<string>();
  // mutation-equivalent next-line ArrayDeclaration `new Array<number[] | undefined>(2 * nS)` -> `new Array()`: an array without a preset length grows as its elements are assigned, so the lookups read the same values.
  const instancesByPrem: (number[] | undefined)[] = new Array<number[] | undefined>(2 * nS);
  const premKey = (pr: Prem): number => pr.slot * 2 + polIndex(pr.p);
  instances.forEach((inst, i) => {
    const keys = new Set<number>();
    for (const pr of inst.prems) {
      keys.add(premKey(pr));
    }
    for (const alternatives of inst.choices) {
      for (const alt of alternatives) {
        for (const pr of alt) {
          keys.add(premKey(pr));
        }
      }
    }
    for (const k of keys) {
      // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the seeded string is no instance index: mark has no element under it, so runPhase never queues it.
      const list = instancesByPrem[k] ?? [];
      list.push(i);
      instancesByPrem[k] = list;
    }
  });

  const candidates = (pr: Prem, phase: 1 | 2): readonly number[] => {
    const k = premKey(pr);
    // mutation-equivalent next-line ConditionalExpression `phase === 1` -> `false`: phase 1 adds only Live entries, so during phase 1 allByKey and liveByKey hold the same entries.
    const list = (phase === 1 || pr.live ? liveByKey[k] : allByKey[k]) ?? [];
    if (pr.baseId === null) {
      return list;
    }
    return list.filter((e) => {
      // mutation-equivalent next-line OptionalChaining `entries[e]?.provenance` -> `entries[e].provenance`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
      const prov = entries[e]?.provenance;
      // mutation-equivalent next-line OptionalChaining `prov?.kind` -> `prov.kind`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
      // mutation-equivalent next-line ConditionalExpression `prov?.kind === "base"` -> `true`: only a base provenance carries a baseId; any other has none, which never equals the string pr.baseId.
      return prov?.kind === "base" && prov.baseId === pr.baseId;
    });
  };

  // The keys of the premises that the round has given an entry.
  // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: runPhase empties fresh before each round, so the seeded element is never read.
  const fresh: number[] = [];
  const addEntry = (inst: Instance, deps: readonly number[], phase: 1 | 2): void => {
    const s = inst.slot;
    const pi = polIndex(inst.p);
    let leaves: readonly string[];
    if (inst.origin === "base") {
      // mutation-equivalent next-line StringLiteral `""` -> `"Stryker was here!"`: every base instance carries its observation's baseId, so the fallback is never used.
      leaves = [inst.baseId ?? ""];
    } else if (inst.origin === "structural") {
      // mutation-equivalent next-line LogicalOperator `inst.structural ?? inst.rule` -> `inst.structural && inst.rule`: every structural instance carries structural, which equals its rule, so either operand gives the same leaf.
      leaves = [`@${inst.structural ?? inst.rule}`];
    } else {
      const set = new Set<string>();
      for (const d of deps) {
        // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: entryLeaves holds the leaves of every entry a dependency names, so the fallback is never used.
        for (const l of entryLeaves[d] ?? []) {
          set.add(l);
        }
      }
      if (inst.tag !== null) {
        set.add(inst.tag);
      }
      leaves = [...set].sort();
    }
    // JSON keeps two leaf sets apart, whatever characters an observation's identifier holds.
    const dedupKey = JSON.stringify([s, pi, leaves]);
    if (dedup.has(dedupKey)) {
      return;
    }
    // mutation-equivalent next-line ArrowFunction `(d) => entryLive[d] === true` -> `() => undefined`: phase 1 tries an instance only on an unobstructed slot and with Live entries, and every combination of Live entries it tries comes back in phase 2 cut by the dedup key, so live is true exactly in phase 1.
    // mutation-equivalent next-line LogicalOperator `phase === 1 || (obsCodes[s] === FALSE && deps.every((d) => entryLive[d] === true))` -> `phase === 1 && obsCodes[s] === FALSE && deps.every(d => entryLive[d] === true)`: phase 1 tries an instance only on an unobstructed slot and with Live entries, and every combination of Live entries it tries comes back in phase 2 cut by the dedup key, so live is true exactly in phase 1.
    // mutation-equivalent next-line ConditionalExpression `phase === 1` -> `false`: phase 1 tries an instance only on an unobstructed slot and with Live entries, and every combination of Live entries it tries comes back in phase 2 cut by the dedup key, so live is true exactly in phase 1.
    // mutation-equivalent next-line ConditionalExpression `obsCodes[s] === FALSE && deps.every((d) => entryLive[d] === true)` -> `false`: phase 1 tries an instance only on an unobstructed slot and with Live entries, and every combination of Live entries it tries comes back in phase 2 cut by the dedup key, so live is true exactly in phase 1.
    // mutation-equivalent next-line ConditionalExpression `entryLive[d] === true` -> `false`: phase 1 tries an instance only on an unobstructed slot and with Live entries, and every combination of Live entries it tries comes back in phase 2 cut by the dedup key, so live is true exactly in phase 1.
    const live = phase === 1 || (obsCodes[s] === FALSE && deps.every((d) => entryLive[d] === true));
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
    // mutation-equivalent next-line ConditionalExpression `live ? liveCodes[pi][s] !== TRUE : recCodes[pi][s] !== TRUE` -> `false`: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
    // mutation-equivalent next-line ConditionalExpression `liveCodes[pi][s] !== TRUE` -> `false`: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
    // mutation-equivalent next-line ConditionalExpression `recCodes[pi][s] !== TRUE` -> `false`: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
    if (live ? liveCodes[pi][s] !== TRUE : recCodes[pi][s] !== TRUE) {
      // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
      // mutation-equivalent next-line StringLiteral `` `Π(Σ): internal error, a derivation of (${boundaryOf(s)}, ${inst.p}, ${itemKey(itemOf(s))}) disagrees with the well-founded model.` `` -> ``` `` ```: the witness search fires the program's own instances: a Live entry concludes a true live atom and every entry a true rec atom, so this internal check never fires.
      throw guardError("G54", `Π(Σ): internal error, a derivation of (${boundaryOf(s)}, ${inst.p}, ${itemKey(itemOf(s))}) disagrees with the well-founded model.`,
      );
    }
    if (entries.length >= MAX_PROVENANCE_ENTRIES) {
      throw guardError("G53", `Π(Σ): more than ${MAX_PROVENANCE_ENTRIES} witnessing entries; the kernel reports this instead of truncating them.`,
      );
    }
    dedup.add(dedupKey);
    const index = entries.length;
    const entryId = `e${index + 1}`;
    const item = itemOf(s);
    const provenance: Provenance =
      inst.origin === "base"
        // mutation-equivalent next-line StringLiteral `""` -> `"Stryker was here!"`: every base instance carries its observation's baseId, so the fallback is never used.
        ? { kind: "base", baseId: inst.baseId ?? "" }
        : inst.origin === "structural"
          // mutation-equivalent next-line StringLiteral `"bottom-excl"` -> `""`: every structural instance carries structural, so the fallback is never used.
          ? { kind: "structural", rule: inst.structural ?? "bottom-excl" }
          : inst.coverCells !== null
            ? {
                kind: "derived",
                rule: inst.rule,
                // mutation-equivalent next-line OptionalChaining `entries[d]?.entryId` -> `entries[d].entryId`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
                // mutation-equivalent next-line StringLiteral `""` -> `"Stryker was here!"`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
                depEntryIds: deps.map((d) => entries[d]?.entryId ?? ""),
                baseLeaves: leaves,
                coverCells: inst.coverCells,
              }
            : {
                kind: "derived",
                rule: inst.rule,
                // mutation-equivalent next-line OptionalChaining `entries[d]?.entryId` -> `entries[d].entryId`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
                // mutation-equivalent next-line StringLiteral `""` -> `"Stryker was here!"`: only indexes of entries already pushed reach this lookup, so the entry is always defined and the fallback is never used.
                depEntryIds: deps.map((d) => entries[d]?.entryId ?? ""),
                baseLeaves: leaves,
              };
    entries.push({
      entryId,
      boundary: boundaryOf(s),
      polarity: inst.p,
      item,
      key: itemKey(item),
      provenance,
    });
    entryLeaves.push(leaves);
    entryLive.push(live);
    const k = s * 2 + pi;
    (allByKey[k] ??= []).push(index);
    if (live) {
      (liveByKey[k] ??= []).push(index);
    }
    fresh.push(k);
  };

  /** Derive entries from one instance with the current entries (phase 1: Live only). */
  const tryInstance = (inst: Instance, phase: 1 | 2): void => {
    if (phase === 1 && obsCodes[inst.slot] !== FALSE) {
      return;
    }
    const lists: (readonly number[])[] = [];
    for (const pr of inst.prems) {
      const c = candidates(pr, phase);
      if (c.length === 0) {
        return;
      }
      lists.push(inst.firstOnly ? c.slice(0, 1) : c);
    }
    for (const alternatives of inst.choices) {
      let chosen: number[] | undefined;
      for (const alt of alternatives) {
        const picks: number[] = [];
        for (const pr of alt) {
          const first = candidates(pr, phase)[0];
          if (first === undefined) {
            break;
          }
          picks.push(first);
        }
        if (picks.length === alt.length) {
          chosen = picks;
          break;
        }
      }
      if (chosen === undefined) {
        return;
      }
      for (const e of chosen) {
        lists.push([e]);
      }
    }
    // Every combination of witnessing entries (one per premise).
    // mutation-equivalent next-line ArrayDeclaration `new Array<number>(lists.length)` -> `new Array()`: positions is read with ?? 0 and assigned before it is read again, so a preset length changes nothing.
    const positions = new Array<number>(lists.length).fill(0);
    for (;;) {
      addEntry(
        inst,
        lists.map((l, j) => l[positions[j] ?? 0] ?? 0),
        phase,
      );
      // mutation-equivalent next-line ArithmeticOperator `lists.length - 1` -> `lists.length + 1`: the two extra positions past the last list hold no list, so the odometer resets them to 0 and steps down to the last real position, where it starts otherwise.
      let j = lists.length - 1;
      while (j >= 0) {
        const next = (positions[j] ?? 0) + 1;
        // mutation-equivalent next-line OptionalChaining `lists[j]?.length` -> `lists[j].length`: j stays within the indexes of lists, so lists[j] is always defined.
        if (next < (lists[j]?.length ?? 0)) {
          positions[j] = next;
          break;
        }
        positions[j] = 0;
        j -= 1;
      }
      if (j < 0) {
        break;
      }
    }
  };

  const runPhase = (phase: 1 | 2): void => {
    let dirty: number[] = instances.map((_, i) => i);
    const mark = new Uint8Array(instances.length);
    while (dirty.length > 0) {
      fresh.length = 0;
      for (const i of dirty) {
        const inst = instances[i];
        // mutation-equivalent next-line ConditionalExpression `inst !== undefined` -> `true`: dirty holds only indexes of instances, so instances[i] is always defined.
        if (inst !== undefined) {
          tryInstance(inst, phase);
        }
      }
      mark.fill(0);
      const next: number[] = [];
      for (const k of fresh) {
        // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: the seeded string is no instance index: mark has no element under it, so runPhase never queues it.
        for (const i of instancesByPrem[k] ?? []) {
          // mutation-equivalent next-line ConditionalExpression `mark[i] === 0` -> `true`: an instance queued twice in one round is tried twice with the same entries, and the dedup key cuts the repeat.
          if (mark[i] === 0) {
            mark[i] = 1;
            next.push(i);
          }
        }
      }
      dirty = next;
    }
  };
  runPhase(1);
  runPhase(2);

  // Every true rec atom has a witnessing entry and every true live atom a Live one.
  // mutation-equivalent next-line EqualityOperator `s < nS` -> `s <= nS`: the extra pass reads past the end of the codes and of allByKey and liveByKey, where both sides of each check are false, and below it the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
  // mutation-equivalent next-line EqualityOperator `s < nS` -> `s >= nS`: 𝔅(Σ) always holds ⊤_B and U(Σ, Q) always holds ⊥, which the engine tracks from its start, so nS is above 0 and the loop never runs, while the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and the check never fires either.
  // mutation-equivalent next-line ConditionalExpression `s < nS` -> `false`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
  // mutation-equivalent next-line BlockStatement `{ for (const pi of [0, 1] as const) { const k = s * 2 + pi; if ((recCodes[pi][s] === TRUE) !== ((allByKey[k]?.length ?? 0) > 0)) {…} if ((liveCodes[pi][s] === TRUE) !== ((liveByKey[k]?.length ?? 0) > 0)) {…} } }` -> `{}`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
  for (let s = 0; s < nS; s++) {
    // mutation-equivalent next-line BlockStatement `{ const k = s * 2 + pi; if ((recCodes[pi][s] === TRUE) !== ((allByKey[k]?.length ?? 0) > 0)) {…} if ((liveCodes[pi][s] === TRUE) !== ((liveByKey[k]?.length ?? 0) > 0)) {…} }` -> `{}`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
    for (const pi of [0, 1] as const) {
      const k = s * 2 + pi;
      // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
      // mutation-equivalent next-line ConditionalExpression `(recCodes[pi][s] === TRUE) !== ((allByKey[k]?.length ?? 0) > 0)` -> `false`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
      if ((recCodes[pi][s] === TRUE) !== ((allByKey[k]?.length ?? 0) > 0)) {
        // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `` `Π(Σ): internal error, the records of (${boundaryOf(s)}, ${pi === 0 ? "+" : "-"}, ${itemKey(itemOf(s))}) lack witnesses.` `` -> ``` `` ```: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line ConditionalExpression `pi === 0` -> `true`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line ConditionalExpression `pi === 0` -> `false`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line EqualityOperator `pi === 0` -> `pi !== 0`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `"+"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `"-"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        throw guardError("G54", `Π(Σ): internal error, the records of (${boundaryOf(s)}, ${pi === 0 ? "+" : "-"}, ${itemKey(itemOf(s))}) lack witnesses.`,
        );
      }
      // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
      // mutation-equivalent next-line ConditionalExpression `(liveCodes[pi][s] === TRUE) !== ((liveByKey[k]?.length ?? 0) > 0)` -> `false`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
      if ((liveCodes[pi][s] === TRUE) !== ((liveByKey[k]?.length ?? 0) > 0)) {
        // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `` `Π(Σ): internal error, the authority of (${boundaryOf(s)}, ${pi === 0 ? "+" : "-"}, ${itemKey(itemOf(s))}) lacks a Live witness.` `` -> ``` `` ```: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line ConditionalExpression `pi === 0` -> `true`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line ConditionalExpression `pi === 0` -> `false`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line EqualityOperator `pi === 0` -> `pi !== 0`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `"+"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        // mutation-equivalent next-line StringLiteral `"-"` -> `""`: the witness search fires every instance of the program until no premise gains an entry, so every true atom has a witnessing entry and this internal check never fires.
        throw guardError("G54", `Π(Σ): internal error, the authority of (${boundaryOf(s)}, ${pi === 0 ? "+" : "-"}, ${itemKey(itemOf(s))}) lacks a Live witness.`,
        );
      }
    }
  }

  const liveEntryIds = new Set<string>();
  entries.forEach((e, i) => {
    if (entryLive[i] === true) {
      liveEntryIds.add(e.entryId);
    }
  });

  return { entries, liveEntryIds };
}

/** The judgment of a conclusion or a premise, by its slot and its polarity. */
function judgmentAt(
  { boundaries, universe }: Pick<PiReport, "boundaries" | "universe">,
  { slot, p }: Pick<Prem, "slot" | "p">,
): GroundDependency {
  return {
    boundary: boundaries[Math.floor(slot / universe.length)]!,
    polarity: polIndex(p) === 0 ? "+" : "-",
    item: universe[slot % universe.length]!,
  };
}

/** A rule instance of the gate's program as its reader sees it. */
function gradedRule(input: PiInput, { rule, programs, slot, p, prems, choices }: Instance): GradedRule {
  const judgments = (premises: readonly Prem[]): readonly GroundDependency[] => premises.map((pr) => judgmentAt(input, pr));
  return {
    rule,
    programs,
    conclusion: judgmentAt(input, { slot, p }),
    premises: judgments(prems),
    choices: choices.map((alternatives) => alternatives.map(judgments)),
  };
}

/**
 * The premises by which an instance fires in `snap`: those it must have, and every alternative of its
 * choices that holds. Undefined when it does not fire.
 */
function firingPremises({ boundaryOf, itemOf }: GroundProgram, snap: EvaluationSnapshot, inst: Instance): readonly Prem[] | undefined {
  const holds = ({ slot, p, live }: Prem): boolean =>
    live ? snap.isLive(boundaryOf(slot), p, itemOf(slot)) : snap.hasRecord(boundaryOf(slot), p, itemOf(slot));
  const met = inst.choices.map((alternatives) => alternatives.filter((alt) => alt.every(holds)));
  return inst.prems.every(holds) && met.every((alternatives) => alternatives.length > 0) ? [...inst.prems, ...met.flat(2)] : undefined;
}

/** The rule instances of a program that fire in `snap`. */
function firedInstances({ input, program }: GateRead, snap: EvaluationSnapshot): readonly RuleInstance[] {
  return program.instances.flatMap((inst) => {
    const premises = firingPremises(program, snap, inst);
    return premises === undefined
      ? []
      : [{ rule: inst.rule, conclusion: judgmentAt(input, inst), premises: premises.map((pr) => judgmentAt(input, pr)) }];
  });
}

/**
 * For the message of a refusal: what the sets given hold of `record`, certain or possible (CORE-23), and a
 * hint at what keeps it from being certain and `Live`. The search starts at the record and goes, nearest
 * first, through every instance that fires in what is possible and over all its premises, those that are
 * certain included. For a record that is not certain the hint is the first contested premise it meets that an
 * instance reads `Live`, or else the first cover it meets that only stands; a conflict over any other premise
 * is passed over. For a certain record it is the first conflict it meets, over the record or over a premise,
 * settled or not. So the hint can be missing, what it names can be no part of what the record lacks, and
 * another conflict can obstruct the record too. Empty when the record is certain and `Live`, or not possible.
 * No verdict reads it.
 */
function doubtOf({ input, program }: GateRead, { settled, certain, possible }: EvidenceSets, record: GroundDependency): string {
  const { boundary, polarity, item } = record;
  if (certain.isLive(boundary, polarity, item) || !possible.hasRecord(boundary, polarity, item)) {
    return "";
  }
  const written = (r: GroundDependency): string => `${r.polarity}${itemKey(r.item)} on "${r.boundary}"`;
  const isCertain = certain.hasRecord(boundary, polarity, item);
  // mutation-equivalent next-line ArithmeticOperator `slot * 2 + polIndex(p)` -> `slot * 2 - polIndex(p)`: polIndex is 0 or 1, so either form gives each slot and polarity a number of its own, and the number is only a key of concluding and a part of the keys of seen.
  const keyOf = ({ slot, p }: Pick<Prem, "slot" | "p">): number => slot * 2 + polIndex(p);
  const concluding = new Map<number, Instance[]>();
  for (const inst of program.instances) {
    const same = concluding.get(keyOf(inst));
    if (same === undefined) {
      concluding.set(keyOf(inst), [inst]);
    } else {
      same.push(inst);
    }
  }
  const root: Prem = { slot: input.boundaries.indexOf(boundary) * input.universe.length + program.idx(item)!, p: polarity, live: true, baseId: null };
  const reached = [root];
  // mutation-equivalent next-line ArithmeticOperator `keyOf(pr) * 2 + Number(pr.live)` -> `keyOf(pr) * 2 - Number(pr.live)`: Number(pr.live) is 0 or 1, so either form gives each key and kind of premise a number of its own, and seen is only asked whether it holds the number.
  const premiseKey = (pr: Prem): number => keyOf(pr) * 2 + Number(pr.live);
  const seen = new Set([premiseKey(root)]);
  let reason = "";
  // The iteration of an array also visits the members that are added while it runs.
  for (const node of reached) {
    const at = judgmentAt(input, node);
    // For a certain record every conflict met counts. A conflict over a record that is not certain only keeps
    // it from being `Live`, so it is no reason why the record is not certain.
    if (isCertain || (node.live && node !== root)) {
      const below = input.boundaries.filter((b) => input.bounds.refines(b, at.boundary) && possible.isCollided(b, at.item));
      const inSettled = below.find((b) => settled.isCollided(b, at.item));
      const on = inSettled ?? below[0];
      if (on !== undefined) {
        const against: GroundDependency = { ...at, boundary: on, polarity: at.polarity === "+" ? "-" : "+" };
        const object = node === root ? "it" : "what it rests on";
        reason =
          inSettled !== undefined
            ? `: a settled conflict with ${written(against)} obstructs ${object}`
            : isCertain
              ? `: the ${gradeOf(certain, against)} record ${written(against)} contests ${object}`
              : `: ${written(against)} contests ${object}`;
        break;
      }
    }
    // mutation-equivalent next-line ArrayDeclaration `[]` -> `["Stryker was here"]`: each node holds in possible, the root by the check at the start and a premise by firingPremises, and possible is a least model of these instances, so some instance concludes the node and the fallback is never used.
    for (const inst of concluding.get(keyOf(node)) ?? []) {
      const premises = firingPremises(program, possible, inst) ?? [];
      if (!isCertain && reason === "" && inst.programs === CONTESTS && inst.coverCells !== null && premises.length > 0) {
        reason = `: it rests on the cover ${JSON.stringify(inst.coverCells)} of "${at.boundary}", which is not witnessed`;
      }
      for (const pr of premises.filter((x) => !seen.has(premiseKey(x)))) {
        seen.add(premiseKey(pr));
        reached.push(pr);
      }
    }
  }
  const grade = !isCertain ? "possible and not certain" : possible.isLive(boundary, polarity, item) ? "certain, but not certain to be Live" : "certain, but not Live";
  return ` The record ${written(record)} is ${grade}${reason}.`;
}

/**
 * For the message of a refusal: why no surviving handle is the witness of M1(iii). A handle on which the
 * criterion is certain and `Live` lacks only a claim that nothing refutes, so the record against its claim is
 * named, on `on` or, where only a conflict from below refutes it, on the boundary of that conflict. Else the
 * first possible record of the criterion is named with what `doubtOf` says of it. No verdict reads it.
 */
function whyNoWitness(
  read: GateRead,
  on: string,
  surviving: readonly { readonly handle: string; readonly criterion: Item; readonly claim: Item }[],
): string {
  const { input, sets } = read;
  const { certain, possible } = sets;
  const refuted = surviving.find(({ criterion }) => certain.isLive(on, "+", criterion));
  if (refuted !== undefined) {
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: hasRecord reads every polarity other than "+" as "-", so "" asks the same question.
    const boundary = possible.hasRecord(on, "-", refuted.claim)
      ? on
      : input.boundaries.find((b) => input.bounds.refines(b, on) && possible.isCollided(b, refuted.claim))!;
    // mutation-equivalent next-line StringLiteral `"-"` -> `""`: only gradeOf reads against, through hasRecord, which reads every polarity other than "+" as "-", and the sentence writes its own "-".
    const against: GroundDependency = { boundary, polarity: "-", item: refuted.claim };
    return ` The surviving handle "${refuted.handle}" has such a witness, and the ${gradeOf(certain, against)} record -${itemKey(refuted.claim)} on "${boundary}" speaks against the claim on it.`;
  }
  const doubted = surviving.find(({ criterion }) => possible.hasRecord(on, "+", criterion));
  return doubted === undefined ? "" : doubtOf(read, sets, { boundary: on, polarity: "+", item: doubted.criterion });
}

/** For the message of a refusal: how a possible record is graded (CORE-23). */
function gradeOf(certain: EvaluationSnapshot, { boundary, polarity, item }: GroundDependency): "certain" | "possible" {
  return certain.hasRecord(boundary, polarity, item) ? "certain" : "possible";
}

export function andAll(items: readonly Item[]): Item {
  const [first, ...rest] = items;
  if (first === undefined) {
    throw guardError("G62", "andAll requires at least one item.");
  }
  return rest.reduce((acc, cur) => and(acc, cur), first);
}

export function orAll(items: readonly Item[]): Item {
  const [first, ...rest] = items;
  if (first === undefined) {
    throw guardError("G62", "orAll requires at least one item.");
  }
  return rest.reduce((acc, cur) => or(acc, cur), first);
}
