/**
 * Boundary meet-semilattice (B, ⊑, ⊓, ⊤_B, ⊥_B), finitary Grothendieck covers,
 * native relation scoping, and handle individuation (I_B) for UL-Core.
 *
 * Implements spec/core.md §2 items 4-6.
 */

import type { TransitionKind } from "./transitions.ts";
import { guardError } from "./guards.ts";

export const TOP_BOUNDARY = "⊤_B";
export const BOT_BOUNDARY = "⊥_B";

/**
 * The meet of two boundaries in the open-world reading of the registry (core.md §2 item 4): known
 * to be a non-empty boundary, known to be ⊥_B, or unknown because nothing registered settles it.
 */
export type MeetStatus =
  | { readonly kind: "overlap"; readonly meet: string }
  | { readonly kind: "disjoint" }
  | { readonly kind: "unknown" };

/** A cover registered by WitnessCover, with the identifier Withdraw names it by (core.md §2 item 7). */
export type RegisteredCover = {
  readonly id: string;
  readonly target: string;
  readonly cells: readonly string[];
};

/**
 * Validity of a registered cover {B_i} ▷ B against the current boundary system (core.md §2 item 5):
 * invalid when some non-empty B' ⊑ B is disjoint from every cell; unverified when no such B' exists
 * but some non-empty B' ⊑ B is known to overlap no cell and has an unknown overlap with one. The
 * witnesses are those sub-boundaries B'.
 */
export type CoverValidity =
  | { readonly kind: "valid" }
  | { readonly kind: "invalid"; readonly witnesses: readonly string[] }
  | { readonly kind: "unverified"; readonly witnesses: readonly string[] };

export type HandleSpec = {
  readonly id: string;
  readonly criterion: string;
  readonly kind: "structural" | "contingent";
};

/** The registry's own frozen copy of a handle specification, each field read once. */
export function snapshotHandleSpec(spec: HandleSpec): HandleSpec {
  const { id, criterion, kind } = spec;
  return Object.freeze({ id, criterion, kind });
}

export type BoundaryConfig = {
  readonly parents?: readonly string[];
  readonly nativeRelations?: readonly string[];
  readonly handles?: readonly HandleSpec[];
  readonly handleFilter?: (handle: HandleSpec) => boolean;
  /** Marks the boundary as a refinement target, for good: what a claimant declares to narrow a claim to (CORE-23). */
  readonly refinementTarget?: boolean;
};

/**
 * The registry's own frozen copy of a boundary declaration's data: each list read once and copied,
 * its handle specifications copied, and a list left out when it reads as undefined. defineBoundary
 * reads the parents, the native relations and the handles only from this copy, so those it checks
 * are those it stores, however the caller's config answers a second read, and no caller keeps a
 * reference into the registry. The handle filter is left out: it is the caller's own function,
 * which defineBoundary calls once for each inherited handle and never stores, so its answers are
 * the caller's at every call, whichever function a read of the field returns.
 */
export function snapshotBoundaryConfig(config: BoundaryConfig): Omit<BoundaryConfig, "handleFilter"> {
  const { parents, nativeRelations, handles, refinementTarget } = config;
  return Object.freeze({
    ...(parents === undefined ? {} : { parents: Object.freeze([...parents]) }),
    ...(nativeRelations === undefined ? {} : { nativeRelations: Object.freeze([...nativeRelations]) }),
    ...(handles === undefined ? {} : { handles: Object.freeze(Array.from(handles, snapshotHandleSpec)) }),
    ...(refinementTarget === undefined ? {} : { refinementTarget }),
  });
}

/**
 * The key of the unordered pair {a, b}. Identifiers are arbitrary strings, so the key is the
 * pair's JSON, which keeps any two pairs apart, not a join with a separator an identifier may hold
 * (audit-composite-key-collision).
 */
function pairKey(a: string, b: string): string {
  // mutation-equivalent next-line EqualityOperator `a < b` -> `a <= b`: the branches differ only for a === b, where both build the same key.
  return JSON.stringify(a < b ? [a, b] : [b, a]);
}

/** A declared disjoint pair. It names neither member first: its only use is to be rendered. */
class UnorderedPair {
  readonly #key: string;

  constructor(key: string) {
    this.#key = key;
  }

  /** The two members, quoted, in key order. */
  toString(): string {
    const [p, q] = JSON.parse(this.#key) as [string, string];
    return `"${p}" and "${q}"`;
  }
}

/**
 * The declared disjoint pairs, each held once as an unordered pair. A reader can only ask whether
 * some pair lies within one set of boundaries or across two, so no reader enumerates the pairs, and
 * none reads a pair in an order of names.
 */
class DisjointPairs {
  readonly #pairs = new Map<string, readonly [string, string]>();

  add(a: string, b: string): void {
    const key = pairKey(a, b);
    this.#pairs.set(key, JSON.parse(key) as [string, string]);
  }

  /** A declared pair both of whose members lie in `members`, named in its key's order. */
  within(members: ReadonlySet<string>): UnorderedPair | undefined {
    for (const [key, [p, q]] of this.#pairs) {
      if (members.has(p) && members.has(q)) {
        return new UnorderedPair(key);
      }
    }
    return undefined;
  }

  /** Whether a declared pair has one member in `left` and the other in `right`. */
  across(left: ReadonlySet<string>, right: ReadonlySet<string>): boolean {
    for (const [p, q] of this.#pairs.values()) {
      if ((left.has(p) && right.has(q)) || (left.has(q) && right.has(p))) {
        return true;
      }
    }
    return false;
  }

  /** A set of its own with the same pairs. */
  copy(): DisjointPairs {
    return this.without(new Set());
  }

  /** A set of its own with the pairs that name no member of `gone`. */
  without(gone: ReadonlySet<string>): DisjointPairs {
    const copy = new DisjointPairs();
    for (const [key, pair] of this.#pairs) {
      if (!pair.some((b) => gone.has(b))) {
        copy.#pairs.set(key, pair);
      }
    }
    return copy;
  }
}

/** Largest cover the transitivity closure of witnessedCoversOf enumerates. */
const MAX_COVER_CELLS = 16;

/** The key of a cell set: its sorted cells' JSON, which keeps any two cell sets apart. */
function coverSignature(cells: readonly string[]): string {
  return JSON.stringify([...cells].sort());
}

/**
 * One state of a registry: the edit that made it and the state that edit was made on. A new registry
 * starts in a state of its own, and every edit makes a new one. A state is known by its identity and
 * never by its version, which only counts the edits behind it: two histories can have the same length.
 * Compare it with `===` only: it is a chain as long as the registry's history.
 */
export type RegistryState = {
  readonly version: number;
  readonly made: (RegistryEdit & { readonly from: RegistryState }) | undefined;
};

/** One edit of a registry: its kind, and the boundaries it names, the one it declares among them. */
export type RegistryEdit = { readonly kind: TransitionKind; readonly names: readonly string[] };

/** How a registry judges the covers it holds (core.md §2 item 5). */
type CoverReading = {
  /** Whether a registered cover witnesses while no sub-boundary refutes it, so an unverified one too. */
  readonly standing: boolean;
  /** The sub-boundaries that no cover is asked about. */
  readonly unasked: ReadonlySet<string>;
};

/**
 * What a registry holds, as far as a registry made from it can differ. What it works out from that, the
 * closure of its covers above all, is no part of it, so no registry can be given another's.
 */
type Contents = {
  readonly defined: Set<string>;
  readonly parents: Map<string, Set<string>>;
  readonly disjointPairs: DisjointPairs;
  readonly explicitMeets: Map<string, string>;
  readonly registeredCovers: Map<string, RegisteredCover>;
  readonly coverReading: CoverReading;
};

/** A state no edit made: every new registry starts in one of its own. */
function unmadeState(): RegistryState {
  return Object.freeze({ version: 0, made: undefined });
}

/**
 * Manages the bounded meet-semilattice of Domain Boundaries, finitary
 * exhaustive covers, and boundary-scoped handle admissibility.
 */
export class BoundarySystem {
  // An edit writes these in place, only in #edit. restore replaces them, and #copy fills those of a new registry.
  #defined = new Set<string>([TOP_BOUNDARY, BOT_BOUNDARY]);
  #parents = new Map<string, Set<string>>();
  #disjointPairs = new DisjointPairs();
  #explicitMeets = new Map<string, string>();
  #nativeRelations = new Map<string, Set<string>>();
  #handles = new Map<string, Map<string, HandleSpec>>();
  #registeredCovers = new Map<string, RegisteredCover>();
  #coverCounter = 0;
  /** The boundaries declared as refinement targets. A mark is never taken away. */
  #refinementTargets = new Set<string>();
  /** Every registry but one that withCoversStanding made judges its covers as item 5 says. */
  #coverReading: CoverReading = { standing: false, unasked: new Set() };
  /**
   * The state this registry is in, with the edits that led to it, so an inquiry can stage them and tag
   * the Declare stage it records (core.md §2 item 7). A clone and a restored registry are in the same
   * state as the registry they copy.
   */
  #state: RegistryState = unmadeState();
  /** Up-sets under ⊑, declared and inferred (core.md §2 item 4); cleared when ⊑ can change. */
  #upCache = new Map<string, ReadonlySet<string>>();
  /**
   * The holder of the closure of the covers, by boundary, which is kept once it is built until the
   * registry changes. #edit and restore put a new holder in its place, #edit before it writes, so a
   * build that an edit interrupts is not kept. A build that throws keeps nothing. An override whose
   * answers change without an edit is not seen. Only witnessedCoversOf reads the closure, and it answers
   * copies, so no caller holds an array of it.
   *
   * #copy hands none on: #derive puts other contents into the copy it takes, and a closure handed on would
   * not be the closure of what that copy then holds. A copy builds its own when it is first asked.
   */
  #coverClosure: { built?: ReadonlyMap<string, readonly (readonly string[])[]> } = {};

  constructor() {
    // mutation-equivalent next-line CallExpression `this.#parents.set(TOP_BOUNDARY, new Set());` -> `;`: the parent set of ⊤_B is never read: every up-set holds ⊤_B from the start (#computeUp), so the climb never reaches its parents, and clone copies only the entries there are.
    this.#parents.set(TOP_BOUNDARY, new Set());
    this.#parents.set(BOT_BOUNDARY, new Set());
    this.#nativeRelations.set(TOP_BOUNDARY, new Set());
    this.#nativeRelations.set(BOT_BOUNDARY, new Set());
    this.#handles.set(TOP_BOUNDARY, new Map());
    this.#handles.set(BOT_BOUNDARY, new Map());
  }

  /** Create a deep independent snapshot copy of the current BoundarySystem. */
  clone(): BoundarySystem {
    return this.#copy();
  }

  /** The copy itself. This class copies a registry only with it: a subclass can answer another registry from clone(). */
  #copy(): BoundarySystem {
    const copy = new BoundarySystem();
    for (const id of this.#defined) {
      copy.#defined.add(id);
    }
    for (const [id, ps] of this.#parents) {
      copy.#parents.set(id, new Set(ps));
    }
    copy.#disjointPairs = this.#disjointPairs.copy();
    for (const [k, m] of this.#explicitMeets) {
      copy.#explicitMeets.set(k, m);
    }
    for (const [id, rels] of this.#nativeRelations) {
      copy.#nativeRelations.set(id, new Set(rels));
    }
    for (const [id, hm] of this.#handles) {
      copy.#handles.set(id, new Map(hm));
    }
    for (const [id, cover] of this.#registeredCovers) {
      copy.#registeredCovers.set(id, { id, target: cover.target, cells: [...cover.cells] });
    }
    copy.#coverCounter = this.#coverCounter;
    copy.#refinementTargets = new Set(this.#refinementTargets);
    copy.#coverReading = this.#coverReading;
    copy.#state = this.#state;
    return copy;
  }

  /**
   * Another registry, which holds `changed` in place of what this one holds. It is changed before any
   * other code has it and is in a state of its own, so nothing worked out for this registry, by its
   * object or by its state, is read as if it were the other's.
   */
  #derive(changed: Partial<Contents>): BoundarySystem {
    const made = this.#copy();
    made.#defined = changed.defined ?? made.#defined;
    made.#parents = changed.parents ?? made.#parents;
    made.#disjointPairs = changed.disjointPairs ?? made.#disjointPairs;
    made.#explicitMeets = changed.explicitMeets ?? made.#explicitMeets;
    made.#registeredCovers = changed.registeredCovers ?? made.#registeredCovers;
    made.#coverReading = changed.coverReading ?? made.#coverReading;
    made.#state = unmadeState();
    return made;
  }

  /**
   * This registry without the boundaries `gone` (CORE-23). A boundary below one of them stays below what
   * that one was declared below. A cover, a disjoint pair and a registered meet that name one go with it,
   * and an order that only the meets that go give goes with them. What was registered on the strength of
   * such an order goes too: a cover with a cell that no longer refines what it covers, and a meet that no
   * longer refines both boundaries of its pair, until nothing more goes. So what is left could be registered
   * as it stands: no meets give one another's orders in a ring, however long, since no two boundaries refine
   * each other.
   */
  withoutBoundaries(gone: ReadonlySet<string>): BoundarySystem {
    const above = (parents: Iterable<string>): string[] =>
      [...parents].flatMap((p) => (gone.has(p) ? above(this.#parents.get(p)!) : [p]));
    let made = this.#derive({
      defined: new Set([...this.#defined].filter((b) => !gone.has(b))),
      parents: new Map([...this.#parents].filter(([b]) => !gone.has(b)).map(([b, parents]) => [b, new Set(above(parents))])),
      disjointPairs: this.#disjointPairs.without(gone),
      explicitMeets: new Map(
        [...this.#explicitMeets].filter(([pair, meet]) => ![...(JSON.parse(pair) as [string, string]), meet].some((b) => gone.has(b))),
      ),
      registeredCovers: new Map([...this.#registeredCovers].filter(([, { target, cells }]) => ![target, ...cells].some((b) => gone.has(b)))),
    });
    // A meet that goes can take the order of another one with it. A cover gives no order, so the covers come last.
    for (let kept = made.#meetsBelowTheirPairs(); kept.size < made.#explicitMeets.size; kept = made.#meetsBelowTheirPairs()) {
      made = made.#derive({ explicitMeets: kept });
    }
    return made.#derive({
      registeredCovers: new Map([...made.#registeredCovers].filter(([, { target, cells }]) => cells.every((c) => made.refines(c, target)))),
    });
  }

  /** The registered meets that refine both boundaries of their pair, as registration asks (core.md §2 item 4). */
  #meetsBelowTheirPairs(): Map<string, string> {
    return new Map(
      [...this.#explicitMeets].filter(([pair, meet]) => (JSON.parse(pair) as [string, string]).every((b) => this.refines(meet, b))),
    );
  }

  /**
   * This registry, in which every registered cover witnesses that no sub-boundary outside `unasked`
   * refutes, an unverified one too (CORE-23): the covers that still stand.
   */
  withCoversStanding(unasked: ReadonlySet<string>): BoundarySystem {
    return this.#derive({ coverReading: { standing: true, unasked } });
  }

  /**
   * Put this registry back to a snapshot that clone() took of it, in place, so that an inquiry that
   * holds this registry reads the snapshot's state: every field is replaced, the state included, and
   * the up-set cache and the kept closure of the covers are dropped. The governed facade undoes a
   * refused Declare with it (transition rights, docs/records/2026-12-19-transition-rights.md). An
   * inquiry that has read a state the snapshot does not hold refuses the registry, whatever edits
   * follow, until it is put back to a snapshot that does (editsSince). The snapshot keeps its own state.
   *
   * The sets are copied first and put in place together with the state, so a restore either ends or
   * changes nothing.
   */
  restore(snapshot: BoundarySystem): void {
    // An object that is no BoundarySystem ends the call here. What follows only assigns.
    const copy = snapshot.#copy();
    this.#defined = copy.#defined;
    this.#parents = copy.#parents;
    this.#disjointPairs = copy.#disjointPairs;
    this.#explicitMeets = copy.#explicitMeets;
    this.#nativeRelations = copy.#nativeRelations;
    this.#handles = copy.#handles;
    this.#registeredCovers = copy.#registeredCovers;
    this.#coverCounter = copy.#coverCounter;
    this.#refinementTargets = copy.#refinementTargets;
    this.#coverReading = copy.#coverReading;
    this.#upCache = copy.#upCache;
    this.#coverClosure = copy.#coverClosure;
    this.#state = copy.#state;
  }

  /** Register a new Domain Boundary into the semilattice. */
  defineBoundary(id: string, config: BoundaryConfig = {}): void {
    const declared = snapshotBoundaryConfig(config);
    const checked = this.#state;
    if (id === TOP_BOUNDARY || id === BOT_BOUNDARY) {
      throw guardError("G03", `Cannot redefine reserved boundary "${id}".`);
    }
    if (this.#defined.has(id)) {
      throw guardError("G03", `Boundary "${id}" is already defined.`);
    }
    // mutation-equivalent next-line ArrayDeclaration `[TOP_BOUNDARY]` -> `[]`: no parents and the one parent ⊤_B define the same boundary: no pair of parents to check, #computeUp holds ⊤_B in every up-set either way, ⊤_B declares no native relation, and the stored parent set is read only by #computeUp's climb, where ⊤_B adds nothing.
    const parentList = declared.parents ?? [TOP_BOUNDARY];
    for (const p of parentList) {
      this.#assertDefined(p);
    }
    // mutation-equivalent next-line EqualityOperator `i < parentList.length` -> `i <= parentList.length`: the extra pass reads parentList[parentList.length], undefined, which the guard below skips.
    for (let i = 0; i < parentList.length; i++) {
      const pi = parentList[i];
      // mutation-equivalent next-line ConditionalExpression `pi === undefined` -> `false`: i stays below parentList.length, so pi is one of the declared strings; the guard only narrows its type.
      // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: i stays below parentList.length, so pi is one of the declared strings and the guard never skips.
      if (pi === undefined) {
        continue;
      }
      if (pi === BOT_BOUNDARY) {
        throw guardError("G50", `Non-empty boundary "${id}" cannot have "${BOT_BOUNDARY}" as a parent.`);
      }
      // mutation-equivalent next-line ArithmeticOperator `i + 1` -> `i - 1`: starting at i - 1 only adds parentList[-1] (undefined, skipped below), the pair (pi, pi), which a defined boundary never refuses, and the pair with the parent before, already checked from that side; the first refused pair stays the same.
      // mutation-equivalent next-line EqualityOperator `j < parentList.length` -> `j <= parentList.length`: the extra pass reads parentList[parentList.length], undefined, which the check below skips.
      for (let j = i + 1; j < parentList.length; j++) {
        const pj = parentList[j];
        // mutation-equivalent next-line ConditionalExpression `pj !== undefined` -> `true`: j stays below parentList.length, so pj is one of the declared strings; the conjunct only narrows its type.
        if (pj !== undefined && this.#hasDisjointAncestors(pi, pj)) {
          throw guardError("G27", `Cannot define non-empty boundary "${id}" under disjoint parents "${pi}" and "${pj}".`,
          );
        }
      }
    }

    // The boundaries the new one will refine: its parents' up-sets, closed under the refinement a
    // registered meet infers (core.md §2 item 4). A non-empty boundary below two disjoint ones is
    // refused, as above for its declared parents.
    const up = this.#computeUp(parentList);
    const below = this.#disjointPairs.within(up);
    if (below !== undefined) {
      throw guardError("G27", `Cannot define non-empty boundary "${id}" below disjoint boundaries ${below} (one of them through a registered meet).`,
      );
    }
    const constraining = [...up].filter((x) => x !== TOP_BOUNDARY);

    // Only the relations this boundary declares: hasNativeRelation reads the inherited ones over
    // the up-set, so they follow ⊑ however it is established (audit-native-relation-inheritance).
    const rels = new Set<string>(declared.nativeRelations ?? []);

    const handleMap = new Map<string, HandleSpec>();
    if (declared.handles !== undefined) {
      for (const h of declared.handles) {
        handleMap.set(h.id, h);
      }
    } else {
      // Default: the handles common to every boundary it refines (core.md §2 item 6), its declared
      // parents and the registered meets inferred above it, so a boundary with several parents
      // admits only individuals all of them admit. Contingent status is inherited: a handle that
      // one of them declares contingent is contingent here.
      const [first, ...rest] = constraining.map((p) => this.#handles.get(p) ?? new Map<string, HandleSpec>());
      for (const [hid, spec] of first ?? new Map<string, HandleSpec>()) {
        const inherited = rest.some((other) => other.get(hid)?.kind === "contingent")
          ? Object.freeze({ ...spec, kind: "contingent" as const })
          : spec;
        if (
          rest.every((other) => other.has(hid)) &&
          (config.handleFilter === undefined || config.handleFilter(inherited))
        ) {
          handleMap.set(hid, inherited);
        }
      }
    }

    // The handle filter is the caller's own function. If it changed the registry, the checks above no
    // longer hold of it, and this declaration could overwrite a boundary the filter declared.
    if (this.#state !== checked) {
      throw guardError("G73", `The handle filter of "${id}" changed the boundary system while the boundary was being declared.`);
    }

    // Domain monotonicity (core.md §2 item 6): Dom(D') ⊆ Dom(D) whenever D' ⊑ D, the inferred
    // refinements included, and a handle contingent in D stays contingent in D'. ⊤_B carries no
    // handle registry, so it constrains nothing.
    for (const p of constraining) {
      const parentHandles = this.#handles.get(p)!;
      for (const hid of handleMap.keys()) {
        if (!parentHandles.has(hid)) {
          throw guardError("G25", `Domain monotonicity violation: handle "${hid}" of "${id}" is not in Dom("${p}"); a sub-boundary's handles must be a subset of every parent's handles.`,
          );
        }
        if (parentHandles.get(hid)!.kind === "contingent" && handleMap.get(hid)!.kind === "structural") {
          throw guardError("G26", `Kind monotonicity violation: handle "${hid}" is contingent in "${p}", so it cannot be structural in "${id}"; a sub-boundary inherits contingent status.`,
          );
        }
      }
    }

    this.#edit("declare-boundary", [id, ...parentList], () => {
      this.#parents.set(id, new Set(parentList));
      this.#nativeRelations.set(id, rels);
      this.#handles.set(id, handleMap);
      if (declared.refinementTarget) {
        this.#refinementTargets.add(id);
      }
      // Last: no reader looks up an entry of a boundary, ⊤_B and ⊥_B aside, that is not in #defined.
      this.#defined.add(id);
    });
  }

  /**
   * Make one edit of the registry. Every edit writes here and nowhere else, after its checks, which
   * write nothing. The up-set cache and the kept closure of the covers go first; then the state the
   * edit makes, frozen, on the state it was made on; then the sets. So however far a call gets, no
   * state it began in has other contents.
   */
  #edit(kind: TransitionKind, names: readonly string[], write: () => void): void {
    this.#upCache.clear();
    this.#coverClosure = {};
    this.#state = Object.freeze({
      version: this.#state.version + 1,
      made: Object.freeze({ kind, names: Object.freeze([...names]), from: this.#state }),
    });
    write();
  }

  /** The kinds of the edits that namedEditsSince tells. */
  editsSince(state: RegistryState): readonly TransitionKind[] {
    return this.namedEditsSince(state).map(({ kind }) => kind);
  }

  /**
   * The edits that lead from `state` to the state this registry is in, in order; none when it is in
   * `state` itself. When `state` is neither that state nor among those that led to it,
   * restore put this registry behind `state` or on another history, so what `state` held may be
   * gone, and the question is refused whatever edits followed (core.md §2 item 7).
   */
  namedEditsSince(state: RegistryState): readonly RegistryEdit[] {
    const edits: RegistryEdit[] = [];
    for (let at = this.#state; at !== state; at = at.made.from) {
      if (at.made === undefined) {
        throw guardError("G72", "The boundary system was put back behind a state already read; restore it to that state, or to one made from it, before the next transition or evaluation (core.md §2 item 7).");
      }
      edits.push({ kind: at.made.kind, names: at.made.names });
    }
    return edits.reverse();
  }

  /** The state this registry is in, for editsSince. */
  get state(): RegistryState {
    return this.#state;
  }

  /** The number of edits behind the registry's state: every change of the registry raises it. */
  get version(): number {
    return this.#state.version;
  }

  /** Declare two boundaries disjoint (a ⊓ b = ⊥_B). */
  declareDisjoint(a: string, b: string): void {
    this.#assertDefined(a);
    this.#assertDefined(b);
    this.#assertCanBeDisjoint(a, b);
    this.#edit("declare-disjointness", [a, b], () => {
      this.#disjointPairs.add(a, b);
    });
  }

  /** Explicitly register the meet boundary (a ⊓ b = meetId). */
  defineMeet(a: string, b: string, meetId: string): void {
    this.#assertDefined(a);
    this.#assertDefined(b);
    // mutation-equivalent next-line CallExpression `this.#assertDefined(meetId);` -> `;`: refines(meetId, a) below checks meetId first and throws the same error for an undefined one.
    this.#assertDefined(meetId);
    if (!this.refines(meetId, a) || !this.refines(meetId, b)) {
      throw guardError("G29", `Meet "${meetId}" must refine both "${a}" and "${b}".`);
    }
    if (meetId === BOT_BOUNDARY) {
      this.#assertCanBeDisjoint(a, b);
    // mutation-equivalent next-line ConditionalExpression `this.#hasDisjointAncestors(a, b)` -> `false`: meetId is not ⊥_B and refines a and b (checked above), so the up-sets of a and b lie within that of meetId; no non-empty boundary's up-set holds a declared disjoint pair (core.md §2 item 4), and every change of the registry keeps that in either name order. defineBoundary keeps it by its parent check ("a definition under both members of a declared pair is refused in either name order") and its up-set check ("registered meet is the greatest lower bound"); declareDisjoint and the ⊥_B meet by #assertCanBeDisjoint's common sub-boundary check ("registered meet is the greatest lower bound", "semilattice consistency of meets, disjointness and definitions"); a meet by the inferred-refinement check below ("a meet that would put a declared member below its own partner is refused in either name order", "inferred refinement below disjoint boundaries is refused"); clone by copying the whole registry ("fuzz MT-4 & MT-5 semilattice laws, disjoint monotonicity, and Grothendieck covers"); restore by putting such a copy in place ("an inquiry holding the registry reads the restored state"). "fuzz declared disjoint pairs under an order-reversing renaming of boundary names" asserts it after every step.
    // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: meetId is not ⊥_B and refines a and b (checked above), so the up-sets of a and b lie within that of meetId; no non-empty boundary's up-set holds a declared disjoint pair (core.md §2 item 4), and every change of the registry keeps that in either name order. defineBoundary keeps it by its parent check ("a definition under both members of a declared pair is refused in either name order") and its up-set check ("registered meet is the greatest lower bound"); declareDisjoint and the ⊥_B meet by #assertCanBeDisjoint's common sub-boundary check ("registered meet is the greatest lower bound", "semilattice consistency of meets, disjointness and definitions"); a meet by the inferred-refinement check below ("a meet that would put a declared member below its own partner is refused in either name order", "inferred refinement below disjoint boundaries is refused"); clone by copying the whole registry ("fuzz MT-4 & MT-5 semilattice laws, disjoint monotonicity, and Grothendieck covers"); restore by putting such a copy in place ("an inquiry holding the registry reads the restored state"). "fuzz declared disjoint pairs under an order-reversing renaming of boundary names" asserts it after every step.
    } else if (this.#hasDisjointAncestors(a, b)) {
      // mutation-equivalent next-line StringLiteral `"G28"` -> `""`: meetId is not ⊥_B and refines a and b (checked above), so the up-sets of a and b lie within that of meetId; no non-empty boundary's up-set holds a declared disjoint pair (core.md §2 item 4), and every change of the registry keeps that in either name order. defineBoundary keeps it by its parent check ("a definition under both members of a declared pair is refused in either name order") and its up-set check ("registered meet is the greatest lower bound"); declareDisjoint and the ⊥_B meet by #assertCanBeDisjoint's common sub-boundary check ("registered meet is the greatest lower bound", "semilattice consistency of meets, disjointness and definitions"); a meet by the inferred-refinement check below ("a meet that would put a declared member below its own partner is refused in either name order", "inferred refinement below disjoint boundaries is refused"); clone by copying the whole registry ("fuzz MT-4 & MT-5 semilattice laws, disjoint monotonicity, and Grothendieck covers"); restore by putting such a copy in place ("an inquiry holding the registry reads the restored state"). "fuzz declared disjoint pairs under an order-reversing renaming of boundary names" asserts it after every step.
      // mutation-equivalent next-line StringLiteral `` `Cannot register non-empty meet "${meetId}" for disjoint boundaries "${a}" and "${b}".` `` -> ``` `` ```: meetId is not ⊥_B and refines a and b (checked above), so the up-sets of a and b lie within that of meetId; no non-empty boundary's up-set holds a declared disjoint pair (core.md §2 item 4), and every change of the registry keeps that in either name order. defineBoundary keeps it by its parent check ("a definition under both members of a declared pair is refused in either name order") and its up-set check ("registered meet is the greatest lower bound"); declareDisjoint and the ⊥_B meet by #assertCanBeDisjoint's common sub-boundary check ("registered meet is the greatest lower bound", "semilattice consistency of meets, disjointness and definitions"); a meet by the inferred-refinement check below ("a meet that would put a declared member below its own partner is refused in either name order", "inferred refinement below disjoint boundaries is refused"); clone by copying the whole registry ("fuzz MT-4 & MT-5 semilattice laws, disjoint monotonicity, and Grothendieck covers"); restore by putting such a copy in place ("an inquiry holding the registry reads the restored state"). "fuzz declared disjoint pairs under an order-reversing renaming of boundary names" asserts it after every step.
      throw guardError("G28", `Cannot register non-empty meet "${meetId}" for disjoint boundaries "${a}" and "${b}".`,
      );
    }
    const key = pairKey(a, b);
    const previous = this.#explicitMeets.get(key);
    if (previous !== undefined && previous !== meetId) {
      throw guardError("G71", `The meet of "${a}" and "${b}" is already registered as "${previous}"; a registered meet is not replaced.`);
    }
    // A registered meet is the greatest lower bound of its pair (core.md §2 item 4): every boundary
    // below both a and b is inferred to lie below meetId. Refuse the meet when an inferred
    // refinement breaks domain or kind monotonicity (item 6) or puts a boundary below two disjoint
    // ones. That is judged on a copy, which nothing else sees.
    const candidate = this.#derive({ explicitMeets: new Map([...this.#explicitMeets, [key, meetId]]) });
    const problem = candidate.#inferredRefinementProblem();
    if (problem !== undefined) {
      throw guardError("G29", `Cannot register "${meetId}" as the meet of "${a}" and "${b}": ${problem}`);
    }
    this.#edit("declare-meet", [a, b, meetId], () => {
      if (meetId === BOT_BOUNDARY && a !== BOT_BOUNDARY && b !== BOT_BOUNDARY) {
        this.#disjointPairs.add(a, b);
      }
      this.#explicitMeets.set(key, meetId);
    });
  }

  /**
   * The first boundary whose up-set breaks domain or kind monotonicity, holds a disjoint pair, or holds a
   * distinct boundary that refines it back (two names for one boundary).
   */
  #inferredRefinementProblem(): string | undefined {
    for (const x of this.#defined) {
      // ⊤_B is checked as any other boundary: nothing but ⊤_B may lie above it (audit-top-boundary-meet).
      if (x === BOT_BOUNDARY) {
        continue;
      }
      const up = this.#up(x);
      const dom = this.#handles.get(x) ?? new Map<string, HandleSpec>();
      for (const y of up) {
        if (y === x || y === TOP_BOUNDARY) {
          continue;
        }
        if (this.#up(y).has(x)) {
          return `"${x}" and "${y}" would refine each other, naming one boundary twice.`;
        }
        const outside = [...dom.keys()].find((h) => !this.#handles.get(y)!.has(h));
        if (outside !== undefined) {
          return `"${x}" would refine "${y}", but its handle "${outside}" is not in Dom("${y}") (domain monotonicity).`;
        }
        const relabelled = [...dom.values()].find(
          (h) => h.kind === "structural" && this.#handles.get(y)!.get(h.id)!.kind === "contingent",
        );
        if (relabelled !== undefined) {
          return `"${x}" would refine "${y}", but its handle "${relabelled.id}" is structural in "${x}" and contingent in "${y}" (kind monotonicity).`;
        }
      }
      const below = this.#disjointPairs.within(up);
      if (below !== undefined) {
        return `"${x}" would lie below the disjoint boundaries ${below}.`;
      }
    }
    return undefined;
  }

  #assertCanBeDisjoint(a: string, b: string): void {
    if (a === b && a !== BOT_BOUNDARY) {
      throw guardError("G27", `Non-empty boundary "${a}" cannot be disjoint from itself.`);
    }
    if (a === BOT_BOUNDARY || b === BOT_BOUNDARY) {
      return;
    }
    if (this.refines(a, b) || this.refines(b, a)) {
      throw guardError("G27", `Cannot declare "${a}" and "${b}" disjoint because one refines the other.`);
    }
    const explicitMeet = this.#explicitMeets.get(pairKey(a, b));
    if (explicitMeet !== undefined && explicitMeet !== BOT_BOUNDARY) {
      throw guardError("G28", `Cannot declare "${a}" and "${b}" disjoint: explicit non-empty meet "${explicitMeet}" is registered.`,
      );
    }
    const common = [...this.#defined].filter(
      (c) => c !== BOT_BOUNDARY && this.refines(c, a) && this.refines(c, b),
    );
    if (common.length > 0) {
      throw guardError("G27", `Cannot declare "${a}" and "${b}" disjoint: common non-empty sub-boundaries [${common.join(", ")}] exist.`,
      );
    }
  }

  /** Test refinement partial order: sub ⊑ sup. */
  refines(sub: string, sup: string): boolean {
    this.#assertDefined(sub);
    this.#assertDefined(sup);
    // mutation-equivalent next-line ConditionalExpression `sub === sup` -> `false`: an up-set holds its own seed, so #up(sub).has(sup) below answers true when sub === sup, and ⊤_B and ⊥_B are answered by the other disjuncts.
    // mutation-equivalent next-line ConditionalExpression `sup === TOP_BOUNDARY` -> `false`: every up-set holds ⊤_B (#computeUp), so #up(sub).has(sup) below answers true for sup = ⊤_B too; sub = ⊥_B and sub = ⊤_B are answered by the other disjuncts.
    if (sub === BOT_BOUNDARY || sup === TOP_BOUNDARY || sub === sup) {
      return true;
    }
    // mutation-equivalent next-line ConditionalExpression `sup === BOT_BOUNDARY` -> `false`: ⊥_B is in no up-set, so #up(sub).has(sup) below answers false for it too.
    // mutation-equivalent next-line ConditionalExpression `sub === TOP_BOUNDARY` -> `false`: the up-set of ⊤_B is {⊤_B}, since only a meet of the pair (⊤_B, ⊤_B) could add to it and defineMeet accepts that meet only as ⊤_B, so #up(sub).has(sup) below answers false for sub = ⊤_B and sup ≠ ⊤_B too.
    // mutation-equivalent next-line ConditionalExpression `sup === BOT_BOUNDARY || sub === TOP_BOUNDARY` -> `false`: #up(sub).has(sup) below answers false for both: ⊥_B is in no up-set, and the up-set of ⊤_B is {⊤_B}, since only a meet of the pair (⊤_B, ⊤_B) could add to it and defineMeet accepts that meet only as ⊤_B.
    // mutation-equivalent next-line LogicalOperator `sup === BOT_BOUNDARY || sub === TOP_BOUNDARY` -> `sup === BOT_BOUNDARY && sub === TOP_BOUNDARY`: #up(sub).has(sup) below answers false for both disjuncts: ⊥_B is in no up-set, and the up-set of ⊤_B is {⊤_B}, since only a meet of the pair (⊤_B, ⊤_B) could add to it and defineMeet accepts that meet only as ⊤_B.
    // mutation-equivalent next-line BlockStatement `{ return false; }` -> `{}`: #up(sub).has(sup) below answers false for both disjuncts: ⊥_B is in no up-set, and the up-set of ⊤_B is {⊤_B}, since only a meet of the pair (⊤_B, ⊤_B) could add to it and defineMeet accepts that meet only as ⊤_B.
    if (sup === BOT_BOUNDARY || sub === TOP_BOUNDARY) {
      return false;
    }
    return this.#up(sub).has(sup);
  }

  /**
   * The meet of a and b in the open-world reading of the registry (core.md §2 item 4): an overlap
   * when one refines the other, a meet is registered, or a unique maximal common sub-boundary is
   * registered; disjoint when ⊥_B is involved or disjointness is declared for them or inherited
   * from declared ancestors; unknown otherwise. Several maximal common sub-boundaries throw.
   */
  meetStatus(a: string, b: string): MeetStatus {
    const status = this.#meetOrAmbiguous(a, b);
    if (status.kind === "ambiguous") {
      throw guardError("G43", `Ambiguous meet for "${a}" and "${b}": candidates [${status.candidates.join(", ")}]; call defineMeet() or declareDisjoint().`,
      );
    }
    return status;
  }

  /** meetStatus without the throw: an ambiguous pair is reported, for callers that may not need it. */
  #meetOrAmbiguous(a: string, b: string): MeetStatus | { readonly kind: "ambiguous"; readonly candidates: readonly string[] } {
    this.#assertDefined(a);
    this.#assertDefined(b);
    if (a === BOT_BOUNDARY || b === BOT_BOUNDARY) {
      return { kind: "disjoint" };
    }
    // mutation-equivalent next-line ConditionalExpression `this.refines(a, b)` -> `false`: for a ⊑ b the next check answers a = b, and otherwise the code below reaches overlap a: a meet registered for the pair can only be a (defineMeet refuses any meet below a, which would refine a back, ⊤_B included, and refuses ⊥_B for a pair one of which refines the other); no declared disjoint pair lies within up(a), which holds up(b); and a is the one maximal common sub-boundary.
    // mutation-equivalent next-line BlockStatement `{ return { kind: "overlap", meet: a }; }` -> `{}`: for a ⊑ b the next check answers a = b, and otherwise the code below reaches overlap a: a meet registered for the pair can only be a (defineMeet refuses any meet below a, which would refine a back, ⊤_B included, and refuses ⊥_B for a pair one of which refines the other); no declared disjoint pair lies within up(a), which holds up(b); and a is the one maximal common sub-boundary.
    if (this.refines(a, b)) {
      return { kind: "overlap", meet: a };
    }
    // mutation-equivalent next-line ConditionalExpression `this.refines(b, a)` -> `false`: for b ⊑ a, a ⋢ b, the code below reaches overlap b: a meet registered for the pair can only be b (defineMeet refuses any meet below b, which would refine b back, ⊤_B included, and refuses ⊥_B for a pair one of which refines the other); no declared disjoint pair lies within up(b), which holds up(a); and b is the one maximal common sub-boundary.
    // mutation-equivalent next-line BlockStatement `{ return { kind: "overlap", meet: b }; }` -> `{}`: for b ⊑ a, a ⋢ b, the code below reaches overlap b: a meet registered for the pair can only be b (defineMeet refuses any meet below b, which would refine b back, ⊤_B included, and refuses ⊥_B for a pair one of which refines the other); no declared disjoint pair lies within up(b), which holds up(a); and b is the one maximal common sub-boundary.
    if (this.refines(b, a)) {
      return { kind: "overlap", meet: b };
    }

    const explicit = this.#explicitMeets.get(pairKey(a, b));
    // mutation-equivalent next-line ConditionalExpression `explicit !== undefined` -> `false`: neither refines the other here, so the code below reaches the same status: a ⊥_B meet's pair is a declared disjoint pair, and a registered meet is inferred above every common sub-boundary, which makes it the one maximal one.
    // mutation-equivalent next-line BlockStatement `{ return explicit === BOT_BOUNDARY ? { kind: "disjoint" } : { kind: "overlap", meet: explicit }; }` -> `{}`: neither refines the other here, so the code below reaches the same status: a ⊥_B meet's pair is a declared disjoint pair, and a registered meet is inferred above every common sub-boundary, which makes it the one maximal one.
    if (explicit !== undefined) {
      return explicit === BOT_BOUNDARY ? { kind: "disjoint" } : { kind: "overlap", meet: explicit };
    }

    // Disjoint if either pair or any pair of ancestors is declared disjoint.
    if (this.#hasDisjointAncestors(a, b)) {
      return { kind: "disjoint" };
    }

    const common = [...this.#defined].filter(
      (c) => c !== BOT_BOUNDARY && this.refines(c, a) && this.refines(c, b),
    );
    if (common.length === 0) {
      return { kind: "unknown" };
    }
    const maximal = common.filter(
      (c) => !common.some((other) => other !== c && this.refines(c, other)),
    );
    if (maximal.length === 1) {
      return { kind: "overlap", meet: maximal[0]! };
    }
    return { kind: "ambiguous", candidates: maximal };
  }

  /**
   * Greatest lower bound a ⊓ b: the known meet, or ⊥_B when the boundaries are disjoint. An unknown
   * overlap has no meet to return and throws; callers that can meet one use meetStatus.
   */
  meet(a: string, b: string): string {
    const status = this.meetStatus(a, b);
    if (status.kind === "unknown") {
      throw guardError("G43", `Unknown meet for "${a}" and "${b}": nothing registered settles their overlap; call defineMeet() or declareDisjoint().`,
      );
    }
    return status.kind === "overlap" ? status.meet : BOT_BOUNDARY;
  }

  /** True iff a and b are known to overlap (a ⊓ b is a known non-empty boundary). */
  overlaps(a: string, b: string): boolean {
    return this.meetStatus(a, b).kind === "overlap";
  }

  /** All defined non-empty boundaries refined by b (including b itself when b ≠ ⊥_B). */
  nonEmptySubBoundaries(b: string): readonly string[] {
    // mutation-equivalent next-line CallExpression `this.#assertDefined(b);` -> `;`: the filter below asks refines(⊤_B, b) first, which throws the same error for an undefined b.
    this.#assertDefined(b);
    // mutation-equivalent next-line ConditionalExpression `b === BOT_BOUNDARY` -> `false`: no boundary other than ⊥_B refines ⊥_B, so the filter below returns [] for it too.
    // mutation-equivalent next-line BlockStatement `{ return []; }` -> `{}`: no boundary other than ⊥_B refines ⊥_B, so the filter below returns [] for it too.
    if (b === BOT_BOUNDARY) {
      return [];
    }
    return [...this.#defined].filter((x) => x !== BOT_BOUNDARY && this.refines(x, b));
  }

  /** All defined non-empty boundaries (excluding ⊤_B only if requested). */
  nonEmptyBoundaries(): readonly string[] {
    return [...this.#defined].filter((x) => x !== BOT_BOUNDARY);
  }

  /** Whether `id` was declared as a refinement target. */
  isRefinementTarget(id: string): boolean {
    return this.#refinementTargets.has(id);
  }

  /** The boundaries declared as refinement targets, in the order of their declarations. */
  refinementTargets(): readonly string[] {
    return [...this.#refinementTargets];
  }

  /** The parents `id` was declared with, each once: none for ⊤_B and ⊥_B. */
  declaredParents(id: string): readonly string[] {
    this.#assertDefined(id);
    return [...this.#parents.get(id)!];
  }

  /** True when b is non-empty and admits no strictly smaller non-empty sub-boundary. */
  isAtomic(b: string): boolean {
    // mutation-equivalent next-line CallExpression `this.#assertDefined(b);` -> `;`: nonEmptySubBoundaries(b) below throws the same error for an undefined b.
    this.#assertDefined(b);
    // mutation-equivalent next-line ConditionalExpression `b !== BOT_BOUNDARY` -> `true`: ⊥_B has no non-empty sub-boundary, so the count below is 0 for it, not 1.
    return b !== BOT_BOUNDARY && this.nonEmptySubBoundaries(b).length === 1;
  }

  /**
   * Register a witnessed finite exhaustive cover {B_i} ▷ target under the identifier `id` (a fresh
   * one when omitted) and return it. Enforces Axiom 1 (Refinement) and Axiom 5 (Non-Vacuity); a
   * cover that later structure refutes stays registered, and coverValidity reports it.
   */
  registerCover(target: string, cells: readonly string[], id?: string): string {
    // The registry's own copy of the cells, read once: the cells it checks are the cells it stores.
    const cellList = [...cells];
    this.#assertDefined(target);
    for (const c of cellList) {
      // mutation-equivalent next-line CallExpression `this.#assertDefined(c);` -> `;`: refines(c, target) below checks c first and throws the same error for an undefined cell.
      this.#assertDefined(c);
      if (!this.refines(c, target)) {
        throw guardError("G20", `Cover Refinement violation: cell "${c}" does not refine "${target}".`);
      }
    }
    const nonEmptyCells = [...new Set(cellList.filter((c) => c !== BOT_BOUNDARY))];
    if (target !== BOT_BOUNDARY && nonEmptyCells.length === 0) {
      throw guardError("G51", `Cover Non-Vacuity violation: empty cover cannot cover non-empty boundary "${target}".`,
      );
    }
    let coverId = id;
    let counter = this.#coverCounter;
    if (coverId === undefined) {
      do {
        counter += 1;
        coverId = `cover${counter}`;
      } while (this.#registeredCovers.has(coverId));
    } else if (this.#registeredCovers.has(coverId)) {
      throw guardError("G03", `Cover identifier "${coverId}" is already registered.`);
    }
    const cover = { id: coverId, target, cells: nonEmptyCells };
    this.#edit("declare-cover", [target, ...cover.cells], () => {
      this.#coverCounter = counter;
      this.#registeredCovers.set(cover.id, cover);
    });
    return coverId;
  }

  /** Withdraw(c) for a cover: remove the registered cover `id`; false when none is registered. */
  withdrawCover(id: string): boolean {
    const cover = this.#registeredCovers.get(id);
    if (cover === undefined) {
      return false;
    }
    this.#edit("withdraw-cover", [cover.target, ...cover.cells], () => {
      this.#registeredCovers.delete(id);
    });
    return true;
  }

  /** The covers registered by WitnessCover and not withdrawn, in registration order. */
  registeredCovers(): readonly RegisteredCover[] {
    return [...this.#registeredCovers.values()].map((c) => ({ ...c, cells: [...c.cells] }));
  }

  /** Validity of the registered cover `id` against the current boundary system (item 5). */
  coverValidity(id: string): CoverValidity {
    const cover = this.#registeredCovers.get(id);
    if (cover === undefined) {
      throw guardError("G52", `No registered cover "${id}".`);
    }
    return this.#assessCover(cover.target, cover.cells, "full");
  }

  /** Validity of an arbitrary cover {cells} ▷ target against the current boundaries (item 5). */
  judgeCover(target: string, cells: readonly string[]): CoverValidity {
    return this.#judgeCover(target, [...cells]);
  }

  /** judgeCover on the registry's own copy of the cells, so the cells it checks are those it judges. */
  #judgeCover(target: string, cells: readonly string[]): CoverValidity {
    this.#assertDefined(target);
    for (const c of cells) {
      this.#assertDefined(c);
    }
    // mutation-equivalent next-line ConditionalExpression `c !== BOT_BOUNDARY` -> `true`: a ⊥_B cell is disjoint from every sub-boundary (#meetOrAmbiguous answers so first), so it never sets an overlap, an unknown or an ambiguous pair, and no verdict changes.
    // mutation-equivalent next-line MethodExpression `cells.filter((c) => c !== BOT_BOUNDARY)` -> `cells`: a ⊥_B cell is disjoint from every sub-boundary (#meetOrAmbiguous answers so first), so it never sets an overlap, an unknown or an ambiguous pair, and no verdict changes.
    return this.#assessCover(target, cells.filter((c) => c !== BOT_BOUNDARY), "full");
  }

  /**
   * Judge a cover (item 5), consulting a meet only where it decides the result (item 14, Role): an
   * ambiguous pair never refutes a cover, so it matters only for a sub-boundary known to overlap no
   * cell, and only when no sub-boundary refutes the cover. With "invalidity", only whether the
   * cover is invalid is asked, which an ambiguous pair never decides.
   */
  #assessCover(target: string, cells: readonly string[], mode: "full" | "invalidity"): CoverValidity {
    // mutation-equivalent next-line ConditionalExpression `target === BOT_BOUNDARY` -> `false`: ⊥_B has no non-empty sub-boundary, so the loop below finds nothing and the cover is valid for it too.
    // mutation-equivalent next-line BlockStatement `{ return { kind: "valid" }; }` -> `{}`: ⊥_B has no non-empty sub-boundary, so the loop below finds nothing and the cover is valid for it too.
    if (target === BOT_BOUNDARY) {
      return { kind: "valid" };
    }
    const invalid: string[] = [];
    const unverified: string[] = [];
    let undecided: { readonly sub: string; readonly cell: string; readonly candidates: readonly string[] } | undefined;
    for (const sub of this.nonEmptySubBoundaries(target)) {
      if (this.#coverReading.unasked.has(sub)) {
        continue;
      }
      let overlap = false;
      let unknown = false;
      let ambiguous: { readonly cell: string; readonly candidates: readonly string[] } | undefined;
      for (const c of cells) {
        const st = this.#meetOrAmbiguous(c, sub);
        if (st.kind === "overlap") {
          overlap = true;
          break;
        }
        if (st.kind === "unknown") {
          unknown = true;
        } else if (st.kind === "ambiguous") {
          ambiguous ??= { cell: c, candidates: st.candidates };
        }
      }
      if (overlap) {
        continue;
      }
      if (ambiguous !== undefined) {
        undecided ??= { sub, ...ambiguous };
      } else {
        (unknown ? unverified : invalid).push(sub);
      }
    }
    if (invalid.length > 0) {
      return { kind: "invalid", witnesses: invalid };
    }
    // mutation-equivalent next-line ConditionalExpression `mode === "full"` -> `true`: only a derived cover is judged in "invalidity" mode, and a derived cover leaves no sub-boundary undecided: base change and transitivity keep, for each sub-boundary, a cell it overlaps (core.md §2 item 5, covers derived from valid registered covers are valid).
    if (undecided !== undefined && mode === "full") {
      throw guardError("G21", `Ambiguous meet for "${undecided.cell}" and "${undecided.sub}": candidates [${undecided.candidates.join(", ")}]; judging the cover of "${target}" needs it. Call defineMeet() or declareDisjoint().`,
      );
    }
    return unverified.length > 0 ? { kind: "unverified", witnesses: unverified } : { kind: "valid" };
  }

  /**
   * Enumerate all finitary witnessed covers {B_i} ▷ target generated by the
   * 5 coverage axioms (Refinement, Identity, Meet-Stability, Transitivity, Non-Vacuity)
   * from the valid registered covers (item 5): an invalid or unverified cover witnesses nothing.
   * The closure is built once and kept until the registry changes; the arrays answered are the caller's own.
   */
  witnessedCoversOf(target: string): readonly (readonly string[])[] {
    this.#assertDefined(target);
    if (target === BOT_BOUNDARY) {
      return [[]];
    }
    // The build calls public methods, which a subclass can override: an edit or a restore made meanwhile
    // leaves this holder behind.
    const kept = this.#coverClosure;
    kept.built ??= this.#closeCovers();
    return kept.built.get(target)!.map((cells) => [...cells]);
  }

  /** Build the closure of the covers: the witnessed covers of every non-empty boundary. */
  #closeCovers(): ReadonlyMap<string, readonly (readonly string[])[]> {
    // The witnessed covers (item 5): the valid registered covers, closed under Identity,
    // Meet-Stability and Transitivity (Axioms 2–4). A derived cover is judged by the same rule as
    // a registered one and is not derived when it is invalid, so no witnessed cover is invalid and
    // no base change comes out empty.
    const covers = new Map<string, Map<string, readonly string[]>>();
    const rejected = new Map<string, Set<string>>();
    for (const b of this.nonEmptyBoundaries()) {
      covers.set(b, new Map([[coverSignature([b]), [b]]]));
      rejected.set(b, new Set());
    }
    // mutation-equivalent next-line BooleanLiteral `false` -> `true`: a derived cover judged as a registered one gets the same verdict, valid, since base change and transitivity keep, for each sub-boundary, a cell it overlaps (core.md §2 item 5); only the registered covers below pass the flag.
    const admit = (b: string, cells: readonly string[], registered = false): boolean => {
      const bCovers = covers.get(b)!;
      const bRejected = rejected.get(b)!;
      const sig = coverSignature(cells);
      if (bCovers.has(sig) || bRejected.has(sig)) {
        return false;
      }
      if (cells.length > MAX_COVER_CELLS) {
        throw guardError("G53", `Cover closure for "${b}" needs a cover of ${cells.length} cells, above the limit of ${MAX_COVER_CELLS}; refusing to truncate the witnessed covers.`,
        );
      }
      // A registered cover witnesses only when valid; a derived one is asked only whether it is
      // invalid, which an ambiguous pair never decides (item 14, Role).
      // mutation-equivalent next-line StringLiteral `"invalidity"` -> `""`: #assessCover only asks whether the mode is "full", so any other mode judges as "invalidity" does.
      const validity = this.#assessCover(b, cells, registered ? "full" : "invalidity").kind;
      if (validity === "invalid" || (registered && validity === "unverified" && !this.#coverReading.standing)) {
        // mutation-equivalent next-line CallExpression `bRejected.add(sig);` -> `;`: only registered covers are ever rejected, each once, and a derived cover with the same cells would be rejected again by the same verdict, since validity depends only on the target and the cells.
        bRejected.add(sig);
        // mutation-equivalent next-line BooleanLiteral `false` -> `true`: only registered covers are ever rejected (a derived cover is valid, core.md §2 item 5), and the loop that registers them ignores the result.
        return false;
      }
      bCovers.set(sig, cells);
      return true;
    };
    for (const { target: sup, cells } of this.#registeredCovers.values()) {
      if (sup !== BOT_BOUNDARY) {
        admit(sup, [...cells], true);
      }
    }

    // The cell cap is a resource limit, not semantics: where it would cut the closure short, admit
    // reports it (item 14, G6). The closure runs pass by pass until a pass admits no cover, and it
    // terminates (audit-closure-pass-bound): each pass runs over snapshots of finite sets; admit
    // only adds covers and never removes one; the covers of a boundary are sets of at most
    // MAX_COVER_CELLS defined boundaries, of which there are finitely many; and baseChanged only
    // grows. So every pass but the last adds a cover, and there are at most as many passes, less
    // one, as there can be covers.
    const baseChanged = new Set<string>();
    for (let changed = true; changed; ) {
      changed = false;
      for (const b of this.nonEmptyBoundaries()) {
        const bCovers = covers.get(b)!;
        for (const cover of [...bCovers.values()]) {
          // Axiom 4 (Transitivity): replace one cell by a witnessed cover of that cell.
          for (const [idx, cell] of cover.entries()) {
            for (const subCover of [...covers.get(cell)!.values()]) {
              // mutation-equivalent next-line ConditionalExpression `subCover.length === 1 && subCover[0] === cell` -> `false`: replacing a cell by its identity cover rebuilds the same cover, which admit finds already present.
              // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: replacing a cell by its identity cover rebuilds the same cover, which admit finds already present.
              if (subCover.length === 1 && subCover[0] === cell) {
                continue;
              }
              const expanded = [
                ...new Set([...cover.slice(0, idx), ...subCover, ...cover.slice(idx + 1)]),
              ];
              if (admit(b, expanded)) {
                changed = true;
              }
            }
          }
          // Axiom 3 (Meet-Stability), once per cover: the base change to every non-empty B' ⊑ b. A
          // cell whose overlap with B' is unknown may hold part of B', so it blocks the base change.
          const key = JSON.stringify([b, coverSignature(cover)]);
          // mutation-equivalent next-line ConditionalExpression `baseChanged.has(key) || (cover.length === 1 && cover[0] === b)` -> `false`: a repeated base change pulls back the covers admitted the first time, and that of the identity cover {b} to B' is {B'}, already present; admit finds each and changes nothing.
          // mutation-equivalent next-line LogicalOperator `baseChanged.has(key) || (cover.length === 1 && cover[0] === b)` -> `baseChanged.has(key) && cover.length === 1 && cover[0] === b`: a repeated base change pulls back the covers admitted the first time, and that of the identity cover {b} to B' is {B'}, already present; admit finds each and changes nothing.
          // mutation-equivalent next-line ConditionalExpression `cover.length === 1 && cover[0] === b` -> `false`: the base change of the identity cover {b} to B' is {B'}, the identity cover already present.
          // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: a repeated base change pulls back the covers admitted the first time, and that of the identity cover {b} to B' is {B'}, already present; admit finds each and changes nothing.
          if (baseChanged.has(key) || (cover.length === 1 && cover[0] === b)) {
            continue;
          }
          // mutation-equivalent next-line CallExpression `baseChanged.add(key);` -> `;`: a repeated base change pulls back the covers admitted the first time, which admit finds already present.
          baseChanged.add(key);
          for (const sub of this.nonEmptySubBoundaries(b)) {
            // mutation-equivalent next-line ConditionalExpression `sub === b` -> `false`: every cell refines b, so the base change to b itself is the cover itself, already present.
            // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: every cell refines b, so the base change to b itself is the cover itself, already present.
            if (sub === b) {
              continue;
            }
            const lazy = cover.map((c) => this.#meetOrAmbiguous(c, sub));
            if (lazy.some((st) => st.kind === "unknown")) {
              continue;
            }
            // Not blocked, so the base change needs every cell's meet with sub.
            // mutation-equivalent next-line ConditionalExpression `st.kind === "ambiguous"` -> `true`: meetStatus returns the status #meetOrAmbiguous gave for every pair that is not ambiguous.
            const statuses = lazy.map((st, k) => (st.kind === "ambiguous" ? this.meetStatus(cover[k]!, sub) : st));
            const pulled = [
              ...new Set(statuses.flatMap((st) => (st.kind === "overlap" ? [st.meet] : []))),
            ];
            // A cover is asked about no such boundary, so it can have no cell there, and then it covers nothing of it.
            if (pulled.length === 0 && this.#coverReading.unasked.has(sub)) {
              continue;
            }
            // mutation-equivalent next-line ConditionalExpression `pulled.length === 0` -> `false`: admit keeps no invalid cover, so with no cell of unknown overlap some cell overlaps sub, a non-empty sub-boundary of b, and pulled is never empty.
            // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: admit keeps no invalid cover, so with no cell of unknown overlap some cell overlaps sub, a non-empty sub-boundary of b, and pulled is never empty.
            if (pulled.length === 0) {
              // mutation-equivalent next-line StringLiteral `"G54"` -> `""`: admit keeps no invalid cover, so with no cell of unknown overlap some cell overlaps sub, a non-empty sub-boundary of b, and pulled is never empty.
              // mutation-equivalent next-line StringLiteral `` `Cover closure derived ∅ ▷ "${sub}" from a cover of "${b}" that is not invalid, which Axiom 5 forbids.` `` -> ``` `` ```: admit keeps no invalid cover, so with no cell of unknown overlap some cell overlaps sub, a non-empty sub-boundary of b, and pulled is never empty.
              throw guardError("G54", `Cover closure derived ∅ ▷ "${sub}" from a cover of "${b}" that is not invalid, which Axiom 5 forbids.`,
              );
            }
            if (admit(sub, pulled)) {
              changed = true;
            }
          }
        }
      }
    }

    return new Map([...covers].map(([b, bCovers]) => [b, [...bCovers.values()]]));
  }

  /** Check whether `cells` constitutes a witnessed exhaustive cover of `target`. */
  isWitnessedCover(target: string, cells: readonly string[]): boolean {
    // The registry's own copy of the cells, read once: the cells it checks are the cells it matches.
    const cellList = [...cells];
    this.#assertDefined(target);
    for (const c of cellList) {
      this.#assertDefined(c);
    }
    const normalized = [...new Set(cellList.filter((c) => c !== BOT_BOUNDARY))];
    if (target === BOT_BOUNDARY) {
      return normalized.length === 0;
    }
    if (normalized.length === 0) {
      return false;
    }
    const sig = coverSignature(normalized);
    return this.witnessedCoversOf(target).some((c) => coverSignature(c) === sig);
  }

  /**
   * Return all handles in Dom(boundary). ⊤_B keeps no handle registry: Dom(⊤_B) is the union of
   * the domains of the declared boundaries (core.md §2 item 6), each handle given by the first
   * boundary, in declaration order, that admits it, with the conservative kind: contingent when
   * any declared boundary declares it contingent, so no declaration order decides it
   * (audit-top-boundary-kind). The reading is ⊤_B's alone: each declared boundary keeps its kind.
   */
  handlesOf(boundary: string): readonly HandleSpec[] {
    this.#assertDefined(boundary);
    if (boundary === TOP_BOUNDARY) {
      const union = new Map<string, HandleSpec>();
      for (const b of this.#defined) {
        for (const [id, spec] of this.#handles.get(b)!) {
          const first = union.get(id);
          if (first === undefined) {
            union.set(id, spec);
          } else if (spec.kind === "contingent") {
            union.set(id, Object.freeze({ ...first, kind: "contingent" as const }));
          }
        }
      }
      return [...union.values()];
    }
    return [...this.#handles.get(boundary)!.values()];
  }

  /** Look up handle specification in Dom(boundary). */
  getHandle(boundary: string, handleId: string): HandleSpec | undefined {
    this.#assertDefined(boundary);
    // mutation-equivalent next-line ConditionalExpression `boundary === TOP_BOUNDARY` -> `true`: for a declared boundary handlesOf lists exactly its own handle map, so finding the id there returns what the map lookup returns.
    if (boundary === TOP_BOUNDARY) {
      return this.handlesOf(boundary).find((h) => h.id === handleId);
    }
    return this.#handles.get(boundary)!.get(handleId);
  }

  /**
   * Verify whether handleId ∈ Dom(boundary) and matches individuation criterion I_B if given. On
   * ⊤_B the criterion of any declared boundary that admits the handle matches.
   */
  isAdmissibleHandle(boundary: string, handleId: string, suppliedCriterion?: string): boolean {
    this.#assertDefined(boundary);
    const registries = boundary === TOP_BOUNDARY ? [...this.#defined] : [boundary];
    return registries.some((b) => {
      const spec = this.#handles.get(b)!.get(handleId);
      return spec !== undefined && (suppliedCriterion === undefined || spec.criterion === suppliedCriterion);
    });
  }

  /**
   * Return true iff `relation` is native to `boundary`: declared by `boundary` or by a boundary it
   * refines, declared or inferred by a registered meet (core.md §2 item 6). The answer follows the
   * current ⊑ whatever the order of registration and only grows with the up-sets; ⊤_B and ⊥_B,
   * whose up-sets hold only themselves and ⊤_B, have none (audit-native-relation-inheritance).
   */
  hasNativeRelation(boundary: string, relation: string): boolean {
    this.#assertDefined(boundary);
    return [...this.#up(boundary)].some((x) => this.#nativeRelations.get(x)!.has(relation));
  }

  #assertDefined(boundary: string): void {
    if (!this.#defined.has(boundary)) {
      throw guardError("G01", `Unknown boundary "${boundary}".`);
    }
  }

  #hasDisjointAncestors(a: string, b: string): boolean {
    return this.#disjointPairs.across(this.#up(a), this.#up(b));
  }

  /** The boundaries b refines, b included (cached). */
  #up(b: string): ReadonlySet<string> {
    let up = this.#upCache.get(b);
    // mutation-equivalent next-line ConditionalExpression `up === undefined` -> `true`: #computeUp is a function of the registry, and the cache is cleared whenever ⊑ can change, so recomputing returns the cached set's members.
    if (up === undefined) {
      up = this.#computeUp([b]);
      // mutation-equivalent next-line CallExpression `this.#upCache.set(b, up);` -> `;`: #computeUp is a function of the registry, so leaving the cache empty only recomputes the same set.
      this.#upCache.set(b, up);
    }
    return up;
  }

  /**
   * The seeds and every boundary above them by declared parents, closed under the inferred
   * refinement of item 4: a set holding both members of a pair with a registered non-empty meet
   * also holds the meet, and everything above it. Every boundary refines ⊤_B, so every up-set
   * holds it, that of a boundary declared with no parents included (audit-top-boundary-meet).
   */
  #computeUp(seeds: readonly string[]): Set<string> {
    const res = new Set<string>([TOP_BOUNDARY]);
    const climb = (start: string): void => {
      const stack = [start];
      while (stack.length > 0) {
        const cur = stack.pop()!;
        // mutation-equivalent next-line ConditionalExpression `res.has(cur)` -> `false`: climbing a boundary again adds members already in the set; the parents graph is acyclic (a parent is defined before its child), so the climb still ends.
        // mutation-equivalent next-line BlockStatement `{ continue; }` -> `{}`: climbing a boundary again adds members already in the set; the parents graph is acyclic (a parent is defined before its child), so the climb still ends.
        if (res.has(cur)) {
          continue;
        }
        res.add(cur);
        for (const p of this.#parents.get(cur)!) {
          stack.push(p);
        }
      }
    };
    for (const seed of seeds) {
      climb(seed);
    }
    for (let changed = true; changed; ) {
      changed = false;
      for (const [key, meetId] of this.#explicitMeets) {
        // mutation-equivalent next-line ConditionalExpression `meetId === BOT_BOUNDARY` -> `false`: a ⊥_B meet's pair is disjoint, so no up-set of a defined boundary holds both, and defineBoundary refuses parents whose up-set does; climbing ⊥_B there can only change which disjoint pair the refusal names.
        if (meetId === BOT_BOUNDARY || res.has(meetId)) {
          continue;
        }
        const [a, b] = JSON.parse(key) as [string, string];
        if (res.has(a) && res.has(b)) {
          climb(meetId);
          changed = true;
        }
      }
    }
    return res;
  }
}

/**
 * Whether `domain` admits `term`: a variable of `eigenScope`, by the domain it ranges over, or a handle.
 * The proof checker asks it of the terms of a derivation, and the engine of an identity that a theorem
 * introduces.
 */
export function isAdmissibleTerm(
  boundaries: BoundarySystem,
  term: string,
  domain: string,
  eigenScope: ReadonlyMap<string, string>,
): boolean {
  const eigenDom = eigenScope.get(term);
  if (eigenDom !== undefined) {
    return boundaries.refines(eigenDom, domain);
  }
  return boundaries.isAdmissibleHandle(domain, term);
}
