/**
 * Inquiry states built with RefineBoundary requests, for the comparison of the M1 + M2 check of
 * formal/ULFormal/Pi/Refine.lean with the kernel's `refineBoundary` (the refinement suite of
 * test/formal/lean-pi.ts) and for the kernel property test of MT-7 (1)
 * (test/mt7-non-erasure.test.ts).
 *
 * A case is a boundary system and a sequence of steps: base observations, Retract, incompatibilities
 * and RefineBoundary requests, and the later transitions: Declare edits of the boundary system,
 * WitnessCover, collapses, CloseDomain, Withdraw, recorded theorems and admitted derivations.
 * `RefineWorld` applies them to an `InquiryEngine` and keeps what the Lean state description needs:
 * the observations with their identifiers and whether each is in force, the constraints in force,
 * the items Σ tracks and those that observations and constraints named, the acts of the admitted
 * transitions with their stages, the theorems with the grounds their proofs introduced, and the
 * admitted refinements with the variable of each criterion
 * (a refinement tracks nothing, CORE-18). `kernelRefine` reads the kernel's answer to a
 * request as a verdict of `ULFormal.Pi.Verdict`; `RefineWorld.attempt` reads any step's verdict,
 * with the guard of a refusal.
 *
 * `namedRefineCases` holds the requests of the specification and of the audit rows on M1: the three
 * attempts of `spec/worked-examples.md` §2, Corollary (a) and (b) of MT-7, the bypasses of
 * `audit-m1-guard-bypasses` (repro-m1-guard-bypasses: the template variable, an `≈_⊤` alias outside `Dom(B)`, `≈`
 * literals and quantifier constraints in M1(i)) and of `audit-top-boundary-kind` (repro-top-refinement-handle-kind, in both
 * declaration orders), and the kernel reproductions repro-refinement-stays-in-collision, repro-later-observe-collides, repro-derived-counterexample-vanishes and repro-refinement-keeps-counterexample of `audit-mt7-statement`.
 *
 * `randomRefineCase` draws a boundary `B` with the handles `h1` to `h4` of random kinds, sometimes
 * below a `C` that adds `c1`, the chain `B2 ⊑ B1 ⊑ B` keeping random subsets of `Dom(B)`, and `D`,
 * disjoint from them, with the handle `k1`; so every overlap is known and no evaluation stops at an
 * ambiguous meet. On it, usually a counterexample `-A(w)` to the universal, random observations,
 * conditionals and incompatibilities, sometimes the evidence a criterion needs (planted), and two to
 * four requests among later observations and retractions. With the option `later`, the steps
 * between requests also draw the later transitions (`laterStep`): Declare edits that add `E` below
 * `B`, `M` and `N` below `B1` and `E`, the meet `B1 ⊓ E`, disjointness, a cover, and
 * `F` with a new handle in `Dom(⊤_B)`; WitnessCover, collapses, CloseDomain, Withdraw, and
 * theorems recorded on an earlier observation. Without it a seed draws exactly what it drew before.
 * Last, a case draws up to three observations, laws and incompatibilities on the targets `B1` and
 * `B2`, whose links `M1` (i) follows (CORE-22), and puts each anywhere among its steps.
 */

import assert from "node:assert/strict";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import {
  InquiryEngine,
  type CoverDependency,
  type EngineOptions,
  type GroundDependency,
  type IntroducedGround,
  type LocalStatus,
  type M1RefinementRequest,
  type M1Result,
  type StandingRefusalCode,
} from "../src/engine.ts";
import type { Act } from "../src/gate.ts";
import { GuardError, guardOf, type GuardId } from "../src/guards.ts";
import { and, atom, bottom, equiv, exists, flip, forall, implies, or, substituteHandle, type Item, type Polarity } from "../src/syntax.ts";
import type { Rng } from "./differential-states.ts";

/** The verdicts of `ULFormal.Pi.Verdict`, as `pieval` writes them; `linkNotClosed` is Lean's alone. */
export type Verdict =
  | "admitted"
  | "notSubBoundary"
  | "outsideDomains"
  | "undeclaredBoundary"
  | "targetAbsent"
  | "emptyExcision"
  | "outOfSort"
  | "notRefuted"
  | "circular"
  | "foreignHandle"
  | "contingentExcision"
  | "unwitnessedProxy"
  | "unboundCriterion"
  | "linkNotClosed"
  | "targetParents"
  | "evalError";

const VIOLATION: Record<Extract<M1Result, { ok: false }>["violation"], Verdict> = {
  "M1-target-absent": "targetAbsent",
  "M1-empty-excision": "emptyExcision",
  "M2-out-of-sort": "outOfSort",
  "M2-not-refuted": "notRefuted",
  "M1-circular": "circular",
  "M1-foreign-handle": "foreignHandle",
  "M1-contingent-excision": "contingentExcision",
  "M1-unwitnessed-proxy": "unwitnessedProxy",
  "M1-unbound-criterion": "unboundCriterion",
};

/**
 * The kernel's answer to a request: its verdict, the status M2 read when admitted, and its message;
 * for a refusal, the code a standing obligation would carry and the guard that refused.
 */
export type KernelAnswer = {
  readonly verdict: Verdict;
  readonly statusBefore?: LocalStatus;
  readonly message: string;
  readonly code?: StandingRefusalCode;
  readonly guard?: GuardId;
};

/** The code of `StandingRefusalCode` that each refusal verdict of the kernel carries. */
const STANDING_CODE: Partial<Record<Verdict, StandingRefusalCode>> = {
  notSubBoundary: "pre-not-sub-boundary",
  outsideDomains: "pre-outside-domains",
  undeclaredBoundary: "pre-undeclared-boundary",
  targetParents: "pre-target-parents",
  evalError: "evaluation-error",
  ...Object.fromEntries(Object.entries(VIOLATION).map(([code, verdict]) => [verdict, code])),
};

/** The verdict of `ULFormal.Pi.Verdict` that a standing obligation's code names. */
export function standingVerdict(code: StandingRefusalCode): Verdict {
  const found = (Object.entries(STANDING_CODE) as [Verdict, StandingRefusalCode][]).find(([, c]) => c === code);
  assert.ok(found !== undefined, `the standing code ${code} names a verdict`);
  return found[0];
}

/** The variable of the criterion, as `refineBoundary` determines it. */
export function bindVariable(req: M1RefinementRequest): string {
  return req.criterionVariable ?? (req.originalUniversal.kind === "forall" ? req.originalUniversal.variable : "x");
}

/** The criterion instance `δ(h)`, as the kernel builds it. */
export function criterionInstance(req: M1RefinementRequest, h: string): Item {
  return substituteHandle(req.criterionItem, bindVariable(req), h);
}

/**
 * The kernel's verdict on a request. The four refusals before M2 that throw are told by their
 * messages (a target that is not a non-empty sub-boundary, a handle outside `Dom(⊤_B)`, an undeclared
 * boundary, a refinement target with more than one parent); any other throw is an `evalError`.
 */
export function kernelRefine(engine: InquiryEngine, req: M1RefinementRequest): KernelAnswer {
  let result: M1Result;
  try {
    result = engine.refineBoundary(req);
  } catch (error) {
    const message = String(error);
    const verdict: Verdict = /Invalid refinement:/.test(message)
      ? "notSubBoundary"
      : /a handle in no domain of 𝔅\(Σ\)/.test(message)
        ? "outsideDomains"
        : /RefineBoundary names the boundary/.test(message)
          ? "undeclaredBoundary"
          : /has more than one parent, so nothing can be read beside it/.test(message)
            ? "targetParents"
            : "evalError";
    const guard = guardOf(error);
    const code = STANDING_CODE[verdict];
    return { verdict, message, ...(code !== undefined ? { code } : {}), ...(guard !== undefined ? { guard } : {}) };
  }
  if (result.ok) {
    return { verdict: "admitted", statusBefore: result.originalStatusBefore, message: "admitted" };
  }
  const guard = guardOf(result);
  return { verdict: VIOLATION[result.violation], message: result.reason, code: result.violation, ...(guard !== undefined ? { guard } : {}) };
}

/** A Declare: an edit of the boundary system after the inquiry started, which the engine logs as a stage. */
export type DeclareEdit =
  | {
      readonly op: "boundary";
      readonly id: string;
      readonly parents?: readonly string[];
      /** The handles of the parents it keeps; all of them when absent. */
      readonly keep?: readonly string[];
      readonly handles?: readonly HandleSpec[];
      readonly nativeRelations?: readonly string[];
      /** Whether it is declared as a refinement target (CORE-23). */
      readonly refinementTarget?: boolean;
    }
  | { readonly op: "disjoint"; readonly a: string; readonly b: string }
  | { readonly op: "meet"; readonly a: string; readonly b: string; readonly meet: string }
  | { readonly op: "cover"; readonly target: string; readonly cells: readonly string[]; readonly id: string };

export type RefineStep =
  /** An observation, under `id` when given and as `o<n>` otherwise, `n` counting the case's observations from 0. */
  | { readonly kind: "observe"; readonly boundary: string; readonly polarity: Polarity; readonly item: Item; readonly id?: string }
  /** Retract the `n`-th observation of the case, counted from 0 (its identifier is `o<n>`), or the one named. */
  | { readonly kind: "retract"; readonly observation: number | string }
  | { readonly kind: "incompatibility"; readonly boundary: string; readonly left: Item; readonly right: Item; readonly id?: string }
  | { readonly kind: "request"; readonly request: M1RefinementRequest; readonly expect?: Verdict }
  | { readonly kind: "declare"; readonly edit: DeclareEdit }
  | { readonly kind: "witness"; readonly target: string; readonly cells: readonly string[]; readonly id: string }
  | { readonly kind: "collapse"; readonly boundary: string; readonly item: Item; readonly id: string }
  | { readonly kind: "close"; readonly domain: string; readonly id: string }
  /** CloseSlot(domain, item): a slot closure of one universal over `domain`. */
  | { readonly kind: "close-slot"; readonly domain: string; readonly item: Item; readonly id: string }
  | { readonly kind: "withdraw"; readonly id: string }
  /** A theorem recorded as given (`recordTheorem`), on the base observations it names by identifier. */
  | {
      readonly kind: "theorem";
      readonly boundary: string;
      readonly polarity: Polarity;
      readonly item: Item;
      readonly id: string;
      readonly bases: readonly string[];
      readonly grounds: readonly GroundDependency[];
      readonly covers?: readonly CoverDependency[];
    }
  /** A derivation admitted through `admitVerifiedDerivation`, whose guards read the evaluation. */
  | { readonly kind: "derive"; readonly proof: ProofNode; readonly id: string };

export type RefineCase = {
  readonly label: string;
  readonly boundaries: () => BoundarySystem;
  readonly steps: readonly RefineStep[];
  readonly options?: EngineOptions;
};

/** A step's admission verdict: admitted, refused by a guard, or a Retract or Withdraw that named nothing in force. */
export type StepVerdict =
  | { readonly kind: "admitted" }
  | { readonly kind: "refused"; readonly guard: GuardId | undefined; readonly message: string; readonly code?: StandingRefusalCode }
  | { readonly kind: "noop" };

export type RecordedTheoremStep = {
  readonly id: string;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
  readonly bases: readonly string[];
  readonly grounds: readonly GroundDependency[];
  readonly covers: readonly CoverDependency[];
  /** The grounds that its proof introduced itself; none for a theorem recorded as given. */
  readonly introduced: readonly IntroducedGround[];
};

/** An act of an admitted transition, as the engine keeps it, with the stage that it made. */
export type StagedAct = { readonly stage: number; readonly act: Act };

const ADMITTED: StepVerdict = { kind: "admitted" };
const NOOP: StepVerdict = { kind: "noop" };

/** The handle set of Dom(domain), as a key a slot closure keeps from when it was made. */
function handleSet(bs: BoundarySystem, domain: string): string {
  return JSON.stringify(bs.handlesOf(domain).map((h) => h.id).sort());
}

function declare(bs: BoundarySystem, edit: DeclareEdit): void {
  switch (edit.op) {
    case "boundary": {
      const keep = edit.keep;
      bs.defineBoundary(edit.id, {
        ...(edit.parents !== undefined ? { parents: edit.parents } : {}),
        ...(keep !== undefined ? { handleFilter: (h: HandleSpec) => keep.includes(h.id) } : {}),
        ...(edit.handles !== undefined ? { handles: edit.handles } : {}),
        ...(edit.nativeRelations !== undefined ? { nativeRelations: edit.nativeRelations } : {}),
        ...(edit.refinementTarget !== undefined ? { refinementTarget: edit.refinementTarget } : {}),
      });
      return;
    }
    case "disjoint":
      bs.declareDisjoint(edit.a, edit.b);
      return;
    case "meet":
      bs.defineMeet(edit.a, edit.b, edit.meet);
      return;
    case "cover":
      bs.registerCover(edit.target, edit.cells, edit.id);
      return;
  }
}

/** The act of a Declare, with the boundaries it names. */
function declareAct(edit: DeclareEdit): Act {
  switch (edit.op) {
    case "boundary":
      return { kind: "declare-boundary", names: [edit.id, ...(edit.parents ?? [])] };
    case "disjoint":
      return { kind: "declare-disjointness", names: [edit.a, edit.b] };
    case "meet":
      return { kind: "declare-meet", names: [edit.a, edit.b, edit.meet] };
    case "cover":
      return { kind: "declare-cover", names: [edit.target, ...edit.cells] };
  }
}

export type ObservedRecord = {
  readonly baseId: string;
  readonly id: number;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
};

export type AdmittedRefinement = { readonly request: M1RefinementRequest; readonly variable: string };

/** A kernel inquiry built step by step, with what the Lean state description reads. */
export class RefineWorld {
  readonly boundaries: BoundarySystem;
  readonly engine: InquiryEngine;
  readonly observed: ObservedRecord[] = [];
  readonly current = new Set<string>();
  /** The incompatibilities in force, with the identifier each was registered under. */
  readonly incompatibilities: { readonly id: string; readonly boundary: string; readonly left: Item; readonly right: Item }[] = [];
  /** The structural collapses in force. */
  readonly collapses: { readonly id: string; readonly boundary: string; readonly item: Item }[] = [];
  /**
   * The slot closures not withdrawn, with the identifier each was registered under and the handle
   * set of its domain when it was made; the kernel has no reader for them, so `closedSlots` reads
   * them here.
   */
  readonly slotClosures: { readonly id: string; readonly domain: string; readonly item: Item; readonly handles: string }[] = [];
  /**
   * The items Σ tracks besides `⊥`, in the order the transitions named them; a retracted
   * observation's item and a withdrawn constraint's items stay, and a refinement adds none.
   */
  readonly tracked: Item[] = [];
  /**
   * Those of them that an observation, an incompatibility or a collapse named, retracted or withdrawn
   * ones too, each with the boundary it was named on; the items of a theorem are not among them.
   */
  readonly historyOn: { readonly boundary: string; readonly item: Item }[] = [];
  /**
   * The acts of the admitted transitions, in order. The kernel keeps its own and has no reader for them,
   * so the stages that the evidence closed are worked out from these.
   */
  readonly acts: StagedAct[] = [];
  /** What a Withdraw of each constraint, cover or closure not withdrawn does, by its identifier. */
  readonly #withdrawals = new Map<string, Act>();
  readonly theorems: RecordedTheoremStep[] = [];
  readonly refinements: AdmittedRefinement[] = [];

  constructor(boundaries: BoundarySystem, options: EngineOptions = {}) {
    this.boundaries = boundaries;
    this.engine = new InquiryEngine(boundaries, options);
    // A cover registered before the inquiry can be withdrawn in it.
    for (const { id, target, cells } of boundaries.registeredCovers()) {
      this.#withdrawals.set(id, { kind: "withdraw-cover", names: [target, ...cells] });
    }
  }

  /**
   * Apply a step; a request returns the kernel's answer. A refusal of any other step throws as the
   * kernel throws it, except a derivation's, which `attempt` reads.
   */
  apply(step: RefineStep): KernelAnswer | undefined {
    return this.#run(step).answer;
  }

  /** Apply a step and read its admission verdict, with the guard of a refusal, thrown or returned. */
  attempt(step: RefineStep): { readonly verdict: StepVerdict; readonly answer?: KernelAnswer } {
    try {
      return this.#run(step);
    } catch (error) {
      if (error instanceof GuardError) {
        return { verdict: { kind: "refused", guard: error.guard, message: error.message } };
      }
      throw error;
    }
  }

  #run(step: RefineStep): { readonly verdict: StepVerdict; readonly answer?: KernelAnswer } {
    switch (step.kind) {
      case "observe": {
        const id = this.observed.length;
        const baseId = step.id ?? `o${id}`;
        if (step.polarity === "+") {
          this.engine.observePositive(step.boundary, step.item, baseId);
        } else {
          this.engine.observeNegative(step.boundary, step.item, baseId);
        }
        this.observed.push({ baseId, id, boundary: step.boundary, polarity: step.polarity, item: step.item });
        this.current.add(baseId);
        this.#name(step.boundary, step.item);
        this.#act({ kind: step.polarity === "+" ? "observe-positive" : "observe-negative" });
        return { verdict: ADMITTED };
      }
      case "retract": {
        const baseId = typeof step.observation === "number" ? `o${step.observation}` : step.observation;
        if (!this.engine.retract(baseId)) {
          return { verdict: NOOP };
        }
        this.current.delete(baseId);
        this.#act({ kind: "retract" });
        return { verdict: ADMITTED };
      }
      case "incompatibility": {
        const id = this.engine.addIncompatibility(step.boundary, step.left, step.right, step.id);
        this.incompatibilities.push({ id, boundary: step.boundary, left: step.left, right: step.right });
        this.#name(step.boundary, step.left, step.right);
        this.#act({ kind: "constrain-incompatibility" }, id, { kind: "withdraw-incompatibility" });
        return { verdict: ADMITTED };
      }
      case "request": {
        const answer = kernelRefine(this.engine, step.request);
        if (answer.verdict !== "admitted") {
          return { verdict: refusalOf(answer), answer };
        }
        this.refinements.push({ request: step.request, variable: bindVariable(step.request) });
        this.#act({ kind: "refine-boundary" });
        return { verdict: ADMITTED, answer };
      }
      case "declare": {
        declare(this.boundaries, step.edit);
        // Reading the stage here makes the engine record the Declare as a stage of its own now, not at the next transition.
        const act = declareAct(step.edit);
        if (step.edit.op === "cover") {
          this.#act(act, step.edit.id, { kind: "withdraw-cover", ...(act.names !== undefined ? { names: act.names } : {}) });
        } else {
          this.#act(act);
        }
        return { verdict: ADMITTED };
      }
      case "witness": {
        this.engine.witnessCover(step.target, step.cells, step.id);
        const names = [step.target, ...step.cells];
        this.#act({ kind: "witness-cover", names }, step.id, { kind: "withdraw-cover", names });
        return { verdict: ADMITTED };
      }
      case "collapse":
        this.engine.addStructuralCollapse(step.boundary, step.item, step.id);
        this.collapses.push({ id: step.id, boundary: step.boundary, item: step.item });
        this.#name(step.boundary, step.item, implies(step.item, bottom()));
        this.#act({ kind: "constrain-collapse" }, step.id, { kind: "withdraw-collapse" });
        return { verdict: ADMITTED };
      case "close":
        this.engine.closeDomain(step.domain, step.id);
        this.#act({ kind: "close-domain", names: [step.domain] }, step.id, { kind: "withdraw-closure", names: [step.domain] });
        return { verdict: ADMITTED };
      case "close-slot": {
        const id = this.engine.closeSlot(step.domain, step.item, step.id);
        this.slotClosures.push({ id, domain: step.domain, item: step.item, handles: handleSet(this.boundaries, step.domain) });
        this.#act({ kind: "close-slot" }, id, { kind: "withdraw-slot-closure" });
        return { verdict: ADMITTED };
      }
      case "withdraw": {
        if (!this.engine.withdraw(step.id)) {
          return { verdict: NOOP };
        }
        const i = this.incompatibilities.findIndex((c) => c.id === step.id);
        if (i >= 0) {
          this.incompatibilities.splice(i, 1);
        }
        const j = this.collapses.findIndex((c) => c.id === step.id);
        if (j >= 0) {
          this.collapses.splice(j, 1);
        }
        const k = this.slotClosures.findIndex((s) => s.id === step.id);
        if (k >= 0) {
          this.slotClosures.splice(k, 1);
        }
        const act = this.#withdrawals.get(step.id);
        assert.ok(act !== undefined, `the withdrawn "${step.id}" is one that a step of this world made`);
        this.#withdrawals.delete(step.id);
        this.#act(act);
        return { verdict: ADMITTED };
      }
      case "theorem": {
        const covers = step.covers ?? [];
        this.engine.recordTheorem(step.boundary, step.polarity, step.item, step.id, step.bases, step.grounds, covers);
        this.#recordTheorem({ id: step.id, boundary: step.boundary, polarity: step.polarity, item: step.item, bases: step.bases, grounds: step.grounds, covers, introduced: [] });
        return { verdict: ADMITTED };
      }
      case "derive": {
        const result = admitVerifiedDerivation(this.engine, step.proof, step.id);
        if (!result.ok) {
          return { verdict: { kind: "refused", guard: guardOf(result), message: result.reason } };
        }
        this.#recordTheorem({
          id: step.id,
          boundary: result.boundary,
          polarity: result.polarity,
          item: result.item,
          bases: result.requiredBaseIds,
          grounds: result.requiredGrounds,
          covers: result.requiredCovers ?? [],
          introduced: result.introducedGrounds ?? [],
        });
        return { verdict: ADMITTED };
      }
    }
  }

  #recordTheorem(t: RecordedTheoremStep): void {
    this.theorems.push(t);
    this.tracked.push(t.item, ...t.grounds.map((g) => g.item));
    this.#act({ kind: "record-theorem" });
  }

  /** Σ tracks `items`, which an observation or a constraint named on `boundary`. */
  #name(boundary: string, ...items: readonly Item[]): void {
    this.tracked.push(...items);
    this.historyOn.push(...items.map((item) => ({ boundary, item })));
  }

  /** Keep the act of the transition just admitted, and what a Withdraw of `id` will do when it made one to withdraw. */
  #act(act: Act, id?: string, withdrawal?: Act): void {
    this.acts.push({ stage: this.engine.stage, act });
    if (id !== undefined && withdrawal !== undefined) {
      this.#withdrawals.set(id, withdrawal);
    }
  }

  /** The observations in force. */
  inForce(): ObservedRecord[] {
    return this.observed.filter((o) => this.current.has(o.baseId));
  }

  /**
   * The universals of the slot closures in force: those whose domain still has the handle set it
   * had when the closure was made, as the kernel reads C_B (spec/core.md §2 item 7).
   */
  closedSlots(): Item[] {
    return this.slotClosures.filter((s) => s.handles === handleSet(this.boundaries, s.domain)).map((s) => s.item);
  }
}

// ---------------------------------------------------------------- items

const un = (rel: string, h: string): Item => atom(rel, [{ role: "subject", handle: h }]);
const bin = (rel: string, h: string, k: string): Item => atom(rel, [{ role: "subject", handle: h }, { role: "object", handle: k }]);
const region = (rel: string, h: string): Item => atom(rel, [{ role: "subject", handle: h }, { role: "region", handle: "Australia" }]);

function req(
  fromBoundary: string,
  toBoundary: string,
  originalUniversal: Item,
  targetRelation: string,
  criterionItem: Item,
  criterionVariable?: string,
): M1RefinementRequest {
  return { fromBoundary, toBoundary, originalUniversal, targetRelation, criterionItem, ...(criterionVariable !== undefined ? { criterionVariable } : {}) };
}

// ---------------------------------------------------------------- named cases

const SWAN_RELATIONS = ["White", "Black", "Habitat", "FoundInLake7", "TaggedOnTuesday", "IsRegion", "Marked"];

/**
 * `Swan` with the contingent handles `swan_402` and `swan_101` (and `extra`, when given) and the
 * structural `Australia`; `Swan_NonAU` drops `swan_402`, `Swan_NoRegion` drops `Australia`.
 */
function swanSystem(extra: readonly string[] = []): () => BoundarySystem {
  return () => {
    const bs = new BoundarySystem();
    bs.defineBoundary("Swan", {
      nativeRelations: SWAN_RELATIONS,
      handles: [
        { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
        { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
        ...extra.map((id) => ({ id, criterion: "I_Swan(cygnus)", kind: "contingent" as const })),
        { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
      ],
    });
    bs.defineBoundary("Swan_NonAU", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
    bs.defineBoundary("Swan_NoRegion", { parents: ["Swan"], handleFilter: (h) => h.id !== "Australia" });
    return bs;
  };
}

const allWhite = forall("x", "Swan", un("White", "x"));
const toNonAU = (criterion: Item, variable?: string): M1RefinementRequest => req("Swan", "Swan_NonAU", allWhite, "White", criterion, variable);
const proxy = flip(and(un("FoundInLake7", "x"), un("TaggedOnTuesday", "x")));
const law = flip(region("Habitat", "x"));
const obs = (boundary: string, polarity: Polarity, item: Item): RefineStep => ({ kind: "observe", boundary, polarity, item });
const ask = (request: M1RefinementRequest, expect?: Verdict): RefineStep => ({ kind: "request", request, ...(expect !== undefined ? { expect } : {}) });

/** The requests of the specification and the audit rows on M1, each with the kernel's verdict. */
export function namedRefineCases(): RefineCase[] {
  const lake: RefineStep[] = [
    obs("Swan", "-", un("White", "swan_402")),
    obs("Swan", "+", un("FoundInLake7", "swan_402")),
    obs("Swan", "+", un("TaggedOnTuesday", "swan_402")),
  ];
  // repro-top-refinement-handle-kind: `Catalog` declares swan_402 structural, `Swan` contingent, in either order.
  const topKind = (catalogFirst: boolean) => () => {
    const bs = new BoundarySystem();
    const catalog = () => bs.defineBoundary("Catalog", { nativeRelations: ["White"], handles: [{ id: "swan_402", criterion: "I_Catalog", kind: "structural" }] });
    if (catalogFirst) {
      catalog();
    }
    bs.defineBoundary("Swan", {
      nativeRelations: ["White"],
      handles: [
        { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
        { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
      ],
    });
    if (!catalogFirst) {
      catalog();
    }
    bs.defineBoundary("Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
    return bs;
  };
  const allWhiteTop = forall("x", TOP_BOUNDARY, un("White", "x"));
  const registry = (kind: "structural" | "contingent") => () => {
    const bs = swanSystem()();
    bs.defineBoundary("Registry", { handles: [{ id: "tag_7", criterion: "I_Registry", kind }] });
    return bs;
  };
  const markedWhite = obs("Swan", "+", implies(un("Marked", "swan_101"), un("White", "swan_101")));
  return [
    {
      label: "worked example §2, attempts 1 to 3",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "+", allWhite),
        obs("Swan", "-", un("White", "swan_402")),
        ask(toNonAU(flip(un("White", "x"))), "circular"),
        ask(toNonAU(flip(equiv("Swan", "x", "swan_402"))), "contingentExcision"),
        { kind: "retract", observation: 0 },
        obs("Swan", "+", region("Habitat", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        ask(toNonAU(law), "admitted"),
      ],
    },
    {
      label: "Corollary (a): the proxy, refused, then admitted on one more record",
      boundaries: swanSystem(),
      steps: [...lake, ask(toNonAU(proxy), "unwitnessedProxy"), obs("Swan", "-", un("FoundInLake7", "swan_101")), ask(toNonAU(proxy), "admitted")],
    },
    {
      label: "Corollary (b): an honest proxy and the law, both admitted",
      boundaries: swanSystem(),
      steps: [
        ...lake,
        obs("Swan", "-", un("FoundInLake7", "swan_101")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        ask(toNonAU(law), "admitted"),
        ask(toNonAU(proxy), "admitted"),
      ],
    },
    {
      label: "M1(iii): a vacuous excision, a refuted witness, a survivor that witnesses -δ",
      boundaries: () => {
        const bs = swanSystem()();
        bs.defineBoundary("Swan_Empty", { parents: ["Swan"], handleFilter: () => false });
        return bs;
      },
      steps: [
        ...lake,
        ask(req("Swan", "Swan_Empty", allWhite, "White", proxy), "unwitnessedProxy"),
        obs("Swan", "-", un("FoundInLake7", "swan_101")),
        obs("Swan", "-", un("White", "swan_101")),
        ask(toNonAU(proxy), "unwitnessedProxy"),
        { kind: "retract", observation: 4 },
        obs("Swan", "+", un("FoundInLake7", "swan_101")),
        ask(toNonAU(proxy), "unwitnessedProxy"),
      ],
    },
    {
      label: "repro-m1-guard-bypasses (1): a contingent handle named like the template variable",
      boundaries: swanSystem(["x"]),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        ask(toNonAU(law), "admitted"),
      ],
    },
    ...(["contingent", "structural"] as const).map((kind) => ({
      label: `repro-m1-guard-bypasses (2): an ≈_⊤ alias to a ${kind} handle outside Dom(Swan)`,
      boundaries: registry(kind),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs(TOP_BOUNDARY, "+", equiv(TOP_BOUNDARY, "swan_402", "tag_7")),
        obs(TOP_BOUNDARY, "-", equiv(TOP_BOUNDARY, "swan_101", "tag_7")),
        ask(toNonAU(flip(equiv(TOP_BOUNDARY, "x", "tag_7"))), "foreignHandle"),
        ask(toNonAU(flip(equiv(TOP_BOUNDARY, "x", "swan_402"))), "contingentExcision"),
        // Both kinds: the kernel reports the handle it collects first.
        ask(toNonAU(flip(and(equiv(TOP_BOUNDARY, "x", "swan_402"), equiv(TOP_BOUNDARY, "x", "tag_7"))))),
      ],
    })),
    {
      label: "repro-m1-guard-bypasses (3a): ≈ literals reach the target",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "+", implies(equiv("Swan", "swan_101", "Australia"), un("White", "swan_101"))),
        ask(toNonAU(equiv("Swan", "x", "Australia")), "circular"),
        obs("Swan", "+", implies(un("Marked", "swan_101"), equiv("Swan", "swan_101", "Australia"))),
        ask(toNonAU(un("Marked", "x")), "circular"),
      ],
    },
    {
      label: "M1(i): a path through an incompatibility alone",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        { kind: "incompatibility", boundary: "Swan", left: un("Marked", "swan_101"), right: flip(un("White", "swan_101")) },
        ask(toNonAU(un("Marked", "x")), "circular"),
      ],
    },
    {
      label: "repro-m1-guard-bypasses (3b, 3c): quantifier constraints and a doubly negated conditional reach the target",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        markedWhite,
        ask(toNonAU(exists("y", "Swan", flip(bottom()), un("Marked", "x"))), "circular"),
        ask(toNonAU(flip(forall("y", "Swan", bottom(), un("Marked", "x")))), "circular"),
        ask(toNonAU(implies(implies(un("Marked", "x"), bottom()), bottom())), "circular"),
      ],
    },
    ...[true, false].map((catalogFirst) => ({
      label: `repro-top-refinement-handle-kind: a bare tag excision from ⊤_B, Catalog declared ${catalogFirst ? "before" : "after"} Swan`,
      boundaries: topKind(catalogFirst),
      steps: [
        obs(TOP_BOUNDARY, "-", un("White", "swan_402")),
        ask(req(TOP_BOUNDARY, "Rest", allWhiteTop, "White", flip(equiv(TOP_BOUNDARY, "x", "swan_402"))), "contingentExcision"),
      ],
    })),
    {
      label: "repro-refinement-stays-in-collision: a refinement in Collision stays in Collision",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "+", allWhite),
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        ask(toNonAU(law), "admitted"),
      ],
    },
    {
      label: "repro-later-observe-collides: Excluded, admitted, then Observe⁺ of the universal",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        ask(toNonAU(law), "admitted"),
        obs("Swan", "+", allWhite),
      ],
    },
    {
      label: "repro-derived-counterexample-vanishes: a derived counterexample, then an observation that quarantines its premise",
      boundaries: swanSystem(),
      steps: [
        { kind: "incompatibility", boundary: "Swan", left: un("Black", "swan_402"), right: un("White", "swan_402") },
        obs("Swan", "+", un("Black", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        ask(toNonAU(law), "admitted"),
        obs("Swan", "-", un("Black", "swan_402")),
      ],
    },
    {
      label: "repro-refinement-keeps-counterexample: an admitted refinement that keeps the counterexample",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "+", un("IsRegion", "Australia")),
        ask(req("Swan", "Swan_NoRegion", allWhite, "White", flip(un("IsRegion", "x"))), "admitted"),
      ],
    },
    {
      label: "obligations: later evidence against a kept handle, then its retraction",
      boundaries: swanSystem(),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        ask(toNonAU(law), "admitted"),
        { kind: "retract", observation: 2 },
        obs("Swan", "+", region("Habitat", "swan_101")),
        { kind: "retract", observation: 3 },
      ],
    },
    {
      label: "obligations on two kept handles, one withdrawn by Retract",
      boundaries: swanSystem(["swan_7"]),
      steps: [
        obs("Swan", "-", un("White", "swan_402")),
        obs("Swan", "+", region("Habitat", "swan_402")),
        obs("Swan", "-", region("Habitat", "swan_101")),
        ask(toNonAU(law), "admitted"),
        obs("Swan", "+", region("Habitat", "swan_7")),
        obs("Swan", "+", region("Habitat", "Australia")),
        { kind: "retract", observation: 3 },
      ],
    },
  ];
}

// ---------------------------------------------------------------- random cases

const HANDLES = ["h1", "h2", "h3", "h4"] as const;
const RELATIONS = ["P", "Q", "R", "S", "L"];
const SIDE = ["Q", "R", "S"] as const;

type Universal = { readonly item: Item; readonly variable: string; readonly domain: string; readonly body: (h: string) => Item };

export type RefineCaseOptions = {
  /** Draw the later transitions between requests (`laterStep`); without it a seed draws what it drew before the option. */
  readonly later?: boolean;
};

/**
 * A random case on the boundary system described in the header. `label` names it in failures. The
 * universal is usually `∀(x : B) P(x)`, refuted by `-P(w)` on `B`, `C` or `⊤_B`; the target is `P`.
 */
export function randomRefineCase(rng: Rng, label: string, options: RefineCaseOptions = {}): RefineCase {
  const kinds = HANDLES.map(() => (rng.bool(0.5) ? "contingent" : "structural") as "contingent" | "structural");
  const withC = rng.bool(0.3);
  const c1Kind = rng.bool(0.5) ? "contingent" : "structural";
  const k1Kind = rng.bool(0.5) ? "contingent" : "structural";
  const keep1 = rng.subset(HANDLES, 0.65);
  const keep2 = rng.subset(keep1, 0.6);
  const boundaries = (): BoundarySystem => {
    const bs = new BoundarySystem();
    const hs = HANDLES.map((id, i) => ({ id, criterion: "I_B", kind: kinds[i] ?? "structural" }));
    if (withC) {
      bs.defineBoundary("C", { nativeRelations: RELATIONS, handles: [...hs, { id: "c1", criterion: "I_C", kind: c1Kind }] });
      bs.defineBoundary("B", { parents: ["C"], handleFilter: (h) => h.id !== "c1" });
    } else {
      bs.defineBoundary("B", { nativeRelations: RELATIONS, handles: hs });
    }
    bs.defineBoundary("B1", { parents: ["B"], handleFilter: (h) => keep1.includes(h.id as (typeof HANDLES)[number]) });
    bs.defineBoundary("B2", { parents: ["B1"], handleFilter: (h) => keep2.includes(h.id as (typeof HANDLES)[number]) });
    bs.defineBoundary("D", { nativeRelations: RELATIONS, handles: [{ id: "k1", criterion: "I_D", kind: k1Kind }] });
    bs.declareDisjoint(withC ? "C" : "B", "D");
    return bs;
  };
  const domB: readonly string[] = HANDLES;
  const domC: readonly string[] = [...HANDLES, "c1"];
  const domTop: readonly string[] = [...(withC ? domC : domB), "k1"];

  const P = (h: string) => un("P", h);
  const universals: Universal[] = [
    { item: forall("x", "B", P("x")), variable: "x", domain: "B", body: P },
    { item: forall("x", "B", or(P("x"), un("R", "x"))), variable: "x", domain: "B", body: (h) => or(P(h), un("R", h)) },
    { item: forall("x", "B", implies(un("S", "x"), P("x"))), variable: "x", domain: "B", body: (h) => implies(un("S", h), P(h)) },
    ...(withC ? [{ item: forall("x", "C", P("x")), variable: "x", domain: "C", body: P }] : []),
  ];
  const r = rng.next();
  const u: Universal =
    r < 0.07
      ? { item: exists("x", "B", P("x")), variable: "x", domain: "B", body: P }
      : r < 0.12
        ? { item: forall("x", "B", P("x"), un("S", "x")), variable: "x", domain: "B", body: P }
        : rng.next() < 0.7
          ? (universals[0] as Universal)
          : rng.pick(universals);
  const domU = u.domain === "C" ? domC : domB;

  const steps: RefineStep[] = [];
  let observations = 0;
  /** The observations drawn, by the identifier `RefineWorld` gives each, for the theorems of `laterStep`. */
  const drawn: { readonly baseId: string; readonly boundary: string; readonly polarity: Polarity; readonly item: Item }[] = [];
  const observe = (boundary: string, polarity: Polarity, item: Item): void => {
    // Named, so that an observation put before it later on leaves it its number.
    const id = `o${observations}`;
    steps.push({ kind: "observe", boundary, polarity, item, id });
    drawn.push({ baseId: id, boundary, polarity, item });
    observations += 1;
  };
  /** A boundary for an observation that names only handles of `Dom(B)`. */
  const onB = (): string => (rng.bool(0.8) ? "B" : rng.bool(0.5) ? TOP_BOUNDARY : withC ? "C" : "B");
  const sideAtom = (h: string): Item => un(rng.pick(SIDE), h);
  const randomObservation = (): void => {
    const h = rng.pick(domB);
    const k = rng.next();
    const item =
      k < 0.5
        ? sideAtom(h)
        : k < 0.6
          ? flip(sideAtom(h))
          : k < 0.7
            ? P(h)
            : k < 0.85
              ? implies(sideAtom(h), rng.bool(0.6) ? P(h) : sideAtom(h))
              : bin("L", h, rng.pick(domB));
    const polarity: Polarity = k >= 0.7 && k < 0.85 ? "+" : rng.bool(0.5) ? "+" : "-";
    observe(onB(), polarity, item);
  };

  // A counterexample to the universal.
  if (rng.bool(0.85)) {
    const w = rng.pick(domU);
    const boundary = !domB.includes(w) ? "C" : rng.bool(0.75) ? "B" : withC && rng.bool(0.5) ? "C" : TOP_BOUNDARY;
    observe(boundary, "-", u.body(w));
  }
  for (let i = rng.int(1, 5); i > 0; i -= 1) {
    randomObservation();
  }
  for (let i = rng.int(0, 2); i > 0; i -= 1) {
    const h = rng.pick(domB);
    const rels = ["P", ...SIDE];
    const side = (): Item => (rng.bool(0.3) ? flip(un(rng.pick(rels), h)) : un(rng.pick(rels), h));
    steps.push({ kind: "incompatibility", boundary: withC && rng.bool(0.3) ? "C" : "B", left: side(), right: side() });
  }
  if (rng.bool(0.15)) {
    observe("B", "+", u.item);
  }

  // The evidence a criterion needs, for a planted request: +ρ(e) for every excised e, -ρ(s) for a
  // survivor, so that δ = ~ρ(x) binds the domain and has a witness; sometimes one part is left out.
  const plantedTo = rng.bool(0.5) ? "B1" : "B2";
  const kept: readonly string[] = plantedTo === "B1" ? keep1 : keep2;
  const rho = rng.pick(SIDE);
  const planted = rng.bool(0.7);
  let witnesses: readonly string[] = [];
  if (planted) {
    for (const e of domB.filter((h) => !kept.includes(h))) {
      if (!rng.bool(0.1)) {
        observe("B", "+", un(rho, e));
      }
    }
    // The witness: -ρ on every survivor, or on one; sometimes none, or a survivor against it.
    witnesses = kept.length === 0 || rng.bool(0.1) ? [] : rng.bool(0.5) ? kept : [rng.pick(kept)];
    for (const s of witnesses) {
      observe("B", "-", un(rho, s));
    }
    if (kept.length > 0 && rng.bool(0.1)) {
      observe("B", "+", un(rho, rng.pick(kept)));
    }
  }

  const criterion = (v: string, depth: number): Item => {
    const k = rng.next();
    if (depth <= 0 || k < 0.35) {
      const leaf = rng.next();
      return leaf < 0.6
        ? un(rng.pick(SIDE), v)
        : leaf < 0.66
          ? un("P", v)
          : leaf < 0.78
            ? bin("L", v, rng.pick(domTop))
            : leaf < 0.9
              ? equiv(rng.bool(0.7) ? "B" : TOP_BOUNDARY, v, rng.pick(domTop))
              : leaf < 0.97
                ? sideAtom(v)
                : rng.bool(0.5)
                  ? bin("L", v, "zz")
                  : equiv("Nowhere", v, "h1");
    }
    const sub = () => criterion(v, depth - 1);
    return k < 0.5
      ? flip(sub())
      : k < 0.62
        ? and(sub(), sub())
        : k < 0.74
          ? or(sub(), sub())
          : k < 0.86
            ? implies(sub(), sub())
            : k < 0.93
              ? exists("y", "B", flip(bottom()), sub())
              : flip(forall("y", "B", bottom(), sub()));
  };
  const request = (): M1RefinementRequest => {
    if (planted && rng.bool(0.55)) {
      return req("B", plantedTo, u.item, "P", flip(un(rho, u.variable)));
    }
    const k = rng.next();
    const [from, to] =
      k < 0.8
        ? ["B", rng.next() < 0.88 ? rng.pick(["B1", "B2"]) : rng.pick(["B", BOT_BOUNDARY, "D"])]
        : k < 0.88
          ? ["B1", "B2"]
          : k < 0.95 && withC
            ? ["C", "B"]
            : [TOP_BOUNDARY, rng.pick(["B", "B1"])];
    const v = rng.bool(0.15) ? "y" : undefined;
    const q = rng.next();
    const universal =
      q < 0.85 ? u.item : q < 0.93 ? forall("x", "B", un("Q", "x")) : q < 0.97 ? forall("x", "B", bin("L", "x", "zz")) : forall("x", "Nowhere", P("x"));
    const target = rng.next() < 0.88 ? "P" : rng.pick(["Q", "L"]);
    const variable = v ?? (universal.kind === "forall" ? universal.variable : "x");
    return req(from, to, universal, target, criterion(variable, rng.int(0, 2)), v);
  };

  // The later transitions, drawn only under `options.later`. The boundaries they declare: `E` below
  // `B` keeping a random subset of `Dom(B)`; `M`, then `N`, below `B1` and `E`, with `M` registered
  // as the meet `B1 ⊓ E` before `N` is declared, so no meet is ever ambiguous;
  // `F` below `⊤_B` alone, with the new handle `f1`.
  const later = options.later === true;
  const parents = new Map<string, string[]>([
    ["B", [withC ? "C" : TOP_BOUNDARY]],
    ["B1", ["B"]],
    ["B2", ["B1"]],
    ["D", [TOP_BOUNDARY]],
    ...(withC ? [["C", [TOP_BOUNDARY]] as [string, string[]]] : []),
  ]);
  let meetB1E: string | undefined;
  const declaredBelow = (sub: string, sup: string): boolean =>
    sub === sup || sup === TOP_BOUNDARY || (parents.get(sub) ?? []).some((p) => declaredBelow(p, sup));
  /** Whether `sub ⊑ sup` in the system the drawn Declares build, with the refinement the registered meet infers. */
  const below = (sub: string, sup: string): boolean =>
    declaredBelow(sub, sup) ||
    (meetB1E !== undefined && sub !== meetB1E && declaredBelow(sub, "B1") && declaredBelow(sub, "E") && declaredBelow(meetB1E, sup));
  const domains = new Map<string, readonly string[]>([
    ["B", domB],
    ["B1", keep1],
    ["B2", keep2],
  ]);
  const disjoint: string[] = [];
  const withdrawable: string[] = [];
  let fresh = 0;
  const freshId = (prefix: string): string => `${prefix}${(fresh += 1)}`;
  /** The next Declare of the chain `E`, `M`, `B1 ⊓ E = M`, `N`, while one is left. */
  const chainStep = (): (() => void) | undefined => {
    const keepE = domains.get("E");
    if (keepE === undefined) {
      return () => {
        const keep = rng.subset(HANDLES, 0.6);
        domains.set("E", keep);
        parents.set("E", ["B"]);
        steps.push({ kind: "declare", edit: { op: "boundary", id: "E", parents: ["B"], keep } });
      };
    }
    const common = keep1.filter((h) => keepE.includes(h));
    if (!parents.has("M")) {
      return () => {
        domains.set("M", common);
        parents.set("M", ["B1", "E"]);
        steps.push({ kind: "declare", edit: { op: "boundary", id: "M", parents: ["B1", "E"] } });
      };
    }
    if (meetB1E === undefined) {
      return () => {
        meetB1E = "M";
        steps.push({ kind: "declare", edit: { op: "meet", a: "B1", b: "E", meet: "M" } });
      };
    }
    if (!parents.has("N")) {
      return () => {
        domains.set("N", common);
        parents.set("N", ["B1", "E"]);
        steps.push({ kind: "declare", edit: { op: "boundary", id: "N", parents: ["B1", "E"] } });
      };
    }
    return undefined;
  };
  const declareStep = (): void => {
    const chain = chainStep();
    if (chain !== undefined && rng.bool(0.8)) {
      chain();
      return;
    }
    const choices: (() => void)[] = chain !== undefined ? [chain] : [];
    if (!parents.has("F")) {
      choices.push(() => {
        domains.set("F", ["f1"]);
        parents.set("F", [TOP_BOUNDARY]);
        const kind = rng.bool(0.5) ? "contingent" : "structural";
        steps.push({ kind: "declare", edit: { op: "boundary", id: "F", nativeRelations: RELATIONS, handles: [{ id: "f1", criterion: "I_F", kind }] } });
      });
    }
    const pairs = [
      ["E", "F"],
      ["F", "B2"],
      ["F", "D"],
      ["D", "E"],
    ].filter(([a, b]) => parents.has(a as string) && parents.has(b as string) && !disjoint.includes(`${a}|${b}`));
    if (pairs.length > 0) {
      choices.push(() => {
        const [a, b] = rng.pick(pairs) as [string, string];
        disjoint.push(`${a}|${b}`);
        steps.push({ kind: "declare", edit: { op: "disjoint", a, b } });
      });
    }
    choices.push(() => {
      const id = freshId("lv");
      withdrawable.push(id);
      steps.push({ kind: "declare", edit: { op: "cover", target: "B", cells: coverCells(), id } });
    });
    rng.pick(choices)();
  };
  const coverCells = (): string[] => {
    const cells = rng.subset(["B1", "B2", "E", "M", "N"].filter((b) => parents.has(b)), 0.5);
    return cells.length > 0 ? cells : ["B1"];
  };
  /** An observation on a boundary a Declare added, over its domain; on `Dom(B)` when it has none. */
  const laterObservation = (): void => {
    const added = ["E", "M", "N", "F"].filter((b) => (domains.get(b) ?? []).length > 0);
    if (added.length === 0) {
      randomObservation();
      return;
    }
    const b = rng.pick(added);
    const h = rng.pick(domains.get(b) ?? []);
    observe(b, rng.bool(0.5) ? "+" : "-", rng.bool(0.6) ? sideAtom(h) : P(h));
  };
  /**
   * A theorem or a derivation weakening an earlier observation to a boundary below its own. A
   * derivation sometimes names any boundary, which the proof checker refuses unless it lies below.
   * A theorem recorded as given stays below, on the observation's own boundary when the draw named
   * another: `recordTheorem` trusts its caller, and a theorem no derivation gives is not chained
   * (`isChained`), so no valid Σ holds it and Lean's `checkState` refuses the state.
   */
  const theoremStep = (): void => {
    const o = rng.pick(drawn);
    const finer = [...parents.keys()].filter((b) => below(b, o.boundary));
    const to = rng.bool(0.85) && finer.length > 0 ? rng.pick(finer) : rng.pick([...parents.keys()]);
    const id = freshId("lt");
    if (rng.bool(0.5)) {
      const ground = { boundary: o.boundary, polarity: o.polarity, item: o.item };
      const boundary = finer.includes(to) ? to : o.boundary;
      steps.push({ kind: "theorem", boundary, polarity: o.polarity, item: o.item, id, bases: [o.baseId], grounds: [ground] });
    } else {
      const proof: ProofNode = { kind: "live-ground", boundary: o.boundary, polarity: o.polarity, item: o.item, baseId: o.baseId };
      steps.push({ kind: "derive", proof: { kind: "weaken-boundary", toBoundary: to, proof }, id });
    }
  };
  /**
   * A slot closure: the case's universal (a ∀ over `B` when the case's is an ∃) re-domained to a
   * refinement target, now and then to another declared boundary; sometimes with its bound variable
   * renamed, and sometimes with a domain constraint added.
   */
  const slotStep = (): void => {
    const id = freshId("ls");
    withdrawable.push(id);
    const domain = rng.bool(0.8) ? rng.pick(["B1", "B2"]) : rng.pick([...parents.keys()]);
    const base = u.item.kind === "forall" ? u.item : forall("x", "B", P("x"));
    const variable = rng.bool(0.3) ? "z" : u.variable;
    const rename = (part: Item): Item => (variable === u.variable ? part : substituteHandle(part, u.variable, variable));
    const constraint = base.kind === "forall" && base.domainConstraint !== undefined ? rename(base.domainConstraint) : rng.bool(0.15) ? un("S", variable) : undefined;
    const body = base.kind === "forall" ? rename(base.body) : P(variable);
    steps.push({ kind: "close-slot", domain, item: forall(variable, domain, body, constraint), id });
  };
  const laterStep = (): void => {
    const k = rng.next();
    if (k < 0.3) {
      declareStep();
    } else if (k < 0.38) {
      const id = freshId("lw");
      withdrawable.push(id);
      steps.push({ kind: "witness", target: "B", cells: coverCells(), id });
    } else if (k < 0.45) {
      const id = freshId("lc");
      withdrawable.push(id);
      steps.push({ kind: "collapse", boundary: onB(), item: rng.bool(0.7) ? sideAtom(rng.pick(domB)) : P(rng.pick(domB)), id });
    } else if (k < 0.485) {
      const id = freshId("ld");
      withdrawable.push(id);
      steps.push({ kind: "close", domain: rng.pick([...parents.keys()]), id });
    } else if (k < 0.52) {
      slotStep();
    } else if (k < 0.62 && withdrawable.length > 0) {
      steps.push({ kind: "withdraw", id: rng.pick(withdrawable) });
    } else if (k < 0.78 && drawn.length > 0) {
      theoremStep();
    } else if (k < 0.84) {
      const id = freshId("li");
      withdrawable.push(id);
      const h = rng.pick(domB);
      steps.push({ kind: "incompatibility", boundary: "B", left: sideAtom(h), right: rng.bool(0.5) ? P(h) : sideAtom(h), id });
    } else if (k < 0.92) {
      laterObservation();
    } else {
      // A request between boundaries a Declare added, once they are declared.
      const pairs = [
        ["B", "E"],
        ["B1", "M"],
        ["E", "M"],
        ["M", "N"],
        ["B", "F"],
      ].filter(([a, b]) => parents.has(a as string) && parents.has(b as string));
      const [from, to] = (pairs.length > 0 ? rng.pick(pairs) : ["B", "B1"]) as [string, string];
      const universal = rng.bool(0.7) ? u.item : forall("x", from, P("x"));
      steps.push({ kind: "request", request: req(from, to, universal, "P", criterion("x", rng.int(0, 2))) });
    }
  };

  if (later) {
    // Sometimes the whole chain at once, so that `M`, the meet of `B1` and `E`, and `N` are there for
    // the later steps.
    if (rng.bool(0.35)) {
      while (!parents.has("N")) {
        chainStep()?.();
      }
    }
    for (let i = rng.int(1, 3); i > 0; i -= 1) {
      laterStep();
    }
  }
  for (let i = rng.int(2, 4); i > 0; i -= 1) {
    steps.push({ kind: "request", request: request() });
    for (let j = rng.int(0, 2); j > 0; j -= 1) {
      const k = rng.next();
      if (k < 0.3 && observations > 0) {
        steps.push({ kind: "retract", observation: rng.int(0, observations - 1) });
      } else if (k < 0.6 && kept.length > 0) {
        // Evidence against a kept handle: a revision obligation once a planted request is admitted,
        // unless it collides with the handle's witness.
        const unwitnessed = kept.filter((h) => !witnesses.includes(h));
        observe("B", "+", un(rho, rng.pick(unwitnessed.length > 0 && rng.bool(0.8) ? unwitnessed : kept)));
      } else if (k < 0.7) {
        observe("B", "+", u.item);
      } else {
        randomObservation();
      }
    }
    if (later) {
      for (let j = rng.int(1, 3); j > 0; j -= 1) {
        laterStep();
      }
    }
  }
  const targets = ([["B1", keep1], ["B2", keep2]] as const).filter(([, handles]) => handles.length > 0);
  for (let i = targets.length > 0 ? rng.int(0, 3) : 0; i > 0; i -= 1) {
    const [boundary, handles] = rng.pick(targets);
    const h = rng.pick(handles);
    const left = rng.bool(0.5) ? flip(sideAtom(h)) : sideAtom(h);
    const right = rng.bool(0.6) ? P(h) : sideAtom(h);
    const id = `t${i}`;
    const step = rng.pick<RefineStep>([
      { kind: "observe", boundary, polarity: rng.bool(0.5) ? "+" : "-", item: right, id },
      { kind: "observe", boundary, polarity: "+", item: implies(left, right), id },
      { kind: "incompatibility", boundary, left, right: rng.bool(0.5) ? flip(right) : right, id },
    ]);
    steps.splice(rng.int(0, steps.length), 0, step);
  }
  return { label, boundaries, steps };
}

/**
 * A base counterexample to an admitted universal `∀(x : D) A(x)` on `from` that stays in force: an
 * observation `-A(w)` in force, on a boundary of 𝔅(Σ) that `from` refines, for some `w ∈ Dom(D)`,
 * matched by α-class: the premise of `pi_mt7_non_erasure`.
 */
export function baseCounterexample(world: RefineWorld, refinement: AdmittedRefinement, alphaKey: (item: Item) => string): ObservedRecord | undefined {
  const u = refinement.request.originalUniversal;
  if (u.kind !== "forall" || u.domainConstraint !== undefined) {
    return undefined;
  }
  const instances = new Set(world.boundaries.handlesOf(u.domain).map((h) => alphaKey(substituteHandle(u.body, u.variable, h.id))));
  return world
    .inForce()
    .find((o) => o.polarity === "-" && world.boundaries.refines(refinement.request.fromBoundary, o.boundary) && instances.has(alphaKey(o.item)));
}

/**
 * Whether a refusal of the step leaves the case running: a later transition may be refused, as any
 * transition may; a base observation, Retract, incompatibility or request the case names is applied
 * as before, and a refusal of one stops the case.
 */
function mayBeRefused(step: RefineStep): boolean {
  return !(step.kind === "observe" || step.kind === "retract" || step.kind === "incompatibility" || step.kind === "request");
}

/**
 * Apply every step of a case, asserting the verdict a named step expects; `visit` sees each state with
 * the step's verdict. A refused later transition leaves the state as it was.
 */
export function runRefineCase(
  c: RefineCase,
  visit: (world: RefineWorld, step: RefineStep, answer: KernelAnswer | undefined, index: number, verdict: StepVerdict) => void,
): RefineWorld {
  const world = new RefineWorld(c.boundaries(), c.options);
  c.steps.forEach((step, i) => {
    const { verdict, answer } = mayBeRefused(step) ? world.attempt(step) : { verdict: undefined, answer: world.apply(step) };
    if (step.kind === "request" && step.expect !== undefined) {
      assert.equal(answer?.verdict, step.expect, `[${c.label}] step ${i}: the kernel's verdict (${answer?.message ?? ""})`);
    }
    visit(world, step, answer, i, verdict ?? (answer === undefined || answer.verdict === "admitted" ? ADMITTED : refusalOf(answer)));
  });
  return world;
}

function refusalOf(answer: KernelAnswer): StepVerdict {
  return { kind: "refused", guard: answer.guard, message: answer.message, ...(answer.code !== undefined ? { code: answer.code } : {}) };
}
