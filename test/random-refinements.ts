/**
 * Inquiry states built with RefineBoundary requests, for the comparison of the M1 + M2 check of
 * formal/ULFormal/Pi/Refine.lean with the kernel's `refineBoundary` (the refinement suite of
 * test/formal/lean-pi.ts) and for the kernel property test of MT-7 (1)
 * (test/mt7-non-erasure.test.ts).
 *
 * A case is a boundary system and a sequence of steps: base observations, Retract, incompatibilities
 * and RefineBoundary requests. `RefineWorld` applies them to an `InquiryEngine` and keeps what the
 * Lean state description needs: the observations with their identifiers and whether each is in
 * force, the incompatibilities, the items Σ tracks, and the admitted refinements with the variable of
 * each criterion. `kernelRefine` reads the kernel's answer to a request as a verdict of
 * `ULFormal.Pi.Verdict`.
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
 * four requests among later observations and retractions.
 */

import assert from "node:assert/strict";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { InquiryEngine, type LocalStatus, type M1RefinementRequest, type M1Result } from "../src/engine.ts";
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

/** The kernel's answer to a request: its verdict, the status M2 read when admitted, and its message. */
export type KernelAnswer = { readonly verdict: Verdict; readonly statusBefore?: LocalStatus; readonly message: string };

/** The variable of the criterion, as `refineBoundary` determines it. */
export function bindVariable(req: M1RefinementRequest): string {
  return req.criterionVariable ?? (req.originalUniversal.kind === "forall" ? req.originalUniversal.variable : "x");
}

/** The criterion instance `δ(h)`, as the kernel builds it. */
export function criterionInstance(req: M1RefinementRequest, h: string): Item {
  return substituteHandle(req.criterionItem, bindVariable(req), h);
}

/**
 * The kernel's verdict on a request. The three refusals before M2 throw (a target that is not a
 * non-empty sub-boundary, a handle outside `Dom(⊤_B)`, an undeclared boundary); any other throw is
 * an `evalError`, which no comparison expects.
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
          : "evalError";
    return { verdict, message };
  }
  return result.ok
    ? { verdict: "admitted", statusBefore: result.originalStatusBefore, message: "admitted" }
    : { verdict: VIOLATION[result.violation], message: result.reason };
}

export type RefineStep =
  | { readonly kind: "observe"; readonly boundary: string; readonly polarity: Polarity; readonly item: Item }
  /** Retract the `n`-th observation of the case, counted from 0 (its identifier is `o<n>`). */
  | { readonly kind: "retract"; readonly observation: number }
  | { readonly kind: "incompatibility"; readonly boundary: string; readonly left: Item; readonly right: Item }
  | { readonly kind: "request"; readonly request: M1RefinementRequest; readonly expect?: Verdict };

export type RefineCase = { readonly label: string; readonly boundaries: () => BoundarySystem; readonly steps: readonly RefineStep[] };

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
  readonly incompatibilities: { readonly boundary: string; readonly left: Item; readonly right: Item }[] = [];
  /** The items Σ tracks besides `⊥`, in the order the transitions named them. */
  readonly tracked: Item[] = [];
  readonly refinements: AdmittedRefinement[] = [];

  constructor(boundaries: BoundarySystem) {
    this.boundaries = boundaries;
    this.engine = new InquiryEngine(boundaries);
  }

  /** Apply a step; a request returns the kernel's answer. */
  apply(step: RefineStep): KernelAnswer | undefined {
    switch (step.kind) {
      case "observe": {
        const id = this.observed.length;
        const baseId = `o${id}`;
        if (step.polarity === "+") {
          this.engine.observePositive(step.boundary, step.item, baseId);
        } else {
          this.engine.observeNegative(step.boundary, step.item, baseId);
        }
        this.observed.push({ baseId, id, boundary: step.boundary, polarity: step.polarity, item: step.item });
        this.current.add(baseId);
        this.tracked.push(step.item);
        return undefined;
      }
      case "retract": {
        const baseId = `o${step.observation}`;
        if (this.engine.retract(baseId)) {
          this.current.delete(baseId);
        }
        return undefined;
      }
      case "incompatibility":
        this.engine.addIncompatibility(step.boundary, step.left, step.right);
        this.incompatibilities.push({ boundary: step.boundary, left: step.left, right: step.right });
        this.tracked.push(step.left, step.right);
        return undefined;
      case "request": {
        const answer = kernelRefine(this.engine, step.request);
        if (answer.verdict === "admitted") {
          const variable = bindVariable(step.request);
          this.refinements.push({ request: step.request, variable });
          this.tracked.push(step.request.originalUniversal);
          for (const h of this.boundaries.handlesOf(step.request.fromBoundary)) {
            this.tracked.push(criterionInstance(step.request, h.id));
          }
        }
        return answer;
      }
    }
  }

  /** The observations in force. */
  inForce(): ObservedRecord[] {
    return this.observed.filter((o) => this.current.has(o.baseId));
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

/**
 * A random case on the boundary system described in the header. `label` names it in failures. The
 * universal is usually `∀(x : B) P(x)`, refuted by `-P(w)` on `B`, `C` or `⊤_B`; the target is `P`.
 */
export function randomRefineCase(rng: Rng, label: string): RefineCase {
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
  const observe = (boundary: string, polarity: Polarity, item: Item): void => {
    steps.push({ kind: "observe", boundary, polarity, item });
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

/** Apply every step of a case, asserting the verdict a named step expects; `visit` sees each state. */
export function runRefineCase(
  c: RefineCase,
  visit: (world: RefineWorld, step: RefineStep, answer: KernelAnswer | undefined, index: number) => void,
): RefineWorld {
  const world = new RefineWorld(c.boundaries());
  c.steps.forEach((step, i) => {
    const answer = world.apply(step);
    if (step.kind === "request" && step.expect !== undefined) {
      assert.equal(answer?.verdict, step.expect, `[${c.label}] step ${i}: the kernel's verdict (${answer?.message ?? ""})`);
    }
    visit(world, step, answer, i);
  });
  return world;
}
