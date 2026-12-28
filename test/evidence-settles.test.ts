/**
 * CORE-23 (spec/core.md §2 item 7): what the checks of a refinement read as settled, as certain and as
 * possible, shown by their verdicts. Each case builds a small inquiry and asks for a refinement, or
 * reads the obligation on one that stands.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine, type M1RefinementRequest } from "../src/engine.ts";
import { isEvidenceAct, type ActKind } from "../src/gate.ts";
import { GovernedInquiry } from "../src/governed.ts";
import { guardOf } from "../src/guards.ts";
import { and, atom, equiv, flip, forall, implies, itemKey, or, refl, type Item } from "../src/syntax.ts";

type Predicate = (term: string) => Item;
const relation = (name: string): Predicate => (term) => atom(name, [{ role: "arg", handle: term }]);
/** The claim's relation, and the splitting criterion's. */
const A = relation("A");
const M = relation("M");
const W = relation("W");
const Z = relation("Z");
const D1 = atom("D1");
const D2 = atom("D2");
const P = atom("P");
const Q = atom("Q");
const R = atom("R");
const S = atom("S");
const not = flip;

const contingent = (...ids: string[]): HandleSpec[] => ids.map((id) => ({ id, criterion: "I", kind: "contingent" }));
type Below = readonly [id: string, parents: readonly string[], options?: { readonly without?: readonly string[]; readonly marked?: true }];

/** `B` with the handles `c`, `h` and `v`, and the boundaries `below` it. Every relation is native there. */
function regimes(...below: readonly Below[]): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["A", "M", "N", "Q", "W", "Z"], handles: contingent("c", "h", "v") });
  for (const [id, parents, { without = [], marked } = {}] of below) {
    bs.defineBoundary(id, { parents, handleFilter: (h) => !without.includes(h.id), ...(marked === undefined ? {} : { refinementTarget: true }) });
  }
  return bs;
}

const engineOver = (...below: readonly Below[]): InquiryEngine => new InquiryEngine(regimes(...below));

/** The same boundaries declared through the facade, and what its actors can do together. */
function governed(...below: readonly Below[]) {
  const g = new GovernedInquiry({
    policy: { obs: ["observer"], reg: ["registrar"], cl: ["claimant"] },
    boundaries: [{ id: "B", config: { nativeRelations: ["A", "M", "N", "Q", "W", "Z"], handles: contingent("c", "h", "v") } }],
  });
  const reg = g.handleFor("reg");
  for (const [id, parents, { without = [], marked } = {}] of below) {
    if (marked === undefined) {
      reg.declareBoundary(id, { parents, excluded: without });
    } else {
      assert.equal(parents.length, 1, "the facade declares a target with one parent");
      reg.declareRefinementTarget(id, parents[0]!, without);
    }
  }
  return { ...g.handleFor("obs"), ...reg, ...g.handleFor("cl"), g, get stage() { return g.log().at(-1)?.stage ?? 0; } };
}
type Governed = ReturnType<typeof governed>;
type Inquiry = InquiryEngine | Governed;
type Make = (...below: readonly Below[]) => Inquiry;

const registryOf = (e: Inquiry) => ("g" in e ? e : e.boundaries);
const derive = (e: Inquiry, proof: ProofNode, id: string): void => assert.ok(("g" in e ? e.recordTheorem(proof, id) : admitVerifiedDerivation(e, proof, id)).ok);
const obligationsOf = (e: Inquiry): readonly string[] => ("g" in e ? e.g : e.evaluate()).standingObligations().map((o) => o.code);
/** Declares an empty refinement target `E` below `parent`. */
const emptyTarget = (e: Inquiry, parent: string): void =>
  "g" in e ? e.declareRefinementTarget("E", parent, []) : e.boundaries.defineBoundary("E", { parents: [parent], refinementTarget: true });

/** The refinement target of most requests: `T` below `B`, without the counterexample `c`. */
const TARGET: Below = ["T", ["B"], { without: ["c"], marked: true }];

/** Narrows `∀(x : from) body(x)` to `to` by `criterion`. */
const ask = (over: { from?: string; to?: string; body?: Predicate; target?: string; criterion?: Predicate } = {}): M1RefinementRequest => {
  const { from = "B", to = "T", body = A, target = "A", criterion = M } = over;
  return { fromBoundary: from, toBoundary: to, originalUniversal: forall("x", from, body("x")), targetRelation: target, criterionItem: criterion("x"), criterionVariable: "x" };
};
const verdict = (e: Inquiry, request = ask()): string => {
  const r = e.refineBoundary(request);
  return r.ok ? "admitted" : r.violation;
};

/** The criterion holds of `h` and fails of `c`. */
function split(e: Inquiry): void {
  e.observePositive("B", M("h"), "mh");
  e.observeNegative("B", M("c"), "mc");
}

/** Observes on `B` the law `[n : P] -> then`, which reads whether `P` is Live at the stage its own observation makes, and returns that stage. */
function lawOnItsOwnStage(e: Inquiry, then: Item, item: Item = P): number {
  const stage = e.stage + 1;
  e.observePositive("B", implies(refl(1, "B", "+", item, stage), then), `law of ${stage}`);
  return stage;
}

// ---------------------------------------------------------------- the acts of the evidence

function test_a_law_on_the_open_stage_refutes_only_after_an_act_of_the_evidence(): void {
  const e = new InquiryEngine(regimes(TARGET));
  split(e);
  e.observePositive("B", P, "p");
  lawOnItsOwnStage(e, not(A("c")));
  assert.equal(verdict(e), "M2-not-refuted", "the stage is open");
  e.recordTheorem("B", "+", implies(Q, Q), "t");
  assert.equal(verdict(e), "M2-not-refuted", "no act of the evidence came after the stage");
  emptyTarget(e, "B");
  assert.equal(verdict(e), "M2-not-refuted", "a refinement target is no act of the evidence");
  e.observePositive("B", R, "r");
  assert.equal(verdict(e), "admitted");

  // At a later stage the law reads the first one as that later stage had it: what came afterwards closes nothing there.
  const nested = new InquiryEngine(regimes(TARGET));
  split(nested);
  nested.observePositive("B", P, "p");
  lawOnItsOwnStage(nested, S);
  nested.recordTheorem("B", "+", implies(Q, Q), "t");
  nested.observePositive("B", implies(refl(1, "B", "+", S, nested.stage), not(A("c"))), "law");
  assert.ok(nested.evaluate([S]).isLive("B", "+", S), "by now the first stage is closed");
  assert.equal(verdict(nested), "M2-not-refuted");
  nested.observePositive("B", implies(refl(1, "B", "+", S, nested.stage), not(A("c"))), "law 2");
  assert.equal(verdict(nested), "admitted");

  // Through the facade the claimant records a theorem, and the observer closes the stage.
  const g = governed(TARGET);
  split(g);
  plus(g, "B", P);
  lawOnItsOwnStage(g, not(A("c")));
  derive(g, { kind: "or-intro", witness: ground(P), side: "left", other: Q }, "t");
  assert.equal(verdict(g), "M2-not-refuted");
  plus(g, "B", R);
  assert.equal(verdict(g), "admitted");
}

/** What a transition of each kind does, once `prepare` has made what it needs, and the same on the refinement target `T`. */
type Case = { readonly prepare?: (e: InquiryEngine) => void; readonly act: (e: InquiryEngine) => void; readonly closes: boolean; readonly onTarget?: Omit<Case, "closes"> };
const withdraw = (e: InquiryEngine): void => assert.ok(e.withdraw("x"));

/** Every kind of act, and whether it closes a stage. A kind without a row does not compile. */
const ACTS: { readonly [Kind in ActKind]: Case } = {
  "observe-positive": { act: (e) => e.observePositive("T", Q, "x"), closes: true },
  "observe-negative": { act: (e) => e.observeNegative("T", Q, "x"), closes: true },
  retract: { prepare: (e) => e.observePositive("T", Q, "x"), act: (e) => assert.ok(e.retract("x")), closes: true },
  "constrain-incompatibility": { act: (e) => void e.addIncompatibility("T", Q, R, "x"), closes: true },
  "constrain-collapse": { act: (e) => void e.addStructuralCollapse("T", and(Q, R), "x"), closes: true },
  "withdraw-incompatibility": { prepare: (e) => void e.addIncompatibility("T", Q, R, "x"), act: withdraw, closes: true },
  "withdraw-collapse": { prepare: (e) => void e.addStructuralCollapse("T", and(Q, R), "x"), act: withdraw, closes: true },
  "witness-cover": {
    act: (e) => void e.witnessCover("B", ["C1", "C2"], "x"),
    closes: true,
    onTarget: { act: (e) => void e.witnessCover("T", ["T1", "T2"], "x") },
  },
  "withdraw-cover": {
    prepare: (e) => void e.witnessCover("B", ["C1", "C2"], "x"),
    act: withdraw,
    closes: true,
    onTarget: { prepare: (e) => void e.witnessCover("T", ["T1", "T2"], "x"), act: withdraw },
  },
  "close-domain": { act: (e) => void e.closeDomain("C1", "x"), closes: true, onTarget: { act: (e) => void e.closeDomain("T", "x") } },
  "withdraw-closure": {
    prepare: (e) => void e.closeDomain("C1", "x"),
    act: withdraw,
    closes: true,
    onTarget: { prepare: (e) => void e.closeDomain("T", "x"), act: withdraw },
  },
  "declare-boundary": {
    act: (e) => e.boundaries.defineBoundary("D", { parents: ["C1"] }),
    closes: true,
    onTarget: { act: (e) => e.boundaries.defineBoundary("D", { parents: ["B"], refinementTarget: true }) },
  },
  "declare-disjointness": {
    act: (e) => e.boundaries.declareDisjoint("C1", "C2"),
    closes: true,
    onTarget: { act: (e) => e.boundaries.declareDisjoint("T", "C2") },
  },
  "declare-meet": {
    prepare: (e) => e.boundaries.defineBoundary("D", { parents: ["C1", "C2"] }),
    act: (e) => e.boundaries.defineMeet("C1", "C2", "D"),
    closes: true,
    onTarget: { prepare: (e) => e.boundaries.defineBoundary("D", { parents: ["C1", "T"] }), act: (e) => e.boundaries.defineMeet("C1", "T", "D") },
  },
  "declare-cover": {
    act: (e) => void e.boundaries.registerCover("B", ["C1", "C2"], "x"),
    closes: true,
    onTarget: { act: (e) => void e.boundaries.registerCover("T", ["T1", "T2"], "x") },
  },
  "refine-boundary": {
    prepare: (e) => e.observeNegative("B", Z("c"), "x"),
    act: (e) => assert.equal(verdict(e, ask({ body: Z, target: "Z" })), "admitted"),
    closes: false,
  },
  "close-slot": { act: (e) => void e.closeSlot("B", forall("x", "B", Z("x")), "x"), closes: false },
  "withdraw-slot-closure": { prepare: (e) => void e.closeSlot("B", forall("x", "B", Z("x")), "x"), act: withdraw, closes: false },
  "record-theorem": { act: (e) => e.recordTheorem("B", "+", implies(Q, Q), "x"), closes: false },
};

function test_only_the_acts_of_the_list_close_a_stage(): void {
  const after = (label: string, { prepare, act }: Omit<Case, "closes">): string => {
    const e = new InquiryEngine(regimes(TARGET, ["C1", ["B"]], ["C2", ["B"]], ["T1", ["T"]], ["T2", ["T"]]));
    split(e);
    e.observePositive("B", P, "p");
    prepare?.(e);
    const stage = lawOnItsOwnStage(e, not(A("c")));
    assert.equal(verdict(e), "M2-not-refuted", `${label}: before the act`);
    act(e);
    assert.equal(e.stage, stage + 1, `${label}: one transition`);
    return verdict(e);
  };
  for (const [kind, row] of Object.entries(ACTS)) {
    assert.equal(after(kind, row), row.closes ? "admitted" : "M2-not-refuted", kind);
    if (row.onTarget !== undefined) {
      assert.equal(after(`${kind} on a target`, row.onTarget), "M2-not-refuted", `${kind}, which names a refinement target`);
      assert.equal(isEvidenceAct({ kind: kind as ActKind }, new Set()), false, `${kind}, when the act does not tell what it names`);
    }
  }
  assert.deepEqual(
    Object.entries(ACTS).filter(([, row]) => row.onTarget !== undefined).map(([kind]) => kind),
    ["witness-cover", "withdraw-cover", "close-domain", "withdraw-closure", "declare-boundary", "declare-disjointness", "declare-meet", "declare-cover"],
  );
  for (const [answer, act] of [["M2-not-refuted", (e: Governed) => emptyTarget(e, "B")], ["admitted", (e: Governed) => e.declareBoundary("E", { parents: ["B"] })]] as const) {
    const g = governed(TARGET);
    split(g);
    plus(g, "B", P);
    lawOnItsOwnStage(g, not(A("c")));
    act(g);
    assert.equal(verdict(g), answer, "a declaration through the facade");
  }
}

function test_each_edit_in_one_declare_counts_by_itself(): void {
  const e = new InquiryEngine(regimes(TARGET));
  split(e);
  e.observePositive("B", P, "p");
  const stage = lawOnItsOwnStage(e, not(A("c")));
  e.boundaries.defineBoundary("D", { parents: ["T"] });
  assert.equal(verdict(e), "M2-not-refuted", "the edit names a target");
  e.boundaries.defineBoundary("D1", { parents: ["D"], refinementTarget: true });
  e.boundaries.defineBoundary("D2", { parents: ["B"] });
  assert.equal(e.stage, stage + 2, "two edits, one Declare");
  assert.equal(verdict(e), "admitted");
}

// ---------------------------------------------------------------- what M1 reads

const plus = (e: Inquiry, boundary: string, ...items: readonly Item[]): void => items.forEach((it) => e.observePositive(boundary, it, `+${itemKey(it)} on ${boundary}`));
const minus = (e: Inquiry, boundary: string, ...items: readonly Item[]): void => items.forEach((it) => e.observeNegative(boundary, it, `-${itemKey(it)} on ${boundary}`));

/** Makes `item` possible on `boundary` and not certain: it follows from one of two observations that a registered incompatibility sets against each other. */
function doubtful(e: Inquiry, boundary: string, item: Item): void {
  plus(e, boundary, D1, D2, implies(D1, item));
  e.addIncompatibility(boundary, D1, D2);
}

function test_the_witness_counts_only_while_its_instance_is_not_contested(): void {
  /** `h` and `v` are kept, and only `h` can be the witness unless the state says more of `v`. */
  const asked = (state: (e: Inquiry) => void, make: Make): string => {
    const e = make(TARGET, ["B1", ["B"]]);
    minus(e, "B", A("c"), M("c"));
    state(e);
    return verdict(e);
  };
  const states: Readonly<Record<string, readonly [string, (e: Inquiry) => void]>> = {
    "nothing speaks against it": ["admitted", (e) => plus(e, "B", M("h"))],
    "the criterion holds of it possibly": ["M1-unwitnessed-proxy", (e) => doubtful(e, "B", M("h"))],
    "the claim is excluded of it": ["M1-unwitnessed-proxy", (e) => (plus(e, "B", M("h")), minus(e, "B", A("h")))],
    "the claim is possibly excluded of it": ["M1-unwitnessed-proxy", (e) => (plus(e, "B", M("h")), doubtful(e, "B", not(A("h"))))],
    "a conflict below B on the claim of it": ["M1-unwitnessed-proxy", (e) => (plus(e, "B", M("h")), plus(e, "B1", A("h")), minus(e, "B1", A("h")))],
    "a possible conflict below B on the claim of it": ["M1-unwitnessed-proxy", (e) => (plus(e, "B", M("h")), plus(e, "B1", A("h")), doubtful(e, "B1", not(A("h"))))],
    "another kept handle is a witness": ["admitted", (e) => (plus(e, "B", M("h"), M("v")), minus(e, "B", A("h")))],
  };
  for (const [label, [expected, state]] of Object.entries(states)) {
    assert.equal(asked(state, engineOver), expected, label);
    assert.equal(asked(state, governed), expected, `${label}, through the facade`);
  }
}

/** What the request gets with `v` kept and with `v` left out, on a state that says something of the criterion at `v`. The facade answers alike. */
function keptAndLeftOut(state: (e: Inquiry) => void): readonly [kept: string, leftOut: string] {
  const [kept, leftOut] = [["c"], ["c", "v"]].map((without) => {
    const asked = (make: Make): string => {
      const e = make(["T", ["B"], { without, marked: true }]);
      split(e);
      minus(e, "B", A("c"));
      state(e);
      return verdict(e);
    };
    const answer = asked(engineOver);
    assert.equal(asked(governed), answer, "through the facade");
    return answer;
  });
  return [kept!, leftOut!];
}
/** Two observations that a registered incompatibility sets against each other. */
const setAgainst = (e: Inquiry): void => {
  e.addIncompatibility("B", M("v"), P);
  plus(e, "B", M("v"), P);
};

function test_two_observations_that_exclude_each_other_leave_a_handle_undecided(): void {
  const neither = ["M1-unwitnessed-proxy", "M1-unbound-criterion"];
  assert.deepEqual(keptAndLeftOut(setAgainst), neither);
  assert.deepEqual(keptAndLeftOut((e) => plus(e, "B", P, Q, implies(P, M("v")), implies(Q, not(M("v"))))), neither, "two laws, one for each side");

  // When no contingent handle goes there is no witness to ask for, and the kept handle is refused by its own word.
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["A", "M"], handles: [{ id: "c", criterion: "I", kind: "structural" }, ...contingent("h", "v")] });
  bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c", refinementTarget: true });
  const structural = new InquiryEngine(bs);
  minus(structural, "B", A("c"), M("c"));
  setAgainst(structural);
  assert.equal(verdict(structural), "M1-unbound-criterion");

  const later = new InquiryEngine(regimes(TARGET));
  split(later);
  minus(later, "B", A("c"));
  assert.equal(verdict(later), "admitted");
  setAgainst(later);
  assert.deepEqual(later.evaluate().refinementObligations().map((o) => [o.fromBoundary, o.toBoundary, o.handle]), [["B", "T", "v"]]);
}

function test_a_settled_conflict_excuses_a_kept_handle(): void {
  assert.deepEqual(keptAndLeftOut(() => undefined), ["admitted", "M1-unbound-criterion"], "nothing is recorded of it");
  assert.deepEqual(keptAndLeftOut((e) => minus(e, "B", M("v"))), ["M1-unwitnessed-proxy", "admitted"], "the criterion fails of it");
  assert.deepEqual(keptAndLeftOut((e) => (plus(e, "B", M("v")), minus(e, "B", M("v")))), ["admitted", "M1-unbound-criterion"], "observed both ways");
  // What an observation says outright stands against what a law concludes.
  assert.deepEqual(keptAndLeftOut((e) => plus(e, "B", P, implies(P, not(M("v"))), M("v"))), ["admitted", "M1-unbound-criterion"]);
  assert.deepEqual(keptAndLeftOut((e) => (plus(e, "B", P, implies(P, M("v"))), minus(e, "B", M("v")))), ["M1-unwitnessed-proxy", "admitted"]);
}

function test_a_settled_conflict_takes_the_revision_obligation_away(): void {
  const e = refuted();
  assert.equal(verdict(e), "admitted");
  const owed = (): readonly string[] => e.evaluate().refinementObligations().map((o) => o.handle);
  assert.deepEqual(owed(), []);
  minus(e, "B", M("v"));
  assert.deepEqual(owed(), ["v"], "the criterion fails of the kept handle");
  plus(e, "B", M("v"));
  // The record stays, and it is not Live in what is possible: the evidence settles the conflict.
  const { possible } = e.evidenceReading(ask()).sets;
  assert.deepEqual([possible.hasRecord("B", "-", M("v")), possible.isLive("B", "-", M("v"))], [true, false]);
  assert.deepEqual(owed(), [], "observed both ways");
}

/**
 * Item 6 reads what the request needs in what is certain, where the instance of a recorded theorem counts,
 * and not in what is settled, where it does not. No rule grounds the conditional `Z(c) -> P` that the law
 * asks for, so only the theorem of a proof that assumes `Z(c)` draws the conclusion of the law.
 */
function test_what_a_theorem_alone_says_is_enough_for_the_witness_and_for_the_handle_left_out(): void {
  const conditional = implies(Z("c"), P);
  const premise: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "z", antecedent: Z("c"), body: ground(P) };
  for (const make of [engineOver, governed]) {
    const witnessed = make(TARGET);
    minus(witnessed, "B", A("c"), M("c"));
    plus(witnessed, "B", P, implies(conditional, M("h")));
    assert.equal(verdict(witnessed), "M1-unwitnessed-proxy", "nothing says that the criterion holds of a kept handle");
    derive(witnessed, { kind: "implies-elim", conditional: ground(implies(conditional, M("h"))), premise }, "t");
    assert.equal(verdict(witnessed), "admitted");

    const leftOut = make(TARGET);
    minus(leftOut, "B", A("c"));
    plus(leftOut, "B", M("h"), P, implies(conditional, not(M("c"))));
    assert.equal(verdict(leftOut), "M1-unbound-criterion", "nothing says that the criterion fails of the handle left out");
    concludeBy(leftOut, implies(conditional, not(M("c"))), premise);
    assert.equal(verdict(leftOut), "admitted");
  }
}

const ground = (item: Item): ProofNode => ({ kind: "live-ground", boundary: "B", polarity: "+", item });
/** Records as a theorem what `law` denies, by a proof that introduces the condition of `law`. */
function concludeBy(e: Inquiry, law: Item, premise: ProofNode): void {
  derive(e, { kind: "flip-elim", inner: { kind: "implies-elim", conditional: ground(law), premise } }, "t");
}

/** The verdicts before and after `condition` is denied, on a state with the law that `denied` fails under it: with the theorem of a proof that introduces it, and without. */
function beforeAndAfterTheDenial(e: () => Inquiry, condition: Item, premise: ProofNode, denied: Item): Record<"with" | "without", readonly string[]> {
  const asked = (theorem: boolean): readonly string[] => {
    const law = implies(condition, not(denied));
    const state = e();
    plus(state, "B", law);
    if (theorem) {
      concludeBy(state, law, premise);
    }
    const before = verdict(state);
    minus(state, "B", condition);
    return [before, verdict(state)];
  };
  return { with: asked(true), without: asked(false) };
}
function refuted(): InquiryEngine;
function refuted(make: Make): Inquiry;
function refuted(make: Make = engineOver): Inquiry {
  const e = make(TARGET);
  split(e);
  minus(e, "B", A("c"));
  return e;
}

function test_a_record_against_an_introduced_reflection_excuses_no_kept_handle(): void {
  for (const make of [engineOver, governed]) {
    const observed = (): Inquiry => {
      const e = refuted(make);
      plus(e, "B", P);
      return e;
    };
    const condition = refl(1, "B", "+", P, observed().stage);
    assert.deepEqual(beforeAndAfterTheDenial(observed, condition, { kind: "refl-intro", boundary: "B", reflItem: condition }, M("v")), {
      with: ["M1-unwitnessed-proxy", "M1-unwitnessed-proxy"],
      without: ["M1-unwitnessed-proxy", "admitted"],
    });
  }
}

function test_a_record_against_an_introduced_identity_excuses_no_kept_handle(): void {
  const itself = (h: string): readonly [Item, ProofNode] => [equiv("B", h, h), { kind: "equiv-refl", boundary: "B", term: h }];
  for (const make of [engineOver, governed]) {
    assert.deepEqual(beforeAndAfterTheDenial(() => refuted(make), ...itself("v"), M("v")), {
      with: ["M1-unwitnessed-proxy", "M1-unwitnessed-proxy"],
      without: ["M1-unwitnessed-proxy", "admitted"],
    });
    // The same theorem for a request: it is all that refutes the claim.
    const unrefuted = (): Inquiry => {
      const e = make(TARGET);
      split(e);
      return e;
    };
    assert.deepEqual(beforeAndAfterTheDenial(unrefuted, ...itself("c"), A("c")).with, ["admitted", "M2-not-refuted"]);
  }
}

function test_no_reported_status_reads_what_a_proof_introduced(): void {
  const observed = refl(1, "B", "+", P, 1);
  const introduced: readonly (readonly [Item, ProofNode])[] = [
    [observed, { kind: "refl-intro", boundary: "B", reflItem: observed }],
    [equiv("B", "v", "v"), { kind: "equiv-refl", boundary: "B", term: "v" }],
  ];
  for (const [item, proof] of introduced) {
    const bs = regimes(TARGET, ["B1", ["B"]], ["B2", ["B"]]);
    bs.declareDisjoint("B1", "B2");
    const e = new InquiryEngine(bs);
    plus(e, "B", P);
    const law = implies(implies(Z("v"), item), M("h"));
    plus(e, "B1", law);
    // On `B` the proof introduces the item under an assumption; what it shows there holds on `B1` too.
    const conditional: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "z", antecedent: Z("v"), body: proof };
    const onB1: ProofNode = { kind: "weaken-boundary", proof: conditional, toBoundary: "B1" };
    assert.ok(admitVerifiedDerivation(e, { kind: "implies-elim", conditional: { kind: "live-ground", boundary: "B1", polarity: "+", item: law }, premise: onB1 }, "t").ok);
    const read = (): readonly unknown[] => {
      const { certain, possible } = e.evidenceReading(ask()).sets;
      return [certain.isLive("B1", "+", M("h")), possible.isLive("B1", "+", M("h")), e.evaluate([M("h")]).localStatus("B1", M("h"))];
    };
    assert.deepEqual(read(), [true, true, "Grounded"], itemKey(item));
    minus(e, "B2", item);
    assert.deepEqual(read(), [false, true, "Grounded"], `${itemKey(item)}, denied on a boundary that B1 shares nothing with`);
  }
}

// ---------------------------------------------------------------- what M2 reads

const claimOn = (boundary: string, body: Predicate = A): Item => forall("x", boundary, body("x"));

function test_a_claim_does_not_speak_for_its_own_refutation(): void {
  const g = new GovernedInquiry({
    policy: { obs: ["observer"], reg: ["registrar"], cl: ["claimant"] },
    boundaries: [{ id: "B", config: { nativeRelations: ["A", "M", "Z"], handles: contingent("c", "d", "h") } }],
  });
  const [obs, reg, cl] = [g.handleFor("obs"), g.handleFor("reg"), g.handleFor("cl")];
  reg.declareRefinementTarget("T1", "B", ["d"]);
  reg.declareRefinementTarget("T2", "T1", ["c"]);
  obs.observeNegative("B", A("d"), "ad");
  obs.observeNegative("B", M("d"), "md");
  for (const h of ["c", "h"]) {
    obs.observePositive("B", A(h), `a${h}`);
    obs.observePositive("B", M(h), `m${h}`);
  }
  obs.observeNegative("B", Z("c"), "zc");
  obs.observePositive("B", Z("h"), "zh");
  obs.observePositive("T1", implies(claimOn("T1"), not(A("c"))), "law");
  assert.ok(cl.refineBoundary(ask({ to: "T1" })).ok);
  const second = (): string => {
    const r = cl.refineBoundary(ask({ from: "T1", to: "T2", criterion: Z }));
    return r.ok ? "admitted" : r.violation;
  };
  assert.equal(second(), "M2-not-refuted");
  assert.equal(g.status("T1", claimOn("T1")), "Open");
  reg.closeSlot("T1", claimOn("T1"), "slot");
  assert.notEqual(g.status("T1", claimOn("T1")), "Open", "its instances ground the claim now");
  assert.equal(second(), "M2-not-refuted");
}

function test_a_claim_grounded_by_its_own_enumeration_is_refuted_by_what_else_is_recorded(): void {
  const e = new InquiryEngine(regimes(TARGET));
  split(e);
  plus(e, "B", A("c"), A("h"), A("v"));
  e.closeDomain("B");
  assert.equal(verdict(e), "M2-not-refuted");
  plus(e, "B", W("v"), implies(W("v"), not(claimOn("B"))));
  const r = e.refineBoundary(ask());
  assert.deepEqual(r.ok && [r.originalStatusBefore, r.refutedWithoutItsOwnWord], ["Grounded", true]);
  const [entry] = e.evaluate().narrowingProvenanceOf("T", claimOn("T"));
  assert.deepEqual([entry!.standing, entry!.kept, entry!.refutedWithoutItsOwnWord], [[], [], true]);
  // A claim that its status already calls refuted needs no such word.
  const plain = refuted();
  const answer = plain.refineBoundary(ask());
  assert.ok(answer.ok && !("refutedWithoutItsOwnWord" in answer));
  assert.equal("refutedWithoutItsOwnWord" in plain.evaluate().narrowingProvenanceOf("T", claimOn("T"))[0]!, false);

  const g = governed(TARGET);
  split(g);
  plus(g, "B", A("c"), A("h"), A("v"));
  g.closeDomain("B");
  assert.equal(verdict(g), "M2-not-refuted");
  plus(g, "B", W("v"), implies(W("v"), not(claimOn("B"))));
  assert.equal(verdict(g), "admitted");
  assert.equal(g.g.narrowingProvenance("T", claimOn("T"))[0]!.refutedWithoutItsOwnWord, true);
}

function test_a_claim_on_the_cells_of_a_cover_does_not_speak_against_its_refutation(): void {
  // The target lies in a cell, so it leaves the cover witnessed.
  for (const make of [engineOver, governed]) {
    const e = make(["C1", ["B"]], ["C2", ["B"]], ["T", ["C1"], { without: ["c"], marked: true }]);
    split(e);
    e.witnessCover("B", ["C1", "C2"]);
    plus(e, "C1", claimOn("B"));
    plus(e, "C2", claimOn("B"));
    const status = "g" in e ? e.g.status("B", claimOn("B")) : e.evaluate([claimOn("B")]).localStatus("B", claimOn("B"));
    assert.equal(status, "Grounded", "the cells ground the claim");
    assert.equal(verdict(e), "M2-not-refuted");
    plus(e, "B", W("c"), implies(W("c"), not(A("c"))));
    assert.equal(verdict(e), "admitted");
    // Another claim on a cell does speak against it, since what it says is not the claim's own word.
    plus(e, "C1", claimOn("C1"));
    assert.equal(verdict(e), "M2-not-refuted");
  }
}

const White = relation("White");
const Black = relation("Black");
/** "What is black is not white", of every bird. */
const LAW = forall("x", "Birds", implies(Black("x"), not(White("x"))));
/** A law above the swans and the ducks makes the swan `s4` a counterexample; someone claims that all ducks are white, and `d1` is black. */
function swansAndDucks(): InquiryEngine {
  const bs = new BoundarySystem();
  bs.defineBoundary("Birds", { nativeRelations: ["White", "Black", "M"], handles: contingent("s4", "s5", "d1", "d2") });
  const only = (letter: string, but = "") => ({ handleFilter: (h: HandleSpec) => h.id.startsWith(letter) && h.id !== but });
  bs.defineBoundary("Swans", { parents: ["Birds"], ...only("s") });
  bs.defineBoundary("Ducks", { parents: ["Birds"], ...only("d") });
  bs.defineBoundary("T", { parents: ["Swans"], ...only("s", "s4"), refinementTarget: true });
  const e = new InquiryEngine(bs);
  plus(e, "Birds", LAW);
  plus(e, "Swans", M("s5"), Black("s4"));
  minus(e, "Swans", M("s4"));
  plus(e, "Ducks", claimOn("Ducks", White));
  return e;
}
const swans = ask({ from: "Swans", body: White, target: "White" });

function test_another_claim_contests_a_derived_counterexample_until_it_is_observed(): void {
  assert.equal(verdict(swansAndDucks(), swans), "admitted", "no duck is black");
  const e = swansAndDucks();
  plus(e, "Ducks", Black("d1"));
  const r = e.refineBoundary(swans);
  assert.equal(r.ok ? "admitted" : r.violation, "M2-not-refuted");
  // The black duck and the claim about ducks speak against the law, on the ducks.
  assert.match(r.ok ? "" : r.reason, new RegExp(`-${itemKey(LAW).replaceAll(/[\\^$.*+?()[\]{}|]/g, "\\$&")} on "Ducks" contests`));
  minus(e, "Swans", White("s4"));
  assert.equal(verdict(e, swans), "admitted");
}

function test_a_narrowed_claim_contests_a_second_derived_counterexample(): void {
  for (const make of [engineOver, governed]) {
    const e = make(["T1", ["B"], { without: ["c"], marked: true }], ["T2", ["T1"], { without: ["c", "v"], marked: true }]);
    split(e);
    plus(e, "B", forall("x", "B", implies(W("x"), not(A("x")))), W("c"), Z("h"));
    minus(e, "B", Z("c"), Z("v"));
    assert.equal(verdict(e, ask({ to: "T1" })), "admitted");
    plus(e, "T1", claimOn("T1"));
    assert.deepEqual(obligationsOf(e), []);
    plus(e, "T1", W("v"));
    assert.deepEqual(obligationsOf(e), ["M2-not-refuted"]);
    assert.equal(verdict(e, ask({ to: "T2", criterion: Z })), "M2-not-refuted");
    minus(e, "B", A("v"));
    assert.deepEqual(obligationsOf(e), []);
    assert.equal(verdict(e, ask({ to: "T2", criterion: Z })), "admitted");
  }
}

function test_an_observed_counterexample_refutes_while_a_conflict_touches_it(): void {
  const conflicts = { settled: (e: Inquiry) => plus(e, "B", A("c")), possible: (e: Inquiry) => doubtful(e, "B", A("c")) };
  for (const [kind, contest] of Object.entries(conflicts)) {
    const e = refuted();
    contest(e);
    assert.equal(e.evaluate([A("c")]).conflictOf("B", A("c")), kind);
    assert.equal(verdict(e), "admitted", kind);
    const g = refuted(governed);
    contest(g);
    assert.equal(verdict(g), "admitted", `${kind}, through the facade`);
  }
}

function test_the_refusal_of_m2_says_what_is_missing(): void {
  for (const make of [engineOver, governed]) {
    const e = make(TARGET);
    split(e);
    assert.equal(
      answerOf(e),
      'M2-not-refuted: Original claim on "B", reported as "Open", is not refuted: with its own word left out, nothing possible speaks against it.',
    );
  }
  const contested = swansAndDucks();
  plus(contested, "Ducks", Black("d1"));
  assert.equal(
    answerOf(contested, swans),
    'M2-not-refuted: Original claim on "Swans", reported as "Open", is not refuted: with its own word left out, what speaks against it is possible and not certain.' +
      ` The record -${itemKey(claimOn("Swans", White))} on "Swans" is possible and not certain: -${itemKey(LAW)} on "Ducks" contests what it rests on.`,
  );
}

// ---------------------------------------------------------------- the covers and the links that stand

/** `B` covered by `C1` and `C2`, and the target `T` below `C2`, so that it leaves the cover witnessed. */
function covered(make: Make = engineOver): Inquiry {
  const e = make(["C1", ["B"]], ["C2", ["B"]], ["T", ["C2"], { without: ["c"], marked: true }]);
  split(e);
  minus(e, "B", A("c"));
  e.witnessCover("B", ["C1", "C2"], "cells of B");
  return e;
}
/** Declares an empty boundary below `B`, a refinement target or not, that leaves the cover unverified, or refutes it since it is apart from both cells. */
const addEmpty = (e: Inquiry, refinementTarget: boolean, apart: boolean): void => {
  if (refinementTarget) {
    emptyTarget(e, "B");
  } else if ("g" in e) {
    e.declareBoundary("E", { parents: ["B"] });
  } else {
    e.boundaries.defineBoundary("E", { parents: ["B"] });
  }
  for (const cell of apart ? ["C1", "C2"] : []) {
    registryOf(e).declareDisjoint("E", cell);
  }
  if (!("g" in e)) {
    assert.equal(e.boundaries.coverValidity("cells of B").kind, apart ? "invalid" : "unverified");
  }
};
const answerOf = (e: Inquiry, request = ask()): string => {
  const r = e.refineBoundary(request);
  return r.ok ? "admitted" : `${r.violation}: ${r.reason}`;
};

function test_a_criterion_that_fails_on_every_cell_refuses_the_kept_handle(): void {
  const failing = (make?: Make): Inquiry => {
    const e = covered(make);
    minus(e, "C1", M("v"));
    minus(e, "C2", M("v"));
    return e;
  };
  const possibly = 'M1-unwitnessed-proxy: M1(iii) violation: surviving handle "v" in "T" possibly witnesses negation of splitting criterion δ on "B".';
  assert.equal(answerOf(failing()), possibly, "the cover is witnessed");
  for (const [isTarget, apart, make] of [[true, false], [true, true], [false, false], [true, false, governed]] as const) {
    const e = failing(make);
    addEmpty(e, isTarget, apart);
    assert.equal(
      answerOf(e),
      `${possibly} The record -${itemKey(M("v"))} on "B" is possible and not certain: it rests on the cover ["C1","C2"] of "B", which is not witnessed.`,
      `a target: ${isTarget}, apart from the cells: ${apart}`,
    );
  }
  const refutedCover = failing();
  addEmpty(refutedCover, false, true);
  assert.equal(answerOf(refutedCover), "admitted", "a boundary that is no target refutes the cover");
  const throughTheFacade = failing(governed);
  addEmpty(throughTheFacade, false, true);
  assert.equal(answerOf(throughTheFacade), "admitted");
  const oneCell = covered();
  minus(oneCell, "C1", M("v"));
  assert.equal(answerOf(oneCell), "admitted");
}

/** That the links of Σ lead from the criterion to the claim on `T`. */
const LINKED = /^M1-circular: M1\(i\) Non-Circularity violation: the links of Σ lead from /;

function test_a_link_along_a_cover_stays_when_a_target_leaves_it_unverified(): void {
  const links: Readonly<Record<string, (e: Inquiry) => void>> = {
    "a law on one cell": (e) => plus(e, "C1", implies(M("v"), A("v"))),
    // Its proof glues over the cover, so the theorem stands as long as the cover does.
    "a theorem over the cells": (e) => {
      const item = or(M("v"), A("v"));
      const cellProofs = ["C1", "C2"].map((cell) => {
        plus(e, cell, M("v"));
        return { cell, proof: { kind: "or-intro", witness: { kind: "live-ground", boundary: cell, polarity: "+", item: M("v") }, side: "left", other: A("v") } as const };
      });
      derive(e, { kind: "cover-glue", boundary: "B", item, cellProofs }, "t");
    },
  };
  for (const [label, link] of Object.entries(links)) {
    const asked = (empty?: { readonly target: boolean; readonly apart: boolean }, make?: Make): string => {
      const e = covered(make);
      link(e);
      if (empty !== undefined) {
        addEmpty(e, empty.target, empty.apart);
      }
      return answerOf(e);
    };
    assert.match(asked(), LINKED, label);
    assert.match(asked({ target: true, apart: false }), LINKED, `${label}, a target leaves the cover unverified`);
    assert.match(asked({ target: true, apart: true }), LINKED, `${label}, a target refutes it`);
    assert.match(asked({ target: false, apart: false }), LINKED, `${label}, another boundary leaves it unverified`);
    assert.equal(asked({ target: false, apart: true }), "admitted", `${label}, another boundary refutes it`);
    assert.match(asked({ target: true, apart: false }, governed), LINKED, `${label}, through the facade`);
    assert.equal(asked({ target: false, apart: true }, governed), "admitted", `${label}, through the facade`);
  }
  assert.equal(answerOf(covered()), "admitted", "nothing links");
}

function test_a_law_on_the_target_links_a_request_into_that_target(): void {
  const law = implies(M("v"), A("v"));
  const states: Readonly<Record<string, readonly [linked: boolean, state: (e: Inquiry) => void]>> = {
    "no law": [false, () => undefined],
    "a law": [true, (e) => plus(e, "T", law)],
    "a law that is possible and not certain": [true, (e) => doubtful(e, "T", law)],
    "a law that an observation on the target denies": [true, (e) => (plus(e, "T", law), minus(e, "T", law))],
  };
  for (const [label, [linked, state]] of Object.entries(states)) {
    for (const make of [engineOver, governed]) {
      const e = make(TARGET);
      counted(e);
      state(e);
      assert.equal(LINKED.test(answerOf(e)), linked, label);
    }
  }

  // The law reads whether `P` was Live at its own stage, and only what comes after that stage links the
  // criterion to `P`. The links of today count for that stage until the evidence has closed it.
  const e = new InquiryEngine(regimes(TARGET));
  counted(e);
  plus(e, "B", M("v"), P);
  e.observePositive("T", implies(refl(1, "B", "+", P, e.stage + 1), A("v")), "law");
  assert.ok(admitVerifiedDerivation(e, { kind: "or-intro", witness: ground(M("v")), side: "left", other: P }, "t").ok);
  assert.match(answerOf(e), LINKED, "the stage of the law is open");
  plus(e, "B", R);
  assert.equal(answerOf(e), "admitted", "an observation has closed it");
}

// ---------------------------------------------------------------- the refinement targets of a check

const N = relation("N");
/** The criterion splits `h` from `c`, and `c` is observed to be a counterexample to the claim. */
function counted(e: Inquiry): void {
  split(e);
  minus(e, "B", A("c"));
  plus(e, "B", A("h"));
}

const refusedBy = (guard: string) => (error: unknown): boolean => {
  assert.equal(guardOf(error), guard, String(error));
  return true;
};

function test_a_target_with_two_parents_refuses_every_request(): void {
  /** `T` keeps `h` and `v` of `B`, and `Two` lies below `B` and `C`. */
  const two = (parents: readonly string[], marked: boolean, last = true): InquiryEngine => {
    const other: Below = ["Two", parents, marked ? { marked: true } : {}];
    const e = new InquiryEngine(regimes(["C", ["B"]], ...(last ? [TARGET, other] : [other, TARGET])));
    counted(e);
    return e;
  };
  assert.equal(verdict(two(["B", "C"], false)), "admitted", "an ordinary boundary may have two parents");
  assert.equal(verdict(two(["B"], true)), "admitted");
  for (const last of [true, false]) {
    assert.throws(() => two(["B", "C"], true, last).refineBoundary(ask()), refusedBy("G75"), `declared after T: ${last}`);
  }

  // The declaration comes after a narrowing that stands: its verdict and its revision obligations are refused too.
  const e = two(["B"], true);
  assert.equal(verdict(e), "admitted");
  assert.deepEqual(e.evaluate().standingObligations(), []);
  assert.deepEqual(e.evaluate().refinementObligations(), []);
  e.boundaries.defineBoundary("Late", { parents: ["B", "C"], refinementTarget: true });
  assert.deepEqual(e.evaluate().standingObligations().map((o) => o.code), ["pre-target-parents"]);
  assert.throws(() => e.evaluate().refinementObligations(), refusedBy("G75"));
}

function test_the_requests_own_target_counts_as_a_refinement_target(): void {
  const own = (parents: readonly string[], marked: boolean): InquiryEngine => {
    const e = new InquiryEngine(regimes(["C", ["B"]], ["T", parents, { without: ["c"], ...(marked ? { marked: true } : {}) }]));
    counted(e);
    return e;
  };
  for (const marked of [true, false]) {
    assert.throws(() => own(["B", "C"], marked).refineBoundary(ask()), refusedBy("G75"), `marked: ${marked}`);
    assert.equal(verdict(own(["B", "B"], marked)), "admitted", `a parent named twice is one parent, marked: ${marked}`);
  }
  const g = governed(["C", ["B"]], ["T", ["B", "C"], { without: ["c"] }], ["T1", ["B"], { without: ["c"] }]);
  counted(g);
  assert.throws(() => verdict(g), refusedBy("G75"), "an ordinary boundary, declared through the facade");
  assert.equal(verdict(g, ask({ to: "T1" })), "admitted");

  // An act that names it is no act of the evidence, so it closes no stage.
  for (const [named, answer] of [["T", "M2-not-refuted"], ["C", "admitted"]] as const) {
    const e = new InquiryEngine(regimes(["C", ["B"]], ["D", ["B"]], ["T", ["B"], { without: ["c"] }]));
    split(e);
    e.observePositive("B", P, "p");
    lawOnItsOwnStage(e, not(A("c")));
    e.boundaries.declareDisjoint(named, "D");
    assert.equal(verdict(e), answer, `an act that names ${named}`);
  }
}

// ---------------------------------------------------------------- the meets that a request needs

/** `G1` and `G2` below `B`; `D1` and `D2` below `G2`; and `m1` and `m2` below `G1` and one of them each, so that the meet of `G1` and `G2` is ambiguous. */
function pairOver<E extends Inquiry>(make: (...below: readonly Below[]) => E, ...below: Below[]): E {
  const e = make(TARGET, ["G1", ["B"]], ["G2", ["B"]], ["D1", ["G2"]], ["D2", ["G2"]], ["m1", ["G1", "D1"]], ["m2", ["G1", "D2"]], ...below);
  counted(e);
  e.witnessCover("G2", ["D1", "D2"], "cells of G2");
  return e;
}
const twoCandidates = (...below: Below[]): InquiryEngine => pairOver(engineOver, ...below);
const settleMeet = (e: Inquiry): void => registryOf(e).defineMeet("G1", "G2", "m1");

/** `N(v)` on the meet needs `Q(v)` on `G2`, which the cells alone say, and the law on `G1`. */
function cutOverThePair(e: Inquiry): void {
  plus(e, "D1", W("v"));
  plus(e, "D2", W("v"));
  e.observePositive("G1", implies(W("v"), N("v")), "law on G1");
}

/** `P or Q(v)` holds on `G2` by a theorem over its cells, and is denied on `G1`. */
function oppositeOverThePair(e: Inquiry): void {
  const either = or(P, W("v"));
  plus(e, "D1", P);
  plus(e, "D2", P);
  const cellProofs = ["D1", "D2"].map((cell) => ({ cell, proof: { kind: "or-intro", witness: { kind: "live-ground", boundary: cell, polarity: "+", item: P }, side: "left", other: W("v") } as const }));
  derive(e, { kind: "cover-glue", boundary: "G2", item: either, cellProofs }, "either");
  minus(e, "G1", either);
}
const needsTheMeet = (e: Inquiry, pair: RegExp, guard = "G43"): void =>
  assert.throws(() => e.refineBoundary(ask()), (error: unknown) => refusedBy(guard)(error) && pair.test(String(error)));
const G1_AND_G2 = /Ambiguous meet for "(G1" and "G2|G2" and "G1)"/;

function test_a_cut_with_possible_premises_needs_the_meet_of_its_pair(): void {
  const e = twoCandidates();
  cutOverThePair(e);
  // A target below G2 leaves the cover unverified, so the state as it stands has no need of the meet.
  emptyTarget(e, "G2");
  assert.doesNotThrow(() => e.evaluate());
  needsTheMeet(e, G1_AND_G2);
  settleMeet(e);
  assert.equal(verdict(e), "admitted");
}

function test_a_cover_that_only_a_target_refutes_needs_the_meets_of_its_judgment(): void {
  // The cover of B by C1 and C2 is judged at X too, and X meets C1 in j1 or in j2.
  const e = new InquiryEngine(regimes(TARGET, ["C1", ["B"]], ["C2", ["B"]], ["TJ", ["T", "C1"]], ["X", ["B"]], ["j1", ["X", "C1"]], ["j2", ["X", "C1"]]));
  counted(e);
  assert.equal(verdict(new InquiryEngine(e.boundaries)), "M2-not-refuted", "without the cover nothing needs the meet");
  e.boundaries.defineBoundary("E", { parents: ["B"], refinementTarget: true });
  e.boundaries.declareDisjoint("E", "C1");
  e.boundaries.declareDisjoint("E", "C2");
  e.witnessCover("B", ["C1", "C2"], "cells of B");
  assert.doesNotThrow(() => e.evaluate(), "E refutes the cover before the meet is asked");
  needsTheMeet(e, /Ambiguous meet for "(C1" and "X|X" and "C1)"/, "G21");
  e.boundaries.defineMeet("X", "C1", "j1");
  assert.equal(verdict(e), "admitted");
}

function test_opposite_possible_records_need_the_meet_of_their_pair(): void {
  const e = twoCandidates();
  oppositeOverThePair(e);
  emptyTarget(e, "G2");
  assert.doesNotThrow(() => e.evaluate());
  needsTheMeet(e, G1_AND_G2);
  settleMeet(e);
  assert.equal(verdict(e), "admitted");
}

function test_a_target_below_an_ambiguous_pair_answers_no_need_for_its_meet(): void {
  for (const [what, prepare] of [["a Scoped Cut", cutOverThePair], ["opposite records", oppositeOverThePair]] as const) {
    for (const place of ["B", "G1", "G2", "D1", "D2", "m1", "m2"]) {
      const e = twoCandidates();
      prepare(e);
      emptyTarget(e, place);
      needsTheMeet(e, G1_AND_G2);
      settleMeet(e);
      assert.equal(verdict(e), "admitted", `${what}, a target below ${place}`);
    }
    const g = pairOver(governed);
    prepare(g);
    emptyTarget(g, "G2");
    needsTheMeet(g, G1_AND_G2);
    settleMeet(g);
    assert.equal(verdict(g), "admitted", `${what}, through the facade`);
  }
}

function test_m2_reads_the_need_for_a_meet_with_the_rules_of_the_claim(): void {
  for (const counterexample of [true, false]) {
    const e = twoCandidates();
    if (!counterexample) {
      assert.ok(e.retract(`-${itemKey(A("c"))} on B`));
    }
    // Without the claim itself nothing says A(v), which the law on G1 reads.
    const claim = forall("x", "B", A("x"));
    plus(e, "D1", claim);
    plus(e, "D2", claim);
    e.observePositive("G1", implies(A("v"), N("v")), "law on G1");
    emptyTarget(e, "G2");
    assert.doesNotThrow(() => e.evaluate());
    needsTheMeet(e, G1_AND_G2);
    settleMeet(e);
    assert.equal(verdict(e), counterexample ? "admitted" : "M2-not-refuted");
  }

  /** `B` and `G2` lie below `R`, and `G1` below `B`. Where the claim is denied, `G1` says what `G2` denies. */
  const opposite = (claimed: boolean): InquiryEngine => {
    const bs = new BoundarySystem();
    bs.defineBoundary("R", { nativeRelations: ["A", "M"], handles: contingent("c", "h", "v") });
    for (const [id, parents] of [["B", ["R"]], ["G2", ["R"]], ["G1", ["B"]], ["m1", ["G1", "G2"]], ["m2", ["G1", "G2"]]] as const) {
      bs.defineBoundary(id, { parents });
    }
    bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c", refinementTarget: true });
    const e = new InquiryEngine(bs);
    counted(e);
    const claim = forall("x", "B", A("x"));
    if (claimed) {
      plus(e, "B", claim);
    }
    plus(e, "G1", P);
    minus(e, "G2", and(not(claim), P));
    return e;
  };
  assert.throws(() => opposite(false).refineBoundary(ask()), G1_AND_G2);
  // A claim that is observed keeps its denial from being Live, so the pair holds no opposite records. The
  // set that leaves the claim's own rules out holds them, and M2 does not ask for the meet on its account.
  assert.equal(verdict(opposite(true)), "admitted");
}

function test_a_request_is_refused_when_a_stage_it_reads_has_no_evaluation(): void {
  /** The law on `G1` stands at one stage and is retracted after it; `reads` names that stage in a later law. */
  const state = (reads: boolean): InquiryEngine => {
    // The ordinary boundary below G2 leaves its cover unverified, so the stage has an evaluation of its own.
    const e = twoCandidates(["Plain", ["G2"]]);
    plus(e, "B", P);
    cutOverThePair(e);
    assert.doesNotThrow(() => e.evaluate());
    const stage = e.stage;
    assert.ok(e.retract("law on G1"));
    if (reads) {
      e.observePositive("B", implies(refl(1, "B", "+", P, stage), N("c")), "law on that stage");
    }
    return e;
  };
  assert.equal(verdict(state(false)), "admitted", "the present state needs no meet");
  needsTheMeet(state(true), G1_AND_G2);
}

function test_a_request_is_refused_when_the_state_has_no_evaluation(): void {
  const e = twoCandidates();
  cutOverThePair(e);
  assert.throws(() => e.evaluate(), refusedBy("G43"));
  const before = e.stage;
  needsTheMeet(e, G1_AND_G2);
  assert.equal(e.stage, before, "the refused request is no stage");
  settleMeet(e);
  assert.equal(verdict(e), "admitted");

  const g = pairOver(governed);
  cutOverThePair(g);
  const log = g.g.log();
  needsTheMeet(g, G1_AND_G2);
  assert.deepEqual(g.g.log(), log);
  settleMeet(g);
  assert.equal(verdict(g), "admitted");
}


// ---------------------------------------------------------------- the limit of provenance entries

function test_a_request_past_the_limit_of_provenance_entries_is_refused(): void {
  const e = new InquiryEngine(regimes(TARGET));
  split(e);
  plus(e, "B", A("h"));
  for (let i = 0; i < 499; i += 1) {
    e.observeNegative("B", A("c"), `A ${i}`);
    e.observeNegative("B", W("c"), `W ${i}`);
  }
  // The 499 records of each disjunct witness its denial together, 499 * 499 entries, and with the records
  // that is past the limit, as test/engine-program-mutants.test.ts counts it for an evaluation.
  e.observePositive("B", implies(or(A("c"), W("c")), Q), "law");
  const before = e.stage;
  assert.throws(() => e.refineBoundary(ask()), /more than 250000 witnessing entries/);
  assert.equal(e.stage, before, "the refused request is no stage");
}

function test_a_cover_that_needs_an_ambiguous_meet_leaves_only_the_covers_of_identity(): void {
  /**
   * `F` is apart from `B`. A law denies the criterion of the kept handle `v` where `P` was not Live on
   * `F`, and only the cover of `F` says that it was. The cover of `R` needs the meet of `B` and `A1`:
   * `m`, or `m` and `x`. The meet that is registered names `T`, so it goes with the target.
   */
  const inquiry = ({ second = true, wide = true } = {}): InquiryEngine => {
    const bs = new BoundarySystem();
    bs.defineBoundary("R", { nativeRelations: ["A", "M"], handles: contingent("c", "h", "v") });
    for (const id of ["B", "A1", "Y"]) {
      bs.defineBoundary(id, { parents: ["R"] });
    }
    bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c", refinementTarget: true });
    for (const id of second ? ["m", "x"] : ["m"]) {
      bs.defineBoundary(id, { parents: ["T", "A1"] });
    }
    bs.defineMeet("T", "A1", "m");
    bs.declareDisjoint("Y", "B");
    bs.declareDisjoint("Y", "A1");
    bs.defineBoundary("F");
    bs.defineBoundary("F1", { parents: ["F"] });
    bs.defineBoundary("F2", { parents: ["F"] });
    const e = new InquiryEngine(bs);
    counted(e);
    e.witnessCover("F", ["F1", "F2"], "cells of F");
    if (wide) {
      e.witnessCover("R", ["A1", "Y"], "cells of R");
    }
    plus(e, "F1", P);
    plus(e, "F2", P);
    e.observePositive("B", implies(not(refl(1, "F", "+", P, e.stage)), not(M("v"))), "law");
    // A Scoped Cut over the pair of B and A1, and one on F1; and a disjunction on F1.
    plus(e, "A1", P);
    e.observePositive("B", implies(P, Q), "law on B");
    e.observePositive("F1", implies(P, Q), "law on F1");
    e.observePositive("F1", implies(or(P, R), S), "law on a disjunction");
    assert.doesNotThrow(() => e.evaluate());
    return e;
  };
  /** Whether the Scoped Cut of `P` on `minor` and the law on `major` settles. */
  const cutSettles = (e: InquiryEngine, minor: string, major: string): boolean =>
    e.evidenceReading(ask()).rules.some(({ rule, programs, premises }) => rule === "mp" && programs === 3 && premises.some((p) => p.boundary === minor && itemKey(p.item) === itemKey(P)) && premises.some((p) => p.boundary === major && itemKey(p.item) === itemKey(implies(P, Q))));
  for (const options of [{ wide: false }, { second: false }]) {
    assert.equal(verdict(inquiry(options)), "admitted");
  }
  assert.ok(cutSettles(inquiry({ second: false }), "A1", "B"));
  assert.ok(!cutSettles(inquiry({ wide: false }), "A1", "B"), "the Scoped Cut loses its pair");
  assert.ok(cutSettles(inquiry({ wide: false }), "F1", "F1"), "and no other pair");

  // No error: the request reads less as settled, on F too.
  const e = inquiry();
  assert.equal(verdict(e), "M1-unwitnessed-proxy");
  const { sets } = e.evidenceReading(ask());
  assert.deepEqual([sets.settled, sets.certain, sets.possible].map((s) => s.isLive("F", "+", P)), [false, true, true]);
  // The cover of F1 by itself still carries a disjunction there.
  assert.ok(sets.settled.isLive("F1", "+", or(P, R)));
  assert.ok(cutSettles(e, "F1", "F1"));
}

// ---------------------------------------------------------------- what is registered on an order that a target gives

type Registered = {
  readonly below: readonly Below[];
  readonly meets: readonly (readonly [a: string, b: string, meet: string])[];
  readonly covers: readonly (readonly [covered: string, cell: string])[];
};
const NO_C = { without: ["c"] };

/**
 * What the request gets when a theorem gives the criterion of the counterexample `c` while `item` is
 * excluded on `B`: the handle is left out rightly only when the evidence settles what the theorem stands on.
 */
function verdictAgainst({ below, meets, covers }: Registered, item: (e: InquiryEngine) => Item, observed: (e: InquiryEngine, item: Item) => void): string {
  const e = engineOver(TARGET, ["D", ["B"], NO_C], ...below);
  meets.forEach(([a, b, meet]) => e.boundaries.defineMeet(a, b, meet));
  covers.forEach(([covered, cell]) => e.witnessCover(covered, [cell], `${cell} covers ${covered}`));
  split(e);
  minus(e, "B", A("c"));
  const it = item(e);
  observed(e, it);
  e.recordTheorem("B", "+", M("c"), "theorem", [], [{ boundary: "B", polarity: "-", item: it }]);
  return verdict(e);
}

/** `L` lies below `K`, the meet of `T` and `D`, by that meet alone, or because it is declared there. */
const THROUGH_T = ["T", "D"];
const DECLARED = ["K"];

function test_a_cover_on_an_order_that_a_target_gives_settles_nothing(): void {
  // The cover of K by L brings two observations on L to K, where their conjunction is excluded.
  const both = and(P, Q);
  const conflict = (parents: readonly string[]): string =>
    verdictAgainst(
      { below: [["K", ["T", "D"]], ["L", parents]], meets: [["T", "D", "K"], ["K", "L", "L"]], covers: [["K", "L"], ["B", "K"]] },
      () => both,
      (e) => (minus(e, "K", both), plus(e, "L", P, Q)),
    );
  assert.equal(conflict(THROUGH_T), "M1-unbound-criterion");
  assert.equal(conflict(DECLARED), "admitted");

  // The same cover says that P was Live on K at a closed stage, while K and L have a meet of their own.
  const reflected = (parents: readonly string[], covers: Registered["covers"] = [["K", "L"]]): string =>
    verdictAgainst(
      { below: [["K", ["T", "D"]], ["L", parents], ["KL", ["K", "L"]]], meets: [["T", "D", "K"]], covers },
      (e) => (plus(e, "L", P), refl(1, "K", "+", P, e.stage)),
      (e, live) => minus(e, "B", live),
    );
  assert.equal(reflected(THROUGH_T), "M1-unbound-criterion");
  assert.equal(reflected(DECLARED), "admitted");
  assert.equal(reflected(DECLARED, []), "M1-unbound-criterion", "nothing but the cover says so");
}

function test_a_meet_on_an_order_that_a_target_gives_settles_nothing(): void {
  // A Scoped Cut over K and L, on L, makes the second part of a conjunction that is excluded there.
  const both = and(P, Q);
  const asked = (parents: readonly string[]): string =>
    verdictAgainst(
      { below: [["K", ["T", "D"]], ["L", parents]], meets: [["T", "D", "K"], ["K", "L", "L"]], covers: [["B", "L"]] },
      () => both,
      (e) => (minus(e, "L", both), plus(e, "L", P, R), plus(e, "K", implies(R, Q))),
    );
  assert.equal(asked(THROUGH_T), "M1-unbound-criterion");
  assert.equal(asked(DECLARED), "admitted");
}

/** What the request gets when `P` is observed on `D`, and only the cover of `B` by `D` says that `P` was Live on `B` at the closed stage. */
const liveByItsCover = (registered: Registered): string =>
  verdictAgainst(registered, (e) => (plus(e, "D", P), refl(1, "B", "+", P, e.stage)), (e, live) => minus(e, "B", live));
const OTHER_TARGET: Below = ["U", ["B"], { ...NO_C, marked: true }];

function test_a_cover_that_goes_with_an_order_needs_no_meet(): void {
  // Without T and U the pair of L and N has two candidates for its meet, which only the cover of K by L would need.
  const asked = (...covers: Registered["covers"]): string =>
    liveByItsCover({
      below: [OTHER_TARGET, ["K", ["T", "D"]], ["L", ["T", "D"]], ["N", ["K"]], ["Y1", ["U", "N", "L"]], ["Y2", ["U", "N", "L"]]],
      meets: [["T", "D", "K"], ["U", "N", "Y1"]],
      covers,
    });
  assert.equal(asked(["K", "L"], ["B", "D"]), "admitted");
  assert.equal(asked(["B", "D"]), "admitted", "as without the cover of K");
  assert.equal(asked(["K", "L"]), "M1-unbound-criterion", "nothing but the cover of B says so");
}

function test_a_meet_that_goes_with_an_order_gives_none(): void {
  // Without T and U the boundary X lies below T1 and G and not below C, so Y is the one meet of C and V, which the cover of K by C needs.
  const asked = (...covers: Registered["covers"]): string =>
    liveByItsCover({
      below: [OTHER_TARGET, ["G", ["D"]], ["T1", ["T", "D"]], ["K", ["D"]], ["C", ["K"]], ["V", ["K"]], ["L", ["T", "G", "C"]], ["Y", ["U", "C", "V"]], ["X", ["U", "T1", "G", "V"]]],
      meets: [["T", "D", "T1"], ["T1", "G", "L"], ["U", "V", "Y"]],
      covers,
    });
  assert.equal(asked(["K", "C"], ["B", "D"]), "admitted");
  assert.equal(asked(["B", "D"]), "admitted", "as without the cover of K");
  assert.equal(asked(["K", "C"]), "M1-unbound-criterion", "nothing but the cover of B says so");
}

function test_a_cover_that_an_order_left_unverified_settles_without_it(): void {
  // In the whole registry X and C meet in Y. Without T they have no meet, and X lies below K only by the meet of A1 and E, so without that meet C covers K.
  const asked = (parents: readonly string[], ...covers: Registered["covers"]): string =>
    verdictAgainst(
      {
        below: [["A1", ["B"], NO_C], ["G", ["B"], NO_C], ["E", ["T", "D"]], ["K", parents], ["X", ["A1", "E"]], ["C", ["K", "G"]], ["Y", ["X", "G"]]],
        meets: [["T", "D", "E"], ["A1", "E", "K"], ["T", "G", "C"]],
        covers,
      },
      (e) => (plus(e, "C", P), refl(1, "K", "+", P, e.stage)),
      (e, live) => minus(e, "B", live),
    );
  assert.equal(asked(["A1", "T", "D"], ["K", "C"]), "admitted");
  assert.equal(asked(["A1", "E"], ["K", "C"]), "M1-unbound-criterion", "the meet stays, and X lies below K");
  assert.equal(asked(["A1", "T", "D"]), "M1-unbound-criterion", "nothing but the cover says so");
}

function test_a_pair_whose_meet_goes_has_the_meet_that_is_left(): void {
  // Without T and U the pair of A and C meets in V, so the cover of B by A gives one of C by V. The whole registry has that one by U.
  const asked = (parents: readonly string[], ...covers: Registered["covers"]): string =>
    verdictAgainst(
      {
        below: [["A", ["T", "D"]], ["C", parents], ["U", ["C"], { ...NO_C, marked: true }], ["V", ["U", "A"]]],
        meets: [["T", "D", "A"], ["A", "C", "C"]],
        covers: [["B", "A"], ["B", "C"], ...covers],
      },
      (e) => (plus(e, "V", P), refl(1, "B", "+", P, e.stage)),
      (e, live) => minus(e, "B", live),
    );
  assert.equal(asked(["T", "D"], ["C", "U"], ["U", "V"]), "admitted");
  assert.equal(asked(["A"], ["C", "U"], ["U", "V"]), "M1-unbound-criterion", "C was declared below A, so C stays their meet");
  assert.equal(asked(["T", "D"], ["U", "V"]), "M1-unbound-criterion", "the whole registry does not have the cover of C by V");
}

function test_the_boundary_a_request_narrows_from_is_not_left_out(): void {
  /** A law denies the criterion of the kept handle where `P` was not Live on the target `U`, and only the cover of `U` says that it was. `T` lies in a cell. */
  const inquiry = (from: string, make: Make = engineOver): Inquiry => {
    const e = make(["U", ["B"], { marked: true }], ["U1", ["U"]], ["U2", ["U"]], ["T", ["U1"], { without: ["c"], marked: true }]);
    counted(e);
    e.witnessCover("U", ["U1", "U2"], "cells of U");
    plus(e, "U1", P);
    plus(e, "U2", P);
    e.observePositive(from, implies(not(refl(1, "U", "+", P, e.stage)), not(M("v"))), "law");
    return e;
  };
  assert.equal(verdict(inquiry("B")), "M1-unwitnessed-proxy", "U is left out");
  assert.equal(verdict(inquiry("U"), ask({ from: "U" })), "admitted");
  assert.equal(verdict(inquiry("U1"), ask({ from: "U1" })), "admitted", "U lies above U1");
  assert.equal(verdict(inquiry("B", governed)), "M1-unwitnessed-proxy");
  assert.equal(verdict(inquiry("U", governed), ask({ from: "U" })), "admitted");
}

test("CORE-23: a law on the open stage refutes a claim only once an act of the evidence has closed that stage", test_a_law_on_the_open_stage_refutes_only_after_an_act_of_the_evidence);
test("CORE-23: the acts that close a stage are those of the list, and no other kind of transition closes one", test_only_the_acts_of_the_list_close_a_stage);
test("CORE-23: each edit of the registry in one Declare counts by itself", test_each_edit_in_one_declare_counts_by_itself);
test("CORE-23: the witness counts only while the claim's instance there has no exclusion and no conflict among what is possible", test_the_witness_counts_only_while_its_instance_is_not_contested);
test("CORE-23: two observations that a registered incompatibility sets against each other let a handle be neither kept nor left out", test_two_observations_that_exclude_each_other_leave_a_handle_undecided);
test("CORE-23: a conflict that the evidence settles excuses a kept handle", test_a_settled_conflict_excuses_a_kept_handle);
test("CORE-23: a conflict that the evidence settles takes the revision obligation of a kept handle away", test_a_settled_conflict_takes_the_revision_obligation_away);
test("CORE-23: what a recorded theorem alone says is enough for the witness and for the handle that is left out", test_what_a_theorem_alone_says_is_enough_for_the_witness_and_for_the_handle_left_out);
test("CORE-23: a record against a reflection that a proof introduced excuses no kept handle that its theorem speaks against", test_a_record_against_an_introduced_reflection_excuses_no_kept_handle);
test("CORE-23: a record against an identity that a proof introduced excuses no kept handle that its theorem speaks against, and the theorem no longer speaks for a request", test_a_record_against_an_introduced_identity_excuses_no_kept_handle);
test("M2: a claim does not speak for its own refutation, before its slot is closed or after", test_a_claim_does_not_speak_for_its_own_refutation);
test("M2: a claim that only its own enumeration grounds is refuted by what else is recorded, and the answer says so", test_a_claim_grounded_by_its_own_enumeration_is_refuted_by_what_else_is_recorded);
test("M2: a claim recorded on the cells of a cover does not speak against its refutation", test_a_claim_on_the_cells_of_a_cover_does_not_speak_against_its_refutation);
test("M2: another claim that contests a derived counterexample keeps the claim from being narrowed until the counterexample is observed", test_another_claim_contests_a_derived_counterexample_until_it_is_observed);
test("M2: a narrowed claim on record contests a second derived counterexample until it is observed", test_a_narrowed_claim_contests_a_second_derived_counterexample);
test("M2: a counterexample that is observed refutes the claim while a conflict touches it", test_an_observed_counterexample_refutes_while_a_conflict_touches_it);
test("M2: the refusal says whether nothing stands against the claim or another record contests what does", test_the_refusal_of_m2_says_what_is_missing);
test("CORE-23: no reported status reads what the proof of a theorem introduced", test_no_reported_status_reads_what_a_proof_introduced);
test("CORE-23: a criterion that fails on every cell of a cover refuses the kept handle while the cover may hold, and the message names the cover", test_a_criterion_that_fails_on_every_cell_refuses_the_kept_handle);
test("CORE-23: a link along a cover stays when a refinement target leaves the cover unverified", test_a_link_along_a_cover_stays_when_a_target_leaves_it_unverified);
test("CORE-23: a law recorded on the target links the criterion to the claim of a request into that target", test_a_law_on_the_target_links_a_request_into_that_target);
test("CORE-23: while a refinement target has more than one parent, every request and every standing verdict is refused", test_a_target_with_two_parents_refuses_every_request);
test("CORE-23: the boundary a request asks to refine to counts as a refinement target, declared as one or not", test_the_requests_own_target_counts_as_a_refinement_target);
test("CORE-23: a Scoped Cut whose premises are possible needs the meet of its pair, and registering the meet answers the need", test_a_cut_with_possible_premises_needs_the_meet_of_its_pair);
test("CORE-23: a cover that only a refinement target refutes still needs the meets of its judgment", test_a_cover_that_only_a_target_refutes_needs_the_meets_of_its_judgment);
test("CORE-23: opposite records that are possible on an ambiguous pair need its meet", test_opposite_possible_records_need_the_meet_of_their_pair);
test("CORE-23: a refinement target below an ambiguous pair answers no need for its meet", test_a_target_below_an_ambiguous_pair_answers_no_need_for_its_meet);
test("CORE-23: a cover with a cell that refines what it covers only through a refinement target settles nothing", test_a_cover_on_an_order_that_a_target_gives_settles_nothing);
test("CORE-23: a meet that refines its pair only through a refinement target licenses no Scoped Cut that settles", test_a_meet_on_an_order_that_a_target_gives_settles_nothing);
test("CORE-23: a cover that goes with an order needs no meet, and the other covers settle as they do without it", test_a_cover_that_goes_with_an_order_needs_no_meet);
test("CORE-23: a meet that goes with an order puts no boundary below another, and a pair that has one meet without it keeps that", test_a_meet_that_goes_with_an_order_gives_none);
test("CORE-23: a cover that an order leaves unverified settles where the order goes with a refinement target", test_a_cover_that_an_order_left_unverified_settles_without_it);
test("CORE-23: a pair whose meet goes with an order has the meet that is left, and a cover by it counts where the whole registry has it too", test_a_pair_whose_meet_goes_has_the_meet_that_is_left);
test("CORE-23: M2 reads the need for a meet with the rules that conclude the claim", test_m2_reads_the_need_for_a_meet_with_the_rules_of_the_claim);
test("CORE-23: a request is refused when a stage that its programs read has no evaluation", test_a_request_is_refused_when_a_stage_it_reads_has_no_evaluation);
test("CORE-23: a request is refused when the state as it stands has no evaluation", test_a_request_is_refused_when_the_state_has_no_evaluation);
test("CORE-23: a request on a state past the limit of provenance entries is refused and recorded nowhere", test_a_request_past_the_limit_of_provenance_entries_is_refused);
test("CORE-23: while a cover needs a meet that is ambiguous without the refinement targets, only the covers of Identity settle anything", test_a_cover_that_needs_an_ambiguous_meet_leaves_only_the_covers_of_identity);
test("CORE-23: the boundary a request narrows from and those above it are not left out, though they are refinement targets", test_the_boundary_a_request_narrows_from_is_not_left_out);
