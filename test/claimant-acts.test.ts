/**
 * CORE-23 item 9 (spec/core.md §2 item 7): what an act of the claimant can change in the answer to a
 * request. A theorem, a refinement, a slot closure, its withdrawal, and a refinement target that carries
 * no record, that nothing names and that adds no handle to Dom(⊤_B) are replaced, in a copy of the
 * inquiry, by acts that say nothing, so that every stage keeps its number. What is possible in the copy,
 * and every link, is possible in the inquiry; and every rule that speaks there and not in the copy is one
 * that item 9 names.
 *
 * Seeded and configurable: UL_FUZZ_MULTIPLIER scales the number of states, UL_FUZZ_SEED replays one.
 * Half of the states of a plain run are in test/claimant-acts-rest.test.ts.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { TOP_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine, type M1RefinementRequest } from "../src/engine.ts";
import { GovernedInquiry } from "../src/governed.ts";
import { atom, exists, flip, forall, refl, type Item, type Polarity } from "../src/syntax.ts";
import { against, APART, checkRandomStates, compared, contingent, play, statesOf, verdictOf, type RandomState, type Transition } from "./claimant-acts-cases.ts";

// ---------------------------------------------------------------- a target and Dom(⊤_B)

const claimAt = (h: string): Item => atom("F", [{ role: "arg", handle: h }]);
const seen = (h: string, by: string): Item => atom("S", [{ role: "arg", handle: h }, { role: "by", handle: by }]);
/** Somebody anywhere has seen `h`: a criterion that quantifies over Dom(⊤_B). */
const seenBySomebody = (h: string): Item => exists("y", TOP_BOUNDARY, seen(h, "y"));

/** `B` with the handles `u`, `v` and `w`, and `T`, which leaves `u` out. */
function birds(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["F", "S"], handles: contingent("u", "v", "w") });
  bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "u", refinementTarget: true });
  return bs;
}

type Observer = Pick<InquiryEngine, "observePositive" | "observeNegative">;

/** `u` counts against the claim and nobody has seen it; `u` has seen `w`; and nobody of `B` has seen `v`. */
function observations(o: Observer): void {
  o.observeNegative("B", claimAt("u"), "claim");
  o.observeNegative("B", seenBySomebody("u"), "unseen");
  o.observePositive("B", seen("w", "u"), "seen");
  for (const y of ["u", "v", "w"]) {
    o.observeNegative("B", seen("v", y), `v by ${y}`);
  }
}

const narrowing = (criterionItem: Item): M1RefinementRequest => ({
  fromBoundary: "B",
  toBoundary: "T",
  originalUniversal: forall("x", "B", claimAt("x")),
  targetRelation: "F",
  criterionItem,
});
const answerTo = (e: Pick<InquiryEngine, "refineBoundary">, criterion: Item): string => {
  const r = e.refineBoundary(narrowing(criterion));
  return r.ok ? "admitted" : r.violation;
};

/** The answer to the request once ⊤_B is closed and `handles` are what a target declared after that lists, and whether the closure is in force. */
function afterATarget(handles: readonly HandleSpec[] | undefined): readonly [answer: string, closed: boolean] {
  const bs = birds();
  const e = new InquiryEngine(bs);
  observations(e);
  e.closeDomain(TOP_BOUNDARY, "all");
  if (handles !== undefined) {
    bs.defineBoundary("T0", { handles, refinementTarget: true });
  }
  return [answerTo(e, seenBySomebody("x")), e.isDomainClosed(TOP_BOUNDARY)];
}

function test_a_target_that_adds_a_handle_to_the_top_domain_ends_a_closure_of_it(): void {
  assert.deepEqual(afterATarget(undefined), ["M1-unwitnessed-proxy", true], "the closure gives -δ(v)");
  assert.deepEqual(afterATarget(contingent("z")), ["admitted", false]);
}

function test_a_target_that_lists_handles_that_are_there_changes_no_answer(): void {
  const without = afterATarget(undefined);
  assert.deepEqual(without, ["M1-unwitnessed-proxy", true]);
  for (const ids of [[], ["u"], ["v"], ["u", "v", "w"]]) {
    assert.deepEqual(afterATarget(contingent(...ids)), without, `lists ${ids.join(", ") || "nothing"}`);
  }
}

function test_what_a_declaration_added_counts_though_another_boundary_has_the_handle_later(): void {
  /** The criterion reads the stage after the target and before the ordinary boundary `C`, which has `z` too. */
  const answer = (listed: readonly string[]): readonly [answer: string, closed: boolean] => {
    const bs = birds();
    const e = new InquiryEngine(bs);
    observations(e);
    e.closeDomain(TOP_BOUNDARY, "all");
    bs.defineBoundary("T0", { handles: contingent(...listed), refinementTarget: true });
    const stage = e.stage;
    bs.defineBoundary("C", { handles: contingent("z") });
    return [answerTo(e, flip(refl(1, "B", "-", seenBySomebody("x"), stage))), e.isDomainClosed(TOP_BOUNDARY)];
  };
  assert.deepEqual(answer([]), ["M1-unwitnessed-proxy", false]);
  assert.deepEqual(answer(["z"]), ["admitted", false]);
}

function test_a_target_declared_through_the_facade_changes_no_answer(): void {
  /** The answer to the claimant once the registrar has closed ⊤_B and then declared the target `T0` as `declared` says. */
  const answer = (declared?: readonly [parent: string, excluded: readonly string[]]): string => {
    const inquiry = new GovernedInquiry({
      policy: { registry: ["registrar"], field: ["observer"], author: ["claimant"] },
      boundaries: [{ id: "B", config: { nativeRelations: ["F", "S"], handles: contingent("u", "v", "w") } }],
    });
    const registrar = inquiry.handleFor("registry");
    registrar.declareRefinementTarget("T", "B", ["u"]);
    observations(inquiry.handleFor("field"));
    registrar.closeDomain(TOP_BOUNDARY, "all");
    if (declared !== undefined) {
      registrar.declareRefinementTarget("T0", ...declared);
    }
    return answerTo(inquiry.handleFor("author"), seenBySomebody("x"));
  };
  assert.equal(answer(), "M1-unwitnessed-proxy");
  assert.equal(answer([TOP_BOUNDARY, []]), "M1-unwitnessed-proxy");
  assert.equal(answer(["B", ["u"]]), "M1-unwitnessed-proxy");
}

// ---------------------------------------------------------------- random states

function test_an_act_of_the_claimant_turns_no_refusal_into_an_admission(): void {
  assert.deepEqual(checkRandomStates("the first"), statesOf("the first", process.env).seeds, "every state of this file is compared");
}

// ---------------------------------------------------------------- states written out

const about = (name: string, handle: string): Item => atom(name, [{ role: "arg", handle }]);
/** The splitting criterion of the request, written δ in the identifiers of the observations. */
const G = (h: string): Item => about("G", h);
/** What the reflections below judge, and what the theorems that say nothing of the request rest on. */
const J = about("J", "a");
const X = about("X", "a");
/** The handles of `B`: the request keeps `a` and `c` and leaves out `b`. */
const OF_B: readonly HandleSpec[] = [{ id: "a", criterion: "I", kind: "structural" }, ...contingent("c", "b")];
const KEPT = OF_B.filter(({ id }) => id !== "b");
const ASKED: M1RefinementRequest = {
  fromBoundary: "B",
  toBoundary: "P",
  originalUniversal: forall("x", "B", about("F", "x")),
  targetRelation: "F",
  criterionItem: G("x"),
  criterionVariable: "x",
};

const observed = (boundary: string, polarity: Polarity, item: Item, id: string): Transition => ({ kind: "observe", boundary, polarity, item, id });
/** A theorem that says `item` on `B` while `ground` is Live there. */
const theorem = (id: string, polarity: Polarity, item: Item, ground: Item): Transition =>
  ({ kind: "theorem", boundary: "B", polarity, item, id, bases: [], grounds: [{ boundary: "B", polarity: "+", item: ground }] });
/** What the evidence says for the request, in this order. */
const [HOLDS_OF_A, HOLDS_OF_C, FAILS_OF_B, REFUTES, BESIDE] = [
  observed("B", "+", G("a"), "+δ(a)"),
  observed("B", "+", G("c"), "+δ(c)"),
  observed("B", "-", G("b"), "-δ(b)"),
  observed("B", "-", about("F", "b"), "the claim fails of b"),
  observed("B", "+", X, "X"),
] as const;
const NARROWED: Transition = { kind: "target", id: "P", parents: ["B"], without: ["b"], handles: [] };
/** An ordinary boundary below `P` and `T1`, so that nothing sets the two apart. */
const BELOW_BOTH: Transition = { kind: "declare", edit: { op: "boundary", id: "K", parents: ["P", "T1"], keep: KEPT.map(({ id }) => id) } };
const BESIDE_THE_REQUEST = theorem("beside", "+", about("X", "c"), X);

type Written = {
  /** Whether `B` is covered by the refinement target `T1` alone, which the request leaves out. */
  readonly covered: boolean;
  readonly transitions: readonly Transition[];
  readonly answer: string;
  /** The acts of the claimant that the comparison replaces. */
  readonly acts: readonly string[];
};

/** Stage 1 is the slot closure that `play` begins with, and each transition makes the next one. */
const WRITTEN: Readonly<Record<string, Written>> = {
  "the evidence says all that the request needs": {
    covered: false,
    transitions: [HOLDS_OF_A, HOLDS_OF_C, FAILS_OF_B, REFUTES, BESIDE, BESIDE_THE_REQUEST, NARROWED],
    answer: "admitted",
    acts: ["beside"],
  },
  // The closure of the slot would let the claim follow from its instances. It is withdrawn, so the enumeration speaks for nothing.
  "a slot that is closed and opened again": {
    covered: false,
    transitions: [
      HOLDS_OF_A, HOLDS_OF_C, FAILS_OF_B, REFUTES, BESIDE,
      { kind: "close-slot", domain: "B", item: ASKED.originalUniversal, id: "slot" },
      { kind: "withdraw", id: "slot" },
      NARROWED,
    ],
    answer: "admitted",
    acts: ["slot", "slot"],
  },
  // Item 4: ±[n: J] speaks for nothing while no act of the evidence came at stage n or later. Only the theorem
  // says -δ(b), from +[6: J], and after stage 6 there are the theorem and the target of the request.
  "a theorem on a value of a stage that the evidence has not closed": {
    covered: false,
    transitions: [observed("B", "+", J, "J"), HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE, theorem("on J", "-", G("b"), refl(1, "B", "+", J, 6)), NARROWED],
    answer: "M1-unbound-criterion",
    acts: ["on J"],
  },
  // The same with one observation later: J was settled at stage 6, so its value is certain, and so is -δ(b).
  "a theorem on a value of a stage that the evidence has closed": {
    covered: false,
    transitions: [observed("B", "+", J, "J"), HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE, theorem("on J", "-", G("b"), refl(1, "B", "+", J, 6)), observed("B", "+", about("X", "b"), "later"), NARROWED],
    answer: "admitted",
    acts: ["on J"],
  },
  // Nothing says J, so it is not possible at stage 5, but -[5: J] speaks for nothing: only the theorem and the
  // target of the request come at that stage or later.
  "a theorem on a value denied of a stage that the evidence has not closed": {
    covered: false,
    transitions: [HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE, theorem("on J", "-", G("b"), flip(refl(1, "B", "+", J, 5))), NARROWED],
    answer: "M1-unbound-criterion",
    acts: ["on J"],
  },
  // The same with one observation later, which closes stage 5.
  "a theorem on a value denied of a stage that the evidence has closed": {
    covered: false,
    transitions: [HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE, theorem("on J", "-", G("b"), flip(refl(1, "B", "+", J, 5))), observed("B", "+", about("X", "b"), "later"), NARROWED],
    answer: "admitted",
    acts: ["on J"],
  },
  // The law reads stage 7, which it makes itself, and only a theorem and the target of the request come later.
  "a law of the evidence on its own stage, and a theorem after it": {
    covered: false,
    transitions: [
      observed("B", "+", J, "J"), HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE,
      { kind: "law", boundary: "B", back: -1, polarity: "+", item: J, denied: false, then: flip(G("b")), id: "law" },
      BESIDE_THE_REQUEST, NARROWED,
    ],
    answer: "M1-unbound-criterion",
    acts: ["beside"],
  },
  // The cover brings -J from the target to B, where it contests J and settles nothing: at stage 3 J is possible
  // and not certain, so +[3: J] is not certain, and neither is the -δ(b) that the theorem draws from it.
  "a theorem on a value that is only possible at its stage": {
    covered: true,
    transitions: [observed("B", "+", J, "J"), observed("T1", "-", J, "-J on T1"), HOLDS_OF_A, HOLDS_OF_C, REFUTES, BESIDE, theorem("on J", "-", G("b"), refl(1, "B", "+", J, 3)), NARROWED, BELOW_BOTH],
    answer: "M1-unbound-criterion",
    acts: ["on J"],
  },
  // The cover brings +δ(b) to B, against the observed -δ(b): what a possible conflict touches is not certain (item 9).
  "a possible conflict on the criterion of the handle that is left out": {
    covered: true,
    transitions: [observed("T1", "+", G("b"), "+δ(b) on T1"), HOLDS_OF_A, HOLDS_OF_C, FAILS_OF_B, REFUTES, BESIDE, BESIDE_THE_REQUEST, NARROWED, BELOW_BOTH],
    answer: "M1-unbound-criterion",
    acts: ["beside"],
  },
  // The cover brings +δ(a) to B, against the observed -δ(a). What a boundary left out says settles no conflict
  // (item 4), so -δ(a) is still possible, and `a` is kept. No act of the claimant is in it, only the answer tells.
  "a record on a boundary left out against an exclusion of a kept handle": {
    covered: true,
    transitions: [observed("B", "-", G("a"), "-δ(a)"), observed("T1", "+", G("a"), "+δ(a) on T1"), HOLDS_OF_C, FAILS_OF_B, REFUTES, BESIDE, NARROWED, BELOW_BOTH],
    answer: "M1-unwitnessed-proxy",
    acts: [],
  },
};

function test_the_answers_on_states_written_out_are_those_of_the_text(): void {
  for (const [label, { covered, transitions, answer, acts }] of Object.entries(WRITTEN)) {
    const boundaries = (): BoundarySystem => {
      const bs = new BoundarySystem();
      bs.defineBoundary("B", { handles: OF_B });
      if (covered) {
        bs.defineBoundary("T1", { parents: ["B"], refinementTarget: true });
        bs.registerCover("B", ["T1"], "T1 covers B");
      }
      bs.defineBoundary(APART, { nativeRelations: ["Nothing"] });
      return bs;
    };
    const state: RandomState = { boundaries, transitions, request: () => ASKED };
    const played = play(state);
    assert.equal(played.made.length, transitions.length, `${label}: every transition stands`);
    const taken = played.made.flatMap(({ transition, ofTheClaimant }, i) => (ofTheClaimant ? [{ i, id: "id" in transition ? transition.id : undefined }] : []));
    assert.deepEqual(taken.map(({ id }) => id), acts, label);
    assert.equal(verdictOf(play(state).engine, ASKED), answer, label);
    assert.equal(against(compared(state, played, new Set(taken.map(({ i }) => i)), ASKED, label), () => {}), undefined, label);
  }
}

test("CORE-23: on states written out, the answer to a request is that of the text, and the acts of the claimant change it only as item 9 says", test_the_answers_on_states_written_out_are_those_of_the_text);
test("CORE-23: on random states an act of the claimant turns no refusal into an admission except in the ways CORE-23 states", test_an_act_of_the_claimant_turns_no_refusal_into_an_admission);
test("CORE-23: a target that adds a handle to the domain of ⊤_B ends a closure of it, so item 9 leaves it out", test_a_target_that_adds_a_handle_to_the_top_domain_ends_a_closure_of_it);
test("CORE-23: a target that lists only handles that are there changes no answer", test_a_target_that_lists_handles_that_are_there_changes_no_answer);
test("CORE-23: what counts is what the declaration added, though another boundary has the handle later", test_what_a_declaration_added_counts_though_another_boundary_has_the_handle_later);
test("CORE-21: a target declared through the facade under ⊤_B changes no answer", test_a_target_declared_through_the_facade_changes_no_answer);
