/**
 * CORE-23 (spec/core.md §2 item 7): how the engine reads the program of a request. Each test asks
 * `evidenceReading` for the rule instances with the programs that hold them (3 for EV, Π′ and ALL, 2 for
 * Π′ and ALL, 1 for ALL alone), or for what is settled, certain and possible.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine, type EvaluationSnapshot, type GradedRule, type M1RefinementRequest, type RuleName } from "../src/engine.ts";
import { atom, exists, forall, implies, itemKey, refl, type Item, type Polarity } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { play, randomLinkCase } from "./random-links.ts";

const A = atom("A");
const C = atom("C");
const P = atom("P");
const Q = atom("Q");
const R = atom("R");
const of = (relation: string, handle: string): Item => atom(relation, [{ role: "arg", handle }]);

/** `B ⊒ B1, B2, T`, where `T` is a refinement target without the handle `u`, and the target of every request. */
function inquiry(): InquiryEngine {
  const bounds = new BoundarySystem();
  const handles = ["u", "v"].map((id) => ({ id, criterion: "I", kind: "contingent" as const }));
  bounds.defineBoundary("B", { nativeRelations: ["F", "D"], handles });
  bounds.defineBoundary("B1", { parents: ["B"] });
  bounds.defineBoundary("B2", { parents: ["B"] });
  bounds.defineBoundary("T", { parents: ["B"], handleFilter: ({ id }) => id !== "u", refinementTarget: true });
  return new InquiryEngine(bounds);
}

function observe(e: InquiryEngine, boundary: string, polarity: Polarity, item: Item): void {
  const id = `${polarity}${itemKey(item)} on ${boundary}`;
  if (polarity === "+") {
    e.observePositive(boundary, item, id);
  } else {
    e.observeNegative(boundary, item, id);
  }
}

const claim = forall("x", "B", of("F", "x"));
const request = (criterionItem: Item = of("D", "x"), originalUniversal: Item = claim): M1RefinementRequest => ({
  fromBoundary: "B",
  toBoundary: "T",
  originalUniversal,
  targetRelation: "F",
  criterionItem,
  criterionVariable: "x",
});

type Judgment = readonly [boundary: string, polarity: Polarity, item: Item];
const rulesFor = (rules: readonly GradedRule[], rule: RuleName, [boundary, polarity, item]: Judgment): readonly GradedRule[] =>
  rules.filter(
    ({ rule: name, conclusion: c }) =>
      name === rule && c.boundary === boundary && c.polarity === polarity && itemKey(c.item) === itemKey(item),
  );
/** The programs that hold the instances of `rule` with this conclusion, each once. */
const programsOf = (e: InquiryEngine, rule: RuleName, conclusion: Judgment, req = request()): readonly number[] =>
  [...new Set(rulesFor(e.evidenceReading(req).rules, rule, conclusion).map(({ programs }) => programs))];

function test_each_instance_carries_the_programs_that_hold_it(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "T", "+", P);
  observe(e, "T", "+", R);
  e.addIncompatibility("B", P, Q);
  assert.deepEqual(programsOf(e, "base", ["B", "+", P]), [3]);
  assert.deepEqual(programsOf(e, "base", ["T", "+", P]), [2], "a boundary left out");
  assert.deepEqual(programsOf(e, "down", ["B1", "+", P]), [3]);
  assert.deepEqual(programsOf(e, "down", ["T", "+", P]), [2], "a conclusion on a boundary left out");
  assert.deepEqual(programsOf(e, "incompat", ["B", "-", Q]), [3]);
  assert.deepEqual(programsOf(e, "incompat", ["T", "-", Q]), [2]);
  assert.deepEqual(programsOf(e, "down", ["B1", "+", R]), [2], "an item that only a boundary left out records");
  assert.deepEqual(programsOf(e, "forall-elim", ["B", "+", of("F", "v")]), [3], "an item of the query");
}

function test_an_enumeration_settles_by_a_closed_domain_alone(): void {
  const e = inquiry();
  const some = exists("x", "B", of("F", "x"));
  const inTarget = forall("x", "T", of("F", "x"));
  observe(e, "B", "+", some);
  observe(e, "B", "+", claim);
  e.closeDomain("T");
  e.closeSlot("B", claim);
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [2], "a slot closure");
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", inTarget], request(of("D", "x"), inTarget)), [2], "a target's domain");
  e.closeDomain("B");
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [3]);
  assert.deepEqual(programsOf(e, "exists-excl", ["B", "-", some]), [3]);
}

function test_a_theorem_settles_nothing_and_its_introduced_reflections_speak_with_it(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, 1);
  e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "B", polarity: "+", item: P }], [], [{ boundary: "B", polarity: "+", item: seen }]);
  const premises = rulesFor(e.evidenceReading(request()).rules, "theorem", ["B", "+", Q]).map((r) => [
    r.programs,
    r.premises.map(({ item }) => itemKey(item)),
  ]);
  assert.deepEqual(premises, [[1, [itemKey(P)]], [2, [itemKey(P), itemKey(seen)]]]);
}

function test_a_theorem_with_a_ground_off_the_declared_boundaries_has_no_instance(): void {
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "Nowhere", polarity: "+", item: P }]);
  assert.deepEqual(programsOf(e, "theorem", ["B", "+", Q]), []);
}

/** A cover `B1, B2 ▷ B` that the target leaves unverified glues in ALL alone, and so does a theorem that requires it. */
function test_a_cover_that_only_a_target_leaves_open_may_contest(): void {
  const e = inquiry();
  e.boundaries.registerCover("B", ["B1", "B2"]);
  observe(e, "B1", "+", P);
  observe(e, "B2", "+", P);
  e.recordTheorem("B", "+", Q, "t", [], [], [{ boundary: "B", cells: ["B1", "B2"] }]);
  assert.deepEqual(programsOf(e, "cover-glue", ["B", "+", P]), [1]);
  assert.deepEqual(programsOf(e, "theorem", ["B", "+", Q]), [1]);
  const { settled, certain, possible } = e.evidenceReading(request()).sets;
  assert.deepEqual([settled, certain, possible].map((s) => s.isLive("B", "+", P)), [false, false, true]);
}

function test_the_value_of_a_reflection_waits_for_an_act_of_the_evidence(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, e.stage);
  const asked = request(seen);
  e.recordTheorem("B", "+", Q, "t");
  assert.deepEqual(programsOf(e, "refl-eval", ["B", "+", seen], asked), [1]);
  assert.deepEqual(programsOf(e, "refl-eval", ["B", "-", seen], asked), []);
  observe(e, "B", "+", R);
  assert.deepEqual(programsOf(e, "refl-eval", ["B", "+", seen], asked), [3]);
}

const reads = (snap: EvaluationSnapshot, item: Item): readonly boolean[] => [
  snap.isLive("B", "+", item),
  snap.isLive("B", "-", item),
  snap.isCollided("B", item),
];

function test_a_conflict_is_settled_by_the_evidence_and_only_possible_by_a_theorem(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "-", P);
  observe(e, "B", "-", Q);
  e.recordTheorem("B", "+", Q, "t");
  const { settled, certain, possible } = e.evidenceReading(request()).sets;
  for (const set of [settled, certain, possible]) {
    assert.deepEqual(reads(set, P), [false, false, true]);
  }
  assert.deepEqual(reads(possible, Q), [true, true, true]);
  assert.deepEqual(reads(certain, Q), [false, false, true], "what a possible conflict touches is not certain");
  assert.equal(settled.isCollided("B", Q), false);
  assert.equal(settled.hasRecord("B", "-", Q), true);
}

function test_a_reading_without_the_rules_of_the_claim(): void {
  const e = inquiry();
  observe(e, "B", "+", claim);
  observe(e, "B", "-", of("F", "u"));
  const { sets, unclaimed } = e.evidenceReading(request());
  assert.deepEqual(reads(sets.possible, claim), [false, false, true]);
  assert.deepEqual(reads(unclaimed.certain, claim), [false, true, false]);
}

function test_the_meets_that_all_needs_are_asked(): void {
  const e = inquiry();
  e.boundaries.defineBoundary("N1", { parents: ["B1", "B2"] });
  e.boundaries.defineBoundary("N2", { parents: ["B1", "B2"] });
  observe(e, "B1", "+", P);
  assert.doesNotThrow(() => e.evidenceReading(request()));
  observe(e, "B2", "-", P);
  assert.throws(() => e.evidenceReading(request()), /Ambiguous meet for "B1" and "B2"/);
  const cut = inquiry();
  cut.boundaries.defineBoundary("N1", { parents: ["B1", "B2"] });
  cut.boundaries.defineBoundary("N2", { parents: ["B1", "B2"] });
  observe(cut, "B1", "+", A);
  observe(cut, "B2", "+", implies(A, C));
  assert.throws(() => cut.evidenceReading(request()), /Scoped Cut needs the meet of "B1" and "B2"/);
}

/** What is settled is certain, and what is certain is possible, on random states with theorems, targets and reflections. */
function test_the_settled_is_certain_and_the_certain_possible(): void {
  const facts = (e: InquiryEngine, snap: EvaluationSnapshot): ReadonlySet<string> => {
    const found = new Set<string>();
    for (const b of e.boundaries.nonEmptyBoundaries()) {
      for (const it of snap.universe()) {
        const at = `${b} ${itemKey(it)}`;
        for (const p of ["+", "-"] as const) {
          if (snap.hasRecord(b, p, it)) found.add(`record ${p} ${at}`);
          if (snap.isLive(b, p, it)) found.add(`live ${p} ${at}`);
        }
        if (snap.isCollided(b, it)) found.add(`conflict ${at}`);
      }
    }
    return found;
  };
  let contested = 0;
  const { seeds, replay } = suiteSeeds(58, 60);
  for (const seed of seeds) {
    const label = `evidence seed=${seed}; replay with UL_FUZZ_SEED=${seed}`;
    const rng = new Rng(seed);
    const c = randomLinkCase(rng, label);
    const { engine } = play(c, { boundary: rng.pick(["W", "B", "C", "M", "T"]), handle: "h1" }, [...c.base, ...c.links]);
    const { sets, unclaimed } = engine.evidenceReading(c.request);
    for (const { settled, certain, possible } of [sets, unclaimed]) {
      const [less, more, most] = [settled, certain, possible].map((snap) => facts(engine, snap));
      assert.deepEqual([...less!].filter((f) => !more!.has(f)), [], label);
      assert.deepEqual([...more!].filter((f) => !most!.has(f)), [], label);
      contested += more!.size < most!.size ? 1 : 0;
    }
  }
  assert.ok(replay || contested > 0);
}

test("CORE-23: what is settled is certain, and what is certain is possible", test_the_settled_is_certain_and_the_certain_possible);
test("CORE-23: each rule instance carries the programs that hold it", test_each_instance_carries_the_programs_that_hold_it);
test("CORE-23: an enumeration settles by a closed domain that is no target's", test_an_enumeration_settles_by_a_closed_domain_alone);
test("CORE-23: a theorem settles nothing, and speaks with the reflections its derivation introduced", test_a_theorem_settles_nothing_and_its_introduced_reflections_speak_with_it);
test("CORE-23: a theorem with a ground on no declared boundary has no instance", test_a_theorem_with_a_ground_off_the_declared_boundaries_has_no_instance);
test("CORE-23: a cover that only a target refutes may contest", test_a_cover_that_only_a_target_leaves_open_may_contest);
test("CORE-23: the value of a reflection settles once an act of the evidence follows its stage", test_the_value_of_a_reflection_waits_for_an_act_of_the_evidence);
test("CORE-23: a conflict in the evidence is settled, one with a theorem is possible", test_a_conflict_is_settled_by_the_evidence_and_only_possible_by_a_theorem);
test("CORE-23: the reading without the rules of the claim", test_a_reading_without_the_rules_of_the_claim);
test("CORE-23: an ambiguous meet that the reading needs is asked for", test_the_meets_that_all_needs_are_asked);
