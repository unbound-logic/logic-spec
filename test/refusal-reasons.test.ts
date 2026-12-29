/**
 * CORE-23 (spec/core.md §2 item 7): the reason that the refusal of a refinement gives. A check of M1 or M2
 * that misses a certain or a `Live` record names the record, its boundary, how it is graded and, as a hint, a
 * conflict or a cover. No verdict reads these words, so the whole answer is compared. Where a state here has
 * such a hint, it names what does hold the record back: in most of them the observation it comes from is then
 * retracted, and the next answer no longer gives it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine, type M1RefinementRequest } from "../src/engine.ts";
import { and, atom, equiv, flip, forall, implies, itemKey, refl, type Item } from "../src/syntax.ts";

type Predicate = (term: string) => Item;
const relation = (name: string): Predicate => (term) => atom(name, [{ role: "arg", handle: term }]);
/** The claim's relation, and those of the splitting criteria. */
const A = relation("A");
const M = relation("M");
const N = relation("N");
const W = relation("W");
const D1 = atom("D1");
const D2 = atom("D2");
const D = atom("D");
const P = atom("P");
const not = flip;
const both: Predicate = (term) => and(M(term), N(term));

const contingent = (...ids: string[]): HandleSpec[] => ids.map((id) => ({ id, criterion: "I", kind: "contingent" }));
type Below = readonly [id: string, parent: string];

/**
 * `B` with the handles `c`, `h` and `v`, the boundaries `below` it, and the refinement target `T` without `c`.
 * `T` lies in `parent`, so that it leaves a cover of `B` with that cell witnessed.
 */
function inquiry({ below = [], parent = "B", excised = contingent("c") }: { below?: readonly Below[]; parent?: string; excised?: readonly HandleSpec[] } = {}): InquiryEngine {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["A", "M", "N", "W"], handles: [...excised, ...contingent("h", "v")] });
  for (const [id, above] of below) {
    bs.defineBoundary(id, { parents: [above] });
  }
  bs.defineBoundary("T", { parents: [parent], handleFilter: (h) => h.id !== "c", refinementTarget: true });
  return new InquiryEngine(bs);
}
const CELLS: readonly Below[] = [["C1", "B"], ["C2", "B"]];

const plus = (e: InquiryEngine, boundary: string, ...items: readonly Item[]): void => items.forEach((it) => e.observePositive(boundary, it, `+${itemKey(it)} on ${boundary}`));
const minus = (e: InquiryEngine, boundary: string, ...items: readonly Item[]): void => items.forEach((it) => e.observeNegative(boundary, it, `-${itemKey(it)} on ${boundary}`));
/** Observes `D1`, and `D2`, which a registered incompatibility sets against it: what follows from `D1` is possible and not certain. */
function doubted(e: InquiryEngine, boundary: string, ...laws: readonly Item[]): void {
  plus(e, boundary, D1, D2, ...laws);
  e.addIncompatibility(boundary, D1, D2);
}
const ground = (item: Item): ProofNode => ({ kind: "live-ground", boundary: "B", polarity: "+", item });
const admit = (e: InquiryEngine, proof: ProofNode): void => assert.ok(admitVerifiedDerivation(e, proof, "t").ok);
/** Declares an empty refinement target below `parent`. It leaves every cover of `parent` unverified, so that it only stands. */
const emptyTarget = (e: InquiryEngine, parent: string): void => e.boundaries.defineBoundary(`E of ${parent}`, { parents: [parent], refinementTarget: true });

/** What the narrowing of `∀(x : B) A(x)` to `T` by `criterion` gets. */
const answerOf = (e: InquiryEngine, criterion: Predicate = M): string => {
  const request: M1RefinementRequest = {
    fromBoundary: "B",
    toBoundary: "T",
    originalUniversal: forall("x", "B", A("x")),
    targetRelation: "A",
    criterionItem: criterion("x"),
    criterionVariable: "x",
  };
  const r = e.refineBoundary(request);
  return r.ok ? "admitted" : `${r.violation}: ${r.reason}`;
};
/** Retracts the observation `id` and asks again. */
const without = (e: InquiryEngine, id: string, criterion?: Predicate): string => {
  assert.ok(e.retract(id), id);
  return answerOf(e, criterion);
};

const NO_WITNESS =
  'M1-unwitnessed-proxy: M1(iii) violation: splitting criterion lacks an independent Live positive witness (+δ), certain, on a non-refuted surviving handle of "T".';
const V_MAY_FAIL = 'M1-unwitnessed-proxy: M1(iii) violation: surviving handle "v" in "T" possibly witnesses negation of splitting criterion δ on "B".';
const C_IS_EXCISED =
  'M1-unbound-criterion: M1 domain binding violation: handle "c" is excised from "B" without a certain Live exclusion of the splitting criterion δ(c).';

function test_a_record_with_one_contested_premise_gets_that_premise(): void {
  // M(v) follows from P, and P from D1. The conjunction gives M(v) back, and its own conflict comes from below.
  const e = inquiry({ below: [["C1", "B"]] });
  minus(e, "B", A("c"), M("c"));
  plus(e, "B", N("v"));
  doubted(e, "B", implies(D1, P), implies(P, M("v")));
  minus(e, "C1", both("v"));
  assert.equal(
    answerOf(e, both),
    `${NO_WITNESS} The record +(M(arg:v) ∧ N(arg:v)) on "B" is possible and not certain: -D1() on "B" contests what it rests on.`,
  );
  assert.equal(
    without(e, "+D2() on B", both),
    `${NO_WITNESS} The record +(M(arg:v) ∧ N(arg:v)) on "B" is certain, but not Live: a settled conflict with -(M(arg:v) ∧ N(arg:v)) on "C1" obstructs it.`,
  );
  assert.equal(without(e, "-(M(arg:v) ∧ N(arg:v)) on C1", both), "admitted");

  // M(v) follows from D1 by a proof of D → D1 and by no rule: the search goes through the theorem.
  const proved = inquiry();
  const law = implies(implies(D, D1), M("v"));
  minus(proved, "B", A("c"), M("c"));
  plus(proved, "B", D1, law);
  const premise: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: D, body: ground(D1) };
  admit(proved, { kind: "implies-elim", conditional: ground(law), premise });
  assert.equal(answerOf(proved), "admitted");
  plus(proved, "B", D2);
  proved.addIncompatibility("B", D1, D2);
  assert.equal(answerOf(proved), `${NO_WITNESS} The record +M(arg:v) on "B" is possible and not certain: -D1() on "B" contests what it rests on.`);
  assert.equal(without(proved, "+D2() on B"), "admitted");

  // No contingent handle goes, so no witness is asked for, and v is kept while P speaks against M(v).
  const kept = inquiry({ excised: [{ id: "c", criterion: "I", kind: "structural" }] });
  minus(kept, "B", A("c"), M("c"));
  plus(kept, "B", M("v"), P);
  kept.addIncompatibility("B", M("v"), P);
  assert.equal(
    answerOf(kept),
    'M1-unbound-criterion: M1 domain binding violation: handle "v" is kept in "T" although a Live exclusion of δ(v) is possible on "B".' +
      ' The record -M(arg:v) on "B" is possible and not certain: -P() on "B" contests what it rests on.',
  );
  assert.equal(without(kept, "+P() on B"), "admitted");
}

function test_a_record_that_rests_on_a_cover_that_only_stands_gets_the_cover(): void {
  const e = inquiry({ below: [...CELLS, ["F1", "C1"], ["F2", "C1"]], parent: "C2" });
  minus(e, "B", A("c"), M("c"));
  plus(e, "B", M("h"));
  e.witnessCover("B", ["C1", "C2"], "cells of B");
  e.witnessCover("C1", ["F1", "F2"], "cells of C1");
  minus(e, "C1", M("v"));
  minus(e, "C2", M("v"));
  assert.equal(answerOf(e), V_MAY_FAIL, "both covers are witnessed");
  emptyTarget(e, "C1");
  assert.equal(answerOf(e), V_MAY_FAIL, "the cover of B is witnessed, and M(v) is observed to fail on C1");
  emptyTarget(e, "B");
  assert.equal(
    answerOf(e),
    `${V_MAY_FAIL} The record -M(arg:v) on "B" is possible and not certain: it rests on the cover ["C1","C2"] of "B", which is not witnessed.`,
  );
  minus(e, "B", M("v"));
  assert.equal(answerOf(e), V_MAY_FAIL, "observed on B");

  // On C1 the record rests on D1, which D2 contests, and that comes before the cover.
  const contested = inquiry({ below: CELLS });
  minus(contested, "B", A("c"), M("c"));
  plus(contested, "B", M("h"));
  contested.witnessCover("B", ["C1", "C2"], "cells of B");
  doubted(contested, "C1", implies(D1, not(M("v"))));
  minus(contested, "C2", M("v"));
  emptyTarget(contested, "B");
  assert.equal(answerOf(contested), `${V_MAY_FAIL} The record -M(arg:v) on "B" is possible and not certain: -D1() on "C1" contests what it rests on.`);
  assert.equal(
    without(contested, "+D2() on C1"),
    `${V_MAY_FAIL} The record -M(arg:v) on "B" is possible and not certain: it rests on the cover ["C1","C2"] of "B", which is not witnessed.`,
  );
}

function test_a_record_gets_its_grade_alone_where_no_contest_and_no_cover_is_met(): void {
  // A theorem whose proof introduces v ≈_B v speaks against M(v), and v ≈_B v is denied: the theorem may contest and does not speak.
  const itself = equiv("B", "v", "v");
  const law = implies(itself, not(M("v")));
  const proof: ProofNode = {
    kind: "flip-elim",
    inner: { kind: "implies-elim", conditional: ground(law), premise: { kind: "equiv-refl", boundary: "B", term: "v" } },
  };
  for (const cover of ["none", "witnessed"]) {
    const e = inquiry({ below: CELLS, parent: "C2" });
    minus(e, "B", A("c"), M("c"));
    plus(e, "B", M("h"), law);
    if (cover === "witnessed") {
      e.witnessCover("B", ["C1", "C2"], "cells of B");
    }
    admit(e, proof);
    minus(e, "B", itself);
    assert.equal(answerOf(e), `${V_MAY_FAIL} The record -M(arg:v) on "B" is possible and not certain.`, `a cover of B: ${cover}`);
    assert.equal(without(e, `-${itemKey(itself)} on B`), V_MAY_FAIL, `a cover of B: ${cover}`);
  }

  // Only the declaration of a refinement target closes stage n, and that is no act of the evidence.
  const early = inquiry({ below: CELLS, parent: "C2" });
  early.witnessCover("B", ["C1", "C2"], "cells of B");
  minus(early, "B", M("c"));
  plus(early, "B", M("h"), P);
  plus(early, "B", implies(refl(1, "B", "+", P, early.stage + 1), not(A("c"))));
  emptyTarget(early, "T");
  assert.equal(
    answerOf(early),
    'M2-not-refuted: Original claim on "B", reported as "Excluded", is not refuted: with its own word left out, what speaks against it is possible and not certain.' +
      ' The record -∀(x:B).A(arg:x) on "B" is possible and not certain.',
  );
  plus(early, "B", N("h"));
  assert.equal(answerOf(early), "admitted", "an observation closes stage n");

  // At stage n it is possible and not certain that W holds of c. The reflection is observed both ways on C1, so
  // it is Live on no boundary above C1 and the cover of B, which only stands, carries nothing.
  const e = inquiry({ below: CELLS });
  minus(e, "B", A("c"));
  plus(e, "B", W("h"), W("v"));
  doubted(e, "B", implies(D1, W("c")));
  const n = e.stage;
  const held: Predicate = (term) => refl(1, "B", "+", W(term), n);
  e.witnessCover("B", ["C1", "C2"], "cells of B");
  plus(e, "C1", held("c"));
  minus(e, "C1", held("c"));
  emptyTarget(e, "B");
  assert.equal(answerOf(e, held), `${C_IS_EXCISED} The record -Refl_1@Σ${n}(B ⊩+ W(arg:c)) on "B" is possible and not certain.`);
}

function test_a_certain_record_with_one_conflict_gets_that_conflict(): void {
  const splitting = (...below: readonly Below[]): InquiryEngine => {
    const e = inquiry({ below });
    minus(e, "B", A("c"), M("c"));
    plus(e, "B", M("h"), N("h"));
    assert.equal(answerOf(e), "admitted");
    return e;
  };
  const settled = splitting();
  plus(settled, "B", M("c"));
  assert.equal(answerOf(settled), `${C_IS_EXCISED} The record -M(arg:c) on "B" is certain, but not Live: a settled conflict with +M(arg:c) on "B" obstructs it.`);
  assert.equal(
    answerOf(settled, both),
    `${C_IS_EXCISED} The record -(M(arg:c) ∧ N(arg:c)) on "B" is certain, but not Live: a settled conflict with +M(arg:c) on "B" obstructs what it rests on.`,
  );
  assert.equal(without(settled, "+M(arg:c) on B", both), "admitted");

  const fromBelow = splitting(...CELLS);
  plus(fromBelow, "C2", M("c"));
  assert.equal(answerOf(fromBelow), `${C_IS_EXCISED} The record -M(arg:c) on "B" is certain, but not Live: a settled conflict with +M(arg:c) on "C2" obstructs it.`);
  assert.equal(without(fromBelow, "+M(arg:c) on C2"), "admitted");

  const possible = splitting();
  minus(possible, "B", M("v"));
  doubted(possible, "B", implies(D1, M("v")));
  assert.equal(answerOf(possible), `${V_MAY_FAIL} The record -M(arg:v) on "B" is certain, but not certain to be Live: the possible record +M(arg:v) on "B" contests it.`);
  assert.equal(
    answerOf(possible, both),
    `${V_MAY_FAIL} The record -(M(arg:v) ∧ N(arg:v)) on "B" is certain, but not certain to be Live: the possible record +M(arg:v) on "B" contests what it rests on.`,
  );
  assert.equal(without(possible, "+D1() on B"), V_MAY_FAIL);
}

function test_a_criterion_with_a_witness_gets_what_speaks_against_the_claim_there(): void {
  // Of the kept handles, h comes first and nothing is recorded of it.
  const witnessed = (...below: readonly Below[]): InquiryEngine => {
    const e = inquiry({ below });
    minus(e, "B", A("c"), M("c"));
    assert.equal(answerOf(e), NO_WITNESS, "nothing is recorded of a kept handle");
    plus(e, "B", M("v"));
    assert.equal(answerOf(e), "admitted");
    return e;
  };
  const speaksAgainst = (grade: string, boundary: string): string =>
    `${NO_WITNESS} The surviving handle "v" has such a witness, and the ${grade} record -A(arg:v) on "${boundary}" speaks against the claim on it.`;

  const observed = witnessed();
  minus(observed, "B", A("v"));
  assert.equal(answerOf(observed), speaksAgainst("certain", "B"));
  assert.equal(without(observed, "-A(arg:v) on B"), "admitted");

  const possible = witnessed();
  doubted(possible, "B", implies(D1, not(A("v"))));
  assert.equal(answerOf(possible), speaksAgainst("possible", "B"));
  assert.equal(without(possible, "+D1() on B"), "admitted");

  // The record against the claim stays on C2, and only its conflict there reaches B.
  const fromBelow = witnessed(...CELLS);
  minus(fromBelow, "C2", A("v"));
  assert.equal(answerOf(fromBelow), "admitted", "an exclusion below B says nothing on B");
  plus(fromBelow, "C2", A("v"));
  assert.equal(answerOf(fromBelow), speaksAgainst("certain", "C2"));
  assert.equal(without(fromBelow, "+A(arg:v) on C2"), "admitted");
}

function test_a_target_with_two_parents_is_named_in_every_refusal(): void {
  const e = inquiry({ below: [["C", "B"]] });
  minus(e, "B", A("c"), M("c"));
  plus(e, "B", M("h"));
  assert.equal(answerOf(e), "admitted");
  e.boundaries.defineBoundary("Two", { parents: ["B", "C"], refinementTarget: true });
  const message = 'The refinement target "Two" has more than one parent, so nothing can be read beside it (core.md §2 item 7, CORE-23).';
  assert.throws(() => answerOf(e), { message });
  assert.deepEqual(e.evaluate().standingObligations().map((o) => o.message), [message]);
  assert.throws(() => e.evaluate().refinementObligations(), { message });
}

test("CORE-23: the refusal over a record that is not certain, with one contested premise, which a rule reads Live, names that premise, and not a conflict of the record itself", test_a_record_with_one_contested_premise_gets_that_premise);
test("CORE-23: the refusal over a record that is not certain and is glued over a cover which only stands names that cover, unless a premise is contested", test_a_record_that_rests_on_a_cover_that_only_stands_gets_the_cover);
test("CORE-23: the refusal over a record that is not certain gives its grade alone where the search meets neither a contested premise nor a cover which only stands", test_a_record_gets_its_grade_alone_where_no_contest_and_no_cover_is_met);
test("CORE-23: the refusal over a certain record that is not certain to be Live, with one conflict over it or over what it rests on, names that conflict", test_a_certain_record_with_one_conflict_gets_that_conflict);
test("M1: where the criterion has its witness, the refusal names the record that speaks against the claim there, on B or below it", test_a_criterion_with_a_witness_gets_what_speaks_against_the_claim_there);
test("CORE-23: a refinement target with more than one parent is named in the refusal of a request, of a standing verdict and of the revision obligations", test_a_target_with_two_parents_is_named_in_every_refusal);
