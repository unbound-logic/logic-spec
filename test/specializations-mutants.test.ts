// Behavioral checks of the specialization checks that the earlier suites left open: each case
// either refuses a state or accepts one, and the comments name the condition it exercises.
import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  evaluateClassicalSpecialization,
  verifyIntuitionisticSpecialization,
  verifyMinimalSpecialization,
  type ClassicalEvaluationResult,
} from "../src/specializations.ts";
import {
  and,
  atom,
  bottom,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  or,
  ref,
  refl,
  type Item,
} from "../src/syntax.ts";

const h = (id: string): HandleSpec => ({ id, criterion: `I(${id})`, kind: "structural" });
const H = (handle: string): Item => atom("H", [{ role: "arg", handle }]);
const P = atom("P");
const R = atom("R");
const U = atom("U");
const G = (handle: string): Item => atom("G", [{ role: "arg", handle }]);

function refused(res: ClassicalEvaluationResult, pattern?: RegExp): string {
  assert.equal(res.ok, false);
  if (res.ok) {
    return "";
  }
  assert.notEqual(res.reason, "");
  if (pattern !== undefined) {
    assert.match(res.reason, pattern);
  }
  return res.reason;
}

function accepted(res: ClassicalEvaluationResult): void {
  assert.equal(res.ok, true, res.ok ? "" : res.reason);
}

function test_minimal_and_intuitionistic_checks_refuse_and_default_to_no_query(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");

  // Without monotoneOnly, both checks refuse, and the intuitionistic one reports the minimal
  // refusal rather than reading a snapshot it does not have.
  const open = new InquiryEngine(b, { monotoneOnly: false });
  open.observePositive("B", P, "w");
  const minOpen = verifyMinimalSpecialization(open, [P]);
  assert.equal(minOpen.ok, false);
  if (!minOpen.ok) {
    assert.notEqual(minOpen.reason, "");
  }
  const intOpen = verifyIntuitionisticSpecialization(open, [P]);
  assert.equal(intOpen.ok, false);
  if (!intOpen.ok) {
    assert.notEqual(intOpen.reason, "");
  }

  // A collision refuses No-Gluts in both.
  const glut = new InquiryEngine(b, { monotoneOnly: true });
  glut.observePositive("B", P, "p");
  glut.observeNegative("B", P, "np");
  const minGlut = verifyMinimalSpecialization(glut, [P]);
  assert.equal(minGlut.ok, false);
  if (!minGlut.ok) {
    assert.notEqual(minGlut.reason, "");
  }
  assert.equal(verifyIntuitionisticSpecialization(glut, [P]).ok, false);

  // With no query items, the snapshot evaluates Σ alone.
  const clean = new InquiryEngine(b, { monotoneOnly: true });
  clean.observePositive("B", P, "p");
  const plain = clean.evaluate().universe().map(itemKey);
  const minDefault = verifyMinimalSpecialization(clean);
  assert.equal(minDefault.ok, true);
  if (minDefault.ok) {
    assert.deepEqual(minDefault.snapshot.universe().map(itemKey), plain);
  }
  const intDefault = verifyIntuitionisticSpecialization(clean);
  assert.equal(intDefault.ok, true);
  if (intDefault.ok) {
    assert.deepEqual(intDefault.snapshot.universe().map(itemKey), plain);
  }
}

function test_classical_refuses_bottom_boundary_open_sigma_and_gluts_with_reasons(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Bs");
  const frozen = new InquiryEngine(b, { monotoneOnly: true });
  // ⊥_B is refused before any item is read, so a quantifier over an undefined domain is never
  // enumerated.
  refused(evaluateClassicalSpecialization(frozen, BOT_BOUNDARY, [], [forall("x", "NoSuch", P)]));

  const open = new InquiryEngine(b, { monotoneOnly: false });
  refused(evaluateClassicalSpecialization(open, "Bs", [], []));

  const glut = new InquiryEngine(b, { monotoneOnly: true });
  glut.observePositive("Bs", P, "p");
  glut.observeNegative("Bs", P, "np");
  refused(evaluateClassicalSpecialization(glut, "Bs", [P], [P]));
}

/** An atomic, closed Bs with Dom = {k, m}: P and R excluded, H(k) grounded, H(m) excluded, G(k) grounded. */
function closedCell(setup: (e: InquiryEngine) => void = () => undefined): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("Bs", { nativeRelations: ["H"], handles: [h("k"), h("m")] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observeNegative("Bs", P, "np");
  e.observeNegative("Bs", R, "nr");
  e.observePositive("Bs", H("k"), "hk");
  e.observeNegative("Bs", H("m"), "nhm");
  e.observePositive("Bs", G("k"), "gk");
  e.closeDomain("Bs");
  setup(e);
  return e;
}

function test_classical_no_gaps_reaches_every_atom_of_the_items(): void {
  const e = closedCell();
  const known = [P, R, H("k"), H("m")];
  accepted(
    evaluateClassicalSpecialization(e, "Bs", known, [and(P, R), forall("x", "Bs", H("x"), R), implies(P, bottom())]),
  );
  // U is never observed, so No-Gaps refuses it wherever an item names it.
  const gap = (q: Item): void => {
    refused(evaluateClassicalSpecialization(e, "Bs", known, [q]), /No-Gaps/);
  };
  gap(flip(U));
  gap(and(P, U));
  gap(or(P, U));
  // Every instance of a quantifier is read, and its constraint: G(m) is never observed.
  gap(forall("x", "Bs", G("x")));
  gap(forall("x", "Bs", P, U));
  gap(forall("x", "Bs", G("x"), R));
}

function test_classical_refuses_reflection_and_references_anywhere_in_the_items(): void {
  const e = closedCell();
  const known = [P, R, H("k"), H("m")];
  const level = /level n = 0/;
  refused(evaluateClassicalSpecialization(e, "Bs", known, [refl(0, "Bs", "+", P)]), level);
  refused(evaluateClassicalSpecialization(e, "Bs", known, [ref("K")]), level);
  refused(evaluateClassicalSpecialization(e, "Bs", known, [forall("x", "Bs", refl(0, "Bs", "+", H("x")))]), level);
  refused(evaluateClassicalSpecialization(e, "Bs", known, [forall("x", "Bs", H("x"), refl(0, "Bs", "+", P))]), level);
  refused(evaluateClassicalSpecialization(e, "Bs", [refl(0, "Bs", "+", P)], []), level);
}

function test_classical_values_congruences_and_queries_their_reflexivity(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Bs", { handles: [h("k"), h("m"), h("n")] });
  const km = equiv("Bs", "k", "m");
  const kn = equiv("Bs", "k", "n");
  const kk = equiv("Bs", "k", "k");
  // With no congruence in Σ, t ≈_B t is grounded only once the query brings it into the universe.
  const bare = new InquiryEngine(b, { monotoneOnly: true });
  assert.equal(bare.evaluate().localStatus("Bs", kk), "Open");
  const reflexive = evaluateClassicalSpecialization(bare, "Bs", [], [kk]);
  accepted(reflexive);
  if (reflexive.ok) {
    assert.equal(reflexive.results.get(itemKey(kk))?.polarity, "+");
  }
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("Bs", km, "km");
  e.observeNegative("Bs", kn, "nkn");
  const res = evaluateClassicalSpecialization(e, "Bs", [], [km, kn]);
  accepted(res);
  if (res.ok) {
    assert.equal(res.results.get(itemKey(km))?.polarity, "+");
    assert.equal(res.results.get(itemKey(kn))?.polarity, "-");
  }
}

function test_classical_names_only_handles_of_the_cell_through_every_item_shape(): void {
  // H(z) is grounded on Bs by heredity from U, but z is not in Dom(Bs); only (C3) refuses it.
  const b = new BoundarySystem();
  b.defineBoundary("U", { nativeRelations: ["H"], handles: [h("k"), h("z")] });
  b.defineBoundary("Bs", { parents: ["U"], handles: [h("k")] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("U", H("z"), "hz");
  e.observePositive("U", H("k"), "hk");
  e.closeDomain("Bs");
  // A bound variable is not a named handle.
  accepted(evaluateClassicalSpecialization(e, "Bs", [], [H("k"), forall("x", "Bs", equiv("Bs", "x", "x"))]));
  const foreign = (q: Item): void => {
    refused(evaluateClassicalSpecialization(e, "Bs", [], [q]), /name only handles of Dom\("Bs"\); "z"/);
  };
  foreign(equiv("U", "z", "z"));
  foreign(flip(H("z")));
  foreign(and(H("z"), H("k")));
  foreign(and(H("k"), H("z")));
  foreign(or(H("z"), H("k")));
  foreign(or(H("k"), H("z")));
  foreign(implies(H("z"), H("k")));
  foreign(implies(H("k"), H("z")));
  foreign(forall("x", "Bs", and(H("x"), H("z"))));
  foreign(exists("x", "Bs", and(H("x"), H("z"))));
  foreign(forall("x", "Bs", H("x"), H("z")));
}

function test_classical_picks_an_atomic_settled_cover_or_says_why_not(): void {
  // A witnessed cover with a non-atomic cell is no atomic cover.
  const mixed = new BoundarySystem();
  mixed.defineBoundary("B");
  mixed.defineBoundary("B1", { parents: ["B"] });
  mixed.defineBoundary("B2", { parents: ["B"] });
  mixed.defineBoundary("B2a", { parents: ["B2"] });
  mixed.declareDisjoint("B1", "B2");
  mixed.registerCover("B", ["B1", "B2"]);
  refused(evaluateClassicalSpecialization(new InquiryEngine(mixed, { monotoneOnly: true }), "B", [], []));

  // Every pair of cells is checked: four cells where only c0 and c2 have an unknown overlap.
  const four = new BoundarySystem();
  four.defineBoundary("B");
  const cells = ["c0", "c1", "c2", "c3"];
  for (const c of cells) {
    four.defineBoundary(c, { parents: ["B"] });
  }
  for (let i = 0; i < cells.length; i++) {
    for (let j = i + 1; j < cells.length; j++) {
      const [x, y] = [cells[i] ?? "", cells[j] ?? ""];
      if (!(x === "c0" && y === "c2")) {
        four.declareDisjoint(x, y);
      }
    }
  }
  four.registerCover("B", cells);
  refused(evaluateClassicalSpecialization(new InquiryEngine(four, { monotoneOnly: true }), "B", [], []), /known overlaps/);
  four.declareDisjoint("c0", "c2");
  accepted(evaluateClassicalSpecialization(new InquiryEngine(four, { monotoneOnly: true }), "B", [], []));

  // An invalid cover of B is not reported as unverified, nor is an unverified cover of another
  // boundary T.
  const bad = new BoundarySystem();
  bad.defineBoundary("B");
  bad.defineBoundary("B1", { parents: ["B"] });
  bad.defineBoundary("B2", { parents: ["B"] });
  bad.declareDisjoint("B1", "B2");
  bad.registerCover("B", ["B1"]);
  bad.defineBoundary("T");
  bad.defineBoundary("T1", { parents: ["T"] });
  bad.defineBoundary("T2", { parents: ["T"] });
  bad.registerCover("T", ["T1"]);
  const badEngine = new InquiryEngine(bad, { monotoneOnly: true });
  assert.doesNotMatch(refused(evaluateClassicalSpecialization(badEngine, "B", [], [])), /unverified/);
  refused(evaluateClassicalSpecialization(badEngine, "T", [], []), /unverified/);
  // With no cover at all, the refusal still says why.
  const bare = new BoundarySystem();
  bare.defineBoundary("B");
  bare.defineBoundary("B1", { parents: ["B"] });
  assert.doesNotMatch(
    refused(evaluateClassicalSpecialization(new InquiryEngine(bare, { monotoneOnly: true }), "B", [], [])),
    /unverified/,
  );
}

const PR = implies(P, R);
const RP = implies(R, P);

function test_classical_checks_tracked_items_only_over_considered_atoms(): void {
  const known = [P, R, H("k"), H("m")];
  // A ground on an item whose atoms the call does not consider is not checked: U is never valued.
  accepted(evaluateClassicalSpecialization(closedCell((e) => e.observePositive("Bs", or(P, U), "w")), "Bs", known, [P]));
  // Congruences are considered atoms: +((E1 → E2) → E1) with -E1 and -E2 conflicts.
  const b = new BoundarySystem();
  b.defineBoundary("Bs", { handles: [h("k"), h("m")] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  const e1 = equiv("Bs", "k", "m");
  const e2 = equiv("Bs", "m", "k");
  e.observeNegative("Bs", e1, "ne1");
  e.observeNegative("Bs", e2, "ne2");
  e.observePositive("Bs", implies(implies(e1, e2), e1), "w");
  refused(evaluateClassicalSpecialization(e, "Bs", [e1, e2], [e1]), /conflicts with existing "Grounded"/);
  // ⊥ is considered: -(P → ⊥) conflicts with -P, also when no query is given.
  const imposs = closedCell((x) => x.observeNegative("Bs", implies(P, bottom()), "w"));
  refused(evaluateClassicalSpecialization(imposs, "Bs", known, [R]), /conflicts with existing "Excluded"/);
  refused(evaluateClassicalSpecialization(imposs, "Bs", known, []), /conflicts with existing "Excluded"/);
  // A tracked item over a closed but empty domain is not considered.
  const empty = closedCell((x) => {
    x.boundaries.defineBoundary("Empty", { handles: [] });
    x.closeDomain("Empty");
    x.observeNegative("Bs", implies(P, forall("x", "Empty", H("x"))), "w");
  });
  accepted(evaluateClassicalSpecialization(empty, "Bs", known, [P]));
  // A tracked reference item is never valued.
  accepted(evaluateClassicalSpecialization(closedCell((x) => x.observePositive("Bs", ref("K"), "w")), "Bs", known, [P]));
}

function test_classical_checks_incompatibilities_of_considered_items_above_the_cell(): void {
  const known = [P, R, H("k"), H("m")];
  const both = /both sides of the incompatibility/;
  const withInc = (left: Item, right: Item, boundary = "Bs", extra: (e: InquiryEngine) => void = () => undefined) =>
    closedCell((e) => {
      extra(e);
      e.addIncompatibility(boundary, left, right);
    });
  // Each pair below is valued "+" on both sides with no ground on either.
  const conflict = (left: Item, right: Item): void => {
    refused(evaluateClassicalSpecialization(withInc(left, right), "Bs", known, [P]), both);
  };
  conflict(flip(implies(PR, R)), flip(implies(RP, P)));
  conflict(and(PR, RP), and(RP, PR));
  conflict(or(PR, P), or(P, RP));
  conflict(forall("x", "Bs", implies(P, H("x"))), exists("x", "Bs", implies(P, H("x"))));

  // Not checked: a side naming an unconsidered atom, a quantifier over an unclosed domain or one
  // reaching beyond the cell, an unconsidered instance or constraint, a boundary the cell does
  // not refine, and a pair that is not "+" on both sides.
  const free = (res: ClassicalEvaluationResult): void => accepted(res);
  free(evaluateClassicalSpecialization(withInc(and(PR, implies(P, U)), RP), "Bs", known, [P]));
  free(evaluateClassicalSpecialization(withInc(implies(P, U), implies(R, U)), "Bs", known, [P]));
  const unclosed = (e: InquiryEngine): void => e.boundaries.defineBoundary("D2", { handles: [h("k"), h("m")] });
  free(
    evaluateClassicalSpecialization(
      withInc(forall("x", "D2", implies(P, H("x"))), exists("x", "D2", implies(P, H("x"))), "Bs", unclosed),
      "Bs",
      known,
      [P],
    ),
  );
  const wide = (e: InquiryEngine): void => {
    e.boundaries.defineBoundary("Wide", { handles: [h("k"), h("m"), h("w")] });
    e.closeDomain("Wide");
  };
  free(evaluateClassicalSpecialization(withInc(forall("x", "Wide", PR), exists("x", "Wide", PR), "Bs", wide), "Bs", known, [P]));
  free(evaluateClassicalSpecialization(withInc(forall("x", "Bs", implies(P, H("x"))), RP), "Bs", [P, R, H("k")], [P]));
  free(evaluateClassicalSpecialization(withInc(forall("x", "Bs", implies(P, H("x")), U), RP), "Bs", known, [P]));
  const other = (e: InquiryEngine): void => e.boundaries.defineBoundary("Other", { handles: [h("k"), h("m")] });
  free(evaluateClassicalSpecialization(withInc(PR, RP, "Other", other), "Bs", known, [P]));
  const mixedSides = closedCell((e) => {
    e.addIncompatibility("Bs", PR, P);
    e.addIncompatibility("Bs", P, PR);
  });
  free(evaluateClassicalSpecialization(mixedSides, "Bs", known, [P]));
}

function test_classical_quantifier_domain_must_lie_in_every_cell_for_an_incompatibility(): void {
  // C1 and C2 cover B; Dom(C1) = {k, w} reaches beyond Dom(C2) = {k}.
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [h("k"), h("w")] });
  b.defineBoundary("C1", { parents: ["B"], handles: [h("k"), h("w")] });
  b.defineBoundary("C2", { parents: ["B"], handles: [h("k")] });
  b.declareDisjoint("C1", "C2");
  b.registerCover("B", ["C1", "C2"]);
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observeNegative("B", P, "np");
  e.observeNegative("B", R, "nr");
  e.closeDomain("C1");
  e.addIncompatibility("B", forall("x", "C1", PR), exists("x", "C1", PR));
  accepted(evaluateClassicalSpecialization(e, "B", [P, R], [P]));
}

function test_classical_structural_collapses_on_a_cell_agree_with_the_valuation(): void {
  const known = [P, R, H("k"), H("m")];
  // A collapse of P on Bs agrees with -P, and a collapse on a boundary the cell does not refine
  // is not checked there.
  accepted(evaluateClassicalSpecialization(closedCell((e) => e.addStructuralCollapse("Bs", P)), "Bs", known, [P]));
  const elsewhere = closedCell((e) => {
    e.boundaries.defineBoundary("Other", { handles: [h("k"), h("m")] });
    e.addStructuralCollapse("Other", PR);
  });
  accepted(evaluateClassicalSpecialization(elsewhere, "Bs", known, [P]));
}

test("minimal and intuitionistic checks refuse and default to no query", test_minimal_and_intuitionistic_checks_refuse_and_default_to_no_query);
test("classical refuses ⊥_B, an open Σ and gluts with reasons", test_classical_refuses_bottom_boundary_open_sigma_and_gluts_with_reasons);
test("classical No-Gaps reaches every atom of the items", test_classical_no_gaps_reaches_every_atom_of_the_items);
test("classical refuses reflection and references anywhere in the items", test_classical_refuses_reflection_and_references_anywhere_in_the_items);
test("classical values congruences and queries their reflexivity", test_classical_values_congruences_and_queries_their_reflexivity);
test("classical names only handles of the cell through every item shape", test_classical_names_only_handles_of_the_cell_through_every_item_shape);
test("classical picks an atomic settled cover or says why not", test_classical_picks_an_atomic_settled_cover_or_says_why_not);
test("classical checks tracked items only over considered atoms", test_classical_checks_tracked_items_only_over_considered_atoms);
test("classical checks incompatibilities of considered items above the cell", test_classical_checks_incompatibilities_of_considered_items_above_the_cell);
test("classical quantifier domain must lie in every cell for an incompatibility", test_classical_quantifier_domain_must_lie_in_every_cell_for_an_incompatibility);
test("classical structural collapses on a cell agree with the valuation", test_classical_structural_collapses_on_a_cell_agree_with_the_valuation);
