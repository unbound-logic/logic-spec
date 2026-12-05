import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { type EvaluationSnapshot, InquiryEngine } from "../src/engine.ts";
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
  refl,
  reflStatus,
  type Item,
  type Polarity,
} from "../src/syntax.ts";

const A = atom("A");
const C = atom("C");
const P = atom("P");
const Q = atom("Q");
const R = atom("R");
const Zz = atom("Zz");
const rel = (relation: string, handle: string): Item => atom(relation, [{ role: "subject", handle }]);

function handles(...ids: readonly string[]): { readonly handles: readonly { id: string; criterion: string; kind: "structural" }[] } {
  return { handles: ids.map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })) };
}

/** The distinct rules of the witnessing entries of (b, p, item). */
function rules(snap: EvaluationSnapshot, b: string, p: Polarity, item: Item): string[] {
  return [
    ...new Set(
      snap.allGrounds(b, p, item).map((e) => (e.provenance.kind === "base" ? "base" : `${e.provenance.kind}:${e.provenance.rule}`)),
    ),
  ].sort();
}

function test_reflections_on_the_current_or_a_later_stage_stay_open(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp"); // Σ1
  e.observePositive("B", Q, "wq"); // Σ2
  e.observePositive("B", R, "wr"); // Σ3
  const now = e.stage;
  const current = [refl(0, "B", "+", P, now), reflStatus(0, now, "B", P, "Grounded")];
  const snap = e.evaluate(current);
  for (const r of current) {
    assert.equal(snap.localStatus("B", r), "Open");
  }
  assert.equal(e.evaluateAtStage(1, [refl(0, "B", "+", P, 2)]).localStatus("B", refl(0, "B", "+", P, 2)), "Open");
  assert.equal(e.evaluateAtStage(2, [refl(0, "B", "+", P, 1)]).localStatus("B", refl(0, "B", "+", P, 1)), "Grounded");
}

function test_status_reflection_reads_an_undetermined_collision(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  e.observePositive("B", Q, "wq");
  e.addIncompatibility("B", P, Q);
  const t = e.stage;
  e.observePositive("B", R, "wr");
  const before = e.evaluateAtStage(t, [P]);
  assert.equal(before.authorityOf("B", "+", P), "Undetermined");
  assert.equal(before.localStatus("B", P), "Collision");
  // A status reflection asks for the local status, which an undetermined authority does not hide.
  const r = reflStatus(0, t, "B", P, "Collision");
  assert.equal(e.evaluate([r]).localStatus("B", r), "Grounded");
}

function test_universe_order_does_not_follow_handle_declaration_order(): void {
  const universe = (order: readonly string[]): string[] => {
    const b = new BoundarySystem();
    b.defineBoundary("B", handles(...order));
    const e = new InquiryEngine(b);
    e.observePositive("B", rel("W", "h3"), "w");
    return e.evaluate().universe().map(itemKey);
  };
  assert.deepEqual(universe(["h2", "h1", "h3"]), universe(["h1", "h2", "h3"]));
}

function test_ambiguous_scoped_cut_names_the_meet_error(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Lab");
  b.defineBoundary("Field");
  b.defineBoundary("M1", { parents: ["Lab", "Field"] });
  b.defineBoundary("M2", { parents: ["Lab", "Field"] });
  const e = new InquiryEngine(b);
  e.observePositive("Lab", A, "wa");
  e.observePositive("Field", implies(A, C), "wac");
  assert.throws(
    () => e.evaluate(),
    /Scoped Cut needs the meet of "Lab" and "Field", which is ambiguous \(Ambiguous meet for "Lab" and "Field"/,
  );
}

function test_rules_never_reach_outside_the_program(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", handles("d1", "d2"));
  const e = new InquiryEngine(b);
  // (⊤_B, +, ⊥) is recorded (flip-elim from -~⊥), so the first atom of the program is true.
  e.observeNegative(TOP_BOUNDARY, flip(bottom()), "nb");
  e.observePositive("B", P, "wp");
  e.observePositive("B", rel("W", "d1"), "wd1");
  // A ground on ⊥_B, a retracted base and a congruence with an undeclared handle name nothing in the
  // program, so the rules that need them never fire. No transition names a handle outside every
  // domain (audit-constraint-foreign-handles), so the query supplies the congruence: its symmetric
  // item (zz ≈_B d1) lies outside U(Σ, Q), and the instance that would conclude it does not exist.
  e.recordTheorem("B", "+", Q, "t-off", [], [{ boundary: BOT_BOUNDARY, polarity: "+", item: P }]);
  e.recordTheorem("B", "+", R, "t-gone", ["wp"]);
  e.retract("wp");
  // A congruence on an undeclared boundary is refused, not read as inert (core.md §5 item 14,
  // Universe; audit-query-undeclared-boundary-divergence).
  assert.throws(() => e.evaluate([equiv("Nowhere", "d1", "d1"), equiv("B", "d1", "zz")]), /names the boundary "Nowhere"/);
  const snap = e.evaluate([equiv("B", "d1", "zz")]);
  assert.equal(snap.hasRecord(TOP_BOUNDARY, "+", bottom()), true);
  assert.equal(snap.localStatus("B", Q), "Open");
  assert.equal(snap.localStatus("B", R), "Open");
  assert.equal(snap.localStatus("B", equiv("B", "d1", "zz")), "Open");
}

function test_an_instance_concluding_outside_the_universe_does_not_exist(): void {
  // The query names zz, which no domain admits: its ∀E instance (h ≈_B zz) lies in U(Σ, Q), but the
  // ≈ symmetry conclusion (zz ≈_B h) does not, since congruence rewrites reach only handles of 𝔅(Σ).
  // P is Undetermined, so -P and +P are both possible: ∀ generic over the closed domain makes the ∀
  // possible through -P, and ∀E then makes +(h ≈_B zz) possible through +P. The instance that would
  // conclude (zz ≈_B h) does not exist (core.md §5 item 14); one with no slot would write the first
  // atom of the program, rec(⊤_B, +, ⊥), and make ⊥ collide.
  const b = new BoundarySystem();
  b.defineBoundary("B", handles("h"));
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  e.observePositive("B", Q, "wq");
  e.addIncompatibility("B", P, Q);
  e.closeDomain("B");
  const snap = e.evaluate([forall("x", "B", equiv("B", "x", "zz"), P)]);
  assert.equal(snap.authorityOf("B", "+", P), "Undetermined");
  assert.equal(snap.localStatus("B", equiv("B", "h", "zz")), "Open");
  for (const boundary of [TOP_BOUNDARY, "B"]) {
    assert.equal(snap.localStatus(boundary, bottom()), "Excluded", boundary);
    assert.equal(snap.authorityOf(boundary, "-", bottom()), "Live", boundary);
  }
}

function test_an_empty_inquiry_records_only_the_exclusion_of_bottom(): void {
  const snap = new InquiryEngine(new BoundarySystem()).evaluate();
  assert.equal(snap.localStatus(TOP_BOUNDARY, bottom()), "Excluded");
  assert.equal(snap.isCollisionFree(), true);
}

function test_obstruction_reaches_only_super_boundaries(): void {
  const b = new BoundarySystem();
  b.defineBoundary("A1");
  b.defineBoundary("B1");
  const e = new InquiryEngine(b);
  e.observeNegative("B1", flip(bottom()), "nb");
  const snap = e.evaluate();
  assert.equal(snap.isCollided("B1", bottom()), true);
  assert.equal(snap.isObstructed(TOP_BOUNDARY, bottom()), true);
  assert.equal(snap.isObstructed("A1", bottom()), false);
  assert.equal(snap.authorityOf("A1", "-", bottom()), "Live");
}

function test_a_long_alternating_chain_reaches_its_fixpoint(): void {
  // +X1 … +X12, and -X(i+1) grounded on Live +X(i): Live alternates down the chain.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const X = (i: number): Item => atom(`X${i}`);
  const n = 12;
  for (let i = 1; i <= n; i++) {
    e.observePositive("B", X(i), `x${i}`);
  }
  for (let i = 1; i < n; i++) {
    e.recordTheorem("B", "-", X(i + 1), `t${i}`, [], [{ boundary: "B", polarity: "+", item: X(i) }]);
  }
  const snap = e.evaluate();
  for (let i = 1; i <= n; i++) {
    assert.equal(snap.authorityOf("B", "+", X(i)), i % 2 === 1 ? "Live" : "Quarantined", `X${i}`);
  }
}

function test_enumeration_choices_wait_for_later_premises(): void {
  // ∃(x : B)[D(x)] (K(x) ∧ M(x)) is excluded by the exclusion of K(d) ∧ M(d), which and-excl derives
  // only after the exists-excl instance was first tried.
  const b = new BoundarySystem();
  b.defineBoundary("B", handles("d"));
  const e = new InquiryEngine(b);
  const some = exists("x", "B", and(rel("K", "x"), rel("M", "x")), rel("D", "x"));
  e.addIncompatibility("B", some, Zz);
  e.observePositive("B", rel("K", "d"), "k-pos");
  e.observeNegative("B", rel("K", "d"), "k-neg");
  e.closeDomain("B");
  const snap = e.evaluate();
  assert.deepEqual(rules(snap, "B", "-", some), ["derived:exists-excl"]);
}

function test_an_instance_is_retried_whenever_a_premise_appears(): void {
  // The exclusion of X ∨ Y needs -X (a base record) and -Y, which takes two rounds of record-only
  // derivations: the or-excl instance is retried in two different rounds.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const [X, Y11, Y12, Y2] = ["X", "Y11", "Y12", "Y2"].map((r) => atom(r)) as [Item, Item, Item, Item];
  const Y = and(and(Y11, Y12), Y2);
  e.addIncompatibility("B", or(X, Y), Zz);
  e.observePositive("B", X, "x-pos");
  e.observeNegative("B", X, "x-neg");
  e.observePositive("B", Y11, "y-pos");
  e.observeNegative("B", Y11, "y-neg");
  const snap = e.evaluate();
  assert.deepEqual(rules(snap, "B", "-", Y), ["derived:and-excl-l"]);
  assert.deepEqual(rules(snap, "B", "-", or(X, Y)), ["derived:or-excl"]);
}

function test_witnessing_entries_past_the_bound_are_reported(): void {
  // -A and -C with n witnesses each: 2 structural entries, 2n base entries and n² or-excl entries.
  const evaluation = (n: number): (() => EvaluationSnapshot) => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    const e = new InquiryEngine(b);
    for (let i = 0; i < n; i++) {
      e.observeNegative("B", A, `a${i}`);
      e.observeNegative("B", C, `c${i}`);
    }
    return () => e.evaluate([or(A, C)]);
  };
  // 2 + 2·499 + 499² = 250,001 entries: one more than the 250,000 allowed.
  assert.throws(evaluation(499), /more than 250000 witnessing entries; the kernel reports this instead of truncating them/);
}

function test_a_cover_listing_its_target_among_its_cells_glues(): void {
  // {B, B2} ▷ B glues (B, +, G) from its own record and that of B2: a new combination of leaves.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B2", { parents: ["B"] });
  const e = new InquiryEngine(b);
  e.witnessCover("B", ["B", "B2"]);
  const G = atom("G");
  e.observePositive("B", G, "g-b");
  e.observePositive("B2", G, "g-b2");
  const glued = e
    .evaluate()
    .allGrounds("B", "+", G)
    .filter((x) => x.provenance.kind === "derived" && x.provenance.rule === "cover-glue");
  assert.deepEqual(
    glued.map((x) => (x.provenance.kind === "derived" ? x.provenance.baseLeaves : [])),
    [["g-b", "g-b2"]],
  );
}

test("reflections on the current or a later stage stay open", test_reflections_on_the_current_or_a_later_stage_stay_open);
test("status reflection reads an undetermined collision", test_status_reflection_reads_an_undetermined_collision);
test("universe order does not follow handle declaration order", test_universe_order_does_not_follow_handle_declaration_order);
test("ambiguous Scoped Cut names the meet error", test_ambiguous_scoped_cut_names_the_meet_error);
test("rules never reach outside the program", test_rules_never_reach_outside_the_program);
test("an instance concluding outside the universe does not exist", test_an_instance_concluding_outside_the_universe_does_not_exist);
test("an empty inquiry records only the exclusion of ⊥", test_an_empty_inquiry_records_only_the_exclusion_of_bottom);
test("obstruction reaches only super-boundaries", test_obstruction_reaches_only_super_boundaries);
test("a long alternating chain reaches its fixpoint", test_a_long_alternating_chain_reaches_its_fixpoint);
test("enumeration choices wait for later premises", test_enumeration_choices_wait_for_later_premises);
test("an instance is retried whenever a premise appears", test_an_instance_is_retried_whenever_a_premise_appears);
test("witnessing entries past the bound are reported", test_witnessing_entries_past_the_bound_are_reported);
test("a cover listing its target among its cells glues", test_a_cover_listing_its_target_among_its_cells_glues);
