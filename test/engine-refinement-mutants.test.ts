import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine, type M1RefinementRequest, type M1Result } from "../src/engine.ts";
import { GuardError } from "../src/guards.ts";
import { and, atom, exists, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";

const rel = (relation: string, handle: string): Item => atom(relation, [{ role: "subject", handle }]);
const W = (x: string): Item => rel("W", x);
const H = (x: string): Item => rel("H", x);
const K = (x: string): Item => rel("K", x);
const J = (x: string): Item => rel("J", x);
const U = forall("x", "S", W("x"));

/**
 * S = {a, b, c}; S_sub excises a; S_empty excises every handle; T is unrelated to S. The universal
 * ∀x W(x) is refuted on S by -W(a).
 */
function swans(kind: HandleSpec["kind"] = "contingent", options: { readonly monotoneOnly?: boolean } = {}): {
  readonly b: BoundarySystem;
  readonly e: InquiryEngine;
} {
  const b = new BoundarySystem();
  b.defineBoundary("S", {
    handles: ["a", "b", "c"].map((id) => ({ id, criterion: `I(${id})`, kind })),
  });
  b.defineBoundary("S_sub", { parents: ["S"], handleFilter: (h) => h.id !== "a" });
  b.defineBoundary("S_empty", { parents: ["S"], handleFilter: () => false });
  b.defineBoundary("T");
  const e = new InquiryEngine(b, options);
  e.observeNegative("S", W("a"), "w-a");
  return { b, e };
}

function request(criterionItem: Item, over: Partial<M1RefinementRequest> = {}): M1RefinementRequest {
  return { fromBoundary: "S", toBoundary: "S_sub", originalUniversal: U, targetRelation: "W", criterionItem, ...over };
}

/** The violation of a refused refinement (its reason must say something), or "ok". */
function outcome(r: M1Result): string {
  if (r.ok) {
    return "ok";
  }
  assert.ok(r.reason.length > 0, `${r.violation} without a reason`);
  return r.violation;
}

/** The excision evidence for criterion H: Live -H(a) and Live +H(b), +H(c). */
function bindH(e: InquiryEngine): void {
  e.observeNegative("S", H("a"), "h-a");
  e.observePositive("S", H("b"), "h-b");
  e.observePositive("S", H("c"), "h-c");
}

function test_refinement_admits_and_records_the_transition(): void {
  const { e } = swans();
  // δ(x) = ~N(x): its instances are not atoms, so nothing tracks them, and the check queries them.
  const N = (x: string): Item => rel("N", x);
  e.observePositive("S", N("a"), "n-a");
  e.observeNegative("S", N("b"), "n-b");
  e.observeNegative("S", N("c"), "n-c");
  const stage = e.stage;
  const r = e.refineBoundary(request(flip(N("x")), { criterionVariable: "x" }));
  assert.deepEqual(r, {
    ok: true,
    fromBoundary: "S",
    toBoundary: "S_sub",
    originalStatusBefore: "Excluded",
  });
  assert.equal(e.stage, stage + 1);
  assert.equal(e.transitionLog.at(-1), `Σ${stage + 1}:RefineBoundary(S → S_sub)`);
  // The refinement tracks neither its universal nor an instance of its criterion (CORE-18).
  const keys = e.evaluate().universe().map(itemKey);
  assert.equal(keys.includes(itemKey(N("a"))), true);
  for (const queried of [U, flip(N("a")), flip(N("b")), flip(N("c"))]) {
    assert.equal(keys.includes(itemKey(queried)), false, itemKey(queried));
  }
}

function test_revision_obligations_query_the_instances_of_the_criterion(): void {
  // δ(x) = ~N(x): nothing tracks its instances, so M1(iv) reads them only because it queries them.
  const { e } = swans();
  const N = (x: string): Item => rel("N", x);
  e.observePositive("S", N("a"), "n-a");
  e.observeNegative("S", N("b"), "n-b");
  const r = request(flip(N("x")), { criterionVariable: "x" });
  assert.equal(outcome(e.refineBoundary(r)), "ok");
  assert.deepEqual(e.evaluate().refinementObligations(), []);
  // +N(c) excludes δ(c), and c is kept.
  e.observePositive("S", N("c"), "n-c");
  const s = e.evaluate();
  assert.equal(s.universe().some((item) => itemKey(item) === itemKey(flip(N("c")))), false);
  assert.deepEqual(s.refinementObligations(), [{ fromBoundary: "S", toBoundary: "S_sub", handle: "c", criterionKey: itemKey(flip(N("c"))) }]);
}

function test_refinement_refuses_bottom_and_unrelated_targets(): void {
  const { e } = swans();
  assert.throws(
    () => e.refineBoundary(request(H("x"), { toBoundary: BOT_BOUNDARY })),
    /Invalid refinement: "⊥_B" must be a non-empty sub-boundary of "S"/,
  );
  assert.throws(() => e.refineBoundary(request(H("x"), { toBoundary: "T" })), /Invalid refinement: "T"/);
}

function test_refinement_stages_a_pending_declare_before_judging(): void {
  const { b, e } = swans("contingent", { monotoneOnly: true });
  b.registerCover("S", ["S"], "cv");
  assert.equal(e.constraintKind("cv"), "cover");
  b.withdrawCover("cv");
  // The request names no relation of the universal, but the revoking Declare is refused first.
  assert.throws(() => e.refineBoundary(request(H("x"), { targetRelation: "Absent" })), /Declare is forbidden/);
}

function test_refinement_violations_carry_reasons(): void {
  const { e } = swans();
  assert.equal(outcome(e.refineBoundary(request(H("x"), { targetRelation: "Absent" }))), "M1-target-absent");
  assert.equal(outcome(e.refineBoundary(request(H("x"), { toBoundary: "S" }))), "M1-empty-excision");
  assert.equal(outcome(e.refineBoundary(request(W("x")))), "M1-circular");
  assert.equal(outcome(e.refineBoundary(request(and(H("x"), K("a"))))), "M1-contingent-excision");
  // No Live +δ on a surviving handle.
  assert.equal(outcome(e.refineBoundary(request(H("x")))), "M1-unwitnessed-proxy");
  const open = swans().e;
  open.retract("w-a");
  assert.equal(outcome(open.refineBoundary(request(H("x")))), "M2-not-refuted");
}

function test_m2_accepts_a_refuted_or_collided_universal(): void {
  const collided = swans();
  bindH(collided.e);
  collided.e.recordTheorem("S", "+", U, "t-u");
  assert.equal(collided.e.evaluate([U]).localStatus("S", U), "Collision");
  const r = collided.e.refineBoundary(request(H("x")));
  assert.equal(r.ok ? r.originalStatusBefore : r.violation, "Collision");
}

function test_m1_iii_vacuous_excision_is_named(): void {
  const { e } = swans();
  bindH(e);
  const r = e.refineBoundary(request(H("x"), { toBoundary: "S_empty" }));
  assert.equal(outcome(r), "M1-unwitnessed-proxy");
  assert.match(r.ok ? "" : r.reason, /no surviving handles/);
}

function test_m1_iii_inconsistent_survivor_and_missing_witness(): void {
  const inconsistent = swans();
  inconsistent.e.observeNegative("S", H("a"), "h-a");
  inconsistent.e.observePositive("S", H("b"), "h-b");
  inconsistent.e.observeNegative("S", H("c"), "h-c");
  const r1 = inconsistent.e.refineBoundary(request(H("x")));
  assert.equal(outcome(r1), "M1-unwitnessed-proxy");
  assert.match(r1.ok ? "" : r1.reason, /witnesses negation/);

  const unwitnessed = swans();
  unwitnessed.e.observeNegative("S", H("a"), "h-a");
  const r2 = unwitnessed.e.refineBoundary(request(H("x")));
  assert.equal(outcome(r2), "M1-unwitnessed-proxy");
  assert.match(r2.ok ? "" : r2.reason, /lacks an independent Live positive witness/);
}

function test_m1_iii_survivor_with_a_collided_instance_is_no_witness(): void {
  const { e } = swans();
  e.observeNegative("S", H("a"), "h-a");
  // c is the only survivor with +H, and W(c) is in Collision on S.
  e.observePositive("S", H("c"), "h-c");
  e.observePositive("S", W("c"), "w-c");
  e.observeNegative("S", W("c"), "w-c-neg");
  assert.equal(outcome(e.refineBoundary(request(H("x")))), "M1-unwitnessed-proxy");
  // With an untroubled survivor the same request is admitted.
  e.observePositive("S", H("b"), "h-b");
  assert.equal(outcome(e.refineBoundary(request(H("x")))), "ok");
}

function test_universal_over_another_boundary_is_out_of_sort(): void {
  // ∀(x : D) (W(x) ∧ K(x)) with Dom(D) = {a} is a ∀ over D, not over S, so the sort check refuses it
  // before M2, whether or not W(b) is excluded. Before the check, M1(iii) probed its instance at b,
  // which only the probe put in the universe; in sort the universal's own instances cover every
  // survivor, so the probe is gone.
  const build = (): InquiryEngine => {
    const { b, e } = swans();
    b.defineBoundary("D", { handles: [{ id: "a", criterion: "I(a)", kind: "contingent" }] });
    e.observeNegative("S", H("a"), "h-a");
    e.observePositive("S", H("b"), "h-b");
    return e;
  };
  const universal = forall("x", "D", and(W("x"), K("x")));
  const plain = build();
  assert.equal(outcome(plain.refineBoundary(request(H("x"), { originalUniversal: universal }))), "M2-out-of-sort");
  const refuted = build();
  refuted.observeNegative("S", W("b"), "w-b");
  assert.equal(outcome(refuted.refineBoundary(request(H("x"), { originalUniversal: universal }))), "M2-out-of-sort");
  // The same body over S is in sort, and the exclusion of W(b) still leaves b no independent witness.
  const inSort = forall("x", "S", and(W("x"), K("x")));
  assert.equal(outcome(build().refineBoundary(request(H("x"), { originalUniversal: inSort }))), "ok");
  const inSortRefuted = build();
  inSortRefuted.observeNegative("S", W("b"), "w-b");
  assert.equal(outcome(inSortRefuted.refineBoundary(request(H("x"), { originalUniversal: inSort }))), "M1-unwitnessed-proxy");
}

function test_an_existential_over_the_domain_is_out_of_sort(): void {
  // Item 7 narrows a ∀ over B: an ∃ over B is out of sort even though its domain is B.
  const { e } = swans();
  bindH(e);
  const some = exists("x", "S", W("x"));
  assert.equal(outcome(e.refineBoundary(request(H("x"), { originalUniversal: some }))), "M2-out-of-sort");
}

function test_an_error_a_guard_throws_is_thrown_and_records_nothing(): void {
  // A boundary that is not registered: the guard that reads it throws, and refineBoundary passes
  // that error on instead of returning a refusal or recording the request.
  const { e } = swans();
  bindH(e);
  const stage = e.stage;
  const log = e.transitionLog.length;
  assert.throws(
    () => e.refineBoundary(request(H("x"), { toBoundary: "Nope" })),
    (error: unknown) => error instanceof GuardError && error.message === 'Unknown boundary "Nope".',
  );
  assert.equal(e.stage, stage);
  assert.equal(e.transitionLog.length, log);
}

function test_criterion_variable_defaults(): void {
  // A universal ∀y names the criterion's variable y.
  const fy = swans();
  bindH(fy.e);
  const Uy = forall("y", "S", W("y"));
  assert.equal(outcome(fy.e.refineBoundary(request(H("y"), { originalUniversal: Uy }))), "ok");
  // Any other claim leaves the variable x; such a claim is out of sort, and the default is read
  // before the sort check, at the foreign-handle pre-check, so another default throws there.
  const fx = swans();
  bindH(fx.e);
  assert.equal(outcome(fx.e.refineBoundary(request(H("x"), { originalUniversal: W("a") }))), "M2-out-of-sort");
  const sx = swans("structural");
  bindH(sx.e);
  assert.equal(outcome(sx.e.refineBoundary(request(H("x"), { originalUniversal: W("a") }))), "M2-out-of-sort");
}

function test_domain_binding_violations(): void {
  // Structural handles skip M1(iii), so the binding itself decides.
  const unbound = swans("structural");
  unbound.e.observePositive("S", H("b"), "h-b");
  assert.equal(outcome(unbound.e.refineBoundary(request(H("x")))), "M1-unbound-criterion");
  const kept = swans("structural");
  kept.e.observeNegative("S", H("a"), "h-a");
  kept.e.observePositive("S", H("b"), "h-b");
  kept.e.observeNegative("S", H("c"), "h-c");
  const r = kept.e.refineBoundary(request(H("x")));
  assert.equal(outcome(r), "M1-unbound-criterion");
  assert.match(r.ok ? "" : r.reason, /handle "c" is kept/);
}

/** The outcome of refining S with criterion δ after `setup` registers links on a fresh scenario. */
function linked(criterion: Item, setup: (e: InquiryEngine) => void): M1Result {
  const { e } = swans("structural");
  setup(e);
  return e.refineBoundary(request(criterion));
}

function test_indirect_links_follow_every_connective(): void {
  const viaConditional = (e: InquiryEngine): void => {
    e.observePositive("S", implies(H("a"), W("a")), "h-to-w");
  };
  for (const criterion of [
    H("x"),
    and(H("x"), K("x")),
    or(K("x"), H("x")),
    implies(J("x"), H("x")),
    forall("y", "S", H("y")),
    exists("y", "S", H("y")),
  ]) {
    const r = linked(criterion, viaConditional);
    assert.equal(outcome(r), "M1-circular", itemKey(criterion));
    assert.match(r.ok ? "" : r.reason, /the links of Σ lead from the splitting criterion to the literal \+W of the universal on "S_sub"/);
  }
  // An antecedent contributes its exclusion literal: -H reaches +W through ~H → W.
  const r = linked(implies(H("x"), J("x")), (e) => e.observePositive("S", implies(flip(H("a")), W("a")), "nh-to-w"));
  assert.equal(outcome(r), "M1-circular");
  // Without a link the same criteria pass the circularity check.
  assert.notEqual(outcome(linked(and(H("x"), K("x")), () => {})), "M1-circular");
  // A conditional that is tracked but not Live links nothing.
  assert.notEqual(outcome(linked(H("x"), (e) => e.observeNegative("S", implies(H("a"), W("a")), "h-to-w-neg"))), "M1-circular");
}

function test_indirect_links_through_incompatibilities(): void {
  // H ⊥ K, then ~K → W: +H excludes K, and -K reaches +W.
  const twoStep = linked(H("x"), (e) => {
    e.addIncompatibility("S", H("a"), K("a"));
    e.observePositive("S", implies(flip(K("a")), W("a")), "nk-to-w");
  });
  assert.equal(outcome(twoStep), "M1-circular");
  // ~W ⊥ H links +H to +W only in the reverse direction of the incompatibility.
  const reverse = linked(H("x"), (e) => e.addIncompatibility("S", flip(W("a")), H("a")));
  assert.equal(outcome(reverse), "M1-circular");
  // An incompatibility registered on a boundary that S does not refine links nothing.
  const outOfScope = linked(H("x"), (e) => e.addIncompatibility("T", H("a"), flip(W("a"))));
  assert.notEqual(outcome(outOfScope), "M1-circular");
  const inScope = linked(H("x"), (e) => e.addIncompatibility("S", H("a"), flip(W("a"))));
  assert.equal(outcome(inScope), "M1-circular");
}

function test_indirect_link_search_ends_on_cycles(): void {
  // H → K → J → K: a cycle that the start literal does not close.
  const r = linked(H("x"), (e) => {
    e.observePositive("S", implies(H("a"), K("a")), "h-to-k");
    e.observePositive("S", implies(K("a"), J("a")), "k-to-j");
    e.observePositive("S", implies(J("a"), K("a")), "j-to-k");
  });
  assert.notEqual(outcome(r), "M1-circular");
}

test("refinement admits and records the transition", test_refinement_admits_and_records_the_transition);
test("the revision obligations of M1(iv) query the instances of the criterion", test_revision_obligations_query_the_instances_of_the_criterion);
test("refinement refuses ⊥_B and unrelated targets", test_refinement_refuses_bottom_and_unrelated_targets);
test("refinement stages a pending Declare before judging", test_refinement_stages_a_pending_declare_before_judging);
test("refinement violations carry reasons", test_refinement_violations_carry_reasons);
test("M2 accepts a refuted or collided universal", test_m2_accepts_a_refuted_or_collided_universal);
test("M1(iii) vacuous excision is named", test_m1_iii_vacuous_excision_is_named);
test("M1(iii) inconsistent survivor and missing witness", test_m1_iii_inconsistent_survivor_and_missing_witness);
test("M1(iii) survivor with a collided instance is no witness", test_m1_iii_survivor_with_a_collided_instance_is_no_witness);
test("a universal over another boundary is out of sort", test_universal_over_another_boundary_is_out_of_sort);
test("an ∃ over the domain is out of sort", test_an_existential_over_the_domain_is_out_of_sort);
test("an error a guard throws is thrown and records nothing", test_an_error_a_guard_throws_is_thrown_and_records_nothing);
test("criterion variable defaults", test_criterion_variable_defaults);
test("domain binding violations", test_domain_binding_violations);
test("indirect links follow every connective", test_indirect_links_follow_every_connective);
test("indirect links through incompatibilities", test_indirect_links_through_incompatibilities);
test("indirect link search ends on cycles", test_indirect_link_search_ends_on_cycles);
