import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { verifyDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, equiv, itemKey } from "../src/syntax.ts";

// audit-native-relation-inheritance (repro-native-relations-ignore-meet): a boundary's native relations include those of every
// boundary it refines, declared or inferred by a registered meet (core.md §2 item 6), so nativeness
// follows ⊑ and the declarations, whatever the order of registration.

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const R = (x: string) => atom("R", [{ role: "arg", handle: x }]);

/**
 * A and B admit t, u, v; D refines both, admits t and u and declares R native; M, admitting t and
 * u, lies under `parents`. The meet A ⊓ B = D is registered before M, after it, or not at all.
 */
function registry(parents: readonly string[], meet: "before" | "after" | "none"): BoundarySystem {
  const b = new BoundarySystem();
  b.defineBoundary("A", { handles: [h("t"), h("u"), h("v")] });
  b.defineBoundary("B", { handles: [h("t"), h("u"), h("v")] });
  b.defineBoundary("D", { parents: ["A", "B"], nativeRelations: ["R"], handles: [h("t"), h("u")] });
  if (meet === "before") {
    b.defineMeet("A", "B", "D");
  }
  b.defineBoundary("M", { parents, handles: [h("t"), h("u")] });
  if (meet === "after") {
    b.defineMeet("A", "B", "D");
  }
  return b;
}

/** equiv-subst of t ≈_M u into R(t), both observed on M. */
const substitution: ProofNode = {
  kind: "equiv-subst",
  direction: "left-to-right",
  position: 0,
  equivProof: { kind: "live-ground", boundary: "M", polarity: "+", item: equiv("M", "t", "u") },
  targetProof: { kind: "live-ground", boundary: "M", polarity: "+", item: R("t") },
};

function test_native_relations_follow_inferred_refinement(): void {
  // M ⊑ D inferred from the meet, registered before or after M, or declared: R is native to M.
  for (const [parents, meet] of [
    [["A", "B"], "after"],
    [["A", "B"], "before"],
    [["D"], "none"],
  ] as const) {
    const b = registry(parents, meet);
    assert.equal(b.refines("M", "D"), true);
    assert.equal(b.hasNativeRelation("M", "R"), true);
  }
  // Only the up-set counts: neither a sibling, nor a boundary below, nor ⊤_B and ⊥_B give or take
  // anything, and inheritance runs down, not up.
  const b = registry(["A", "B"], "after");
  b.defineBoundary("Side", { parents: ["A"], nativeRelations: ["S"] });
  b.defineBoundary("Below", { parents: ["M"], nativeRelations: ["T"] });
  assert.equal(b.hasNativeRelation("M", "S"), false);
  assert.equal(b.hasNativeRelation("M", "T"), false);
  assert.equal(b.hasNativeRelation("Below", "R"), true);
  assert.equal(b.hasNativeRelation("Below", "T"), true);
  assert.equal(b.hasNativeRelation("A", "R"), false);
  assert.equal(b.hasNativeRelation(TOP_BOUNDARY, "R"), false);
  assert.equal(b.hasNativeRelation(BOT_BOUNDARY, "R"), false);
  // The answer grows with the up-set when the meet is registered, and a clone taken before keeps
  // its own answer.
  const late = registry(["A", "B"], "none");
  assert.equal(late.hasNativeRelation("M", "R"), false);
  const snapshot = late.clone();
  late.defineMeet("A", "B", "D");
  assert.equal(late.hasNativeRelation("M", "R"), true);
  assert.equal(snapshot.hasNativeRelation("M", "R"), false);
}

function test_congruence_rewrites_by_relations_native_above_an_inferred_parent(): void {
  const b = registry(["A", "B"], "none");
  const e = new InquiryEngine(b);
  e.observePositive("M", equiv("M", "t", "u"), "eq");
  e.observePositive("M", R("t"), "rt");
  const before = e.stage;
  assert.equal(e.evaluate([R("u")]).localStatus("M", R("u")), "Open");
  b.defineMeet("A", "B", "D"); // a Declare: M ⊑ D by inference, so R becomes native to M
  const snap = e.evaluate([R("u")]);
  assert.equal(e.stage, before + 1);
  assert.equal(snap.isLive("M", "+", R("u")), true);
  assert.equal(snap.localStatus("M", R("u")), "Grounded");
  // The stage before the meet keeps its answer.
  assert.equal(e.evaluateAtStage(before, [R("u")]).localStatus("M", R("u")), "Open");
}

function test_equiv_subst_rewrites_by_relations_native_above_an_inferred_parent(): void {
  const b = registry(["A", "B"], "none");
  const e = new InquiryEngine(b);
  e.observePositive("M", equiv("M", "t", "u"), "eq");
  e.observePositive("M", R("t"), "rt");
  const refused = verifyDerivation(e, substitution);
  assert.equal(refused.ok ? "accepted" : refused.violation, "non-native-relation");
  b.defineMeet("A", "B", "D");
  const accepted = verifyDerivation(e, substitution);
  assert.equal(accepted.ok ? itemKey(accepted.item) : accepted.violation, itemKey(R("u")));
}

test("native relations follow inferred refinement", test_native_relations_follow_inferred_refinement);
test("congruence rewrites by relations native above an inferred parent", test_congruence_rewrites_by_relations_native_above_an_inferred_parent);
test("equiv-subst rewrites by relations native above an inferred parent", test_equiv_subst_rewrites_by_relations_native_above_an_inferred_parent);
