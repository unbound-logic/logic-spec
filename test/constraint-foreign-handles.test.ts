import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, equiv, exists, flip, forall } from "../src/syntax.ts";

// audit-constraint-foreign-handles (repro-constraint-foreign-handles): an incompatibility and a structural collapse name only
// handles of Dom(⊤_B) (core.md §2 item 7), the many-sorted rule that observations follow on Dom(B)
// and recorded theorems on Dom(⊤_B). A constraint that names a handle outside every domain is
// refused and leaves Σ as it was.

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const P = (x: string) => atom("P", [{ role: "r", handle: x }]);
const Rel = (x: string, y: string) => atom("Rel", [{ role: "from", handle: x }, { role: "to", handle: y }]);

function test_constraints_name_only_handles_of_a_domain(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P"], handles: [h("d1")] });
  b.defineBoundary("Other", { handles: [h("o1")] });
  const e = new InquiryEngine(b);
  const stage = e.stage;
  const outside = /names "zz" in .+, a handle in no domain of 𝔅\(Σ\)/;
  // The reproduction: a collapse of ~(d1 ≈_B zz) would make +(d1 ≈_B zz) Live.
  assert.throws(() => e.addStructuralCollapse("B", flip(equiv("B", "d1", "zz")), "k1"), /^Error: Structural collapse names "zz"/);
  assert.throws(() => e.addStructuralCollapse(TOP_BOUNDARY, P("zz"), "k1"), outside);
  // Either side of an incompatibility, and a handle under a quantifier that does not bind it.
  assert.throws(() => e.addIncompatibility("B", P("zz"), P("d1"), "k1"), /^Error: Incompatibility names "zz"/);
  assert.throws(() => e.addIncompatibility("B", P("d1"), P("zz"), "k1"), outside);
  assert.throws(() => e.addIncompatibility("B", P("d1"), forall("x", "B", Rel("x", "zz")), "k1"), outside);
  // Nothing enters Σ: no stage, no tracked handle, no Live congruence, no identifier spent.
  assert.equal(e.stage, stage);
  assert.equal(e.mentionedHandles().has("zz"), false);
  assert.equal(e.evaluate([equiv("B", "d1", "zz")]).isLive("B", "+", equiv("B", "d1", "zz")), false);
  assert.equal(e.constraintKind("k1"), undefined);
  // Handles of Dom(⊤_B) outside Dom(B) pass, as do variables bound by the item's quantifiers.
  assert.equal(e.addIncompatibility("B", P("o1"), P("d1"), "k1"), "k1");
  assert.equal(e.addStructuralCollapse("B", exists("x", "B", Rel("x", "o1")), "k2"), "k2");
  assert.equal(e.constraintKind("k2"), "collapse");
  // A handle that a later Declare adds to Dom(⊤_B) passes from then on.
  b.defineBoundary("Late", { handles: [h("zz")] });
  assert.equal(e.addStructuralCollapse("B", flip(equiv("B", "d1", "zz")), "k3"), "k3");
  assert.equal(e.addIncompatibility("B", P("zz"), P("d1"), "k4"), "k4");
  assert.equal(e.stage, stage + 5); // k1, k2, the Declare, k3 and k4
}

test("constraints name only handles of a domain", test_constraints_name_only_handles_of_a_domain);
