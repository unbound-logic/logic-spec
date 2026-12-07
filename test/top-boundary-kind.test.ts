import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, equiv, flip, forall } from "../src/syntax.ts";

// audit-top-boundary-kind (repro-top-refinement-handle-kind): ⊤_B keeps no handle registry, and a handle's kind there is the
// conservative reading: contingent when any declared boundary declares it contingent, structural
// only when every boundary that admits it declares it structural (core.md §2 item 6). The reading
// belongs to ⊤_B alone: each declared boundary keeps the kind it declares or inherits.

type Kind = "structural" | "contingent";
const White = (h: string) => atom("White", [{ role: "subject", handle: h }]);

/**
 * Catalog declares swan_402 with `catalogKind` under the criterion I_Catalog; Swan declares it with
 * `swanKind`, and swan_101 contingent, under I_Swan; Rest ⊑ Swan drops swan_402.
 */
function registry(catalogFirst: boolean, catalogKind: Kind, swanKind: Kind): BoundarySystem {
  const b = new BoundarySystem();
  const catalog = () => b.defineBoundary("Catalog", { handles: [{ id: "swan_402", criterion: "I_Catalog", kind: catalogKind }] });
  if (catalogFirst) {
    catalog();
  }
  b.defineBoundary("Swan", {
    nativeRelations: ["White"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: swanKind },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  if (!catalogFirst) {
    catalog();
  }
  b.defineBoundary("Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  return b;
}

/** RefineBoundary(⊤_B → Rest) with δ = ~(x ≈_⊤ swan_402), only -White(swan_402) observed on ⊤_B. */
function refineFromTop(b: BoundarySystem): string {
  const e = new InquiryEngine(b);
  e.observeNegative(TOP_BOUNDARY, White("swan_402"), "black");
  const r = e.refineBoundary({
    fromBoundary: TOP_BOUNDARY,
    toBoundary: "Rest",
    originalUniversal: forall("x", TOP_BOUNDARY, White("x")),
    targetRelation: "White",
    criterionItem: flip(equiv(TOP_BOUNDARY, "x", "swan_402")),
  });
  return r.ok ? "admitted" : r.violation;
}

function test_a_handle_on_top_is_contingent_when_any_boundary_declares_it_contingent(): void {
  for (const catalogFirst of [true, false]) {
    const b = registry(catalogFirst, "structural", "contingent");
    // ⊤_B gives the spec of the first boundary that admits the handle, with the conservative kind.
    const criterion = catalogFirst ? "I_Catalog" : "I_Swan";
    assert.deepEqual(b.getHandle(TOP_BOUNDARY, "swan_402"), { id: "swan_402", criterion, kind: "contingent" });
    assert.deepEqual(
      b.handlesOf(TOP_BOUNDARY).map((h) => [h.id, h.kind]),
      [["swan_402", "contingent"], ["swan_101", "contingent"]],
    );
    // No propagation: the sibling keeps the kind it declares.
    assert.equal(b.getHandle("Catalog", "swan_402")?.kind, "structural");
    assert.equal(b.getHandle("Swan", "swan_402")?.kind, "contingent");
  }
  // Structural on ⊤_B only when every boundary that admits it declares it structural.
  const structural = registry(true, "structural", "structural");
  assert.deepEqual(structural.getHandle(TOP_BOUNDARY, "swan_402"), { id: "swan_402", criterion: "I_Catalog", kind: "structural" });
}

function test_m1_from_top_refuses_a_contingent_excision_in_either_declaration_order(): void {
  // The bare tag excision of repro-top-refinement-handle-kind is refused M1(ii) whichever boundary is declared first.
  assert.equal(refineFromTop(registry(true, "structural", "contingent")), "M1-contingent-excision");
  assert.equal(refineFromTop(registry(false, "structural", "contingent")), "M1-contingent-excision");
  // A criterion that names only handles no boundary declares contingent passes from ⊤_B.
  assert.equal(refineFromTop(registry(true, "structural", "structural")), "admitted");
  assert.equal(refineFromTop(registry(false, "structural", "structural")), "admitted");
}

test("a handle on ⊤_B is contingent when any boundary declares it contingent", test_a_handle_on_top_is_contingent_when_any_boundary_declares_it_contingent);
test("M1 from ⊤_B refuses a contingent excision in either declaration order", test_m1_from_top_refuses_a_contingent_excision_in_either_declaration_order);
