import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { and, atom, equiv, exists, flip, forall, type Item } from "../src/syntax.ts";

// audit-refinement-foreign-handles (repro-refinement-foreign-handle): the universal and the criterion of
// RefineBoundary name, besides the variables their own quantifiers bind and the criterion's
// template variable, only handles of Dom(⊤_B) (core.md §2 item 7), the many-sorted rule that
// observations follow on Dom(B) and constraints and recorded theorems on Dom(⊤_B). A request that
// names a handle outside every domain is refused before M2 and leaves Σ as it was.

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const White = (x: string) => atom("White", [{ role: "subject", handle: x }]);
const Green = (x: string) => atom("Green", [{ role: "subject", handle: x }]);
const Z = (x: string) => atom("Z", [{ role: "subject", handle: x }]);

/** Swan admits s1, s2 and zero, Rest ⊑ Swan excises zero, and -White(zero) is observed on Swan. */
function swans(): { readonly b: BoundarySystem; readonly e: InquiryEngine } {
  const b = new BoundarySystem();
  b.defineBoundary("Swan", { handles: [h("s1"), h("s2"), h("zero")] });
  b.defineBoundary("Rest", { parents: ["Swan"], handles: [h("s1"), h("s2")] });
  b.defineBoundary("Other", { handles: [h("o1")] });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", White("zero"), "w0");
  return { b, e };
}

const refine = (universal: Item, criterionItem: Item, criterionVariable?: string) => ({
  fromBoundary: "Swan",
  toBoundary: "Rest",
  originalUniversal: universal,
  targetRelation: "White",
  criterionItem,
  ...(criterionVariable === undefined ? {} : { criterionVariable }),
});

function test_refinements_name_only_handles_of_a_domain(): void {
  const { b, e } = swans();
  const stage = e.stage;
  const notZero = flip(equiv("Swan", "x", "zero"));
  // The reproduction: -White(zero) alone excludes the universal, so it passes M2, and zz is tracked.
  const withZz = forall("x", "Swan", and(White("x"), Z("zz")));
  assert.throws(() => e.refineBoundary(refine(withZz, notZero)), /^Error: The universal of RefineBoundary names "zz", a handle in no domain/);
  // Before M2: a universal that M2 would find unrefuted is refused for its handle all the same.
  const unrefuted = forall("x", "Swan", and(Green("x"), Z("zz")));
  assert.throws(() => e.refineBoundary(refine(unrefuted, notZero)), /^Error: The universal of RefineBoundary names "zz"/);
  // The criterion, besides its template variable: refused before M1(ii) would report it.
  const allWhite = forall("x", "Swan", White("x"));
  assert.throws(() => e.refineBoundary(refine(allWhite, flip(equiv("Swan", "x", "zz")))), /^Error: The criterion of RefineBoundary names "zz"/);
  // Nothing enters Σ: no stage, no tracked handle.
  assert.equal(e.stage, stage);
  assert.equal(e.mentionedHandles().has("zz"), false);
  // A handle of another domain, the variables the universal and the criterion bind and the template
  // variable pass.
  const viaOther = forall("x", "Swan", and(White("x"), exists("y", "Other", and(Z("y"), Z("o1")))));
  const boundCriterion = (R: (x: string) => Item) => and(flip(equiv("Swan", "u", "zero")), exists("v", "Other", R("v")));
  // A criterion that shares Z with the universal is refused by M1 (i) and not for a handle (CORE-22).
  const shared = e.refineBoundary(refine(viaOther, boundCriterion(Z), "u"));
  assert.equal(shared.ok ? "ok" : shared.violation, "M1-circular");
  assert.equal(e.refineBoundary(refine(viaOther, boundCriterion(Green), "u")).ok, true);
  assert.equal(e.stage, stage + 1);
  // A handle that a later Declare adds to Dom(⊤_B) passes from then on.
  b.defineBoundary("Late", { handles: [h("zz")] });
  assert.equal(e.refineBoundary(refine(withZz, notZero)).ok, true);
  assert.equal(e.mentionedHandles().has("zz"), true);
  assert.equal(e.stage, stage + 3); // the first refinement, the Declare and the second
}

test("refinements name only handles of a domain", test_refinements_name_only_handles_of_a_domain);
