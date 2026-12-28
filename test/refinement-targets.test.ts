/**
 * CORE-21 item 3 (spec/core.md §2 item 7): the mark of a refinement target is part of the target's entry
 * in the boundary registry. A declaration that does not stand leaves none, and a copy holds those there are.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type BoundaryConfig } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { GovernedInquiry } from "../src/governed.ts";
import { guardOf } from "../src/guards.ts";
import { atom, forall } from "../src/syntax.ts";

/** `B` with a counterexample `c` and a handle `h`, and `C` below it. */
function registry(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["A", "M"], handles: ["c", "h"].map((id) => ({ id, criterion: "I", kind: "contingent" })) });
  bs.defineBoundary("C", { parents: ["B"] });
  return bs;
}
const target = (...parents: string[]): BoundaryConfig => ({ parents, refinementTarget: true });

/** Which of the boundaries of `bs` are marked, by both questions a registry answers. */
function marks(bs: BoundarySystem): readonly string[] {
  const marked = bs.nonEmptyBoundaries().filter((b) => bs.isRefinementTarget(b));
  assert.deepEqual(bs.refinementTargets(), marked);
  return marked;
}

const guardAt = (use: () => unknown): unknown => {
  try {
    use();
  } catch (error) {
    return guardOf(error);
  }
  return "no refusal";
};

/** What a request into the new target `N` gets on `bs`: while a refinement target has two parents, every request is refused by G75. */
function answerOn(bs: BoundarySystem): unknown {
  const e = new InquiryEngine(bs);
  bs.defineBoundary("N", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
  const A = (h: string) => atom("A", [{ role: "arg", handle: h }]);
  const M = (h: string) => atom("M", [{ role: "arg", handle: h }]);
  e.observeNegative("B", A("c"), "ac");
  e.observeNegative("B", M("c"), "mc");
  e.observePositive("B", M("h"), "mh");
  return guardAt(() => {
    const r = e.refineBoundary({ fromBoundary: "B", toBoundary: "N", originalUniversal: forall("x", "B", A("x")), targetRelation: "A", criterionItem: M("x"), criterionVariable: "x" });
    assert.ok(r.ok);
  });
}

function test_a_refused_declaration_leaves_no_mark(): void {
  const inquiry = new GovernedInquiry({
    policy: { registry: ["registrar"] },
    boundaries: [{ id: "B" }, { id: "B1", config: { parents: ["B"] } }, { id: "B2", config: { parents: ["B"] } }],
    options: { monotoneOnly: true },
  });
  const registrar = inquiry.handleFor("registry");
  registrar.witnessCover("B", ["B1", "B2"], "halves");
  // The inquiry refuses the target, which would leave the witnessed cover unverified.
  assert.equal(guardAt(() => registrar.declareRefinementTarget("T", "B", [])), "G30");
  registrar.declareBoundary("T", { parents: ["B1"] });
  registrar.closeDomain("T", "T is closed");
  // Below a cell the cover stands. A target is not closed whole.
  registrar.declareRefinementTarget("U", "B1", []);
  assert.equal(guardAt(() => registrar.closeDomain("U")), "G65");

  // A declaration that the registry refuses leaves none either, on a name that is taken and on a free one.
  const bs = registry();
  assert.equal(guardAt(() => bs.defineBoundary("C", target("B"))), "G03");
  assert.equal(guardAt(() => bs.defineBoundary("D", { ...target("B"), handles: [{ id: "z", criterion: "I", kind: "contingent" }] })), "G25");
  assert.deepEqual(marks(bs), []);
  assert.deepEqual(bs.refinementTargets(), []);
}

function test_a_copy_of_the_registry_holds_the_marks(): void {
  const bs = registry();
  bs.defineBoundary("D", target("B", "C"));
  bs.defineBoundary("E", target("B"));
  const copy = bs.clone();
  assert.deepEqual(marks(copy), ["D", "E"]);
  // Each has marks of its own from here on.
  copy.defineBoundary("F", target("B"));
  bs.defineBoundary("G", target("B"));
  assert.deepEqual([marks(copy), marks(bs)], [["D", "E", "F"], ["D", "E", "G"]]);
  // `D` has two parents, and a request on the copy is refused for it as on the registry itself.
  assert.deepEqual([answerOn(copy), answerOn(bs), answerOn(registry())], ["G75", "G75", "no refusal"]);
}

function test_a_registry_put_back_before_the_declaration_holds_no_mark(): void {
  const bs = registry();
  bs.defineBoundary("D", target("B"));
  const before = bs.clone();
  bs.defineBoundary("E", target("B", "C"));
  const after = bs.clone();
  assert.deepEqual(marks(bs), ["D", "E"]);
  bs.restore(before);
  assert.deepEqual(marks(bs), ["D"]);
  assert.deepEqual(bs.refinementTargets(), ["D"]);
  bs.restore(after);
  assert.deepEqual(marks(bs), ["D", "E"], "a state after the declaration holds it");
  bs.restore(before);
  assert.equal(answerOn(bs), "no refusal");
}

function test_a_name_taken_back_can_be_declared_as_an_ordinary_boundary(): void {
  const bs = registry();
  const before = bs.clone();
  bs.defineBoundary("D", target("B", "C"));
  bs.restore(before);
  bs.defineBoundary("D", { parents: ["B", "C"] });
  assert.deepEqual(marks(bs), []);
  assert.equal(answerOn(bs), "no refusal", "an ordinary boundary may have two parents");
  // And the other way round: a name that was an ordinary boundary's can be a target's.
  const other = registry();
  const free = other.clone();
  other.defineBoundary("D", { parents: ["B", "C"] });
  other.restore(free);
  other.defineBoundary("D", target("B", "C"));
  assert.deepEqual(marks(other), ["D"]);
  assert.equal(answerOn(other), "G75");
}

test("CORE-21: a declaration that the inquiry refuses leaves no mark of a refinement target", test_a_refused_declaration_leaves_no_mark);
test("CORE-21: a copy of the registry holds the marks of its refinement targets", test_a_copy_of_the_registry_holds_the_marks);
test("CORE-21: a registry put back to a state before the declaration holds no mark of the target", test_a_registry_put_back_before_the_declaration_holds_no_mark);
test("CORE-21: a name whose declaration was undone can be declared again as an ordinary boundary", test_a_name_taken_back_can_be_declared_as_an_ordinary_boundary);
