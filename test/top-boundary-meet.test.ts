import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";

// audit-top-boundary-meet: a registered meet is the greatest lower bound of its pair (core.md §2
// item 4) when the pair holds ⊤_B as well. Every boundary's up-set holds ⊤_B, one declared with no
// parents included, and the check of inferred refinement covers ⊤_B, so defineMeet(a, a, m) and
// defineMeet(a, ⊤_B, m) are accepted only for m = a, a = ⊤_B included.

function test_top_meet_top_is_top_alone(): void {
  const b = new BoundarySystem();
  b.defineBoundary("M");
  b.defineBoundary("X");
  const version = b.version;
  // ⊤_B lies below both members and not below M, so M is no greatest lower bound.
  assert.throws(() => b.defineMeet(TOP_BOUNDARY, TOP_BOUNDARY, "M"), /"⊤_B" and "M" would refine each other/);
  // The refused meet leaves nothing behind: no boundary is inferred below M, later ones neither.
  assert.equal(b.version, version);
  assert.equal(b.refines("X", "M"), false);
  b.defineBoundary("Y");
  assert.equal(b.refines("Y", "M"), false);
  assert.deepEqual(b.meetStatus(TOP_BOUNDARY, TOP_BOUNDARY), { kind: "overlap", meet: TOP_BOUNDARY });
  // ⊤_B itself is accepted, and changes nothing that refines reads.
  b.defineMeet(TOP_BOUNDARY, TOP_BOUNDARY, TOP_BOUNDARY);
  assert.equal(b.refines("X", "M"), false);
  assert.equal(b.refines("M", TOP_BOUNDARY), true);
  assert.deepEqual(b.meetStatus(TOP_BOUNDARY, TOP_BOUNDARY), { kind: "overlap", meet: TOP_BOUNDARY });
}

function test_a_boundary_with_no_parents_meets_top_in_itself(): void {
  const b = new BoundarySystem();
  b.defineBoundary("X", { parents: [] });
  b.defineBoundary("m", { parents: ["X"] });
  // X lies below X and ⊤_B, and not below m.
  assert.throws(() => b.defineMeet("X", TOP_BOUNDARY, "m"), /"X" and "m" would refine each other/);
  assert.throws(() => b.defineMeet(TOP_BOUNDARY, "X", "m"), /"X" and "m" would refine each other/);
  assert.equal(b.refines("X", "m"), false);
  b.defineMeet("X", TOP_BOUNDARY, "X");
  assert.deepEqual(b.meetStatus("X", TOP_BOUNDARY), { kind: "overlap", meet: "X" });
  assert.equal(b.refines("m", "X"), true);
  assert.equal(b.refines("X", "m"), false);
}

function test_a_meet_with_itself_or_top_is_the_boundary_itself(): void {
  // The same rule for a boundary under ⊤_B by default, by an empty parent list, and through a
  // parent declared with an empty one.
  for (const parents of [undefined, [], ["R"]]) {
    const b = new BoundarySystem();
    b.defineBoundary("R", { parents: [] });
    b.defineBoundary("A", parents === undefined ? {} : { parents });
    b.defineBoundary("Sub", { parents: ["A"] });
    const ctx = `parents ${JSON.stringify(parents)}`;
    assert.throws(() => b.defineMeet("A", "A", "Sub"), /"A" and "Sub" would refine each other/, ctx);
    assert.throws(() => b.defineMeet("A", TOP_BOUNDARY, "Sub"), /"A" and "Sub" would refine each other/, ctx);
    assert.equal(b.refines("A", "Sub"), false, ctx);
    b.defineMeet("A", "A", "A");
    b.defineMeet("A", TOP_BOUNDARY, "A");
    assert.deepEqual(b.meetStatus("A", TOP_BOUNDARY), { kind: "overlap", meet: "A" }, ctx);
    assert.deepEqual(b.meetStatus("A", "A"), { kind: "overlap", meet: "A" }, ctx);
  }
  // Through R, declared with no parents, ⊤_B lies above S as well: R ⊓ ⊤_B is R, not S below it.
  const c = new BoundarySystem();
  c.defineBoundary("R", { parents: [] });
  c.defineBoundary("S", { parents: ["R"] });
  assert.throws(() => c.defineMeet("R", TOP_BOUNDARY, "S"), /"R" and "S" would refine each other/);
}

function test_meets_below_top_keep_their_inference(): void {
  // Roots declared with no parents meet as any other pair: a registered meet is inferred above
  // every boundary below both members, and a pair of roots has no meet until one is registered.
  const b = new BoundarySystem();
  b.defineBoundary("L", { parents: [] });
  b.defineBoundary("F", { parents: [] });
  b.defineBoundary("LF", { parents: ["L", "F"] });
  b.defineBoundary("Probe", { parents: ["L", "F"] });
  assert.throws(() => b.meetStatus("L", "F"), /Ambiguous meet/);
  b.defineMeet("L", "F", "LF");
  assert.equal(b.refines("Probe", "LF"), true);
  assert.deepEqual(b.meetStatus("L", "F"), { kind: "overlap", meet: "LF" });
  assert.deepEqual(b.meetStatus("LF", TOP_BOUNDARY), { kind: "overlap", meet: "LF" });
}

test("top meet top is top alone", test_top_meet_top_is_top_alone);
test("a boundary with no parents meets top in itself", test_a_boundary_with_no_parents_meets_top_in_itself);
test("a meet with itself or top is the boundary itself", test_a_meet_with_itself_or_top_is_the_boundary_itself);
test("meets below top keep their inference", test_meets_below_top_keep_their_inference);
