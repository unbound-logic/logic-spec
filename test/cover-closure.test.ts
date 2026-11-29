import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";

// audit-closure-pass-bound: the witnessed covers are closed under Transitivity and Meet-Stability
// until a pass adds no cover. Each test builds covers whose derivations take many steps and checks
// that the closure reaches its whole fixed point.

/** T covered by k cells, each the top of a chain of d single-cell covers a_i_0 ⊐ ... ⊐ a_i_d. */
function chains(k: number, d: number): BoundarySystem {
  const b = new BoundarySystem();
  b.defineBoundary("T");
  const cells: string[] = [];
  for (let i = 0; i < k; i++) {
    let prev = `a${i}_0`;
    b.defineBoundary(prev, { parents: ["T"] });
    cells.push(prev);
    for (let j = 1; j <= d; j++) {
      const cur = `a${i}_${j}`;
      b.defineBoundary(cur, { parents: [prev] });
      b.registerCover(prev, [cur]);
      prev = cur;
    }
  }
  b.registerCover("T", cells);
  return b;
}

function test_the_closure_reaches_every_refinement_of_every_cell(): void {
  // Every cell a_i_0 is witnessed as covered by each a_i_j, so T is covered by every choice of
  // one a_i_j per i: (d + 1)^k covers, with the identity cover {T} besides.
  const [k, d] = [3, 4];
  const b = chains(k, d);
  for (let i = 0; i < k; i++) {
    assert.equal(b.witnessedCoversOf(`a${i}_0`).length, d + 1);
    assert.equal(b.isWitnessedCover(`a${i}_0`, [`a${i}_${d}`]), true);
  }
  const covers = b.witnessedCoversOf("T");
  assert.equal(covers.length, (d + 1) ** k + 1);
  assert.equal(b.isWitnessedCover("T", ["a0_4", "a1_4", "a2_4"]), true);
  assert.equal(b.isWitnessedCover("T", ["a0_4", "a1_2", "a2_0"]), true);
  // A cell from another chain covers nothing of a_0_0.
  assert.equal(b.isWitnessedCover("a0_0", ["a1_4"]), false);
}

function test_the_closure_follows_a_nested_chain_of_covers_to_its_end(): void {
  // T0 ⊐ T1 ⊐ ... ⊐ T8, each Ti covered by {T(i+1), Ui} with Ui disjoint from T(i+1): T0 is
  // covered by {T8, U7, ..., U0}, reached by one transitivity step per link.
  const depth = 8;
  const b = new BoundarySystem();
  b.defineBoundary("T0");
  for (let i = 0; i < depth; i++) {
    b.defineBoundary(`T${i + 1}`, { parents: [`T${i}`] });
    b.defineBoundary(`U${i}`, { parents: [`T${i}`] });
    b.declareDisjoint(`T${i + 1}`, `U${i}`);
    b.registerCover(`T${i}`, [`T${i + 1}`, `U${i}`]);
  }
  const deepest = [`T${depth}`, ...Array.from({ length: depth }, (_, i) => `U${i}`)];
  assert.equal(b.isWitnessedCover("T0", deepest), true);
  for (let i = 0; i <= depth; i++) {
    // T0's covers: {T0} and, for each j ≥ 1, {Tj, U(j-1), ..., U0}.
    assert.equal(b.witnessedCoversOf(`T${i}`).length, depth - i + 1);
  }
}

test("the closure reaches every refinement of every cell", test_the_closure_reaches_every_refinement_of_every_cell);
test("the closure follows a nested chain of covers to its end", test_the_closure_follows_a_nested_chain_of_covers_to_its_end);
