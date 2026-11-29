import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { and, atom, equiv, type Item } from "../src/syntax.ts";
import { evaluatePi } from "./oracle/pi-sigma.ts";

// audit-composite-key-collision: identifiers are arbitrary strings, so an internal key joined with
// a separator merges distinct parts as soon as an identifier holds that separator. Each test below
// names identifiers that the old NUL (or comma) joins merged, and checks that the kernel, and the
// oracle where it builds the same key, keeps them apart.

function handle(id: string): HandleSpec {
  return { id, criterion: `I(${id})`, kind: "structural" };
}

function test_a_meet_of_identifiers_holding_nul_stays_the_greatest_lower_bound(): void {
  // The pairs (a, b\0c) and (a\0b, c) joined to one key: the disjointness declared for the first
  // was read for the second, although E lies below a\0b and c.
  const b = new BoundarySystem();
  for (const id of ["a", "b\0c", "a\0b", "c"]) b.defineBoundary(id);
  b.defineBoundary("E", { parents: ["a\0b", "c"] });
  b.declareDisjoint("a", "b\0c");
  assert.deepEqual(b.meetStatus("a", "b\0c"), { kind: "disjoint" });
  assert.deepEqual(b.meetStatus("a\0b", "c"), { kind: "overlap", meet: "E" });
  b.declareDisjoint("a\0b", "b\0c");
  assert.deepEqual(b.meetStatus("a\0b", "c"), { kind: "overlap", meet: "E" });

  // A registered meet's pair is read back from its key: the pair (p\0q, r), not (p, q).
  const m = new BoundarySystem();
  for (const id of ["p\0q", "r", "p", "q"]) m.defineBoundary(id);
  m.defineBoundary("M", { parents: ["p\0q", "r"] });
  m.defineMeet("p\0q", "r", "M");
  m.defineBoundary("X", { parents: ["p\0q", "r"] });
  m.defineBoundary("Y", { parents: ["p", "q"] });
  assert.equal(m.refines("X", "M"), true);
  assert.equal(m.refines("Y", "M"), false);
}

/** T covered by {x\0y, z}; x below x\0y beside a disjoint w, and y\0z below z. */
function nulCovers(): BoundarySystem {
  const c = new BoundarySystem();
  c.defineBoundary("T");
  c.defineBoundary("x\0y", { parents: ["T"] });
  c.defineBoundary("z", { parents: ["T"] });
  c.declareDisjoint("x\0y", "z");
  c.defineBoundary("x", { parents: ["x\0y"] });
  c.defineBoundary("w", { parents: ["x\0y"] });
  c.declareDisjoint("x", "w");
  c.defineBoundary("y\0z", { parents: ["z"] });
  return c;
}

function test_cover_signatures_keep_cells_holding_nul_apart(): void {
  // {x\0y, z} and {x, y\0z} joined to one signature: the second, invalid, read as witnessed.
  const c = nulCovers();
  c.registerCover("T", ["x\0y", "z"]);
  assert.deepEqual(c.judgeCover("T", ["x", "y\0z"]), { kind: "invalid", witnesses: ["w"] });
  assert.equal(c.isWitnessedCover("T", ["x", "y\0z"]), false);
  assert.equal(c.isWitnessedCover("T", ["x\0y", "z"]), true);

  // Registered first and rejected, the invalid cover no longer hides the valid one.
  const d = nulCovers();
  const invalid = d.registerCover("T", ["x", "y\0z"]);
  d.registerCover("T", ["x\0y", "z"]);
  assert.deepEqual(d.coverValidity(invalid), { kind: "invalid", witnesses: ["w"] });
  assert.equal(d.isWitnessedCover("T", ["x\0y", "z"]), true);
  assert.equal(d.isWitnessedCover("T", ["x", "y\0z"]), false);
}

function test_each_base_change_of_a_cover_is_made_once_whatever_its_names(): void {
  // The base changes of {c1, c2} ▷ T and of {c2} ▷ T\0c1 had one key. T comes first and its
  // cover's base changes are all blocked (c1's overlap with each sub-boundary is unknown), so the
  // base change of {c2} to S, which gives {Z} ▷ S, was skipped.
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("c1", { parents: ["T"] });
  b.defineBoundary("T\0c1", { parents: ["T"] });
  b.defineBoundary("c2", { parents: ["T\0c1"] });
  b.defineBoundary("S", { parents: ["T\0c1"] });
  b.defineBoundary("Z", { parents: ["S", "c2"] });
  b.registerCover("T", ["c1", "c2"]);
  b.registerCover("T\0c1", ["c2"]);
  assert.deepEqual(b.witnessedCoversOf("S"), [["S"], ["Z"]]);
  assert.equal(b.isWitnessedCover("S", ["Z"]), true);
}

function test_monotone_growth_refuses_replacing_a_cover_by_one_of_the_same_joined_cells(): void {
  // Under monotoneOnly, replacing {x\0y, z} by {x, y\0z} under one identifier withdraws the cover;
  // the two cell lists joined to one signature, so the Declare was admitted.
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("x\0y", { parents: ["T"] });
  b.defineBoundary("z", { parents: ["T"] });
  b.declareDisjoint("x\0y", "z");
  b.defineBoundary("x", { parents: ["x\0y"] });
  b.defineBoundary("y\0z", { parents: ["z"] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  const P = atom("P");
  const id = e.witnessCover("T", ["x\0y", "z"]);
  e.observePositive("x\0y", P, "w1");
  e.observePositive("z", P, "w2");
  assert.equal(e.evaluate([P]).localStatus("T", P), "Grounded");
  b.withdrawCover(id);
  b.registerCover("T", ["x", "y\0z"], id);
  assert.equal(b.isWitnessedCover("T", ["x", "y\0z"]), true);
  assert.equal(b.isWitnessedCover("T", ["x\0y", "z"]), false);
  assert.throws(() => e.evaluate([P]), new RegExp(`withdraw the cover "${id}"`));
}

function test_congruence_chains_only_through_a_shared_term(): void {
  // a ≈_x y\0z and z ≈_{x\0y} w share no term, but the transitivity lookup joined boundary and
  // handle with NUL, so both kernel and oracle chained them into a ≈_x w on x\0y.
  const b = new BoundarySystem();
  b.defineBoundary("x", { handles: [handle("a"), handle("y\0z"), handle("z"), handle("w")] });
  b.defineBoundary("x\0y", { parents: ["x"], handles: [handle("z"), handle("w")] });
  const e = new InquiryEngine(b);
  const first = equiv("x", "a", "y\0z");
  const second = equiv("x\0y", "z", "w");
  e.observePositive("x", first, "o1");
  e.observePositive("x\0y", second, "o2");
  const chained = equiv("x", "a", "w");
  const kernel = e.evaluate([chained]);
  assert.equal(kernel.localStatus("x\0y", chained), "Open");
  assert.equal(kernel.localStatus("x", chained), "Open");
  const oracle = evaluatePi({
    boundaries: b,
    observations: [
      { boundary: "x", polarity: "+", item: first },
      { boundary: "x\0y", polarity: "+", item: second },
    ],
    queries: [chained],
  });
  assert.equal(oracle.at("x\0y", chained).localStatus, "Open");
  assert.equal(oracle.at("x", chained).localStatus, "Open");

  // A chain through the shared term y\0z still grounds a ≈_x w, in both.
  const link = equiv("x", "y\0z", "w");
  e.observePositive("x", link, "o3");
  assert.equal(e.evaluate([chained]).localStatus("x\0y", chained), "Grounded");
  const linked = evaluatePi({
    boundaries: b,
    observations: [
      { boundary: "x", polarity: "+", item: first },
      { boundary: "x\0y", polarity: "+", item: second },
      { boundary: "x", polarity: "+", item: link },
    ],
    queries: [chained],
  });
  assert.equal(linked.at("x\0y", chained).localStatus, "Grounded");
}

function test_witness_entries_keep_leaf_sets_apart(): void {
  // An observation named "a,b" and the pair of observations a and b joined to one leaf key, so the
  // entry of P ∧ Q that rests on a and b was dropped as a duplicate of the base entry "a,b".
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const P = atom("P");
  const Q = atom("Q");
  const PQ = and(P, Q);
  e.observePositive("B", P, "a");
  e.observePositive("B", Q, "b");
  e.observePositive("B", PQ, "a,b");
  const leaves = e
    .evaluate([PQ])
    .liveGrounds("B", "+", PQ)
    .map((entry) => (entry.provenance.kind === "derived" ? entry.provenance.baseLeaves : [entry.provenance.kind]));
  assert.deepEqual(leaves.filter((l) => l.length === 2 && l[0] === "a" && l[1] === "b"), [["a", "b"]]);
}

function test_proof_dependencies_keep_grounds_and_covers_apart(): void {
  // (B, +, s\0+\0R) and (B\0+\0s, +, R) joined to one dependency, so the theorem outlived the
  // retraction of the second ground.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B\0+\0s");
  b.defineBoundary("D", { parents: ["B", "B\0+\0s"] });
  const e = new InquiryEngine(b);
  const left = atom("s\0+\0R");
  const right = atom("R");
  e.observePositive("B", left, "o1");
  e.observePositive("B\0+\0s", right, "o2");
  const ground = (boundary: string, item: Item): ProofNode => ({
    kind: "weaken-boundary",
    proof: { kind: "live-ground", boundary, polarity: "+", item },
    toBoundary: "D",
  });
  const proof: ProofNode = { kind: "and-intro", left: ground("B", left), right: ground("B\0+\0s", right) };
  const res = admitVerifiedDerivation(e, proof, "thm");
  assert.equal(res.ok, true);
  assert.deepEqual(res.ok ? res.requiredGrounds : [], [
    { boundary: "B", polarity: "+", item: left },
    { boundary: "B\0+\0s", polarity: "+", item: right },
  ]);
  const both = and(left, right);
  assert.equal(e.evaluate([both]).localStatus("D", both), "Grounded");
  e.retract("o2");
  assert.equal(e.evaluate([both]).localStatus("D", both), "Open");

  // The covers (T, {a\0b, c}) and (T, {a, b\0c}) joined to one key, so a derivation that glues
  // through both depended on only one.
  const c = new BoundarySystem();
  c.defineBoundary("T");
  c.defineBoundary("a\0b", { parents: ["T"] });
  c.defineBoundary("c", { parents: ["T"] });
  c.declareDisjoint("a\0b", "c");
  c.defineBoundary("a", { parents: ["a\0b"] });
  c.defineBoundary("b\0c", { parents: ["c"] });
  const g = new InquiryEngine(c);
  g.witnessCover("T", ["a\0b", "c"]);
  g.witnessCover("T", ["a", "b\0c"]);
  const P = atom("P");
  const Q = atom("Q");
  g.observePositive("a\0b", P, "p1");
  g.observePositive("c", P, "p2");
  g.observePositive("a", Q, "q1");
  g.observePositive("b\0c", Q, "q2");
  const glue = (item: Item, cells: readonly string[]): ProofNode => ({
    kind: "cover-glue",
    boundary: "T",
    item,
    cellProofs: cells.map((cell) => ({ cell, proof: { kind: "live-ground", boundary: cell, polarity: "+", item } })),
  });
  const glued = verifyDerivation(g, { kind: "and-intro", left: glue(P, ["a\0b", "c"]), right: glue(Q, ["a", "b\0c"]) });
  assert.deepEqual(glued.ok ? glued.requiredCovers : [], [
    { boundary: "T", cells: ["a\0b", "c"] },
    { boundary: "T", cells: ["a", "b\0c"] },
  ]);
}

test("a meet of identifiers holding NUL stays the greatest lower bound", test_a_meet_of_identifiers_holding_nul_stays_the_greatest_lower_bound);
test("cover signatures keep cells holding NUL apart", test_cover_signatures_keep_cells_holding_nul_apart);
test("each base change of a cover is made once, whatever its names", test_each_base_change_of_a_cover_is_made_once_whatever_its_names);
test("monotone growth refuses replacing a cover by one of the same joined cells", test_monotone_growth_refuses_replacing_a_cover_by_one_of_the_same_joined_cells);
test("congruence chains only through a shared term", test_congruence_chains_only_through_a_shared_term);
test("witness entries keep leaf sets apart", test_witness_entries_keep_leaf_sets_apart);
test("proof dependencies keep grounds and covers apart", test_proof_dependencies_keep_grounds_and_covers_apart);
