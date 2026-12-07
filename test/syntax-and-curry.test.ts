import assert from "node:assert/strict";
import { test } from "node:test";
import {
  and,
  atom,
  bottom,
  checkRecursiveDefinition,
  checkRecursiveDefinitionSystem,
  equiv,
  exists,
  flip,
  forall,
  itemKey,
  or,
  ref,
  refl,
  structImposs,
  implies,
} from "../src/syntax.ts";

function test_role_indexed_atomic_items_and_reserved_forms(): void {
  const boilOrderA = atom("Boils", [
    { role: "substance", handle: "h2o" },
    { role: "pressure", handle: "1atm" },
  ]);
  const boilOrderB = atom("Boils", [
    { role: "pressure", handle: "1atm" },
    { role: "substance", handle: "h2o" },
  ]);
  assert.equal(itemKey(boilOrderA), itemKey(boilOrderB));

  const unary = atom("White", [{ role: "subject", handle: "swan_1" }]);
  assert.equal(unary.kind, "atom");
  assert.equal(itemKey(unary), "White(subject:swan_1)");

  const bot = bottom();
  assert.equal(bot.kind, "bottom");
  assert.equal(itemKey(bot), "⊥");

  const eq = equiv("B_macro", "river_t0", "river_t1");
  assert.equal(eq.kind, "equiv");
  assert.equal(itemKey(eq), "(river_t0 ≈_B_macro river_t1)");
}

function test_compound_items_and_structural_impossibility_shorthand(): void {
  const a = atom("A");
  const c = atom("C");
  const compound = forall(
    "x",
    "D",
    implies(and(a, flip(c)), or(a, exists("y", "D", equiv("D", "x", "y")))),
  );
  assert.equal(compound.kind, "forall");

  const imposs = structImposs(a);
  assert.equal(imposs.kind, "implies");
  if (imposs.kind === "implies") {
    assert.equal(imposs.antecedent, a);
    assert.equal(imposs.consequent.kind, "bottom");
  }
  assert.equal(itemKey(imposs), "(A() → ⊥)");

  const r = refl(0, "B", "+", a);
  assert.equal(r.kind, "refl");
  assert.equal(itemKey(r), "Refl_0(B ⊩+ A())");
}

function test_curry_firewall_blocks_all_four_vectors_and_allows_cross_stage(): void {
  const z = atom("MoonIsCheese");

  // Vector 1: K := K → Z (direct negative recursion left of →)
  const v1 = checkRecursiveDefinition({
    name: "K",
    level: 0,
    body: implies(ref("K"), z),
  });
  assert.equal(v1.ok, false);
  if (!v1.ok) {
    assert.equal(v1.violation, "left-of-implies");
  }

  // Vector 2: K_n := Refl_k(Σ ; B ⊩+ K_n) → Z (same-level reflection diagonal)
  const v2SameLevel = checkRecursiveDefinition({
    name: "K_n",
    level: 1,
    body: implies(refl(1, "B", "+", ref("K_n")), z),
  });
  assert.equal(v2SameLevel.ok, false);
  if (!v2SameLevel.ok) {
    assert.equal(v2SameLevel.violation, "stratification-violation");
  }

  const v2LowerK = checkRecursiveDefinition({
    name: "K_n",
    level: 1,
    body: implies(refl(0, "B", "+", ref("K_n")), z),
  });
  assert.equal(v2LowerK.ok, false);
  if (!v2LowerK.ok) {
    assert.equal(v2LowerK.violation, "stratification-violation");
  }

  // Valid cross-stage reflection: K_{t+1} := Refl_t(Σ_t ; B ⊩+ K_t) → Z is well-formed
  const known = new Map<string, number>([["K_t", 0]]);
  const crossStage = checkRecursiveDefinition(
    {
      name: "K_t1",
      level: 1,
      body: implies(refl(0, "B", "+", ref("K_t")), z),
    },
    known,
  );
  assert.equal(crossStage.ok, true);

  // Vector 3: K := (~K) → Z (polarity flip disguise)
  const v3 = checkRecursiveDefinition({
    name: "K",
    level: 0,
    body: implies(flip(ref("K")), z),
  });
  assert.equal(v3.ok, false);
  if (!v3.ok) {
    assert.equal(v3.violation, "polarity-flip");
  }

  // Vector 4: K := ∀(y : B ⊓ [K]) Z (contravariant boundary promotion)
  const v4 = checkRecursiveDefinition({
    name: "K",
    level: 0,
    body: forall("y", "B", z, ref("K")),
  });
  assert.equal(v4.ok, false);
  if (!v4.ok) {
    assert.equal(v4.violation, "boundary-promotion");
  }

  // Strictly positive recursive definition is permitted
  const positive = checkRecursiveDefinition({
    name: "Stream",
    level: 0,
    body: and(atom("Head"), ref("Stream")),
  });
  assert.equal(positive.ok, true);
}

function test_mutual_recursion_curry_firewall_and_positive_systems(): void {
  const z = atom("MoonIsCheese");

  // Mutual left-of-implies cycle: X := Y → Z, Y := X
  const mutImplies = checkRecursiveDefinitionSystem([
    { name: "X", level: 0, body: implies(ref("Y"), z) },
    { name: "Y", level: 0, body: ref("X") },
  ]);
  assert.equal(mutImplies.ok, false);
  if (!mutImplies.ok) {
    assert.equal(mutImplies.violation, "left-of-implies");
  }

  // Mutual polarity flip cycle: X := ~Y, Y := X
  const mutFlip = checkRecursiveDefinitionSystem([
    { name: "X", level: 0, body: flip(ref("Y")) },
    { name: "Y", level: 0, body: ref("X") },
  ]);
  assert.equal(mutFlip.ok, false);
  if (!mutFlip.ok) {
    assert.equal(mutFlip.violation, "polarity-flip");
  }

  // Mutual boundary promotion cycle: X := ∀(y : B ⊓ [Y]) Z, Y := X
  const mutBound = checkRecursiveDefinitionSystem([
    { name: "X", level: 0, body: forall("y", "B", z, ref("Y")) },
    { name: "Y", level: 0, body: ref("X") },
  ]);
  assert.equal(mutBound.ok, false);
  if (!mutBound.ok) {
    assert.equal(mutBound.violation, "boundary-promotion");
  }

  // 3-node cycle traversing a contravariant edge: X := A ∧ Y, Y := W → Z, W := X
  const cycle3 = checkRecursiveDefinitionSystem([
    { name: "X", level: 0, body: and(atom("A"), ref("Y")) },
    { name: "Y", level: 0, body: implies(ref("W"), z) },
    { name: "W", level: 0, body: ref("X") },
  ]);
  assert.equal(cycle3.ok, false);
  if (!cycle3.ok) {
    assert.equal(cycle3.violation, "left-of-implies");
  }

  // Mutual reflection stratification violation: A (lvl 1) := Refl_0(B), B (lvl 1) := Refl_0(A)
  const mutRefl = checkRecursiveDefinitionSystem([
    { name: "A", level: 1, body: refl(0, "Bnd", "+", ref("B")) },
    { name: "B", level: 1, body: refl(0, "Bnd", "+", ref("A")) },
  ]);
  assert.equal(mutRefl.ok, false);
  if (!mutRefl.ok) {
    assert.equal(mutRefl.violation, "stratification-violation");
  }

  // Permitted mutual strictly positive recursion: EvenList / OddList
  const posSystem = checkRecursiveDefinitionSystem([
    { name: "EvenList", level: 0, body: or(atom("Empty"), and(atom("Elem"), ref("OddList"))) },
    { name: "OddList", level: 0, body: and(atom("Elem"), ref("EvenList")) },
  ]);
  assert.equal(posSystem.ok, true);

  // Permitted non-cyclic negative dependencies: NotP := ~P, Rule := P → Q
  const acyclicNeg = checkRecursiveDefinitionSystem([
    { name: "P", level: 0, body: atom("BaseP") },
    { name: "NotP", level: 0, body: flip(ref("P")) },
    { name: "Rule", level: 0, body: implies(ref("P"), atom("Q")) },
  ]);
  assert.equal(acyclicNeg.ok, true);
}

/**
 * repro-liar-through-reflection of docs/design-review.md (audit-mt2-statement, G1): a Liar through a reflection meets the
 * reflection clause of MT-2 (1) and meets (2), and only the level clause of (1), CORE-3's "level-
 * stratified across every referenced definition", refuses it.
 */
function test_level_cover_refuses_a_liar_through_a_reflection(): void {
  const liar = { name: "X", level: 1, body: refl(0, "B", "-", ref("Y")) };
  // The one reflection reads Y at level 0 inside X at level 1 (0 ≤ 0 < 1), and neither edge is
  // contravariant; Y's declared level 0 is below the level 1 of its body X.
  const g1 = checkRecursiveDefinitionSystem([liar, { name: "Y", level: 0, body: ref("X") }]);
  assert.equal(g1.ok, false);
  if (!g1.ok) {
    assert.equal(g1.violation, "stratification-violation");
    assert.match(g1.reason, /"Y" declared level 0 is below required body level 1/);
  }
  // Raising Y to level 1 or 2 breaks the reflection clause instead.
  for (const level of [1, 2]) {
    const raised = checkRecursiveDefinitionSystem([liar, { name: "Y", level, body: ref("X") }]);
    assert.equal(raised.ok, false);
    if (!raised.ok) {
      assert.equal(raised.violation, "stratification-violation");
      assert.ok(raised.reason.includes(`via Refl_0 (target level ${level})`), raised.reason);
    }
  }
  // The level clause also refuses a system with no cycle.
  const acyclic = checkRecursiveDefinitionSystem([
    { name: "X", level: 0, body: ref("Y") },
    { name: "Y", level: 1, body: refl(0, "B", "+", atom("A")) },
  ]);
  assert.equal(acyclic.ok, false);
  if (!acyclic.ok) {
    assert.match(acyclic.reason, /"X" declared level 0 is below required body level 1/);
  }
}

/**
 * repro-kernel-flags-every-flip of docs/design-review.md (audit-mt2-statement, Q3): the kernel flags every polarity flip on a
 * cycle, not only one that feeds a conditional or a negative position, and the domain constraint of
 * an existential as well as of a universal.
 */
function test_strict_positivity_flags_every_flip_and_both_domain_constraints(): void {
  const z = atom("MoonIsCheese");
  const a = atom("A");
  const refused = (defs: Parameters<typeof checkRecursiveDefinitionSystem>[0], violation: string): void => {
    const r = checkRecursiveDefinitionSystem(defs);
    assert.equal(r.ok, false);
    if (!r.ok) assert.equal(r.violation, violation);
  };
  refused([{ name: "K", level: 0, body: flip(ref("K")) }], "polarity-flip");
  refused([{ name: "K", level: 0, body: flip(flip(ref("K"))) }], "polarity-flip");
  refused([{ name: "K", level: 0, body: or(a, flip(ref("K"))) }], "polarity-flip");
  refused(
    [
      { name: "X", level: 0, body: flip(ref("Y")) },
      { name: "Y", level: 0, body: ref("X") },
    ],
    "polarity-flip",
  );
  refused([{ name: "K", level: 0, body: forall("y", "B", z, ref("K")) }], "boundary-promotion");
  refused([{ name: "K", level: 0, body: exists("y", "B", z, ref("K")) }], "boundary-promotion");
  // A quantifier body is no domain constraint, and a contravariant edge on no cycle is admitted.
  assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 0, body: exists("y", "B", ref("K")) }]).ok, true);
  assert.equal(
    checkRecursiveDefinitionSystem([
      { name: "X", level: 0, body: implies(ref("Y"), z) },
      { name: "Y", level: 0, body: a },
    ]).ok,
    true,
  );
}

test("role-indexed atomic items and reserved forms", test_role_indexed_atomic_items_and_reserved_forms);
test("compound items and structural impossibility shorthand", test_compound_items_and_structural_impossibility_shorthand);
test("Curry firewall blocks all four vectors and allows cross-stage reflection", test_curry_firewall_blocks_all_four_vectors_and_allows_cross_stage);
test(
  "mutual recursion Curry firewall and positive definition systems",
  test_mutual_recursion_curry_firewall_and_positive_systems,
);
test("the level cover refuses a Liar through a reflection", test_level_cover_refuses_a_liar_through_a_reflection);
test(
  "strict positivity flags every flip and both domain constraints",
  test_strict_positivity_flags_every_flip_and_both_domain_constraints,
);
