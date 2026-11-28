// Behavioral checks of the syntax layer that the earlier suites left open: the shape of built
// items, the canonical itemKey, capture-avoiding substitution, the collectors, item levels and
// the Curry firewall's level and positivity checks.
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  and,
  atom,
  bottom,
  checkRecursiveDefinition,
  checkRecursiveDefinitionSystem,
  collectAllIdentifiers,
  collectBoundaryRefs,
  collectHandles,
  collectRelations,
  computeItemLevel,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  or,
  ref,
  refl,
  reflStatus,
  substituteHandle,
  type Item,
  type WellFormedResult,
} from "../src/syntax.ts";

const A = atom("A");
const Z = atom("Z");
const P = (handle: string): Item => atom("P", [{ role: "arg", handle }]);
const P2 = (a: string, b: string): Item =>
  atom("P2", [
    { role: "a", handle: a },
    { role: "b", handle: b },
  ]);
const sorted = (s: ReadonlySet<string>): string[] => [...s].sort();

function test_constructors_leave_absent_options_out_of_the_item(): void {
  assert.deepStrictEqual(forall("x", "D", A), { kind: "forall", variable: "x", domain: "D", body: A });
  assert.deepStrictEqual(exists("x", "D", A), { kind: "exists", variable: "x", domain: "D", body: A });
  assert.deepStrictEqual(refl(0, "B", "-", A), {
    kind: "refl",
    reflectedLevel: 0,
    targetBoundary: "B",
    targetPolarity: "-",
    targetItem: A,
  });
  assert.deepStrictEqual(reflStatus(1, 2, "B", A, "Grounded"), {
    kind: "refl",
    reflectedLevel: 1,
    targetBoundary: "B",
    targetPolarity: "+",
    targetItem: A,
    targetStage: 2,
    targetStatus: "Grounded",
  });
}

function test_item_keys_are_canonical_for_roles_constraints_stages_and_references(): void {
  // Roles sort by name, then by handle within one role.
  assert.equal(
    itemKey(atom("R", [
      { role: "r2", handle: "a" },
      { role: "r1", handle: "z" },
    ])),
    "R(r1:z,r2:a)",
  );
  const sameRole = (first: string, second: string): Item =>
    atom("R", [
      { role: "r", handle: first },
      { role: "r", handle: second },
    ]);
  assert.equal(itemKey(sameRole("b", "a")), "R(r:a,r:b)");
  assert.equal(itemKey(sameRole("a", "b")), "R(r:a,r:b)");

  // A domain constraint is part of the key.
  assert.equal(itemKey(forall("x", "D", A, Z)), "∀(x:D ⊓ [Z()]).A()");
  assert.equal(itemKey(exists("x", "D", A, Z)), "∃(x:D ⊓ [Z()]).A()");
  assert.notEqual(itemKey(forall("x", "D", A, Z)), itemKey(forall("x", "D", A)));
  assert.notEqual(itemKey(exists("x", "D", A, Z)), itemKey(exists("x", "D", A)));

  // A status reflection names its stage, or "?" when it has none.
  assert.equal(itemKey(reflStatus(0, 3, "B", A, "Open")), "Refl_0@Σ3(B : A() == Open)");
  assert.notEqual(itemKey(reflStatus(0, 1, "B", A, "Open")), itemKey(reflStatus(0, 2, "B", A, "Open")));
  const unstaged: Item = {
    kind: "refl",
    reflectedLevel: 0,
    targetBoundary: "B",
    targetPolarity: "+",
    targetItem: A,
    targetStatus: "Open",
  };
  assert.equal(itemKey(unstaged), "Refl_0@Σ?(B : A() == Open)");

  assert.equal(itemKey(ref("K")), "@K");
}

function test_substitution_rewrites_each_side_and_keeps_reflection_fields(): void {
  assert.deepStrictEqual(substituteHandle(ref("K"), "x", "y"), ref("K"));
  assert.deepStrictEqual(substituteHandle(equiv("B", "a", "b"), "a", "z"), equiv("B", "z", "b"));
  assert.deepStrictEqual(substituteHandle(equiv("B", "a", "b"), "b", "z"), equiv("B", "a", "z"));

  assert.deepStrictEqual(substituteHandle(refl(0, "B", "+", P("a")), "a", "z"), refl(0, "B", "+", P("z")));
  assert.deepStrictEqual(substituteHandle(refl(0, "B", "-", P("a"), 2), "a", "z"), refl(0, "B", "-", P("z"), 2));
  assert.deepStrictEqual(
    substituteHandle(reflStatus(1, 3, "B", P("a"), "Excluded"), "a", "z"),
    reflStatus(1, 3, "B", P("z"), "Excluded"),
  );
  const unstaged = (handle: string): Item => ({
    kind: "refl",
    reflectedLevel: 0,
    targetBoundary: "B",
    targetPolarity: "+",
    targetItem: P(handle),
    targetStatus: "Collision",
  });
  assert.deepStrictEqual(substituteHandle(unstaged("a"), "a", "z"), unstaged("z"));
}

function test_substitution_renames_a_bound_variable_only_to_avoid_capture(): void {
  // No capture: the replacement is the bound variable but the substituted handle is not free.
  assert.equal(itemKey(substituteHandle(forall("y", "D", P("y")), "x", "y")), "∀(y:D).P(arg:y)");
  assert.equal(itemKey(substituteHandle(exists("y", "D", P("y"), P("y")), "x", "y")), "∃(y:D ⊓ [P(arg:y)]).P(arg:y)");
  // No capture: a free handle is replaced by another handle.
  assert.equal(itemKey(substituteHandle(forall("y", "D", P2("x", "y")), "x", "z")), "∀(y:D).P2(a:z,b:y)");
  // Capture: the bound variable takes the first fresh name y_1, y_2, ...
  assert.equal(itemKey(substituteHandle(forall("y", "D", P2("x", "y")), "x", "y")), "∀(y_1:D).P2(a:y,b:y_1)");
  assert.equal(
    itemKey(substituteHandle(forall("y", "D", and(P2("x", "y"), P("y_1"))), "x", "y")),
    "∀(y_2:D).(P2(a:y,b:y_2) ∧ P(arg:y_1))",
  );
  assert.equal(
    itemKey(substituteHandle(exists("y", "D", P("y"), P2("x", "y")), "x", "y")),
    "∃(y_1:D ⊓ [P2(a:y,b:y_1)]).P(arg:y_1)",
  );
}

function test_collectors_return_exactly_the_identifiers_boundaries_relations_and_free_handles(): void {
  // No bound variable also occurs as a handle, so each collector shows where it found what.
  const item = and(
    equiv("B1", "a", "b"),
    or(
      forall("x", "D1", implies(P("c"), flip(bottom())), P("e")),
      exists("y", "D2", and(refl(0, "B2", "+", P("d")), ref("K"))),
    ),
  );
  assert.deepStrictEqual(sorted(collectAllIdentifiers(item)), ["a", "b", "c", "d", "e", "x", "y"]);
  assert.deepStrictEqual(sorted(collectBoundaryRefs(item)), ["B1", "B2", "D1", "D2"]);
  assert.deepStrictEqual(sorted(collectRelations(item)), ["P", "≈_B1"]);
  assert.deepStrictEqual(sorted(collectHandles(item)), ["a", "b", "c", "d", "e"]);

  assert.deepStrictEqual(sorted(collectHandles(equiv("B", "a", "b"))), ["a", "b"]);
  assert.deepStrictEqual(sorted(collectHandles(forall("x", "D", equiv("B", "x", "b")))), ["b"]);
  assert.deepStrictEqual(sorted(collectHandles(forall("x", "D", equiv("B", "a", "x")))), ["a"]);
  assert.deepStrictEqual(sorted(collectHandles(implies(P("a"), P("b")))), ["a", "b"]);
  assert.deepStrictEqual(sorted(collectHandles(exists("x", "D", P("a")))), ["a"]);
  assert.deepStrictEqual(sorted(collectHandles(forall("x", "D", P("x"), P("c")))), ["c"]);
  assert.deepStrictEqual(sorted(collectHandles(refl(0, "B", "+", P("e")))), ["e"]);
}

function test_item_levels_count_every_reflection_once_per_nesting(): void {
  const r0 = refl(0, "B", "+", A);
  assert.equal(computeItemLevel(bottom()), 0);
  assert.equal(computeItemLevel(equiv("B", "a", "b")), 0);
  assert.equal(computeItemLevel(flip(r0)), 1);
  assert.equal(computeItemLevel(exists("x", "D", r0)), 1);
  assert.equal(computeItemLevel(forall("x", "D", A, refl(1, "B", "+", A))), 2);
  assert.equal(computeItemLevel(refl(2, "B", "+", A)), 3);
  assert.equal(computeItemLevel(refl(0, "B", "+", refl(3, "B", "+", A))), 5);
}

function violation(res: WellFormedResult): string {
  assert.equal(res.ok, false);
  if (res.ok) {
    return "";
  }
  assert.notEqual(res.reason, "");
  return res.violation;
}

function test_definition_systems_refuse_bad_levels_duplicates_and_hidden_reflections(): void {
  const strat = "stratification-violation";
  // Levels are non-negative integers, also where nothing else would refuse the definition.
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 0.5, body: A })), strat);
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: -1, body: ref("K") })), strat);
  // Names are unique.
  assert.equal(
    violation(checkRecursiveDefinitionSystem([
      { name: "K", level: 0, body: A },
      { name: "K", level: 0, body: Z },
    ])),
    strat,
  );
  // A reflection whose target outranks it is refused wherever it sits, though the declared level
  // covers the body's level.
  const deep = refl(0, "B", "+", refl(0, "B", "+", Z));
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 2, body: deep })), strat);
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 2, body: forall("y", "B", Z, deep) })), strat);
  // A reflection at the definition's own level is refused by the walk itself, also where a nested
  // reflection's level is not a number and the level of the body cannot be compared.
  assert.equal(
    violation(checkRecursiveDefinition({ name: "K", level: 1, body: refl(1, "B", "+", refl(Number.NaN, "B", "+", Z)) })),
    strat,
  );
  // A body above the declared level through an external definition.
  assert.equal(
    violation(checkRecursiveDefinition({ name: "K", level: 1, body: ref("Ext") }, new Map([["Ext", 3]]))),
    strat,
  );
}

function test_definition_systems_find_negative_cycles_in_every_position(): void {
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 0, body: or(A, flip(ref("K"))) })), "polarity-flip");
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 0, body: implies(A, flip(ref("K"))) })), "polarity-flip");
  assert.equal(
    violation(checkRecursiveDefinition({ name: "K", level: 0, body: exists("y", "B", Z, ref("K")) })),
    "boundary-promotion",
  );
  assert.equal(violation(checkRecursiveDefinition({ name: "K", level: 0, body: implies(ref("K"), Z) })), "left-of-implies");

  // Positive or acyclic dependencies pass, and report the least level of the bodies.
  assert.deepStrictEqual(checkRecursiveDefinition({ name: "K", level: 0, body: forall("y", "B", ref("K")) }), {
    ok: true,
    minLevel: 0,
  });
  assert.deepStrictEqual(
    checkRecursiveDefinitionSystem([
      { name: "X", level: 0, body: flip(ref("Y")) },
      { name: "Y", level: 0, body: A },
      { name: "W", level: 0, body: ref("X") },
    ]),
    { ok: true, minLevel: 0 },
  );
  assert.deepStrictEqual(
    checkRecursiveDefinition(
      { name: "K_t1", level: 1, body: implies(refl(0, "B", "+", ref("K_t")), Z) },
      new Map([["K_t", 0]]),
    ),
    { ok: true, minLevel: 1 },
  );
}

test("constructors leave absent options out of the item", test_constructors_leave_absent_options_out_of_the_item);
test("item keys are canonical for roles, constraints, stages and references", test_item_keys_are_canonical_for_roles_constraints_stages_and_references);
test("substitution rewrites each side and keeps reflection fields", test_substitution_rewrites_each_side_and_keeps_reflection_fields);
test("substitution renames a bound variable only to avoid capture", test_substitution_renames_a_bound_variable_only_to_avoid_capture);
test("collectors return exactly the identifiers, boundaries, relations and free handles", test_collectors_return_exactly_the_identifiers_boundaries_relations_and_free_handles);
test("item levels count every reflection once per nesting", test_item_levels_count_every_reflection_once_per_nesting);
test("definition systems refuse bad levels, duplicates and hidden reflections", test_definition_systems_refuse_bad_levels_duplicates_and_hidden_reflections);
test("definition systems find negative cycles in every position", test_definition_systems_find_negative_cycles_in_every_position);
