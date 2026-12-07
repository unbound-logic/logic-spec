import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { verifyDerivation } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  atom,
  checkRecursiveDefinition,
  checkRecursiveDefinitionSystem,
  implies,
  isNaturalLevel,
  ref,
  refl,
  reflectionLevelsAreNatural,
  reflStatus,
  type Item,
  type WellFormedResult,
} from "../src/syntax.ts";

// audit-reflection-level-domain: every level is a natural number (core.md §1 item 3). A level
// outside ℕ makes every stratification comparison false, so the Curry firewall, evaluation and
// refl-intro refuse a reflection or an external name whose level is not a non-negative integer,
// wherever it stands, and leave integer levels as they were.

const OUTSIDE = [NaN, -1, 1.5, Infinity] as const;
const K = ref("K");
const Z = atom("Z");

function refused(res: WellFormedResult, reason: RegExp, ctx: string): void {
  assert.equal(res.ok, false, ctx);
  assert.equal(res.ok ? undefined : res.violation, "stratification-violation", ctx);
  assert.match(res.ok ? "" : res.reason, reason, ctx);
}

function test_a_level_is_a_natural_number(): void {
  for (const level of [0, 1, 7]) {
    assert.equal(isNaturalLevel(level), true, String(level));
  }
  for (const level of OUTSIDE) {
    assert.equal(isNaturalLevel(level), false, String(level));
  }
  assert.equal(reflectionLevelsAreNatural(Z), true);
  assert.equal(reflectionLevelsAreNatural(refl(1, "B", "+", refl(0, "B", "+", Z))), true);
  for (const level of OUTSIDE) {
    assert.equal(reflectionLevelsAreNatural(refl(level, "B", "+", Z)), false, String(level));
    assert.equal(reflectionLevelsAreNatural(refl(2, "B", "+", refl(level, "B", "+", Z), 0)), false, String(level));
    assert.equal(reflectionLevelsAreNatural(implies(Z, reflStatus(level, 0, "B", Z, "Grounded"))), false, String(level));
  }
}

function test_the_firewall_refuses_reflection_levels_outside_the_naturals(): void {
  for (const level of OUTSIDE) {
    const ctx = `level ${level}`;
    const invalid = new RegExp(`reflects at invalid level ${level}; level must be a non-negative integer`);
    // The Liar-shaped K := Refl(B ⊩- K), which every integer level refuses.
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(level, "B", "-", K) }]), invalid, ctx);
    refused(checkRecursiveDefinition({ name: "K", level: 3, body: refl(level, "B", "+", Z) }), invalid, ctx);
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: reflStatus(level, 0, "B", K, "Excluded") }]), invalid, ctx);
    // In the consequent of an implication.
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 3, body: implies(Z, refl(level, "B", "+", Z)) }]), invalid, ctx);
    // Nested in a reflection at an integer level. The outer comparison reads the inner level
    // first: Infinity fails it, and the other levels pass it and are refused for themselves.
    const nested = checkRecursiveDefinitionSystem([{ name: "K", level: 4, body: refl(3, "B", "+", refl(level, "B", "+", Z)) }]);
    refused(nested, level === Infinity ? /failed stratification-violation via Refl_3/ : invalid, ctx);
  }
}

function test_the_firewall_refuses_external_levels_outside_the_naturals(): void {
  for (const level of OUTSIDE) {
    const ctx = `external level ${level}`;
    const invalid = new RegExp(`External name "Ext" has invalid level ${level}; level must be a non-negative integer`);
    const levels = new Map([["Ext", level]]);
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "+", ref("Ext")) }], levels), invalid, ctx);
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 0, body: ref("Ext") }], levels), invalid, ctx);
    // Every external level is checked, a name no definition reads included.
    refused(checkRecursiveDefinitionSystem([{ name: "K", level: 0, body: Z }], new Map([["Ok", 0], ["Ext", level]])), invalid, ctx);
    refused(checkRecursiveDefinition({ name: "K", level: 0, body: Z }, levels), invalid, ctx);
  }
}

function test_integer_levels_keep_their_stratification(): void {
  // A reflection reflects a judgment of level at most its own, at a level below its definition's.
  refused(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "-", K) }]), /failed stratification-violation via Refl_0/, "Refl_0 of K at 1");
  refused(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(1, "B", "+", Z) }]), /failed stratification-violation via Refl_1/, "Refl_1 at 1");
  assert.deepEqual(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "+", Z) }]), { ok: true, minLevel: 1 });
  assert.deepEqual(checkRecursiveDefinitionSystem([{ name: "K", level: 3, body: refl(2, "B", "+", refl(1, "B", "+", Z)) }]), { ok: true, minLevel: 3 });
  // External names keep their levels: Ext at 0 may be reflected at 0, Ext at 1 may not.
  assert.deepEqual(
    checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "+", ref("Ext")) }], new Map([["Ext", 0]])),
    { ok: true, minLevel: 1 },
  );
  // minLevel reads a body as the level cover does (audit-definition-min-level, repro-min-level-reads-zero): K reads A at 5
  // whether A is a definition of the system or an external name.
  assert.deepEqual(
    checkRecursiveDefinitionSystem([
      { name: "A", level: 5, body: atom("A0") },
      { name: "K", level: 5, body: ref("A") },
    ]),
    { ok: true, minLevel: 5 },
  );
  assert.deepEqual(
    checkRecursiveDefinitionSystem([{ name: "K", level: 5, body: ref("A") }], new Map([["A", 5]])),
    { ok: true, minLevel: 5 },
  );
  refused(
    checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "+", ref("Ext")) }], new Map([["Ext", 1]])),
    /target level 1/,
    "Ext at 1",
  );
  // A definition's own level is held to the same rule as before.
  for (const level of OUTSIDE) {
    refused(checkRecursiveDefinition({ name: "K", level, body: Z }), new RegExp(`Definition "K" has invalid level ${level}`), `definition level ${level}`);
  }
}

/** An engine one stage past +P on B. */
function staged(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", atom("P"), "p");
  return e;
}

function test_evaluation_gives_no_value_to_a_reflection_holding_a_level_outside_the_naturals(): void {
  const P = atom("P");
  const e = staged();
  const status = (it: Item): string => e.evaluate([it]).localStatus("B", it);
  for (const level of OUTSIDE) {
    const ctx = `level ${level}`;
    assert.equal(status(refl(level, "B", "+", P, 0)), "Open", ctx);
    assert.equal(status(refl(0, "B", "+", refl(level, "B", "+", P), 0)), "Open", ctx);
    assert.equal(status(refl(3, "B", "+", refl(level, "B", "+", P), 0)), "Open", ctx);
  }
  // Integer levels reflect as before: +P is absent at stage 0, and a level too low has no value.
  assert.equal(status(refl(0, "B", "+", P, 0)), "Excluded");
  assert.equal(status(refl(3, "B", "+", refl(0, "B", "+", P), 0)), "Excluded");
  assert.equal(status(refl(0, "B", "+", refl(0, "B", "+", P), 0)), "Open");
}

function test_refl_intro_refuses_a_reflection_holding_a_level_outside_the_naturals(): void {
  const P = atom("P");
  const e = staged();
  for (const level of OUTSIDE) {
    for (const reflItem of [refl(level, "B", "+", P, 0), refl(0, "B", "+", refl(level, "B", "+", P), 0), refl(3, "B", "+", refl(level, "B", "+", P), 0)]) {
      const res = verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem });
      assert.equal(res.ok ? "accepted" : res.violation, "stratification-violation", `level ${level}`);
      assert.match(res.ok ? "" : res.reason, /holds a level outside the natural numbers/, `level ${level}`);
    }
  }
  // Integer levels as before: a level too low is refused for its target's level, one high enough
  // reflects the record's absence at stage 0.
  const low = verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: refl(0, "B", "+", refl(0, "B", "+", P), 0) });
  assert.match(low.ok ? "" : low.reason, /cannot reflect item requiring level 1/);
  const high = verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: refl(3, "B", "+", refl(0, "B", "+", P), 0) });
  assert.equal(high.ok ? high.polarity : high.reason, "-");
}

test("a level is a natural number", test_a_level_is_a_natural_number);
test("the firewall refuses reflection levels outside the naturals", test_the_firewall_refuses_reflection_levels_outside_the_naturals);
test("the firewall refuses external levels outside the naturals", test_the_firewall_refuses_external_levels_outside_the_naturals);
test("integer levels keep their stratification", test_integer_levels_keep_their_stratification);
test("evaluation gives no value to a reflection holding a level outside the naturals", test_evaluation_gives_no_value_to_a_reflection_holding_a_level_outside_the_naturals);
test("refl-intro refuses a reflection holding a level outside the naturals", test_refl_intro_refuses_a_reflection_holding_a_level_outside_the_naturals);
