import assert from "node:assert/strict";
import { test } from "node:test";
import type { M1Result } from "../src/engine.ts";
import { GUARD_IDS, GuardError, GuardFault, type GuardId, guardError, guardOf, refused, relayed, relayedError } from "../src/guards.ts";
import { GUARD_OUTCOMES } from "./guards/outcomes.ts";

// The guards at run time (K8). Every refusal is built by guardError or refused, which check its guard
// against GUARD_IDS; relayed and relayedError carry over a guard that was checked when its source was
// built. Stryker's StringLiteral mutator turns a guard's literal into "" (and "" into "Stryker was
// here!"), never into another guard, so a mutated literal at a site that a test executes throws a
// GuardFault where the site refused: these tests pin the check itself and the list it reads.

// The two strings Stryker's StringLiteral mutator puts in place of a string literal.
const MUTATED = ["", "Stryker was here!"];
const FAULT = /^kernel fault: a refusal names ".*", which is no guard of GUARD_IDS$/;

function test_tsc_rejects_a_refusal_that_no_guard_built(): void {
  const tagged: M1Result = refused("G16", { ok: false, violation: "M2-not-refuted", reason: "r" });
  // @ts-expect-error a refusal literal carries no brand, as it carries no guard
  const bare: M1Result = { ok: false, violation: "M2-not-refuted", reason: "r" };
  // @ts-expect-error a spread copy drops the brand, as it drops the guard
  const copy: M1Result = { ...tagged };
  assert.equal(guardOf(tagged), "G16");
  assert.equal(guardOf(bare), undefined);
  assert.equal(guardOf(copy), undefined);
  // A relay needs a source that carries a guard: a refusal value or a GuardError.
  assert.equal(guardOf(relayed(tagged, { ok: false })), "G16");
  // @ts-expect-error an unbranded object is no relay source
  relayed({ ok: false }, { ok: false });
  // @ts-expect-error neither is a plain Error
  relayedError(new Error("e"), "m");
  assert.equal(guardOf(relayedError(guardError("G01", "e"), "m")), "G01");
  // GuardError's constructor asks for a token that only guards.ts can name; called without it, the
  // message takes the guard's place, which is no guard.
  // @ts-expect-error a GuardError built outside guards.ts
  assert.throws(() => new GuardError("G01", "m"), GuardFault);
}

function test_guard_ids_are_the_guards_of_the_outcome_table_once_each(): void {
  // GUARD_OUTCOMES, a Record over GuardId that tsc holds complete, keeps its own copy of every ID in
  // test/, where no mutant reaches it: a mutated or emptied entry of GUARD_IDS differs from it.
  assert.equal(new Set(GUARD_IDS).size, GUARD_IDS.length, "no guard is listed twice");
  assert.deepEqual([...GUARD_IDS].sort(), Object.keys(GUARD_OUTCOMES).sort());
}

function test_every_guard_builds_a_refusal_that_carries_it(): void {
  for (const guard of GUARD_IDS) {
    const error = guardError(guard, `refused by ${guard}`);
    assert.ok(error instanceof GuardError);
    assert.equal(error.guard, guard);
    assert.equal(error.message, `refused by ${guard}`);
    assert.equal(guardOf(error), guard);
    assert.equal(guardOf(refused(guard, { ok: false })), guard);
    assert.equal(guardOf(relayed(error, { ok: false })), guard);
    assert.equal(guardOf(relayedError(refused(guard, { ok: false }), "m")), guard);
  }
}

function test_a_guard_outside_guard_ids_is_a_kernel_fault(): void {
  for (const bad of [...MUTATED, "G11", "g01", "G01 "]) {
    const guard = bad as GuardId;
    const fault = (e: unknown): boolean => e instanceof GuardFault && !(e instanceof GuardError) && FAULT.test(e.message) && e.message.includes(JSON.stringify(bad));
    assert.throws(() => guardError(guard, "m"), fault, `guardError(${JSON.stringify(bad)})`);
    const refusal = { ok: false };
    assert.throws(() => refused(guard, refusal), fault, `refused(${JSON.stringify(bad)})`);
    assert.equal(guardOf(refusal), undefined, "a refusal that faulted carries no guard");
  }
}

function test_a_relay_never_erases_a_guard(): void {
  // relayed names no guard of its own: from a source that carries none, the refusal keeps the guard
  // it had, and one that had none still has none.
  const tagged = refused("G16", { ok: false });
  // @ts-expect-error an unbranded object is no relay source
  assert.equal(relayed({ ok: false }, tagged), tagged);
  assert.equal(guardOf(tagged), "G16");
  const fresh = { ok: false };
  // @ts-expect-error an unbranded object is no relay source
  relayed({ ok: false }, fresh);
  assert.equal(guardOf(fresh), undefined);
  // guardOf reads no guard off a value that is not an object.
  for (const value of [undefined, null, "G16", 16, true]) {
    assert.equal(guardOf(value), undefined);
  }
}

test("tsc rejects a refusal that no guard built", test_tsc_rejects_a_refusal_that_no_guard_built);
test("GUARD_IDS lists the guards of the outcome table, each once", test_guard_ids_are_the_guards_of_the_outcome_table_once_each);
test("every guard builds a refusal that carries it, and relays keep it", test_every_guard_builds_a_refusal_that_carries_it);
test("a guard outside GUARD_IDS is a kernel fault, never a refusal", test_a_guard_outside_guard_ids_is_a_kernel_fault);
test("a relay never erases a guard, and a primitive carries none", test_a_relay_never_erases_a_guard);
