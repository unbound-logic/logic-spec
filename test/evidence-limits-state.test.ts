/**
 * CORE-23 item 8 (spec/core.md §2 item 7): a state past the limit of provenance entries has no evaluation, also
 * when nothing besides the state is asked. Why the case has a file of its own: test/evidence-limits-cases.ts.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { atom, implies, or } from "../src/syntax.ts";
import { denied, inquiry, M, PAST, W } from "./evidence-limits-cases.ts";

function test_a_state_past_the_limit_of_provenance_entries_has_no_evaluation(): void {
  const e = inquiry();
  // The denials of the two disjuncts witness that of the disjunction in pairs, on `B` and on `T`:
  // 2 * 360 * 360 = 259200 entries, past the limit of 250000.
  denied(e, 360, M("c"), W("c"));
  assert.doesNotThrow(() => e.evaluate(), "nothing in the state asks for the disjunction");
  e.observePositive("B", implies(or(M("c"), W("c")), atom("Q")), "law");
  assert.throws(() => e.evaluate(), PAST, "the law asks for it");
}

test("CORE-23: a state past the limit of provenance entries has no evaluation, with nothing asked besides it", test_a_state_past_the_limit_of_provenance_entries_has_no_evaluation);
