/**
 * CORE-23 item 8 (spec/core.md §2 item 7): the limit of provenance entries does not count what a check of a
 * request asks a closed stage for together. Why the case has a file of its own: test/evidence-limits-cases.ts.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { and, atom, implies, or, refl, type Item } from "../src/syntax.ts";
import { answerTo, denied, inquiry, M, N, PAST, W, Z } from "./evidence-limits-cases.ts";

function test_the_limit_of_provenance_entries_does_not_count_what_a_closed_stage_is_asked_together(): void {
  const e = inquiry();
  e.observePositive("B", N("h"), "nh");
  e.observeNegative("B", N("c"), "nc");
  // Each disjunction below has 2 * 255 * 255 = 130050 entries at this stage, as the pairs stand on `B` and
  // on `T`. The state asks the stage for one of them at a time, within the limit of 250000, or it would refuse
  // the request; the check of the links asks for both together, 260100. With 240 of each the limit would hold both.
  denied(e, 255, M("c"), W("c"), Z("c"));
  assert.throws(() => e.evaluate([W("c"), Z("c")].map((other) => or(M("c"), other))), PAST, "both together pass the limit");
  const stage = e.stage;
  const deniedThen = (other: Item): Item => refl(1, "B", "-", or(M("c"), other), stage);
  e.observePositive("B", implies(and(deniedThen(W("c")), deniedThen(Z("c"))), atom("Q")), "law");
  assert.equal(answerTo(e, N), "admitted");
}

test("CORE-23: the limit of provenance entries does not count what a check of a request asks a closed stage for together", test_the_limit_of_provenance_entries_does_not_count_what_a_closed_stage_is_asked_together);
