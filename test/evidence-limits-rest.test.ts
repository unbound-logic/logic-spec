/**
 * CORE-23 item 8 (spec/core.md §2 item 7): the limit of provenance entries does not count what the criterion of
 * a request asks. Why the case has a file of its own: test/evidence-limits-cases.ts.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { or } from "../src/syntax.ts";
import { answerTo, denied, inquiry, M, PAST, W, type Predicate } from "./evidence-limits-cases.ts";

function test_the_limit_of_provenance_entries_does_not_count_what_the_criterion_asks(): void {
  const e = inquiry();
  e.observePositive("B", M("h"), "mh");
  // The denials of the two disjuncts witness that of the disjunction in pairs, on `B` and on `T`:
  // 2 * 360 * 360 = 259200 entries, past the limit of 250000. With 350 of each it would hold them.
  denied(e, 360, M("c"), W("c"));
  const either: Predicate = (t) => or(M(t), W(t));
  assert.throws(() => e.evaluate([either("c")]), PAST, "the criterion is not an item of the state");
  assert.equal(answerTo(e, either), "admitted");
}

test("CORE-23: the limit of provenance entries does not count what the criterion of a request asks besides the state with the claim", test_the_limit_of_provenance_entries_does_not_count_what_the_criterion_asks);
