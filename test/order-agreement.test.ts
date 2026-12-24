/**
 * The order-agreement property (core.md §2 item 7, the time-of-check reading, and §3's replay
 * invariant), over the first part of its random cases (`checkOrderAgreement`,
 * test/order-agreement-cases.ts) and over the named refinement cases.
 * test/order-agreement-rest.test.ts plays the other random cases.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { checkPair, checkReplay, normalize, removalsAfter, Run, snapshot, Tally } from "./order-agreement.ts";
import { checkOrderAgreement } from "./order-agreement-cases.ts";
import { namedRefineCases, type RefineStep } from "./random-refinements.ts";

function test_both_orders_of_a_pair_agree_and_admitted_refinements_replay(): void {
  checkOrderAgreement("the first");
}

test("both orders of a pair of steps agree, and an admitted refinement replays to its standing verdict", test_both_orders_of_a_pair_agree_and_admitted_refinements_replay);

/**
 * The named refinement cases (`namedRefineCases`), which hold the shapes random cases rarely reach,
 * a kept handle with evidence against it among them: the closure check in every state, the replay
 * invariant at the end, and every adjacent pair and every request against each removal before it.
 */
function test_named_cases_keep_the_order_agreement_the_replay_invariant_and_the_slot_closure(): void {
  const tally = new Tally();
  for (const raw of namedRefineCases()) {
    const found = normalize(raw);
    assert.ok(found !== undefined, `${raw.label}: its admitted steps replay`);
    const c = found.normal;
    const steps = c.steps;
    const run = new Run(c);
    steps.forEach((s, i) => {
      run.step(s);
      tally.noteSnapshot(snapshot(run.world), `${c.label} state ${i}`);
    });
    checkReplay(c, steps, run.world, snapshot(run.world), tally, `${c.label} final`);
    for (let k = 0; k + 1 < steps.length; k++) {
      checkPair(c, steps.slice(0, k), steps[k] as RefineStep, steps[k + 1] as RefineStep, tally, `${c.label} (${k}, ${k + 1})`);
    }
    steps.forEach((s, k) => {
      if (s.kind === "request") {
        for (const t of removalsAfter(steps, k)) {
          const where = `${c.label} (${k}, removal)`;
          checkPair(c, steps.slice(0, k), s, t, tally, where, ({ x, sx }) => checkReplay(c, x.admitted, x.world, sx, tally, `${where} X`));
        }
      }
    });
  }
  console.log(`order agreement over the named cases: ${tally.summary()}; closure ${JSON.stringify(tally.closure)}`);
  assert.deepEqual(tally.violations.slice(0, 10), [], `${tally.violations.length} violations`);
  assert.ok(tally.closure.withKept > 0 && tally.closure.withStanding > 0, "the closure check closes over kept handles and standing obligations");
  assert.ok(tally.count("replay:standing") > 0, "the replay invariant compares a standing refinement");
  assert.ok(tally.count("replay:skipped") < tally.count("replay:admitted") + tally.count("replay:standing"), "the replay invariant compares more refinements than it skips");
}

test("the named refinement cases keep the order agreement, the replay invariant and the closure of the slot report", test_named_cases_keep_the_order_agreement_the_replay_invariant_and_the_slot_closure);
