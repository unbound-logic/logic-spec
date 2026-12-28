/**
 * CORE-23 item 9 over the random states that test/claimant-acts.test.ts leaves in a plain run
 * (`checkRandomStates`, test/claimant-acts-cases.ts), and what the two files play between them.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { AN_OPEN_STAGE_WITH_A_THEOREM, checkRandomStates, statesOf } from "./claimant-acts-cases.ts";
import { defaultSeeds } from "./differential-states.ts";

function test_the_two_files_play_each_random_state_once(): void {
  const all = [AN_OPEN_STAGE_WITH_A_THEOREM, ...defaultSeeds(59, 40)];
  const sorted = (seeds: readonly number[]): number[] => [...seeds].sort((a, b) => a - b);
  assert.equal(new Set(all).size, 41);
  assert.deepEqual(sorted([...statesOf("the first", {}).seeds, ...statesOf("the other", {}).seeds]), sorted(all), "a plain run plays each of the 41 states in one of the two files");
  // The fuzz workflow names the first file and not the other, so that file plays all that the variables ask for.
  for (const [env, count] of [
    [{ UL_FUZZ_MULTIPLIER: "1" }, 40],
    [{ UL_FUZZ_MULTIPLIER: "50" }, 2000],
    [{ UL_FUZZ_MULTIPLIER: "" }, 40],
    [{ UL_FUZZ_SEED: "" }, 40],
  ] as const) {
    assert.deepEqual(statesOf("the first", env).seeds, [AN_OPEN_STAGE_WITH_A_THEOREM, ...defaultSeeds(59, count)], `the first file plays everything with ${JSON.stringify(env)}`);
  }
  assert.deepEqual(statesOf("the first", { UL_FUZZ_SEED: "7" }).seeds, [7]);
}

function test_an_act_of_the_claimant_turns_no_refusal_into_an_admission_over_the_other_states(): void {
  assert.deepEqual(checkRandomStates("the other"), statesOf("the other").seeds, "every state of this file is compared");
}

test("CORE-23: on the other random states an act of the claimant turns no refusal into an admission except in the ways CORE-23 states", test_an_act_of_the_claimant_turns_no_refusal_into_an_admission_over_the_other_states);
test("the two files with random states of item 9 play each state once, and a run with a variable plays all of them in the first", test_the_two_files_play_each_random_state_once);
