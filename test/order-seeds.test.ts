/**
 * The order-agreement property from seeded pre-states (`test/order-seeds.ts`): the known order
 * dependences, each as the state just before its two steps. From each pre-state the test plays one
 * further step of the seed's alphabet, swaps every pair of alphabet steps on the pre-state, and
 * swaps the seed's own pair after each other alphabet step: two and three steps past the pre-state.
 * Every pair is classified as in the random property (`checkPair`), every state it reads gets the
 * closure check of the slot report, and every state both orders reach gets the replay invariant.
 *
 * The seeds reach shapes that random cases rarely do (a refinement standing on a later transition
 * of each kind, a theorem out of force, a meet replaced, two refinements that shut each other out),
 * so each seed's own pair is pinned to the class its reproduction found.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { checkPair, checkReplay, Run, snapshot, Tally, type PlayedPair } from "./order-agreement.ts";
import { orderSeeds } from "./order-seeds.ts";
import type { RefineStep } from "./random-refinements.ts";

/**
 * The class of each seed's own pair (its alphabet's first two steps) on the pre-state, in the order
 * of `orderSeeds()`: the refinement admitted first and refused after, by the guard its
 * reproduction found, with the standing obligation of that guard's code in the order that admits it
 * (replayed); the theorem out of force in the order that admits it (credited); the meet refused in
 * both orders (agree); the meet's replacement, which the open ledger row excuses (overlay); and the
 * cross-wired pair, each refinement shutting the other out (mutual).
 */
const SEED_PAIR: readonly string[] = [
  "admittedFirst:replayed:G14",
  "admittedFirst:replayed:G14",
  "admittedFirst:replayed:G14",
  "admittedFirst:replayed:G14",
  "admittedFirst:replayed:G14",
  "admittedFirst:replayed:G14",
  "agree",
  "admittedFirst:replayed:G16k",
  "admittedFirst:replayed:G16k",
  "admittedFirst:replayed:G17b",
  "admittedFirst:replayed:G18",
  "admittedFirst:credited:G37",
  "admittedFirst:credited:G37",
  "admittedFirst:credited:G37",
  "admittedFirst:replayed:G45",
  "admittedFirst:overlay:kernel-meet-replacement:G41",
  "mutual:G45+G45",
];

/** The second pair two seeds carry, by seed index: the alphabet indices and the class. */
const SECOND_PAIR: ReadonlyMap<number, readonly [number, number, string]> = new Map([
  [9, [0, 2, "admittedFirst:replayed:G17b"]],
  [10, [2, 3, "admittedFirst:replayed:G18"]],
]);

/** The alphabet steps refused alone on the pre-state, by seed index: a derivation before its premise, and the meet the seed keeps as a control. */
const REFUSED_ALONE: ReadonlyMap<number, readonly number[]> = new Map([
  [2, [2]],
  [6, [1]],
]);

function test_seeded_pre_states_keep_the_order_agreement_and_the_replay_invariant(): void {
  const seeds = orderSeeds();
  assert.equal(seeds.length, SEED_PAIR.length, "one expected class per seed");
  const tally = new Tally();
  let pairs = 0;
  seeds.forEach((seed, index) => {
    const label = `seed ${index} (${seed.label})`;
    const pre = new Run(seed);
    seed.steps.forEach((s, i) => assert.equal(pre.step(s).verdict, "admitted", `${label}: pre-state step ${i} is admitted`));
    const preSnap = snapshot(pre.world);
    tally.noteSnapshot(preSnap, `${label} pre-state`);
    checkReplay(seed, seed.steps, pre.world, preSnap, tally, `${label} pre-state`);

    const both =
      (where: string) =>
      ({ x, y, sx, sy }: PlayedPair): void => {
        checkReplay(seed, x.admitted, x.world, sx, tally, `${where} X`);
        checkReplay(seed, y.admitted, y.world, sy, tally, `${where} Y`);
      };
    const pair = (prefix: readonly RefineStep[], i: number, j: number, where: string): string => {
      pairs += 1;
      const name = `${label} ${where} (${i}, ${j})`;
      return checkPair(seed, prefix, seed.alphabet[i] as RefineStep, seed.alphabet[j] as RefineStep, tally, name, both(name));
    };

    const alone = seed.alphabet.map((a) => {
      const run = new Run(seed);
      seed.steps.forEach((s) => run.step(s));
      return run.step(a).verdict;
    });
    const refusedAlone = alone.flatMap((v, i) => (v === "admitted" ? [] : [i]));
    assert.deepEqual(refusedAlone, REFUSED_ALONE.get(index) ?? [], `${label}: the alphabet steps refused alone`);

    for (let i = 0; i < seed.alphabet.length; i++) {
      for (let j = i + 1; j < seed.alphabet.length; j++) {
        const cls = pair(seed.steps, i, j, "pre-state");
        if (i === 0 && j === 1) {
          assert.equal(cls, SEED_PAIR[index], `${label}: the seed's own pair`);
        }
        const second = SECOND_PAIR.get(index);
        if (second !== undefined && second[0] === i && second[1] === j) {
          assert.equal(cls, second[2], `${label}: the seed's second pair`);
        }
      }
    }
    // The seed's own pair after one further admitted step of the alphabet.
    for (let a = 2; a < seed.alphabet.length; a++) {
      if (alone[a] === "admitted") {
        pair([...seed.steps, seed.alphabet[a] as RefineStep], 0, 1, `after step ${a}`);
      }
    }
  });

  const replayed = tally.count("replay:admitted") + tally.count("replay:standing");
  console.log(
    `order agreement over ${seeds.length} seeds (${pairs} pairs): ${tally.summary()}; ` +
      `closure ${JSON.stringify(tally.closure)}; reach ${[...tally.reach].sort().map(([g, n]) => `${g}:${n}`).join(" ")}`,
  );
  assert.deepEqual(tally.violations.slice(0, 10), [], `${tally.violations.length} violations`);
  assert.ok(tally.count("replay:standing") > 0 && replayed > tally.count("replay:standing"), "the replay invariant compares standing and admitted refinements");
  assert.ok(tally.count("replay:skipped") < replayed, "the replay invariant compares more refinements than it skips");
  assert.ok(tally.closure.withStanding > 0 && tally.closure.withSharedSlot > 0, "the closure check closes over standing obligations and shared slots");
}

test("from each seeded pre-state, both orders of a pair agree and admitted refinements replay to their standing verdicts", test_seeded_pre_states_keep_the_order_agreement_and_the_replay_invariant);
