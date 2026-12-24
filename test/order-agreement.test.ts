/**
 * The order-agreement property over random cases (core.md §2 item 7, the time-of-check reading,
 * and §3's replay invariant): random refinement cases with random later transitions, from
 * `randomRefineCase` with the option `later`, each reduced to its admitted steps
 * (`normalize`, test/order-agreement.ts).
 *
 * For each case the test swaps pairs of steps on top of the steps before the first and classifies
 * each pair by its four verdicts (`checkPair`): adjacent pairs, a request with a later step that
 * changes evidence, a request with the removal of something in force before it, a request the case
 * refused with an admitted step before it, and a random pair; and, until the pairs have logged it,
 * each kind of transition a case draws and each kind of thing a case removes.
 * Each state the test reads gets the closure check of the slot report, and the case's final state
 * the replay invariant, with the kernel's own identity of requests (one request key, every record
 * of it erased).
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { TRANSITION_KINDS } from "../src/transitions.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { checkPair, checkReplay, normalize, removalsAfter, Run, snapshot, Tally, type PlayedPair } from "./order-agreement.ts";
import { namedRefineCases, randomRefineCase, type RefineStep } from "./random-refinements.ts";

/** The suite of the order-agreement property; `UL_FUZZ_SEED` and `UL_FUZZ_MULTIPLIER` apply. */
const ORDER_SUITE = 50;
/**
 * Cases per run. Set from the dry run of the mutation command (`scripts/mutation/run-tests.mjs`)
 * when the test was written, and not to be lowered for speed (`mutation-test-bounds`). The first 17
 * cases draw every kind of transition, which the test asks of its pairs.
 */
const ORDER_CASES = 17;
/** Pairs per case of each selection. */
const ADJACENT_PAIRS = 3;
const EVIDENCE_PAIRS = 3;
const REFUSED_PAIRS = 3;
const REMOVAL_PAIRS = 4;
const RANDOM_PAIRS = 1;

/** The kinds of step that can change the evidence a refinement was admitted on. */
const EVIDENCE_KINDS: ReadonlySet<RefineStep["kind"]> = new Set(["observe", "retract", "withdraw", "declare", "collapse", "incompatibility", "close", "close-slot", "witness", "theorem", "derive"]);

/** `count` distinct integers of [min, max], or all of them when there are fewer. */
function distinct(rng: Rng, min: number, max: number, count: number): number[] {
  const all = Array.from({ length: Math.max(0, max - min + 1) }, (_, i) => min + i);
  const out: number[] = [];
  while (out.length < count && all.length > 0) {
    out.push(...all.splice(rng.int(0, all.length - 1), 1));
  }
  return out;
}

function test_both_orders_of_a_pair_agree_and_admitted_refinements_replay(): void {
  const { seeds, replay } = suiteSeeds(ORDER_SUITE, ORDER_CASES);
  const tally = new Tally();
  let normalized = 0;
  let pairs = 0;
  const removed = new Set<string>();
  const onPlayed =
    (c: Parameters<typeof checkReplay>[0], where: string) =>
    ({ x, sx }: PlayedPair): void => {
      checkReplay(c, x.admitted, x.world, sx, tally, `${where} X`);
    };
  for (const seed of seeds) {
    const label = `order-agreement seed ${seed}`;
    const found = normalize(randomRefineCase(new Rng(seed), label, { later: true }));
    if (found === undefined) {
      tally.add("case:not-normalized", label);
      continue;
    }
    normalized += 1;
    const c = found.normal;
    const steps = c.steps;
    const rng = new Rng(seed + 0x5eed);

    const run = new Run(c);
    const logged = steps.map((s) => run.step(s).kinds);
    const final = snapshot(run.world);
    tally.noteSnapshot(final, `${label} final`);
    checkReplay(c, steps, run.world, final, tally, `${label} final`);

    const pair = (k: number, t2: RefineStep, where: string, after?: (played: PlayedPair) => void): void => {
      pairs += 1;
      checkPair(c, steps.slice(0, k), steps[k] as RefineStep, t2, tally, `${label} ${where}`, after);
    };
    for (const k of distinct(rng, 0, steps.length - 2, ADJACENT_PAIRS)) {
      pair(k, steps[k + 1] as RefineStep, `(${k}, ${k + 1})`);
    }
    // A step that logs a kind no pair has logged yet, against the step before it, so that the pairs
    // reach every kind the cases draw.
    for (let j = 1; j < steps.length; j++) {
      if ((logged[j] ?? []).some((kind) => !tally.kinds.has(kind))) {
        pair(j - 1, steps[j] as RefineStep, `(${j - 1}, ${j}) for its kind`);
      }
    }
    // A request admitted at k against a later step that changes evidence: where a refinement's
    // verdict moves, so the replay invariant is checked on the order that admits the request first.
    const evidence = steps.flatMap((s, k) =>
      s.kind !== "request" ? [] : steps.slice(k + 1).flatMap((t, i) => (EVIDENCE_KINDS.has(t.kind) ? [[k, k + 1 + i] as const] : [])),
    );
    for (const i of distinct(rng, 0, evidence.length - 1, EVIDENCE_PAIRS)) {
      const [k, j] = evidence[i] as readonly [number, number];
      pair(k, steps[j] as RefineStep, `(${k}, ${j})`, onPlayed(c, `${label} (${k}, ${j})`));
    }
    // A request admitted at k against the removal of something in force before it: a Retract of an
    // observation or a Withdraw of a constraint, the steps most likely to move its verdict.
    const removals = steps.flatMap((s, k) => (s.kind === "request" ? removalsAfter(steps, k).map((t) => [k, t] as const) : []));
    const removing = (t: RefineStep): string => (t.kind === "withdraw" ? `withdraw ${steps.find((s) => "id" in s && s.id === t.id)?.kind}` : t.kind);
    const chosen = new Set(distinct(rng, 0, removals.length - 1, REMOVAL_PAIRS));
    // And the first removal of each kind of thing removed, a Withdraw by what it withdraws.
    removals.forEach(([, t], i) => {
      if (!removed.has(removing(t))) {
        removed.add(removing(t));
        chosen.add(i);
      }
    });
    for (const i of chosen) {
      const [k, t] = removals[i] as readonly [number, RefineStep];
      pair(k, t, `(${k}, removal)`, onPlayed(c, `${label} (${k}, removal)`));
    }
    // A request the case refused, against the admitted step just before it and one further back.
    for (const r of found.refused.filter((r) => r.after > 0).slice(0, REFUSED_PAIRS)) {
      for (const k of new Set([r.after - 1, rng.int(0, r.after - 1)])) {
        pair(k, r.step, `(${k}, refused request after ${r.after})`, onPlayed(c, `${label} (${k}, refused request)`));
      }
    }
    for (let i = 0; i < RANDOM_PAIRS && steps.length > 2; i++) {
      const k = rng.int(0, steps.length - 2);
      const j = rng.int(k + 1, steps.length - 1);
      pair(k, steps[j] as RefineStep, `(${k}, ${j})`);
    }
  }

  const replayed = tally.count("replay:admitted") + tally.count("replay:standing");
  console.log(
    `order agreement over ${seeds.length} cases (${normalized} normalized, ${pairs} pairs${replay ? ", replay" : ""}): ${tally.summary()}; ` +
      `closure ${JSON.stringify(tally.closure)}; reach ${[...tally.reach].sort().map(([g, n]) => `${g}:${n}`).join(" ")}; ` +
      `kinds no pair logged: ${TRANSITION_KINDS.filter((k) => !tally.kinds.has(k)).join(" ") || "none"}`,
  );
  assert.deepEqual(tally.violations.slice(0, 10), [], `${tally.violations.length} violations`);
  if (!replay) {
    assert.ok(normalized > 0, "some case normalizes");
    assert.ok(tally.count("agree") > 0, "some pair agrees with no verdict moving");
    assert.ok(tally.total("refusedFirst:") > 0, "some step is refused first and admitted after");
    assert.ok(replayed > 0, "the replay invariant compares some request");
    assert.ok(tally.count("replay:skipped") < replayed, "the replay invariant compares more requests than it skips");
    assert.ok(tally.closure.withSlots > 0, "the closure check has a slot to close over");
    assert.deepEqual(TRANSITION_KINDS.filter((k) => !tally.kinds.has(k)), [], "the pairs log every kind of transition");
  }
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
