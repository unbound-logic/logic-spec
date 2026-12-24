/**
 * The random run of the order-agreement property (core.md §2 item 7, the time-of-check reading,
 * and §3's replay invariant): random refinement cases with random later transitions, from
 * `randomRefineCase` with the option `later`, each reduced to its admitted steps
 * (`normalize`, test/order-agreement.ts).
 *
 * For each case the run swaps pairs of steps on top of the steps before the first and classifies
 * each pair by its four verdicts (`checkPair`): adjacent pairs, a request with a later step that
 * changes evidence, a request with the removal of something in force before it, a request the case
 * refused with an admitted step before it, and a random pair; and, until the pairs have logged it,
 * each kind of transition a case draws and each kind of thing a case removes.
 * Each state the run reads gets the closure check of the slot report, and the case's final state
 * the replay invariant, with the kernel's own identity of requests (one request key, every record
 * of it erased).
 *
 * The cases are played in two parts, by test/order-agreement.test.ts and
 * test/order-agreement-rest.test.ts, so that neither file nears the bound of a test file on the
 * instrumented code (`mutation-test-bounds`). Each part ends with `everyKindCase`.
 */
import assert from "node:assert/strict";
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { atom, flip, forall, type Item } from "../src/syntax.ts";
import { TRANSITION_KINDS, type TransitionKind } from "../src/transitions.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { checkPair, checkReplay, normalize, removalsAfter, Run, snapshot, Tally, type PlayedPair } from "./order-agreement.ts";
import { randomRefineCase, type RefineCase, type RefineStep } from "./random-refinements.ts";

/** The suite of the order-agreement property; `UL_FUZZ_SEED` and `UL_FUZZ_MULTIPLIER` apply. */
const ORDER_SUITE = 50;
/**
 * Cases per run, over both parts. Set from the dry run of the mutation command
 * (`scripts/mutation/run-tests.mjs`) when the test was written, and not to be lowered for speed
 * (`mutation-test-bounds`).
 */
const ORDER_CASES = 12;
/** The first part has every third case, as the named cases are played in its file too. */
const EVERY_THIRD = 3;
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

/** The part of the random cases a test file plays. */
export type OrderPart = "the first" | "the other";

/** The seeds of one part, which may be none under a small `UL_FUZZ_MULTIPLIER`; a replayed seed (`UL_FUZZ_SEED`) is in both. */
function orderSeeds(part: OrderPart): { readonly seeds: readonly number[]; readonly replay: boolean } {
  const { seeds, replay } = suiteSeeds(ORDER_SUITE, ORDER_CASES);
  if (replay) {
    return { seeds, replay };
  }
  return { seeds: seeds.filter((_, i) => ((i + 1) % EVERY_THIRD === 0) === (part === "the first")), replay };
}

/**
 * A small case whose steps log every kind of transition between them, all of them admitted in this
 * order: `B` with the handles `c` and `h`, `B_star` without `c`, and a request that excises `c` by the
 * criterion `Marked`. `U`, `V` and `UV` carry no observation and are there for their meet.
 */
function everyKindCase(): RefineCase {
  const el = (relation: string, handle: string): Item => atom(relation, [{ role: "el", handle }]);
  const structural = (id: string): HandleSpec => ({ id, criterion: `I_B(${id})`, kind: "structural" });
  return {
    label: "every kind",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("B", { nativeRelations: ["A", "Marked"], handles: [structural("c"), structural("h")] });
      bs.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
      bs.defineBoundary("U", { parents: ["B"] });
      bs.defineBoundary("V", { parents: ["B"] });
      bs.defineBoundary("UV", { parents: ["U", "V"] });
      return bs;
    },
    steps: [
      { kind: "observe", boundary: "B", polarity: "-", item: el("A", "c"), id: "c_not_A" },
      { kind: "observe", boundary: "B", polarity: "-", item: el("Marked", "c"), id: "c_not_marked" },
      { kind: "observe", boundary: "B", polarity: "+", item: el("Marked", "h"), id: "h_marked" },
      { kind: "request", request: { fromBoundary: "B", toBoundary: "B_star", originalUniversal: forall("x", "B", el("A", "x")), targetRelation: "A", criterionItem: el("Marked", "x") } },
      { kind: "declare", edit: { op: "boundary", id: "B_c", parents: ["B"], keep: ["c"] } },
      { kind: "declare", edit: { op: "disjoint", a: "B_c", b: "B_star" } },
      { kind: "declare", edit: { op: "meet", a: "U", b: "V", meet: "UV" } },
      { kind: "declare", edit: { op: "cover", target: "B", cells: ["B_c", "B_star"], id: "cover" } },
      { kind: "witness", target: "B", cells: ["B_c", "B_star"], id: "witnessed" },
      { kind: "withdraw", id: "witnessed" },
      { kind: "incompatibility", boundary: "B", left: el("Marked", "h"), right: flip(el("A", "h")), id: "inc" },
      { kind: "withdraw", id: "inc" },
      { kind: "collapse", boundary: "B", item: el("A", "c"), id: "col" },
      { kind: "withdraw", id: "col" },
      { kind: "close", domain: "B_star", id: "closed" },
      { kind: "close-slot", domain: "B_star", item: forall("x", "B_star", el("A", "x")), id: "slot_closed" },
      { kind: "withdraw", id: "slot_closed" },
      {
        kind: "theorem",
        boundary: "B_star",
        polarity: "+",
        item: el("Marked", "h"),
        id: "marked_on_star",
        bases: ["h_marked"],
        grounds: [{ boundary: "B", polarity: "+", item: el("Marked", "h") }],
      },
      { kind: "retract", observation: "h_marked" },
    ],
  };
}

/**
 * Play one part of the random cases, and then the case of every kind, each adjacent pair of it: so
 * that the pairs log every kind of transition, and the replay invariant has a request to compare,
 * whatever the part draws.
 */
export function checkOrderAgreement(part: OrderPart): void {
  const { seeds, replay } = orderSeeds(part);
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
  // At the full number of cases, the random pairs alone meet each demand below but the one on kinds,
  // which the case of every kind would otherwise meet for them.
  if (!replay && suiteSeeds(ORDER_SUITE, ORDER_CASES).seeds.length >= ORDER_CASES) {
    assert.ok(tally.count("agree") > 0, "some random pair agrees with no verdict moving");
    assert.ok(tally.total("refusedFirst:") > 0, "some step of the random cases is refused first and admitted after");
    assert.ok(tally.count("replay:admitted") + tally.count("replay:standing") > 0, "the replay invariant compares some request of the random cases");
    assert.ok(tally.closure.withSlots > 0, "the closure check has a slot of the random cases to close over");
  }
  const undrawn = TRANSITION_KINDS.filter((k) => !tally.kinds.has(k));

  const every = everyKindCase();
  const everyRun = new Run(every);
  const everyLogged = new Set<TransitionKind>();
  for (const [i, s] of every.steps.entries()) {
    const played = everyRun.step(s);
    assert.equal(played.verdict, "admitted", `the case of every kind, step ${i}: ${played.message}`);
    for (const k of played.kinds) everyLogged.add(k);
  }
  assert.deepEqual(TRANSITION_KINDS.filter((k) => !everyLogged.has(k)), [], "the case of every kind logs every kind of transition");
  for (let k = 0; k + 1 < every.steps.length; k++) {
    const where = `every kind (${k}, ${k + 1})`;
    pairs += 1;
    checkPair(every, every.steps.slice(0, k), every.steps[k] as RefineStep, every.steps[k + 1] as RefineStep, tally, where, onPlayed(every, where));
  }

  const replayed = tally.count("replay:admitted") + tally.count("replay:standing");
  console.log(
    `order agreement, ${part} random cases, ${seeds.length} of them (${normalized} normalized, ${pairs} pairs${replay ? ", replay" : ""}): ${tally.summary()}; ` +
      `closure ${JSON.stringify(tally.closure)}; reach ${[...tally.reach].sort().map(([g, n]) => `${g}:${n}`).join(" ")}; ` +
      `kinds that only the case of every kind logged: ${undrawn.join(" ") || "none"}`,
  );
  assert.deepEqual(tally.violations.slice(0, 10), [], `${tally.violations.length} violations`);
  if (!replay) {
    assert.ok(normalized > 0 || seeds.length === 0, "some case normalizes");
    assert.ok(tally.count("agree") > 0, "some pair agrees with no verdict moving");
    assert.ok(tally.total("refusedFirst:") > 0, "some step is refused first and admitted after");
    assert.ok(replayed > 0, "the replay invariant compares some request");
    assert.ok(tally.count("replay:skipped") < replayed, "the replay invariant compares more requests than it skips");
    assert.ok(tally.closure.withSlots > 0, "the closure check has a slot to close over");
    assert.deepEqual(TRANSITION_KINDS.filter((k) => !tally.kinds.has(k)), [], "the pairs log every kind of transition");
  }
}
