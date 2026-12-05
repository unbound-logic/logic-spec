/**
 * Every theorem the proof checker admits is chained (formal/ULFormal/Pi/Flow.lean, `Climb` and
 * `State.ThmChained`): each premise of its rule in Π(Σ), the record of a base observation it names or
 * a ground it requires, lies on a boundary that the theorem's boundary reaches by the checker's
 * boundary moves read from the conclusion: up to a boundary it refines (Weaken-Boundary, and the
 * meet of Implies-Elim, And-Intro and Equiv-Subst) or into a cell of a cover the theorem names
 * (Cover-Glue, Or-Cover-Intro). The Lean proofs of MT-4 (3) take the condition as a hypothesis, and
 * the Lean evaluator refuses a state that breaks it (`unchainedTheorem`); this test checks it of the
 * kernel (test/random-derivations.ts): on one planted derivation for each rule kind of UL-Core,
 * which together take every boundary move, and on random derivations, whose number
 * UL_FUZZ_MULTIPLIER scales.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { everyKindTheoremStates, exFalsoRefused, isChained, randomTheoremState, RULE_KINDS } from "./random-derivations.ts";

function test_planted_theorems_are_chained(): void {
  const kinds = new Set<string>();
  for (const { kind, state } of everyKindTheoremStates()) {
    for (const t of state.theorems) {
      assert.ok(isChained(state.boundaries, state.observed, t), `[planted ${kind}] theorem ${t.theoremId} on ${t.boundary} is chained`);
      for (const k of t.kinds) {
        kinds.add(k);
      }
    }
  }
  const admissible = RULE_KINDS.filter((k) => k !== "ex-falso-bottom");
  assert.deepEqual(admissible.filter((k) => !kinds.has(k)), [], "the planted derivations use every rule kind of UL-Core");
}

function test_admitted_theorems_are_chained(): void {
  const { seeds, replay } = suiteSeeds(43, 1);
  let theorems = 0;
  for (const seed of seeds) {
    const ctx = `[theorem-chained seed ${seed}; replay with UL_FUZZ_SEED=${seed}]`;
    const state = randomTheoremState(new Rng(seed), { reflections: true });
    for (const t of state.theorems) {
      assert.ok(isChained(state.boundaries, state.observed, t), `${ctx} theorem ${t.theoremId} on ${t.boundary} is chained`);
      theorems += 1;
    }
  }
  if (!replay) {
    assert.ok(theorems > seeds.length, `the states admit more than one theorem each on average (${theorems})`);
  }
}

function test_ex_falso_is_verified_but_never_admitted(): void {
  const { seeds } = suiteSeeds(44, 8);
  for (const seed of seeds) {
    assert.ok(exFalsoRefused(new Rng(seed)), `[ex-falso seed ${seed}] a derivation using ex-falso-bottom is verified under UL-Intuitionistic and not admitted`);
  }
}

test("planted theorems are chained: one derivation for each rule kind of UL-Core, every premise reached by the boundary moves", test_planted_theorems_are_chained);
test("admitted theorems are chained: on random derivations, every premise lies on a boundary the theorem's boundary moves reach", test_admitted_theorems_are_chained);
test("ex-falso-bottom: a derivation that uses it is verified under UL-Intuitionistic and never admitted", test_ex_falso_is_verified_but_never_admitted);
