/**
 * MT-7 (1), Non-Erasure, on the kernel (spec/metatheory.md §4): once `RefineBoundary(B → B')` is
 * admitted for `∀(x : D) A(x)`, the universal stays refuted on `B`, `Excluded` or in `Collision`, in
 * every later state while a base counterexample `-A(w)` stays in force on `B` or a boundary above
 * it, with `w ∈ Dom(D)`. formal/ULFormal/Pi/MT7.lean proves it for the Lean transitions model
 * (`pi_mt7_non_erasure`), with no admission assumed; this test checks the kernel on the named and
 * random cases of test/random-refinements.ts, whose number UL_FUZZ_MULTIPLIER scales, and that
 * the admission alone leaves the status of the universal as M2 read it.
 *
 * Neither check is vacuous: some later state has its counterexample in force and the universal in
 * `Collision`, so "stays `Excluded`" would be false; and some later state whose counterexample was
 * retracted no longer finds the universal refuted, so the premise is needed.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { LocalStatus } from "../src/engine.ts";
import { alphaKey } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { baseCounterexample, namedRefineCases, randomRefineCase, runRefineCase, type RefineCase } from "./random-refinements.ts";

function cases(): { readonly cases: RefineCase[]; readonly replay: boolean } {
  const { seeds, replay } = suiteSeeds(47, 25);
  return {
    cases: [...namedRefineCases(), ...seeds.map((seed) => randomRefineCase(new Rng(seed), `mt7 seed=${seed}; replay with UL_FUZZ_SEED=${seed}`))],
    replay,
  };
}

const refuted = (s: LocalStatus): boolean => s === "Excluded" || s === "Collision";

function test_mt7_refinement_keeps_the_status_m2_read(): void {
  let admitted = 0;
  for (const c of cases().cases) {
    runRefineCase(c, (world, step, answer, i) => {
      if (step.kind !== "request" || answer?.verdict !== "admitted") {
        return;
      }
      const u = step.request.originalUniversal;
      const after = world.engine.evaluate([u]).localStatus(step.request.fromBoundary, u);
      assert.equal(after, answer.statusBefore, `[${c.label}] step ${i}: RefineBoundary alone keeps the status of the universal on ${step.request.fromBoundary}`);
      admitted += 1;
    });
  }
  assert.ok(admitted > 0, "some request is admitted");
}

function test_mt7_refutation_survives_downstream_transitions(): void {
  const { cases: all, replay } = cases();
  let standing = 0;
  let collision = 0;
  let released = 0;
  for (const c of all) {
    runRefineCase(c, (world, _step, _answer, i) => {
      world.refinements.forEach((r, k) => {
        // The state right after an admission counts as downstream of it too.
        const u = r.request.originalUniversal;
        const status = world.engine.evaluate([u]).localStatus(r.request.fromBoundary, u);
        const g = baseCounterexample(world, r, alphaKey);
        if (g !== undefined) {
          assert.ok(refuted(status), `[${c.label}] step ${i}: refinement ${k} (${r.request.fromBoundary} → ${r.request.toBoundary}): -${g.baseId} stands, yet the universal is ${status}`);
          standing += 1;
          if (status === "Collision") {
            collision += 1;
          }
        } else if (!refuted(status)) {
          released += 1;
        }
      });
    });
  }
  assert.ok(standing > 0, "some later state keeps a base counterexample in force");
  if (!replay) {
    assert.ok(collision > 0, `some later state with its counterexample in force is in Collision (${collision} of ${standing})`);
    assert.ok(released > 0, "some later state whose counterexample is gone no longer finds the universal refuted");
  }
}

test("MT-7: an admitted RefineBoundary alone keeps the status of the universal that M2 read", test_mt7_refinement_keeps_the_status_m2_read);
test("MT-7 (1): the universal stays Excluded or in Collision while a base counterexample stays in force", test_mt7_refutation_survives_downstream_transitions);
