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
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine, type LocalStatus } from "../src/engine.ts";
import { alphaKey, and, atom, flip, forall, itemKey, or, type Item } from "../src/syntax.ts";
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

// A refinement keeps a refutation by a base counterexample (M2), but one by a derived
// counterexample can be erased: tracking the criterion instances δ(h) of the refinement
// (core.md §5 item 14, Universe) can close a possible conflict on a premise of the counterexample
// (audit-wfs-collision-over-report). X admits b (structural), w and u (contingent) and is closed,
// and holds the Σ of repro-tracked-universal-changes-slot on b: +P(b), -Q(b) and a theorem +Q(b)
// grounded on +P(b). The counterexample -A(w) is observed, or derived from the Live +P(b) through
// P(b) ⊥_X A(w). X1 excises w by δ, with -R(w) and +R(u). δ(x) := R(x) ∧ (Z ∨ R(x)) carries that
// repro's universal Z = ∀(y : X ⊓ [~Q(y)]) ~P(y); δ(x) := R(x) carries nothing more.
function test_a_criterion_can_erase_a_refutation_by_a_derived_counterexample(): void {
  const rel = (r: string) => (h: string): Item => atom(r, [{ role: "arg", handle: h }]);
  const P = rel("P");
  const Q = rel("Q");
  const R = rel("R");
  const A = rel("A");
  const Z = forall("y", "X", flip(P("y")), flip(Q("y")));
  const all = forall("x", "X", A("x"));
  const run = (counterexample: "derived" | "base", criterion: Item) => {
    const b = new BoundarySystem();
    b.defineBoundary("X", {
      nativeRelations: ["P", "Q", "R", "A"],
      handles: [
        { id: "b", criterion: "I(b)", kind: "structural" },
        { id: "w", criterion: "I(c)", kind: "contingent" },
        { id: "u", criterion: "I(c)", kind: "contingent" },
      ],
    });
    b.defineBoundary("X1", { parents: ["X"], handleFilter: (h) => h.id !== "w" });
    const e = new InquiryEngine(b);
    e.observePositive("X", P("b"), "wp");
    e.observeNegative("X", Q("b"), "wq");
    e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
    e.observePositive("X", Q("w"), "qw");
    e.observePositive("X", Q("u"), "qu");
    e.closeDomain("X");
    if (counterexample === "derived") {
      e.addIncompatibility("X", P("b"), A("w"), "inc");
    } else {
      e.observeNegative("X", A("w"), "cw");
    }
    e.observeNegative("X", R("w"), "rw");
    e.observePositive("X", R("u"), "ru");
    const before = e.evaluate([all]);
    const answer = e.refineBoundary({ fromBoundary: "X", toBoundary: "X1", originalUniversal: all, targetRelation: "A", criterionItem: criterion });
    assert.equal(answer.ok, true, `the ${counterexample} refinement is admitted`);
    return { before, after: e.evaluate() };
  };
  const withZ = and(R("x"), or(Z, R("x")));

  // A derived counterexample: the refinement erases the refutation on X.
  const derived = run("derived", withZ);
  assert.equal(derived.before.localStatus("X", all), "Excluded");
  assert.equal(derived.before.localStatus("X", P("b")), "Grounded");
  assert.equal(derived.before.isLive("X", "+", P("b")), true);
  assert.equal(derived.after.localStatus("X", all), "Open");
  assert.equal(derived.after.hasRecord("X", "-", all), false);
  assert.equal(derived.after.hasRecord("X", "-", A("w")), false);
  // Its premise +P(b) is in a possible conflict: Collision with no -P(b) record, its authority
  // Undetermined, with an obligation.
  assert.equal(derived.after.localStatus("X", P("b")), "Collision");
  assert.equal(derived.after.hasRecord("X", "-", P("b")), false);
  assert.equal(derived.after.authorityOf("X", "+", P("b")), "Undetermined");
  assert.ok(derived.after.revisionObligations().some((r) => r.boundary === "X" && r.itemKey === itemKey(P("b"))));

  // The same refinement with a criterion that does not carry Z keeps the refutation: the tracked
  // criterion instances are what erase it.
  const plain = run("derived", R("x"));
  assert.equal(plain.after.localStatus("X", all), "Excluded");
  assert.equal(plain.after.isLive("X", "+", P("b")), true);

  // A base counterexample keeps the refutation, though the same conflict closes (M2, MT-7 (1)).
  const base = run("base", withZ);
  assert.equal(base.before.localStatus("X", all), "Excluded");
  assert.equal(base.after.localStatus("X", all), "Excluded");
  assert.equal(base.after.isLive("X", "-", all), true);
  assert.equal(base.after.localStatus("X", P("b")), "Collision");
}

test("MT-7: an admitted RefineBoundary alone keeps the status of the universal that M2 read", test_mt7_refinement_keeps_the_status_m2_read);
test("MT-7 (1): the universal stays Excluded or in Collision while a base counterexample stays in force", test_mt7_refutation_survives_downstream_transitions);
test("M2: a criterion can erase a refutation by a derived counterexample", test_a_criterion_can_erase_a_refutation_by_a_derived_counterexample);
