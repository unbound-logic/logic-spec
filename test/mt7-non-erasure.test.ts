/**
 * MT-7 (1), Non-Erasure, on the kernel (spec/metatheory.md §4): once `RefineBoundary(B → B')` is
 * admitted for `∀(x : D) A(x)`, the universal stays refuted on `B`, `Excluded` or in `Collision`, in
 * every later state while a base counterexample `-A(w)` stays in force on `B` or a boundary above
 * it, with `w ∈ Dom(D)`. formal/ULFormal/Pi/MT7.lean proves it for the Lean transitions model
 * (`pi_mt7_non_erasure`), with no admission assumed; this test checks the kernel on the named and
 * random cases of test/random-refinements.ts, whose number UL_FUZZ_MULTIPLIER scales, and that,
 * on those cases, the admission alone leaves the status of the universal as M2 read it. It does not
 * in general: tracking the items of a refinement can close a possible conflict on the only Live
 * premise of a derived counterexample and erase the refutation
 * (test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample).
 *
 * Neither check is vacuous: some later state has its counterexample in force and the universal in
 * `Collision`, so "stays `Excluded`" would be false; and some later state whose counterexample was
 * retracted no longer finds the universal refuted, so the premise is needed.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine, type LocalStatus } from "../src/engine.ts";
import { alphaKey, and, atom, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";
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
      assert.equal(after, answer.statusBefore, `[${c.label}] step ${i}: on the named and random cases, RefineBoundary alone keeps the status of the universal on ${step.request.fromBoundary}`);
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
// counterexample can be erased: the items the refinement tracks, its universal and the criterion
// instances δ(h) (core.md §5 item 14, Universe), can close a possible conflict on the
// counterexample's only Live premise (audit-wfs-collision-over-report). X admits b (structural),
// w and u (contingent) and is closed, and holds the Σ of repro-tracked-universal-changes-slot on b:
// +P(b), -Q(b) and a theorem +Q(b) grounded on +P(b). The counterexample -A(w) is observed, or
// derived from the Live +P(b) through P(b) ⊥_X A(w), and in one case also from a Live +S(u)
// through S(u) ⊥_X A(w). X1 excises w by δ, with -R(w) and +R(u). That repro's universal
// Z = ∀(y : X ⊓ [~Q(y)]) ~P(y) is carried by the criterion δ(x) := R(x) ∧ (Z ∨ R(x)), or by the
// universal ∀(x : X) (A(x) ∧ (Z ∨ A(x))); δ(x) := R(x) and ∀(x : X) A(x) carry nothing more.
// Tracking Z is what erases, refinement or not: an observation that tracks it erases the same
// refutation with no refinement.
function test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample(): void {
  const rel = (r: string) => (h: string): Item => atom(r, [{ role: "arg", handle: h }]);
  const P = rel("P");
  const Q = rel("Q");
  const R = rel("R");
  const A = rel("A");
  const S = rel("S");
  const Z = forall("y", "X", flip(P("y")), flip(Q("y")));
  const all = forall("x", "X", A("x"));
  const constrained = forall("x", "X", A("x"), S("x"));
  const allWithZ = forall("x", "X", and(A("x"), or(Z, A("x"))));
  const withZ = and(R("x"), or(Z, R("x")));
  type Counterexample = "derived" | "derived twice" | "base" | "base, derived constraint" | "base, observed constraint";
  const sigma = (counterexample: Counterexample): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("X", {
      nativeRelations: ["P", "Q", "R", "A", "S"],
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
    if (counterexample === "base") {
      e.observeNegative("X", A("w"), "cw");
    } else if (counterexample === "base, derived constraint") {
      e.observeNegative("X", A("w"), "cw");
      e.observePositive("X", implies(P("b"), S("w")), "ps");
    } else if (counterexample === "base, observed constraint") {
      e.observeNegative("X", A("b"), "cb");
    } else {
      e.addIncompatibility("X", P("b"), A("w"), "inc");
    }
    e.observeNegative("X", R("w"), "rw");
    e.observePositive("X", R("u"), "ru");
    if (counterexample === "derived twice") {
      e.addIncompatibility("X", S("u"), A("w"), "inc2");
      e.observePositive("X", S("u"), "su");
    }
    return e;
  };
  const run = (label: string, counterexample: Counterexample, criterion: Item, universal: Item = all) => {
    const e = sigma(counterexample);
    const before = e.evaluate([universal]);
    const answer = e.refineBoundary({ fromBoundary: "X", toBoundary: "X1", originalUniversal: universal, targetRelation: "A", criterionItem: criterion });
    // The answer reports what M2 read before; it claims nothing of the status after.
    assert.deepEqual(answer, { ok: true, fromBoundary: "X", toBoundary: "X1", originalStatusBefore: "Excluded" }, `the ${label} refinement is admitted`);
    return { before, after: e.evaluate() };
  };

  // A derived counterexample: the refinement erases the refutation on X through its criterion.
  const derived = run("derived", "derived", withZ);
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

  // The same refinement with a criterion and a universal that do not carry Z keeps the refutation.
  const plain = run("plain", "derived", R("x"));
  assert.equal(plain.after.localStatus("X", all), "Excluded");
  assert.equal(plain.after.isLive("X", "+", P("b")), true);

  // With the plain criterion, a universal that carries Z erases it too: the refinement tracks its
  // universal as well as its criterion instances.
  const universal = run("universal", "derived", R("x"), allWithZ);
  assert.equal(universal.before.localStatus("X", allWithZ), "Excluded");
  assert.equal(universal.after.localStatus("X", allWithZ), "Open");
  assert.equal(universal.after.hasRecord("X", "-", allWithZ), false);
  assert.equal(universal.after.hasRecord("X", "-", A("w")), false);
  assert.equal(universal.after.localStatus("X", P("b")), "Collision");
  assert.equal(universal.after.authorityOf("X", "+", P("b")), "Undetermined");

  // A second Live premise of -A(w) keeps the refutation, though the conflict on +P(b) closes.
  const twice = run("twice-derived", "derived twice", withZ);
  assert.equal(twice.before.localStatus("X", all), "Excluded");
  assert.equal(twice.after.localStatus("X", P("b")), "Collision");
  assert.equal(twice.after.authorityOf("X", "+", P("b")), "Undetermined");
  assert.equal(twice.after.isLive("X", "+", S("u")), true);
  assert.equal(twice.after.localStatus("X", all), "Excluded");
  assert.equal(twice.after.isLive("X", "-", A("w")), true);

  // A base counterexample keeps the refutation, though the same conflict closes (M2, MT-7 (1)).
  const base = run("base", "base", withZ);
  assert.equal(base.before.localStatus("X", all), "Excluded");
  assert.equal(base.after.localStatus("X", all), "Excluded");
  assert.equal(base.after.isLive("X", "-", all), true);
  assert.equal(base.after.localStatus("X", P("b")), "Collision");

  // A constrained universal also needs Live +S(w): where that is derived, the refinement erases a
  // refutation by a base counterexample, which stays Live itself.
  const chosen = run("constrained", "base, derived constraint", withZ, constrained);
  assert.equal(chosen.before.localStatus("X", constrained), "Excluded");
  assert.equal(chosen.after.localStatus("X", constrained), "Open");
  assert.equal(chosen.after.hasRecord("X", "-", constrained), false);
  assert.equal(chosen.after.isLive("X", "-", A("w")), true);
  assert.equal(chosen.after.hasRecord("X", "+", S("w")), false);
  const kept = run("constrained, plain", "base, derived constraint", R("x"), constrained);
  assert.equal(kept.after.localStatus("X", constrained), "Excluded");

  // So does one whose +P(b) is an observation: the closed conflict leaves it Undetermined.
  const onP = forall("x", "X", A("x"), P("x"));
  const watched = run("constrained, observed", "base, observed constraint", withZ, onP);
  assert.equal(watched.before.localStatus("X", onP), "Excluded");
  assert.equal(watched.after.localStatus("X", onP), "Open");
  assert.equal(watched.after.isLive("X", "-", A("b")), true);
  assert.equal(watched.after.authorityOf("X", "+", P("b")), "Undetermined");

  // No refinement: an observation that tracks Z erases the same refutation.
  const observed = sigma("derived");
  assert.equal(observed.evaluate([all]).localStatus("X", all), "Excluded");
  observed.observePositive("X", or(R("b"), Z), "wor");
  const tracked = observed.evaluate([all]);
  assert.equal(tracked.localStatus("X", all), "Open");
  assert.equal(tracked.hasRecord("X", "-", all), false);
  assert.equal(tracked.localStatus("X", P("b")), "Collision");
  assert.equal(tracked.authorityOf("X", "+", P("b")), "Undetermined");
}

test("MT-7: on the named and random cases, an admitted RefineBoundary alone keeps the status of the universal that M2 read", test_mt7_refinement_keeps_the_status_m2_read);
test("MT-7 (1): the universal stays Excluded or in Collision while a base counterexample stays in force", test_mt7_refutation_survives_downstream_transitions);
test("M2: a refinement can erase a refutation by a derived counterexample", test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample);
