import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, refl } from "../src/syntax.ts";

// Every transition starts a new stage (core.md §2 item 7), and a stage-indexed reflection on the
// stage that a transition leaves takes its first value in the next one (§1 item 3), a structural
// fact of item 14 that no transition of Σ adds. MT-4 (3) and MT-6 (1)–(2) therefore assume that no
// reflection item of U(Σ, Q) is indexed by the current stage of the state before the transition
// (audit-reflection-first-values). Each test below gives a state that breaks the result without
// that premise and the same state with the reflection indexed by another stage, where it holds.

const P = atom("P");

function test_mt4_selective_survival_needs_no_first_reflection_value(): void {
  const A = atom("A");
  const disjointPair = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("B1");
    b.defineBoundary("B2");
    b.declareDisjoint("B1", "B2");
    return new InquiryEngine(b);
  };

  // Without the premise: R is indexed by the stage that Σ0 reaches by observing +R on B1, so R
  // has no value in Σ0 and +R on B1 is Live from its Base node alone.
  const e = disjointPair();
  const R = refl(1, "B1", "+", P, e.stage + 1);
  e.observePositive("B1", R, "wr");
  const snap0 = e.evaluate([A, R]);
  assert.ok(snap0.isCollisionFree());
  assert.ok(snap0.isLive("B1", "+", R));
  // Σ1 adds only a counterexample on B2. R now reads the stage of Σ0, where +P is not Live, and
  // takes -, which quarantines the ground on B1.
  e.observeNegative("B2", A, "wna");
  const snap1 = e.evaluate([A, R]);
  assert.equal(snap1.localStatus("B2", A), "Excluded");
  assert.equal(snap1.localStatus("B1", R), "Collision");
  assert.equal(snap1.isLive("B1", "+", R), false);

  // With the premise: R is indexed by an earlier stage, where +P is Live on B1, so R already
  // takes + in Σ0, and the ground on B1 survives the counterexample on B2.
  const f = disjointPair();
  f.observePositive("B1", P, "wp");
  const S = refl(1, "B1", "+", P, f.stage);
  f.observePositive("B1", S, "ws");
  const kept0 = f.evaluate([A, S]);
  assert.ok(kept0.isCollisionFree());
  assert.ok(kept0.isLive("B1", "+", S));
  f.observeNegative("B2", A, "wna");
  const kept1 = f.evaluate([A, S]);
  assert.equal(kept1.localStatus("B2", A), "Excluded");
  assert.ok(kept1.isLive("B1", "+", S));
}

function test_mt6_retract_needs_no_first_reflection_value(): void {
  const single = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    return new InquiryEngine(b);
  };

  // (1) without the premise: (B, R) is Grounded solely through the base leaf wr, and R is
  // indexed by the current stage of Σ. Retract(wr) starts the next stage, where R takes -.
  const e = single();
  const R = refl(1, "B", "+", P, e.stage + 1);
  e.observePositive("B", R, "wr");
  assert.equal(e.evaluate([R]).localStatus("B", R), "Grounded");
  e.retract("wr");
  assert.equal(e.evaluate([R]).localStatus("B", R), "Excluded");

  // (1) with the premise: R is indexed by a later stage, so it still has no value after the
  // retraction, and (B, R) becomes Open.
  const f = single();
  const S = refl(1, "B", "+", P, f.stage + 2);
  f.observePositive("B", S, "ws");
  assert.equal(f.evaluate([S]).localStatus("B", S), "Grounded");
  f.retract("ws");
  assert.equal(f.evaluate([S]).localStatus("B", S), "Open");

  // (2) without the premise: (B, R) is in Collision between +R [gp] and -R [gn], and R is indexed
  // by the current stage of Σ. Retract(gn) removes -R [gn], but R takes - in the next stage, so
  // +R [gp] stays in Collision.
  const g = single();
  const R2 = refl(1, "B", "+", P, g.stage + 2);
  g.observePositive("B", R2, "gp");
  g.observeNegative("B", R2, "gn");
  assert.equal(g.evaluate([R2]).localStatus("B", R2), "Collision");
  g.retract("gn");
  const afterG = g.evaluate([R2]);
  assert.equal(afterG.localStatus("B", R2), "Collision");
  assert.equal(afterG.isLive("B", "+", R2), false);

  // (2) with the premise: R is indexed by a later stage, and the retraction restores Live
  // authority to +R [gp].
  const h = single();
  const S2 = refl(1, "B", "+", P, h.stage + 3);
  h.observePositive("B", S2, "gp");
  h.observeNegative("B", S2, "gn");
  assert.equal(h.evaluate([S2]).localStatus("B", S2), "Collision");
  h.retract("gn");
  const afterH = h.evaluate([S2]);
  assert.equal(afterH.localStatus("B", S2), "Grounded");
  assert.ok(afterH.isLive("B", "+", S2));
}

test(
  "MT-4 (3) fails when the transition gives a reflection its first value, and holds otherwise",
  test_mt4_selective_survival_needs_no_first_reflection_value,
);
test(
  "MT-6 (1) and (2) fail when Retract gives a reflection its first value, and hold otherwise",
  test_mt6_retract_needs_no_first_reflection_value,
);
