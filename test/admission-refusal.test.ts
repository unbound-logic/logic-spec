import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem } from "../src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, bottom, implies, type Item } from "../src/syntax.ts";

// audit-admission-throws (repro-admission-throws): admission refuses whatever recording a theorem refuses, and records
// nothing, so a verified derivation is either admitted or refused with a reason, never thrown on
// (core.md §3 item 12).

const S = atom("S");
const NOT_ADMITTED = " The derivation is verified but not admitted into Σ.";

/** `S → S`, closed: `implies-intro` discharging `assume S`. */
const tautology: ProofNode = {
  kind: "implies-intro",
  boundary: "B",
  assumptionId: "a",
  antecedent: S,
  body: { kind: "assume", assumptionId: "a", boundary: "B" },
};

function engineOn(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  return new InquiryEngine(b, { monotoneOnly: true });
}

function test_admission_refuses_a_closed_bottom_it_cannot_record(): void {
  // Only +((S → S) → ⊥) is observed: No-Gluts holds, and UL-Minimal verifies B ⊩⁺ ⊥ from it.
  const e = engineOn();
  e.observePositive("B", implies(implies(S, S), bottom()), "w");
  assert.equal(e.evaluate([implies(S, S)]).isCollisionFree(), true);
  const closedBottom: ProofNode = {
    kind: "implies-elim",
    premise: tautology,
    conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(implies(S, S), bottom()) },
  };
  const verified = verifyDerivation(e, closedBottom, "UL-Minimal");
  assert.equal(verified.ok ? `${verified.polarity}${verified.item.kind}` : verified.reason, "+bottom");
  const stage = e.stage;
  const log = [...e.transitionLog];
  assert.deepEqual(admitVerifiedDerivation(e, closedBottom, "t_bot", "UL-Minimal"), {
    ok: false,
    violation: "unrecordable-theorem",
    reason: `Unsatisfiable item "⊥" admits no positive witness on non-empty boundary "B".${NOT_ADMITTED}`,
  });
  assert.equal(e.stage, stage);
  assert.deepEqual(e.transitionLog, log);
  // The identifier stays free: the refused admission recorded nothing.
  assert.equal(admitVerifiedDerivation(e, tautology, "t_bot", "UL-Minimal").ok, true);
}

function test_admission_refuses_an_identifier_already_used(): void {
  const e = engineOn();
  assert.equal(admitVerifiedDerivation(e, tautology, "t1").ok, true);
  const stage = e.stage;
  assert.deepEqual(admitVerifiedDerivation(e, tautology, "t1"), {
    ok: false,
    violation: "unrecordable-theorem",
    reason: `Theorem identifier "t1" is already used in this inquiry.${NOT_ADMITTED}`,
  });
  assert.equal(e.stage, stage);
  assert.equal(admitVerifiedDerivation(e, tautology, "t2").ok, true);
  assert.equal(e.stage, stage + 1);
}

function test_theorem_refusal_reads_what_recording_refuses(): void {
  const e = engineOn();
  const P = atom("P");
  const cases: readonly [string, "+" | "-", Item, string][] = [
    [BOT_BOUNDARY, "+", P, "t"],
    [BOT_BOUNDARY, "-", P, "t"],
    ["B", "+", bottom(), "t"],
    ["Nowhere", "+", P, "t"],
  ];
  for (const [boundary, polarity, item, id] of cases) {
    const refusal = e.theoremRefusal(boundary, polarity, item, id);
    assert.notEqual(refusal, undefined, `${polarity}${boundary}`);
    assert.throws(() => e.recordTheorem(boundary, polarity, item, id), { message: refusal });
  }
  const stage = e.stage;
  assert.equal(e.theoremRefusal("B", "+", P, "t"), undefined);
  assert.equal(e.theoremRefusal("B", "-", bottom(), "t"), undefined);
  assert.equal(e.stage, stage);
  e.recordTheorem("B", "+", P, "t");
  assert.equal(e.theoremRefusal("B", "+", P, "t"), 'Theorem identifier "t" is already used in this inquiry.');
}

function test_theorem_refusal_rethrows_an_error_no_guard_threw(): void {
  // A refusal is a guard's message; an error no guard threw is a kernel fault, which theoremRefusal
  // passes on rather than reading it as a reason, as recordTheorem does.
  const e = engineOn();
  const stage = e.stage;
  const nonEmptySubBoundaries = BoundarySystem.prototype.nonEmptySubBoundaries;
  BoundarySystem.prototype.nonEmptySubBoundaries = () => {
    throw new Error("sub-boundaries failed");
  };
  try {
    assert.throws(() => e.theoremRefusal("B", "+", S, "t"), /^Error: sub-boundaries failed$/);
    assert.throws(() => e.recordTheorem("B", "+", S, "t"), /^Error: sub-boundaries failed$/);
  } finally {
    BoundarySystem.prototype.nonEmptySubBoundaries = nonEmptySubBoundaries;
  }
  assert.equal(e.stage, stage);
  assert.equal(e.theoremRefusal("B", "+", S, "t"), undefined);
}

test("admission refuses a closed ⊥ it cannot record", test_admission_refuses_a_closed_bottom_it_cannot_record);
test("admission refuses an identifier already used", test_admission_refuses_an_identifier_already_used);
test("theoremRefusal reads what recording refuses", test_theorem_refusal_reads_what_recording_refuses);
test("theoremRefusal rethrows an error no guard threw", test_theorem_refusal_rethrows_an_error_no_guard_threw);
