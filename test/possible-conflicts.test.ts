/**
 * Possible conflicts (core.md §5 item 14, Reporting; audit-wfs-collision-over-report): `(B, A)` is
 * in `Collision` when `coll(B, A)` is true or undefined in the well-founded model of `Π(Σ)`, and an
 * undefined `coll` can be one that no two-valued model of `Π(Σ)` has: a cycle through a `not obs`
 * literal whose positive part needs an atom and its failure stays undefined. repro-tracked-universal-changes-slot and repro-cycle-without-quantifier (Audit
 * Reproductions in docs/design-review.md) are two such states. The kernel reads them as `Collision`
 * with `Undetermined` authority; the oracle agrees, and its ground program has exactly one stable
 * model, in which the slot does not collide. A slot in `Collision` holds a settled conflict when
 * `coll(B, A)` is true and a possible one when it is undefined, and both report which.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";
import { evaluatePi, type PiState } from "./oracle/pi-sigma.ts";
import { slotOf, stableModels } from "./pi-relaxation.ts";

const rel = (r: string, h: string): Item => atom(r, [{ role: "arg", handle: h }]);
const P = (x: string): Item => rel("P", x);
const Q = (x: string): Item => rel("Q", x);
const R = (x: string): Item => rel("R", x);
const S = (x: string): Item => rel("S", x);
const ALL = forall("x", "X", flip(P("x")), flip(Q("x")));

/**
 * Reads `(boundary, item)` in the oracle's model of `state` as `Collision` with `Undetermined`
 * authority for `polarity`, and checks that the one stable model of its ground program has no
 * collision there and makes that record `Live`.
 */
function assertPossibleOnly(state: PiState, boundary: string, item: Item, polarity: "+" | "-", label: string): void {
  const model = evaluatePi(state);
  const row = model.rows.find((r) => r.boundary === boundary && itemKey(r.item) === itemKey(item))!;
  assert.equal(row.coll, "undefined", `${label}: coll is undefined in the well-founded model`);
  assert.equal(row.localStatus, "Collision", `${label}: oracle status`);
  assert.equal(row.authority[polarity], "Undetermined", `${label}: oracle authority ${polarity}`);
  const g = model.groundProgram();
  const slot = slotOf(g, boundary, item)!;
  const models = stableModels(g);
  assert.equal(models.length, 1, `${label}: one two-valued model`);
  assert.equal(models[0]!.has(slot.coll), false, `${label}: no collision in the two-valued model`);
  assert.equal(models[0]!.has(slot.live[polarity]), true, `${label}: ${polarity} is Live in the two-valued model`);
}

function singleHandleSystem(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("X", { handles: [{ id: "b", criterion: "I(b)", kind: "structural" }] });
  return bs;
}

/** The Σ of repro-tracked-universal-changes-slot in the kernel, before the universal is tracked. */
function trackedUniversalSigma(): InquiryEngine {
  const e = new InquiryEngine(singleHandleSystem());
  e.observePositive("X", P("b"), "wp");
  e.observeNegative("X", Q("b"), "wq");
  e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
  e.closeDomain("X");
  return e;
}

/** The same Σ for the oracle, which stands `+(P(b) → Q(b))` for the theorem. */
const TRACKED_UNIVERSAL_OBSERVATIONS: PiState["observations"] = [
  { boundary: "X", polarity: "+", item: P("b") },
  { boundary: "X", polarity: "-", item: Q("b") },
  { boundary: "X", polarity: "+", item: implies(P("b"), Q("b")) },
];

/**
 * repro-tracked-universal-changes-slot: the Σ of repro-query-changes-sigma-slot (`X` admits only `b` and is closed; `+P(b)`, `-Q(b)`, and a theorem `+Q(b)`
 * grounded on `+P(b)`) reads `(X, P(b))` `Grounded` with `+P(b)` `Live`. Tracking the universal
 * `∀(x : X ⊓ [~Q(x)]) ~P(x)`, which gets no record of its own, as a disjunct of an observation or
 * as the item of a retracted observation, closes a cycle that leaves `coll(X, P(b))` undefined, so
 * the slot reads `Collision`, though no `-P(b)` record is present. A disjunct with no quantifier
 * changes nothing. The oracle omits recorded theorems (reading-no-theorem-reflection-values), so `+(P(b) → Q(b))` stands for the
 * theorem there.
 */
function test_tracking_an_item_with_no_record_can_close_a_possible_conflict(): void {
  const sigma = trackedUniversalSigma;
  const plain = sigma().evaluate();
  assert.equal(plain.localStatus("X", P("b")), "Grounded");
  assert.equal(plain.authorityOf("X", "+", P("b")), "Live");
  const disjunct = sigma();
  disjunct.observePositive("X", or(R("b"), ALL), "wor");
  const retracted = sigma();
  retracted.observeNegative("X", ALL, "wa");
  retracted.retract("wa");
  for (const [label, e] of [["disjunct", disjunct], ["retracted", retracted]] as const) {
    const snap = e.evaluate();
    assert.equal(snap.localStatus("X", P("b")), "Collision", label);
    assert.equal(snap.authorityOf("X", "+", P("b")), "Undetermined", label);
    assert.equal(snap.hasRecord("X", "-", P("b")), false, label);
    assert.equal(snap.hasRecord("X", "+", ALL), false, label);
  }
  const control = sigma();
  control.observePositive("X", or(R("b"), S("b")), "wor");
  assert.equal(control.evaluate().localStatus("X", P("b")), "Grounded");

  const observations = TRACKED_UNIVERSAL_OBSERVATIONS;
  assertPossibleOnly(
    { boundaries: singleHandleSystem(), observations: [...observations, { boundary: "X", polarity: "+", item: or(R("b"), ALL) }], closedDomains: ["X"] },
    "X",
    P("b"),
    "+",
    "repro-tracked-universal-changes-slot disjunct",
  );
  assertPossibleOnly(
    { boundaries: singleHandleSystem(), observations, closedDomains: ["X"], historyItems: [ALL] },
    "X",
    P("b"),
    "+",
    "repro-tracked-universal-changes-slot retracted",
  );
}

/**
 * repro-cycle-without-quantifier: with no quantifier, `+P`, `+(P → C)` and `-C` on `B` read `(B, P)` `Grounded` and `(B, C)`
 * `Excluded`. Adding `C ⊥_B P` closes a cycle through one `not obs` literal: a `-P` record needs
 * `+C`, which needs a `Live` `+(P → C)`, which needs `+P` not to be `Live`. `(B, P)` and `(B, C)`
 * then read `Collision`, though no `-P` record is present.
 */
function test_a_possible_conflict_needs_no_quantifier(): void {
  const Pa = atom("P");
  const Ca = atom("C");
  const sigma = (incompatible: boolean): InquiryEngine => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B");
    const e = new InquiryEngine(bs);
    e.observePositive("B", Pa, "wp");
    e.observePositive("B", implies(Pa, Ca), "wpc");
    e.observeNegative("B", Ca, "wc");
    if (incompatible) {
      e.addIncompatibility("B", Ca, Pa);
    }
    return e;
  };
  const plain = sigma(false).evaluate();
  assert.equal(plain.localStatus("B", Pa), "Grounded");
  assert.equal(plain.authorityOf("B", "+", Pa), "Live");
  assert.equal(plain.localStatus("B", Ca), "Excluded");
  const snap = sigma(true).evaluate();
  assert.equal(snap.localStatus("B", Pa), "Collision");
  assert.equal(snap.authorityOf("B", "+", Pa), "Undetermined");
  assert.equal(snap.hasRecord("B", "-", Pa), false);
  assert.equal(snap.localStatus("B", Ca), "Collision");
  assert.equal(snap.authorityOf("B", "-", Ca), "Undetermined");

  const bs = new BoundarySystem();
  bs.defineBoundary("B");
  const state: PiState = {
    boundaries: bs,
    observations: [
      { boundary: "B", polarity: "+", item: Pa },
      { boundary: "B", polarity: "+", item: implies(Pa, Ca) },
      { boundary: "B", polarity: "-", item: Ca },
    ],
    incompatibilities: [{ boundary: "B", left: Ca, right: Pa }],
  };
  assertPossibleOnly(state, "B", Pa, "+", "repro-cycle-without-quantifier (B, P)");
  assertPossibleOnly(state, "B", Ca, "-", "repro-cycle-without-quantifier (B, C)");
}

/**
 * Each `(B, A)` in `Collision` holds a settled or a possible conflict (core.md §5 item 14,
 * Reporting): settled when `coll(B, A)` is true in the well-founded model, possible when it is
 * undefined. `+P(b)` and `-P(b)` observed on `X` hold a settled conflict, both records
 * `Quarantined`; the two states of repro-tracked-universal-changes-slot hold a possible one on
 * `(X, P(b))`. A slot outside `Collision` holds none, and so does a slot outside 𝔅(Σ) × U(Σ, Q).
 * The kernel and the oracle give the same kind.
 */
function test_a_collision_holds_a_settled_or_a_possible_conflict(): void {
  const row = (state: PiState, label: string) => {
    const found = evaluatePi(state).rows.find((r) => r.boundary === "X" && itemKey(r.item) === itemKey(P("b")));
    assert.ok(found !== undefined, `${label}: the oracle has the slot (X, P(b))`);
    return found;
  };

  const settled = new InquiryEngine(singleHandleSystem());
  settled.observePositive("X", P("b"), "w1");
  settled.observeNegative("X", P("b"), "w2");
  const snap = settled.evaluate();
  assert.equal(snap.localStatus("X", P("b")), "Collision");
  assert.equal(snap.conflictOf("X", P("b")), "settled");
  assert.equal(snap.authorityOf("X", "+", P("b")), "Quarantined");
  assert.equal(snap.authorityOf("X", "-", P("b")), "Quarantined");
  const settledRow = row(
    {
      boundaries: singleHandleSystem(),
      observations: [
        { boundary: "X", polarity: "+", item: P("b") },
        { boundary: "X", polarity: "-", item: P("b") },
      ],
    },
    "settled",
  );
  assert.equal(settledRow.coll, "true");
  assert.equal(settledRow.conflict, "settled");

  const disjunct = trackedUniversalSigma();
  disjunct.observePositive("X", or(R("b"), ALL), "wor");
  const retracted = trackedUniversalSigma();
  retracted.observeNegative("X", ALL, "wa");
  retracted.retract("wa");
  for (const [label, e] of [["disjunct", disjunct], ["retracted", retracted]] as const) {
    const possible = e.evaluate();
    assert.equal(possible.localStatus("X", P("b")), "Collision", label);
    assert.equal(possible.conflictOf("X", P("b")), "possible", label);
  }
  const observedDisjunct: PiState = {
    boundaries: singleHandleSystem(),
    observations: [...TRACKED_UNIVERSAL_OBSERVATIONS, { boundary: "X", polarity: "+", item: or(R("b"), ALL) }],
    closedDomains: ["X"],
  };
  const trackedRetraction: PiState = {
    boundaries: singleHandleSystem(),
    observations: TRACKED_UNIVERSAL_OBSERVATIONS,
    closedDomains: ["X"],
    historyItems: [ALL],
  };
  for (const [label, state] of [["disjunct", observedDisjunct], ["retracted", trackedRetraction]] as const) {
    const possibleRow = row(state, label);
    assert.equal(possibleRow.coll, "undefined", label);
    assert.equal(possibleRow.conflict, "possible", label);
  }

  const plain = trackedUniversalSigma().evaluate();
  assert.equal(plain.localStatus("X", P("b")), "Grounded");
  assert.equal(plain.conflictOf("X", P("b")), null);
  assert.equal(plain.conflictOf("Y", P("b")), null, "a boundary outside 𝔅(Σ)");
  assert.equal(plain.conflictOf("X", R("b")), null, "an item outside U(Σ, Q)");
  const plainRow = row({ boundaries: singleHandleSystem(), observations: TRACKED_UNIVERSAL_OBSERVATIONS, closedDomains: ["X"] }, "plain");
  assert.equal(plainRow.coll, "false");
  assert.equal(plainRow.conflict, null);
}

test("item 14: tracking an item with no record can close a possible conflict (repro-tracked-universal-changes-slot)", test_tracking_an_item_with_no_record_can_close_a_possible_conflict);
test("item 14: a possible conflict needs no quantifier (repro-cycle-without-quantifier)", test_a_possible_conflict_needs_no_quantifier);
test("item 14: a collision holds a settled or a possible conflict (repro-tracked-universal-changes-slot)", test_a_collision_holds_a_settled_or_a_possible_conflict);
