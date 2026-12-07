/**
 * MT-6 (1) and (2) (spec/metatheory.md) as restated on the negation-free relaxation `Π⁺(Σ)` of
 * `Π(Σ)`, which reads every `not obs` literal as satisfied; its least model holds the atoms that
 * MT-1 (2) calls derivable (audit-mt6-retraction-overclaim).
 *
 * The property tests draw states over `X` with the handles `a` and `b` and its sub-boundary `Y`
 * with `b` alone: base observations of random items (conjunctions, disjunctions, conditionals and
 * universals over `X`, constrained or not), a collision `+A [gp]`, `-A [gn]` of one item on `X` or
 * `Y`, random incompatibilities on `X`, sometimes `CloseDomain(X)` and a past item. Each state is
 * read before and after three transitions: `Retract(gn)`, `Retract` of another observation, and
 * `Withdraw` of an incompatibility when there is one. The oracle's ground program gives the
 * well-founded model and `Π⁺`; the states hold no recorded theorem, so the oracle reads them as the
 * kernel does (reading-no-theorem-reflection-values of test/oracle/AMBIGUITIES.md), and the kernel is checked against it on every slot.
 *
 * repro-retract-only-negative-ground, repro-retract-keeps-symmetric-conflict and repro-retract-reinstates-exclusion (Audit Reproductions in docs/design-review.md) are the states that refuted the
 * earlier, unconditional wording of (1) and (2); their tests show that the restated premise fails
 * on each, as the opposite record is derivable in `Π⁺`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { and, atom, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { evaluatePi, type PiIncompatibility, type PiModel, type PiObservation, type PiState } from "./oracle/pi-sigma.ts";
import { atomNames, leastModel, relaxation, slotOf, stableModels } from "./pi-relaxation.ts";

const HANDLES = ["a", "b"] as const;
/** The boundaries at or below each boundary of the property tests. */
const BELOW: Readonly<Record<string, readonly string[]>> = { X: ["X", "Y"], Y: ["Y"] };
const rel = (r: string, h: string): Item => atom(r, [{ role: "arg", handle: h }]);

function system(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("X", { handles: HANDLES.map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })) });
  bs.defineBoundary("Y", { parents: ["X"], handleFilter: (h) => h.id === "b" });
  return bs;
}

function randomAtom(rng: Rng): Item {
  return rng.bool(0.3) ? atom(rng.pick(["A", "C"])) : rel(rng.pick(["P", "Q"]), rng.pick(HANDLES));
}

function randomItem(rng: Rng, depth: number): Item {
  const r = rng.next();
  if (depth === 0 || r < 0.35) {
    return rng.bool(0.2) ? flip(randomAtom(rng)) : randomAtom(rng);
  }
  if (r < 0.5) {
    return and(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
  }
  if (r < 0.65) {
    return or(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
  }
  if (r < 0.85) {
    return implies(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
  }
  const body = rng.pick([rel("P", "x"), flip(rel("P", "x")), rel("Q", "x")]);
  const c = rng.next();
  return c < 0.3 ? forall("x", "X", body) : forall("x", "X", body, c < 0.65 ? rel("Q", "x") : flip(rel("Q", "x")));
}

type Observation = PiObservation & { readonly id: string };

type Case = {
  readonly observations: readonly Observation[];
  readonly incompatibilities: readonly PiIncompatibility[];
  readonly closed: readonly string[];
  readonly history: readonly Item[];
  /** The boundary and item of the collision +A [gp], -A [gn]. */
  readonly boundary: string;
  readonly target: Item;
};

/** What a transition removes: an observation by its identifier, or an incompatibility by its index. */
type Removal = { readonly name: string; readonly observation?: string; readonly incompatibility?: number };

/** Y holds only b, so an item that names a is observed on X. */
const fits = (boundary: string, item: Item): boolean => boundary !== "Y" || !itemKey(item).includes("arg:a");

function randomCase(rng: Rng): Case {
  const observations: Observation[] = [];
  const count = rng.int(2, 6);
  for (let i = 0; i < count; i++) {
    const boundary = rng.bool(0.8) ? "X" : "Y";
    let item = randomItem(rng, 2);
    while (!fits(boundary, item)) {
      item = randomItem(rng, 2);
    }
    observations.push({ boundary, polarity: rng.bool(0.6) ? "+" : "-", item, id: `o${i}` });
  }
  const boundary = rng.bool(0.85) ? "X" : "Y";
  let target = randomItem(rng, rng.bool(0.6) ? 0 : 1);
  while (!fits(boundary, target)) {
    target = randomItem(rng, rng.bool(0.6) ? 0 : 1);
  }
  observations.push({ boundary, polarity: "+", item: target, id: "gp" }, { boundary, polarity: "-", item: target, id: "gn" });
  const incompatibilities = Array.from({ length: rng.int(0, 2) }, () => ({ boundary: "X", left: randomAtom(rng), right: randomAtom(rng) }))
    .filter((c) => itemKey(c.left) !== itemKey(c.right));
  const closed = rng.bool(0.6) ? ["X"] : [];
  const history = rng.bool(0.3) ? [randomItem(rng, 2)] : [];
  return { observations, incompatibilities, closed, history, boundary, target };
}

/** The three transitions of a case: a retracted or withdrawn item stays tracked (item 14). */
function removals(rng: Rng, c: Case): readonly Removal[] {
  const others = c.observations.filter((o) => o.id !== "gp" && o.id !== "gn");
  const other = rng.pick(others).id;
  const out: Removal[] = [{ name: "Retract(gn)", observation: "gn" }, { name: `Retract(${other})`, observation: other }];
  if (c.incompatibilities.length > 0) {
    const i = rng.int(0, c.incompatibilities.length - 1);
    out.push({ name: `Withdraw(incompatibility ${i})`, incompatibility: i });
  }
  return out;
}

function oracleState(c: Case, removal?: Removal): PiState {
  const removed = c.observations.filter((o) => o.id === removal?.observation).map((o) => o.item);
  const withdrawn = c.incompatibilities.filter((_, i) => i === removal?.incompatibility).flatMap((x) => [x.left, x.right]);
  return {
    boundaries: system(),
    observations: c.observations.filter((o) => o.id !== removal?.observation),
    incompatibilities: c.incompatibilities.filter((_, i) => i !== removal?.incompatibility),
    closedDomains: c.closed,
    historyItems: [...c.history, ...removed, ...withdrawn],
  };
}

function kernelAfter(c: Case, removal: Removal): ReturnType<InquiryEngine["evaluate"]> {
  const e = new InquiryEngine(system());
  for (const o of c.observations) {
    if (o.polarity === "+") {
      e.observePositive(o.boundary, o.item, o.id);
    } else {
      e.observeNegative(o.boundary, o.item, o.id);
    }
  }
  const ids = c.incompatibilities.map((x) => e.addIncompatibility(x.boundary, x.left, x.right));
  for (const d of c.closed) {
    e.closeDomain(d);
  }
  c.history.forEach((item, i) => {
    e.observePositive("X", item, `h${i}`);
    e.retract(`h${i}`);
  });
  if (removal.observation !== undefined) {
    assert.equal(e.retract(removal.observation), true);
  }
  if (removal.incompatibility !== undefined) {
    assert.equal(e.withdraw(ids[removal.incompatibility]!), true);
  }
  return e.evaluate();
}

function assertKernelReadsAsOracle(where: string, snap: ReturnType<InquiryEngine["evaluate"]>, model: PiModel): void {
  for (const row of model.rows) {
    const label = `${where} (${row.boundary}, ${itemKey(row.item)})`;
    assert.equal(snap.localStatus(row.boundary, row.item), row.localStatus, `${label} local status`);
    for (const p of ["+", "-"] as const) {
      assert.equal(snap.authorityOf(row.boundary, p, row.item), row.authority[p], `${label} authority ${p}`);
    }
  }
}

const isAux = (name: string): boolean => name.startsWith("aux(");

/**
 * Restated (1): every record present after `Retract(g)` or `Withdraw(c)` is derivable in `Π⁺` of
 * the state before it (T2), so a transition of this kind reveals records that a conflict
 * suppressed but creates none. Also MT-1 (2) after each transition (T1): an atom true or undefined
 * in the well-founded model is derivable in `Π⁺`. The kernel reads every slot as the oracle does.
 */
function test_mt6_retract_and_withdraw_reveal_only_what_the_relaxation_derives(): void {
  const { seeds, replay } = suiteSeeds(7, 200);
  const cov = { states: 0, retractions: 0, withdrawals: 0, presentRecords: 0, revealed: 0 };
  for (const seed of seeds) {
    const ctx = `[mt6 (1) seed ${seed}; replay with UL_FUZZ_SEED=${seed}]`;
    const rng = new Rng(seed);
    const c = randomCase(rng);
    const g0 = evaluatePi(oracleState(c)).groundProgram();
    const derivableBefore = atomNames(g0, relaxation(g0));
    const trueBefore = new Set(g0.atoms.filter((_, i) => g0.truth[i] === "true"));
    cov.states += 1;
    for (const removal of removals(rng, c)) {
      const where = `${ctx} after ${removal.name}`;
      const model = evaluatePi(oracleState(c, removal));
      const g = model.groundProgram();
      const derivable = relaxation(g);
      g.atoms.forEach((name, i) => {
        if (isAux(name)) {
          return;
        }
        if (g.truth[i] !== "false") {
          assert.ok(derivable.has(i), `${where}: T1 ${name} is ${g.truth[i]} but not derivable in Π⁺`);
        }
        if (name.startsWith("rec(") && g.truth[i] === "true") {
          cov.presentRecords += 1;
          assert.ok(derivableBefore.has(name), `${where}: T2 ${name} is present but not derivable in Π⁺ before`);
          if (!trueBefore.has(name)) {
            cov.revealed += 1;
          }
        }
      });
      assertKernelReadsAsOracle(where, kernelAfter(c, removal), model);
      if (removal.incompatibility === undefined) {
        cov.retractions += 1;
      } else {
        cov.withdrawals += 1;
      }
    }
  }
  if (!replay) {
    assert.ok(cov.withdrawals > 0, "some state withdraws an incompatibility");
    assert.ok(cov.revealed > 0, "some transition reveals a record that was not present before it");
  }
}

/**
 * Restated (2): when `(B, A)` collides between `+A [gp]` and `-A [gn]` and no `(B', -, A)` with
 * `B' ⊑ B` is derivable in `Π⁺` after `Retract(gn)`, the collision is gone and `+A [gp]` is `Live`
 * (T3). Its general part after each transition (T4): with `F` the `obs` atoms not derivable in
 * `Π⁺`, every atom of the least model of the rules whose negated atoms all lie in `F` is true.
 */
function test_mt6_reinstatement_holds_when_no_opposite_record_is_derivable(): void {
  const { seeds, replay } = suiteSeeds(7, 200);
  const cov = { collisions: 0, premise: 0, premiseFails: 0, premiseFailsAndConclusionFails: 0, generalAtoms: 0 };
  for (const seed of seeds) {
    const ctx = `[mt6 (2) seed ${seed}; replay with UL_FUZZ_SEED=${seed}]`;
    const rng = new Rng(seed);
    const c = randomCase(rng);
    for (const removal of removals(rng, c)) {
      const g = evaluatePi(oracleState(c, removal)).groundProgram();
      const derivable = relaxation(g);
      const blocked = new Set(g.slots.filter((s) => !derivable.has(s.obs)).map((s) => s.obs));
      for (const i of leastModel(g, (neg) => neg.every((x) => blocked.has(x)))) {
        cov.generalAtoms += 1;
        assert.equal(g.truth[i], "true", `${ctx} after ${removal.name}: T4 ${g.atoms[i]} is ${g.truth[i]}`);
      }
    }
    const g0 = evaluatePi(oracleState(c)).groundProgram();
    if (g0.truth[slotOf(g0, c.boundary, c.target)!.coll] === "false") {
      continue;
    }
    cov.collisions += 1;
    const retractGn: Removal = { name: "Retract(gn)", observation: "gn" };
    const g1 = evaluatePi(oracleState(c, retractGn)).groundProgram();
    const derivable = relaxation(g1);
    const premise = BELOW[c.boundary]!.every((b) => {
      const s = slotOf(g1, b, c.target);
      return s === undefined || !derivable.has(s.rec["-"]);
    });
    const s1 = slotOf(g1, c.boundary, c.target)!;
    const holds = g1.truth[s1.coll] === "false" && g1.truth[s1.live["+"]] === "true";
    if (premise) {
      cov.premise += 1;
      assert.ok(holds, `${ctx}: T3 no -${itemKey(c.target)} is derivable in Π⁺ below ${c.boundary}, yet coll is ${g1.truth[s1.coll]} and live + is ${g1.truth[s1.live["+"]]}`);
      const snap = kernelAfter(c, retractGn);
      assert.equal(snap.localStatus(c.boundary, c.target), "Grounded", `${ctx}: T3 kernel status`);
      assert.equal(snap.authorityOf(c.boundary, "+", c.target), "Live", `${ctx}: T3 kernel authority`);
    } else {
      cov.premiseFails += 1;
      if (!holds) {
        cov.premiseFailsAndConclusionFails += 1;
      }
    }
  }
  if (!replay) {
    assert.ok(cov.premise > 0, "some collision meets the premise of (2)");
    assert.ok(cov.premiseFailsAndConclusionFails > 0, "some collision fails the premise and is not lifted");
    assert.ok(cov.generalAtoms > 0, "some atom is derived through slots with no derivable conflict");
  }
}

const P = (x: string): Item => rel("P", x);
const Q = (x: string): Item => rel("Q", x);
const R = (x: string): Item => rel("R", x);
const ALL = forall("x", "X", flip(P("x")), flip(Q("x")));

function singleHandleSystem(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("X", { handles: [{ id: "b", criterion: "I(b)", kind: "structural" }] });
  return bs;
}

function plainSystem(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("B");
  return bs;
}

/** Whether the record `(boundary, polarity, item)` is derivable in `Π⁺` of the oracle's state. */
function derivableInRelaxation(state: PiState, boundary: string, polarity: "+" | "-", item: Item): boolean {
  const g = evaluatePi(state).groundProgram();
  return relaxation(g).has(slotOf(g, boundary, item)!.rec[polarity]);
}

/**
 * repro-retract-only-negative-ground: `(X, P(b))` collides between `+P(b) [wp]` and `-P(b) [wn]`, each with its base observation as
 * its only ground, and `Retract(wn)` leaves it in `Collision`. The premise of (2) fails: through the
 * tracked universal `∀(x : X ⊓ [~Q(x)]) ~P(x)`, `-P(b)` stays derivable in `Π⁺` after the retraction.
 * The oracle omits recorded theorems (reading-no-theorem-reflection-values), so `+(P(b) → Q(b))` stands for the theorem `+Q(b)`
 * grounded on `+P(b)`; the kernel reads that state as it reads repro-retract-only-negative-ground.
 */
function test_mt6_r35_premise_fails_through_a_tracked_universal(): void {
  for (const theorem of [true, false]) {
    const e = new InquiryEngine(singleHandleSystem());
    e.observePositive("X", P("b"), "wp");
    e.observeNegative("X", Q("b"), "wq");
    if (theorem) {
      e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
    } else {
      e.observePositive("X", implies(P("b"), Q("b")), "wpq");
    }
    e.closeDomain("X");
    e.observePositive("X", or(R("b"), ALL), "wor");
    e.observeNegative("X", P("b"), "wn");
    const before = e.evaluate();
    assert.equal(before.localStatus("X", P("b")), "Collision");
    assert.deepEqual(before.allGrounds("X", "-", P("b")).map((g) => g.provenance), [{ kind: "base", baseId: "wn" }]);
    e.retract("wn");
    const after = e.evaluate();
    assert.equal(after.hasRecord("X", "-", P("b")), false);
    assert.equal(after.localStatus("X", P("b")), "Collision", `theorem ${theorem}`);
    assert.equal(after.authorityOf("X", "+", P("b")), "Undetermined", `theorem ${theorem}`);
  }
  const state: PiState = {
    boundaries: singleHandleSystem(),
    observations: [
      { boundary: "X", polarity: "+", item: P("b") },
      { boundary: "X", polarity: "-", item: Q("b") },
      { boundary: "X", polarity: "+", item: implies(P("b"), Q("b")) },
      { boundary: "X", polarity: "+", item: or(R("b"), ALL) },
    ],
    closedDomains: ["X"],
    historyItems: [P("b")],
  };
  assert.equal(derivableInRelaxation(state, "X", "-", P("b")), true, "-P(b) is derivable in Π⁺ after Retract(wn)");
}

/**
 * repro-retract-keeps-symmetric-conflict: `(B, A)` collides between `+A [gp]` and `-A [gn]` while `+C [gc]` and `A ⊥_B C` hold, and
 * `Retract(gn)` leaves `A` and `C` excluding each other, both in `Collision`. The premise of (2)
 * fails: `-A` is derivable in `Π⁺` from `+C`. The conflict is genuine: `Π(Σ)` then has two
 * two-valued models, one for each side.
 */
function test_mt6_r36_premise_fails_for_a_symmetric_incompatibility(): void {
  const A = atom("A");
  const C = atom("C");
  const e = new InquiryEngine(plainSystem());
  e.observePositive("B", A, "gp");
  e.observeNegative("B", A, "gn");
  e.observePositive("B", C, "gc");
  e.addIncompatibility("B", A, C);
  assert.equal(e.evaluate().localStatus("B", A), "Collision");
  e.retract("gn");
  const after = e.evaluate();
  assert.equal(after.localStatus("B", A), "Collision");
  assert.equal(after.authorityOf("B", "+", A), "Undetermined");
  assert.equal(after.localStatus("B", C), "Collision");
  const state: PiState = {
    boundaries: plainSystem(),
    observations: [
      { boundary: "B", polarity: "+", item: A },
      { boundary: "B", polarity: "+", item: C },
    ],
    incompatibilities: [{ boundary: "B", left: A, right: C }],
    historyItems: [A],
  };
  assert.equal(derivableInRelaxation(state, "B", "-", A), true, "-A is derivable in Π⁺ after Retract(gn)");
  const g = evaluatePi(state).groundProgram();
  const models = stableModels(g);
  const coll = slotOf(g, "B", A)!.coll;
  assert.equal(models.length, 2);
  assert.deepEqual(models.map((m) => m.has(coll)).sort(), [false, true]);
}

/**
 * repro-retract-reinstates-exclusion: `(B, A)` is `Grounded` solely via `g`, and a theorem `-C` that names `g` quarantines `+C`
 * against `A ⊥_B C`. `Retract(g)` disables the theorem, `+C` turns `Live`, and the incompatibility
 * excludes `A`. Restated (1) holds: `-A` is derivable in `Π⁺` before the retraction, from `+C`, and
 * the slot is not `Open` because `-A` is derivable in `Π⁺` after it, the exception (1) names. The
 * theorem only adds rules, so `Π⁺` before it derives at least what it derives without the theorem,
 * which is the state the oracle reads (reading-no-theorem-reflection-values).
 */
function test_mt6_r37_a_retraction_reveals_an_exclusion_the_relaxation_derives(): void {
  const A = atom("A");
  const C = atom("C");
  const e = new InquiryEngine(plainSystem());
  e.observePositive("B", A, "g");
  e.observePositive("B", C, "gc");
  e.addIncompatibility("B", A, C);
  e.recordTheorem("B", "-", C, "t", ["g"], []);
  const before = e.evaluate();
  assert.equal(before.localStatus("B", A), "Grounded");
  assert.equal(before.hasRecord("B", "-", A), false);
  e.retract("g");
  const after = e.evaluate();
  assert.equal(after.localStatus("B", A), "Excluded");
  assert.equal(after.authorityOf("B", "-", A), "Live");
  const sigma: PiState = {
    boundaries: plainSystem(),
    observations: [
      { boundary: "B", polarity: "+", item: A },
      { boundary: "B", polarity: "+", item: C },
    ],
    incompatibilities: [{ boundary: "B", left: A, right: C }],
  };
  assert.equal(derivableInRelaxation(sigma, "B", "-", A), true, "-A is derivable in Π⁺ before Retract(g)");
  const retracted: PiState = { ...sigma, boundaries: plainSystem(), observations: [{ boundary: "B", polarity: "+", item: C }], historyItems: [A] };
  assert.equal(derivableInRelaxation(retracted, "B", "-", A), true, "-A is derivable in Π⁺ after Retract(g)");
}

test("MT-6 (1): Retract and Withdraw reveal only what Π⁺ of the state before derives", test_mt6_retract_and_withdraw_reveal_only_what_the_relaxation_derives);
test("MT-6 (2): a collision is lifted when no opposite record is derivable in Π⁺", test_mt6_reinstatement_holds_when_no_opposite_record_is_derivable);
test("MT-6 (2): repro-retract-only-negative-ground fails the premise through a tracked universal", test_mt6_r35_premise_fails_through_a_tracked_universal);
test("MT-6 (2): repro-retract-keeps-symmetric-conflict fails the premise through a symmetric incompatibility", test_mt6_r36_premise_fails_for_a_symmetric_incompatibility);
test("MT-6 (1): repro-retract-reinstates-exclusion reveals an exclusion that Π⁺ derives", test_mt6_r37_a_retraction_reveals_an_exclusion_the_relaxation_derives);
