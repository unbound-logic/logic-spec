/**
 * MT-7 (1), Non-Erasure, on the kernel (spec/metatheory.md §4): once `RefineBoundary(B → B')` is
 * admitted for `∀(x : D) A(x)`, the universal stays refuted on `B`, `Excluded` or in `Collision`, in
 * every later state while a base counterexample `-A(w)` stays in force on `B` or a boundary above
 * it, with `w ∈ Dom(D)`. formal/ULFormal/Pi/MT7.lean proves it for the Lean transitions model
 * (`pi_mt7_non_erasure`), with no admission assumed; this test checks the kernel on the named and
 * random cases of test/random-refinements.ts, whose number UL_FUZZ_MULTIPLIER scales, and that the
 * admission alone changes the status and the authority of no slot (`pi_refine`; core.md CORE-18),
 * beside what the stage it opens changes, whatever refutes the universal. A refutation by a derived
 * counterexample, or of a constrained universal, can go by a later transition of another kind.
 *
 * Neither check of (1) is vacuous: some later state has its counterexample in force and the universal in
 * `Collision`, so "stays `Excluded`" would be false; and some later state whose counterexample was
 * retracted no longer finds the universal refuted, so the premise is needed.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import {
  InquiryEngine,
  type EvaluationSnapshot,
  type LocalStatus,
  type M1RefinementRequest,
  type M1Result,
} from "../src/engine.ts";
import { alphaKey, and, atom, flip, forall, implies, itemKey, or, refl, type Item } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import {
  baseCounterexample,
  criterionInstance,
  namedRefineCases,
  randomRefineCase,
  RefineWorld,
  runRefineCase,
  type RefineCase,
  type RefineStep,
} from "./random-refinements.ts";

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

/** Every slot of a snapshot, as its status, its conflict and the authority of each record. */
function slotsOf(snap: EvaluationSnapshot, boundaries: readonly string[]): Map<string, string> {
  const out = new Map<string, string>();
  for (const b of boundaries) {
    for (const item of snap.universe()) {
      const record = (p: "+" | "-"): string => (snap.hasRecord(b, p, item) ? String(snap.authorityOf(b, p, item)) : "none");
      out.set(`${b}: ${alphaKey(item)}`, `${snap.localStatus(b, item)} ${snap.conflictOf(b, item) ?? "no conflict"} +${record("+")} -${record("-")}`);
    }
  }
  return out;
}

/**
 * The queries a refinement's slots are compared under: none, and all that the checks of item 7 query
 * between them (the universal and the criterion instance of every handle of Dom(B)) with further
 * items built from it. Each check queries its own part of these (CORE-18).
 */
function queriesOf(world: RefineWorld, r: M1RefinementRequest): readonly (readonly Item[])[] {
  const u = r.originalUniversal;
  const instances = world.boundaries.handlesOf(r.fromBoundary).map((h) => criterionInstance(r, h.id));
  return [[], [u, ...instances, flip(u), ...instances.slice(0, 1).flatMap((d) => [implies(u, d), or(d, flip(d))])]];
}

// CORE-18: the admission of a refinement changes the status and the authority of no slot, whatever
// the query holds. Every slot of U(Σ, Q) is read on the stage before each admitted request and on the
// one it opens, for the named and random cases and for the requests of the fixture below, whose
// criterion or universal carries an item that would close a possible conflict if it were tracked.
function test_a_refinement_changes_no_status_and_no_authority(): void {
  let admitted = 0;
  let slots = 0;
  const check = (label: string, world: RefineWorld, step: Extract<RefineStep, { kind: "request" }>): boolean => {
    const stage = world.engine.stage;
    if (world.attempt(step).verdict.kind !== "admitted") {
      return false;
    }
    assert.equal(world.engine.stage, stage + 1);
    const boundaries = world.boundaries.nonEmptyBoundaries();
    queriesOf(world, step.request).forEach((q, i) => {
      const after = slotsOf(world.engine.evaluate(q), boundaries);
      assert.deepEqual(after, slotsOf(world.engine.evaluateAtStage(stage, q), boundaries), `[${label}] query ${i}: a slot changed at the admission of ${step.request.fromBoundary} → ${step.request.toBoundary}`);
      slots += after.size;
    });
    admitted += 1;
    return true;
  };
  for (const c of cases().cases) {
    const world = new RefineWorld(c.boundaries(), c.options);
    c.steps.forEach((step, i) => {
      if (step.kind === "request") {
        check(`${c.label} step ${i}`, world, step);
      } else {
        world.attempt(step);
      }
    });
  }
  const random = admitted;
  assert.ok(random > 0, "some request of the named and random cases is admitted");
  for (const [counterexample, criterion, universal] of FIXTURE_REQUESTS) {
    const world = new RefineWorld(fixtureBoundaries());
    fixtureSteps(world.engine, counterexample);
    assert.ok(check(`fixture ${counterexample}`, world, { kind: "request", request: fixtureRequest(criterion, universal) }), `the request on ${counterexample} is admitted`);
  }
  assert.equal(admitted - random, FIXTURE_REQUESTS.length);
  assert.ok(slots > 0, "some slot is compared");
}

// The Σ of repro-tracked-universal-changes-slot on b: X admits b (structural), w and u (contingent)
// and is closed, with +P(b), -Q(b) and a theorem +Q(b) grounded on +P(b). The counterexample -A(w)
// is observed, or derived from the Live +P(b) through P(b) ⊥_X A(w), and in one case also from a
// Live +S(u) through S(u) ⊥_X A(w). X1 excises w by δ, with -R(w) and +R(u). That repro's universal
// Z = ∀(y : X ⊓ [~Q(y)]) ~P(y) is carried by the criterion δ(x) := R(x) ∧ (Z ∨ R(x)), or by the
// universal ∀(x : X) (A(x) ∧ (Z ∨ A(x))); δ(x) := R(x) and ∀(x : X) A(x) carry nothing more. A
// universal constrained by P shares P with a criterion that carries Z, which M1 (i) refuses (CORE-22).
// A transition that tracks Z closes a possible conflict on +P(b) (core.md §5 item 14, Universe;
// audit-wfs-collision-over-report): an observation and a recorded theorem do, a refinement tracks
// nothing (CORE-18).
const rel = (r: string) => (h: string): Item => atom(r, [{ role: "arg", handle: h }]);
const P = rel("P");
const Q = rel("Q");
const R = rel("R");
const A = rel("A");
const S = rel("S");
const Z = forall("y", "X", flip(P("y")), flip(Q("y")));
const all = forall("x", "X", A("x"));
const constrained = forall("x", "X", A("x"), S("x"));
const onP = forall("x", "X", A("x"), P("x"));
const allWithZ = forall("x", "X", and(A("x"), or(Z, A("x"))));
const withZ = and(R("x"), or(Z, R("x")));
type Counterexample = "derived" | "derived twice" | "base" | "base, derived constraint" | "base, observed constraint" | "base, possible conflict";

const FIXTURE_REQUESTS: readonly (readonly [Counterexample, Item, Item])[] = [
  ["derived", withZ, all],
  ["derived", R("x"), all],
  ["derived", R("x"), allWithZ],
  ["derived twice", withZ, all],
  ["base", withZ, all],
  ["base, derived constraint", withZ, constrained],
  ["base, observed constraint", R("x"), onP],
  ["base, possible conflict", withZ, all],
];

function fixtureBoundaries(): BoundarySystem {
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
  return b;
}

function fixtureSteps(e: InquiryEngine, counterexample: Counterexample): InquiryEngine {
  const onPb = [{ boundary: "X", polarity: "+", item: P("b") }] as const;
  e.observePositive("X", P("b"), "wp");
  e.observeNegative("X", Q("b"), "wq");
  e.recordTheorem("X", "+", Q("b"), "t", [], onPb);
  e.observePositive("X", Q("w"), "qw");
  e.observePositive("X", Q("u"), "qu");
  e.closeDomain("X");
  if (counterexample === "derived" || counterexample === "derived twice") {
    e.addIncompatibility("X", P("b"), A("w"), "inc");
  } else {
    e.observeNegative("X", A(counterexample === "base, observed constraint" ? "b" : "w"), "cw");
  }
  if (counterexample === "derived twice") {
    e.addIncompatibility("X", S("u"), A("w"), "inc2");
    e.observePositive("X", S("u"), "su");
  } else if (counterexample === "base, derived constraint") {
    e.observePositive("X", implies(P("b"), S("w")), "ps");
  } else if (counterexample === "base, possible conflict") {
    // An observation tracks Z, so +P(b) is Undetermined and so is a record of +∀ that rests on it.
    e.observePositive("X", or(R("b"), Z), "wor");
    e.recordTheorem("X", "+", all, "tall", [], onPb);
  }
  e.observeNegative("X", R("w"), "rw");
  e.observePositive("X", R("u"), "ru");
  return e;
}

const fixture = (counterexample: Counterexample): InquiryEngine => fixtureSteps(new InquiryEngine(fixtureBoundaries()), counterexample);

function fixtureRequest(criterionItem: Item, originalUniversal: Item = all): M1RefinementRequest {
  return { fromBoundary: "X", toBoundary: "X1", originalUniversal, targetRelation: "A", criterionItem };
}

const outcome = (r: M1Result): string => (r.ok ? "ok" : r.violation);
const standing = (e: InquiryEngine): string[] => e.evaluate().standingObligations().map((o) => o.code);

// M2: the refuted slot keeps its status and its conflict, whatever refutes it and whatever items the
// criterion and the universal carry. A later transition of another kind can still take away what the
// refutation of a constrained universal rests on (core.md §2 item 7, M2).
function test_a_refinement_erases_no_refutation_by_a_derived_counterexample(): void {
  const run = (counterexample: Counterexample, criterion: Item, universal: Item = all) => {
    const e = fixture(counterexample);
    const label = `${counterexample}, ${itemKey(criterion)}, ${itemKey(universal)}`;
    const read = () => {
      const s = e.evaluate([universal]);
      const slot = (item: Item) => [s.localStatus("X", item), s.conflictOf("X", item), s.authorityOf("X", "+", item), s.authorityOf("X", "-", item)];
      return { universal: slot(universal), premise: slot(P("b")), counterexample: slot(A("w")) };
    };
    const before = read();
    const answer = e.refineBoundary(fixtureRequest(criterion, universal));
    assert.ok(answer.ok, `${label}: admitted`);
    assert.equal(answer.originalStatusBefore, before.universal[0], label);
    assert.deepEqual(read(), before, `${label}: the refuted slot, its premise and the counterexample`);
    assert.deepEqual(standing(e), [], label);
    return { e, before };
  };
  const live = ["Grounded", null, "Live", null];
  const excluded = ["Excluded", null, null, "Live"];
  // A derived counterexample: through the criterion, with neither, and through the universal.
  assert.deepEqual(run("derived", withZ).before, { universal: excluded, premise: live, counterexample: excluded });
  assert.deepEqual(run("derived", R("x")).before, { universal: excluded, premise: live, counterexample: excluded });
  assert.deepEqual(run("derived", R("x"), allWithZ).before, { universal: excluded, premise: live, counterexample: excluded });
  // A second Live premise, and a base counterexample.
  assert.deepEqual(run("derived twice", withZ).before.universal, excluded);
  assert.deepEqual(run("base", withZ).before.universal, excluded);
  // A refuted universal in a possible conflict stays in it, as its counterexample does.
  assert.deepEqual(run("base, possible conflict", withZ).before, {
    universal: ["Collision", "possible", null, "Undetermined"],
    premise: ["Collision", "possible", "Undetermined", null],
    counterexample: ["Collision", "possible", null, "Undetermined"],
  });
  // A constrained universal also needs a Live +S(w): derived from +P(b), or the observed +P(b)
  // itself. The refinement keeps it; an observation that tracks Z then takes it away, while the base
  // counterexample stays Live, and the recorded refinement stands with M2-not-refuted.
  for (const [counterexample, criterion, universal, w] of [
    ["base, derived constraint", withZ, constrained, "w"],
    ["base, observed constraint", R("x"), onP, "b"],
  ] as const) {
    const { e, before } = run(counterexample, criterion, universal);
    assert.deepEqual(before.universal, excluded);
    e.observePositive("X", or(R("b"), Z), "wor");
    const after = e.evaluate([universal]);
    assert.equal(after.localStatus("X", universal), "Open");
    assert.equal(after.hasRecord("X", "-", universal), false);
    assert.equal(after.isLive("X", "-", A(w)), true);
    assert.deepEqual(standing(e), ["M2-not-refuted"]);
  }
  assert.equal(outcome(fixture("base, observed constraint").refineBoundary(fixtureRequest(withZ, onP))), "M1-circular");
}

// What a refinement does not track, a recorded theorem and an observation do (core.md §2 item 7, M2;
// audit-theorem-tracking-erasure): either order leaves the universal Open, the request refused after
// the transition, the recorded refinement standing with M2-not-refuted.
function test_a_recorded_theorem_can_erase_a_refutation_by_a_derived_counterexample(): void {
  const tautology: ProofNode = { kind: "implies-intro", boundary: "X", assumptionId: "a", antecedent: Z, body: { kind: "assume", assumptionId: "a", boundary: "X" } };
  const transitions = {
    theorem: (e: InquiryEngine) => assert.equal(admitVerifiedDerivation(e, tautology, "tz").ok, true),
    observation: (e: InquiryEngine) => e.observePositive("X", or(R("b"), Z), "wor"),
  };
  for (const [label, transition] of Object.entries(transitions)) {
    const erased = (e: InquiryEngine): void => {
      const s = e.evaluate([all]);
      assert.equal(s.localStatus("X", all), "Open", label);
      assert.equal(s.hasRecord("X", "-", all), false, label);
      assert.equal(s.hasRecord("X", "-", A("w")), false, label);
      // The premise +P(b) is in a possible conflict: Collision with no -P(b) record, its authority
      // Undetermined, with an obligation.
      assert.equal(s.conflictOf("X", P("b")), "possible", label);
      assert.equal(s.hasRecord("X", "-", P("b")), false, label);
      assert.equal(s.authorityOf("X", "+", P("b")), "Undetermined", label);
      assert.ok(s.revisionObligations().some((r) => r.boundary === "X" && r.itemKey === itemKey(P("b"))), label);
    };
    const first = fixture("derived");
    assert.equal(first.evaluate([all]).localStatus("X", all), "Excluded");
    transition(first);
    erased(first);
    assert.equal(outcome(first.refineBoundary(fixtureRequest(R("x")))), "M2-not-refuted", label);
    assert.deepEqual(standing(first), [], label);

    const after = fixture("derived");
    assert.equal(outcome(after.refineBoundary(fixtureRequest(R("x")))), "ok", label);
    assert.deepEqual(standing(after), [], label);
    assert.equal(after.evaluate([all]).localStatus("X", all), "Excluded", label);
    transition(after);
    erased(after);
    assert.deepEqual(standing(after), ["M2-not-refuted"], label);

    // A base refutation of the same universal stays (MT-7 (1)).
    const base = fixture("base");
    transition(base);
    assert.equal(base.evaluate([all]).localStatus("X", all), "Excluded", label);
  }
}

// CORE-18's one exception: an admission opens a stage, as any transition does, and a reflection on the
// stage just closed takes its value (core.md §1 item 3). Here -A(c) is derived from +P(c), and a law
// makes +G(h) follow from a reflection of a stage still open; +G(h) is incompatible with +P(c).
function test_an_admission_changes_a_status_only_through_the_stage_it_opens(): void {
  const G = rel("G");
  const universal = forall("x", "B", A("x"));
  const request = { fromBoundary: "B", toBoundary: "T", originalUniversal: universal, targetRelation: "A", criterionItem: R("x") };
  const build = () => {
    const b = new BoundarySystem();
    b.defineBoundary("B", {
      nativeRelations: ["P", "Q", "R", "A", "G"],
      handles: ["c", "h"].map((id) => ({ id, criterion: `I(${id})`, kind: "contingent" as const })),
    });
    b.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    const e = new InquiryEngine(b);
    e.observePositive("B", P("c"), "p");
    e.addIncompatibility("B", P("c"), A("c"), "i");
    e.observeNegative("B", R("c"), "rc");
    e.observePositive("B", R("h"), "rh");
    e.observePositive("B", Q("h"), "q");
    // Two transitions from here the stage named is the current one, so the next transition closes it.
    const named = e.stage + 2;
    const reflection = refl(1, "B", "+", Q("h"), named);
    e.observePositive("B", implies(reflection, G("h")), "law");
    e.addIncompatibility("B", G("h"), P("c"), "i2");
    assert.equal(e.stage, named);
    return { e, reflection };
  };
  const status = ({ e, reflection }: ReturnType<typeof build>): string[] => {
    const s = e.evaluate([universal, reflection]);
    return [universal, reflection, P("c"), A("c")].map((item) => s.localStatus("B", item));
  };
  const open = ["Excluded", "Open", "Grounded", "Excluded"];
  const admitted = build();
  assert.deepEqual(status(admitted), open);
  assert.equal(outcome(admitted.e.refineBoundary(request)), "ok");
  const closed = status(admitted);
  assert.deepEqual(closed.slice(0, 2), ["Open", "Grounded"]);
  assert.deepEqual(standing(admitted.e), ["M2-not-refuted"]);
  // An unrelated observation in its place opens the same stage and does the same, and a request after
  // it is refused.
  const observed = build();
  assert.deepEqual(status(observed), open);
  observed.e.observePositive("B", Q("c"), "unrelated");
  assert.deepEqual(status(observed), closed);
  assert.equal(outcome(observed.e.refineBoundary(request)), "M2-not-refuted");
  assert.deepEqual(standing(observed.e), []);
  // The same Σ without the law keeps the refutation: the stage alone takes nothing.
  const lawless = build();
  assert.equal(lawless.e.retract("law"), true);
  assert.equal(outcome(lawless.e.refineBoundary(request)), "ok");
  assert.equal(status(lawless)[0], "Excluded");
  assert.deepEqual(standing(lawless.e), []);
}

// CORE-18 names the items that each check of item 7 queries. In the states below, +P(v), -Q(v) and a
// theorem from +P(v) to +Q(v) leave a slot of v that is Undetermined once Σ tracks Z, so that one item
// more or less in a query changes what the check reads. With the plain criterion, δ(x) = R(x) in the
// first state and S(x) ∧ S(x) in the second, one query of the universal and every δ(h) for all the
// checks admits the request too.
const twice = (h: string): Item => and(S(h), S(h));
const queried = (e: InquiryEngine, r: M1RefinementRequest, handles: readonly string[]): EvaluationSnapshot =>
  e.evaluate([r.originalUniversal, ...handles.map((h) => criterionInstance(r, h))]);

function undeterminedAt(v: string, tracksZ: Item): InquiryEngine {
  const e = new InquiryEngine(fixtureBoundaries());
  e.observePositive("X", P(v), "p");
  e.observeNegative("X", Q(v), "q");
  e.recordTheorem("X", "+", Q(v), "t", [], [{ boundary: "X", polarity: "+", item: P(v) }]);
  for (const h of ["b", "w", "u"].filter((x) => x !== v)) {
    e.observePositive("X", Q(h), `q${h}`);
  }
  e.closeDomain("X");
  e.observePositive("X", tracksZ, "z");
  e.observeNegative("X", A("w"), "cw");
  return e;
}

// M2 queries the universal. Here the criterion carries an item that takes the authority of +(S(w) ∧ S(w))
// away, on which the refutation of the universal rests, as the domain constraint of its instance or as
// its antecedent. M1 (i) refuses both requests (CORE-22), where M2 would refuse them before if it queried
// the criterion: a domain constraint counts with both polarities, and what contests the refutation of
// the second universal is a law that links the criterion to it (CORE-23).
function test_m2_queries_no_item_of_the_criterion(): void {
  const e = undeterminedAt("w", or(R("u"), Z));
  e.observePositive("X", S("w"), "sw");
  e.observeNegative("X", R("w"), "rw");
  e.observePositive("X", R("u"), "ru");
  const item = forall("y", "X", flip(twice("y")), flip(Q("y")));
  const request = (criterion: Item, universal: Item) => fixtureRequest(and(R("x"), or(criterion, R("x"))), universal);
  const constrained = request(item, forall("x", "X", A("x"), twice("x")));
  const conditional = request(flip(item), forall("x", "X", implies(twice("x"), A("x"))));
  for (const r of [constrained, conditional]) {
    assert.equal(queried(e, r, []).localStatus("X", r.originalUniversal), "Excluded");
    assert.equal(queried(e, r, ["b", "w", "u"]).localStatus("X", r.originalUniversal), "Open");
    assert.equal(outcome(e.refineBoundary(r)), "M1-circular");
    assert.deepEqual(standing(e), []);
  }
}

// M1 (iii) queries the universal and δ of the handles of B'. Here only δ(w), of the excised w, carries
// an item that takes the authority of the witness +δ(u) away, so M1 (iii) would refuse if it queried
// δ(w). M1 (iv), which comes after it and queries δ of every handle of Dom(B), does refuse: what δ(w)
// brings contests its own exclusion there (CORE-23).
function test_m1_iii_queries_no_criterion_instance_of_an_excised_handle(): void {
  const e = undeterminedAt("u", or(S("u"), Z));
  e.observePositive("X", R("w"), "rw");
  e.observeNegative("X", S("w"), "sw");
  e.observePositive("X", S("u"), "su");
  const item = forall("y", "X", implies(R("x"), flip(twice("y"))), flip(Q("y")));
  const request = fixtureRequest(and(twice("x"), or(item, twice("x"))));
  const witness = criterionInstance(request, "u");
  assert.ok(queried(e, request, ["b", "u"]).isLive("X", "+", witness));
  assert.ok(!queried(e, request, ["b", "w", "u"]).isLive("X", "+", witness));
  assert.equal(outcome(e.refineBoundary(request)), "M1-unbound-criterion");
  assert.deepEqual(standing(e), []);
}

// The revision obligations query δ of every handle of Dom(B), the excised ones included. Here δ(w), of
// the excised w, carries an item that takes the authority of -δ(b) away. An item of the query settles no
// conflict, so the kept b is owed as it is without that item (CORE-23).
function test_the_criterion_instance_of_an_excised_handle_takes_no_revision_obligation_away(): void {
  const item = forall("y", "X", implies(R("x"), twice("y")), flip(Q("y")));
  const owed = (criterion: Item): readonly [string[], string[]] => {
    const e = undeterminedAt("b", or(S("u"), Z));
    e.observePositive("X", R("w"), "rw");
    e.observeNegative("X", S("w"), "sw");
    e.observePositive("X", S("u"), "su");
    assert.equal(outcome(e.refineBoundary(fixtureRequest(criterion))), "ok");
    e.observeNegative("X", S("b"), "sb");
    return [e.evaluate().refinementObligations().map((o) => o.handle), standing(e)];
  };
  assert.deepEqual(owed(twice("x")), [["b"], ["M1-unwitnessed-proxy"]]);
  assert.deepEqual(owed(and(twice("x"), or(item, twice("x")))), [["b"], ["M1-unwitnessed-proxy"]]);
}

// M1 (iv) queries δ of every handle of Dom(B). With δ(x) = ~R(x), +R(h) gives -δ(h) and nothing tracks
// δ(h), so only the query shows it: on the excised d it admits the request, and on a kept handle,
// whichever it is, it refuses the request, or is owed when it comes later. No handle is contingent, so
// M1 (iii) reads nothing and the refusal is that of M1 (iv).
function test_m1_iv_and_its_obligations_query_the_criterion_instance_of_every_handle(): void {
  const kept = ["a", "b", "c"];
  const refuted = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("Y", {
      nativeRelations: ["R", "A"],
      handles: [...kept, "d"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })),
    });
    b.defineBoundary("Y1", { parents: ["Y"], handleFilter: (h) => h.id !== "d" });
    const e = new InquiryEngine(b);
    e.observeNegative("Y", A("d"), "ad");
    return e;
  };
  const r: M1RefinementRequest = {
    fromBoundary: "Y", toBoundary: "Y1", originalUniversal: forall("x", "Y", A("x")), targetRelation: "A", criterionItem: flip(R("x")),
  };
  assert.equal(outcome(refuted().refineBoundary(r)), "M1-unbound-criterion");
  for (const h of kept) {
    const before = refuted();
    before.observePositive("Y", R("d"), "rd");
    before.observePositive("Y", R(h), "rh");
    assert.equal(outcome(before.refineBoundary(r)), "M1-unbound-criterion", h);
    const after = refuted();
    after.observePositive("Y", R("d"), "rd");
    assert.equal(outcome(after.refineBoundary(r)), "ok", h);
    assert.deepEqual(after.evaluate().refinementObligations(), [], h);
    after.observePositive("Y", R(h), "rh");
    assert.equal(after.evaluate().universe().some((item) => itemKey(item) === itemKey(flip(R(h)))), false, h);
    assert.deepEqual(after.evaluate().refinementObligations().map((o) => o.handle), [h]);
    assert.deepEqual(standing(after), ["M1-unbound-criterion"], h);
  }
}

test("MT-7 (1): an admitted RefineBoundary alone keeps the status of the universal that M2 read", test_mt7_refinement_keeps_the_status_m2_read);
test("MT-7 (1): the universal stays Excluded or in Collision while a base counterexample stays in force", test_mt7_refutation_survives_downstream_transitions);
test("CORE-18: an admitted RefineBoundary changes the status and the authority of no slot, for every query", test_a_refinement_changes_no_status_and_no_authority);
test("M2: a refinement erases no refutation, by a derived counterexample or of a constrained universal", test_a_refinement_erases_no_refutation_by_a_derived_counterexample);
test("M2: a recorded theorem can erase a refutation by a derived counterexample, and an observation can", test_a_recorded_theorem_can_erase_a_refutation_by_a_derived_counterexample);
test("CORE-18: an admission changes a status only through the stage it opens", test_an_admission_changes_a_status_only_through_the_stage_it_opens);
test("CORE-18: M2 queries no item of the criterion", test_m2_queries_no_item_of_the_criterion);
test("CORE-18: M1 (iii) queries no criterion instance of an excised handle", test_m1_iii_queries_no_criterion_instance_of_an_excised_handle);
test("CORE-18: M1 (iv) and its obligations query the criterion instance of every handle", test_m1_iv_and_its_obligations_query_the_criterion_instance_of_every_handle);
test("CORE-23: the criterion instance of an excised handle takes no revision obligation away", test_the_criterion_instance_of_an_excised_handle_takes_no_revision_obligation_away);
