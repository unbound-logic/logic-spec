import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { InquiryEngine, type EvaluationSnapshot } from "../src/engine.ts";
import { and, atom, bottom, equiv, exists, flip, forall, implies, itemKey, or, refl, reflStatus, type Item } from "../src/syntax.ts";
import { evaluatePi, type PiObservation } from "./oracle/pi-sigma.ts";

// audit-query-conservativity-cycles (repro-query-changes-sigma-slot): queries are evaluated above Σ. When Q is not empty, a
// rule instance whose conclusion lies in U(Σ, ∅) exists only when all its premises lie in U(Σ, ∅),
// so a queried item reads the records of Σ and supplies none to its items (core.md §5 item 14,
// Atoms). Without that, a query could close a negative cycle through the slots of Σ: the vacuous
// branch of ∀ generic and ∀E at one handle need δ(b) both excluded and grounded, which no two-valued
// model gives, and the well-founded model leaves the cycle undefined, so a Grounded slot of Σ read
// Collision.

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const unary = (relation: string, x: string): Item => atom(relation, [{ role: "arg", handle: x }]);
const P = (x: string): Item => unary("P", x);
const Q = (x: string): Item => unary("Q", x);
const S = (x: string): Item => unary("S", x);
const T = (x: string): Item => unary("T", x);
/** The universal of repro-query-changes-sigma-slot with the body `body`: ∀(x : X ⊓ [~Q(x)]) body(x). */
const universal = (body: (x: string) => Item): Item => forall("x", "X", body("x"), flip(Q("x")));

/** Every slot of U(Σ, ∅) reads the same with the queries as without them, No-Gluts included. */
function assertConservative(plain: EvaluationSnapshot, queried: EvaluationSnapshot, label: string): void {
  assert.ok(queried.universe().length > plain.universe().length, `${label}: the queries add items`);
  for (const item of plain.universe()) {
    for (const b of ["X", TOP_BOUNDARY]) {
      const where = `${label}: (${b}, ${itemKey(item)})`;
      assert.equal(queried.localStatus(b, item), plain.localStatus(b, item), `${where} local status`);
      for (const p of ["+", "-"] as const) {
        assert.equal(queried.authorityOf(b, p, item), plain.authorityOf(b, p, item), `${where} authority ${p}`);
      }
    }
  }
  assert.equal(queried.isCollisionFree(), plain.isCollisionFree(), `${label}: No-Gluts`);
}

/** repro-query-changes-sigma-slot: X admits only b and is closed, +P(b) and -Q(b) are observed, and +Q(b) is a theorem on +P(b). */
function r32(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [h("b")] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P("b"), "wp");
  e.observeNegative("X", Q("b"), "wq");
  e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
  e.closeDomain("X");
  return e;
}

function test_a_query_reads_sigma_and_supplies_nothing_to_it(): void {
  const e = r32();
  const ALL = universal((x) => flip(P(x)));
  const plain = e.evaluate();
  assert.equal(plain.localStatus("X", P("b")), "Grounded");
  assert.equal(plain.authorityOf("X", "+", P("b")), "Live");
  const queried = e.evaluate([ALL]);
  // The slots of Σ read as they do without the query (repro-query-changes-sigma-slot read Collision, with +P(b) Undetermined).
  assertConservative(plain, queried, "repro-query-changes-sigma-slot");
  assert.equal(queried.localStatus("X", P("b")), "Grounded");
  assert.equal(queried.authorityOf("X", "+", P("b")), "Live");
  // The queried items read the records of Σ: ~P(b) is Excluded by +P(b), ~Q(b) collides with Q(b),
  // so δ(b) is neither Live excluded nor Live grounded, and the universal has no record.
  assert.equal(queried.localStatus("X", flip(P("b"))), "Excluded");
  assert.equal(queried.authorityOf("X", "-", flip(P("b"))), "Live");
  assert.equal(queried.localStatus("X", flip(Q("b"))), "Collision");
  assert.equal(queried.localStatus("X", ALL), "Open");
}

/**
 * Each kind of instance that concludes over U(Σ, ∅) from a queried premise (flip-elim, ∧E, ∀E,
 * Scoped Cut, ∨E, imposs-excl and Congruence) closes repro-query-changes-sigma-slot's cycle through the last step from the
 * queried universal to -P(b), and is left out. The states carry no theorem, so the oracle reads
 * them too: +(P(b) → Q(b)) stands for the theorem.
 */
function test_each_kind_of_feedback_from_a_query_is_left_out(): void {
  const cases: readonly {
    readonly kind: string;
    readonly handles: readonly string[];
    readonly native?: readonly string[];
    readonly body: (x: string) => Item;
    /** Observations beside +P(b), +(P(b) → Q(b)) and -Q(b). */
    readonly more: readonly PiObservation[];
    /** Items observed and retracted, so that Σ tracks them with no record. */
    readonly tracked: readonly Item[];
  }[] = [
    // +~P(b) from ∀E is a queried item; flip-elim takes it to -P(b).
    { kind: "flip-elim", handles: ["b"], body: (x) => flip(P(x)), more: [], tracked: [] },
    // ∧E takes ~P(b), which Σ tracks, from the queried conjunction that ∀E gives.
    { kind: "∧E", handles: ["b"], body: (x) => and(flip(P(x)), S(x)), more: [], tracked: [flip(P("b"))] },
    // ∀E takes ~P(b), which Σ tracks, from the queried universal.
    { kind: "∀E", handles: ["b"], body: (x) => flip(P(x)), more: [], tracked: [flip(P("b"))] },
    // Scoped Cut takes ~P(b) from +S(b) and the queried conditional S(b) → ~P(b).
    {
      kind: "Scoped Cut",
      handles: ["b"],
      body: (x) => implies(S(x), flip(P(x))),
      more: [{ boundary: "X", polarity: "+", item: S("b") }],
      tracked: [flip(P("b"))],
    },
    // ∨E takes ~P(b) from +(S(b) ∨ T(b)), +(T(b) → ~P(b)) and the queried S(b) → ~P(b).
    {
      kind: "∨E",
      handles: ["b"],
      body: (x) => implies(S(x), flip(P(x))),
      more: [
        { boundary: "X", polarity: "+", item: or(S("b"), T("b")) },
        { boundary: "X", polarity: "+", item: implies(T("b"), flip(P("b"))) },
      ],
      tracked: [],
    },
    // imposs-excl takes -P(b) from the queried P(b) → ⊥.
    { kind: "imposs-excl", handles: ["b"], body: (x) => implies(P(x), bottom()), more: [], tracked: [] },
    // Congruence takes -P(b) from -P(c) and the queried c ≈_X b; at c the universal holds through
    // c ≈_X c and +~Q(c).
    {
      kind: "Congruence",
      handles: ["b", "c"],
      native: ["P"],
      body: (x) => equiv("X", "c", x),
      more: [
        { boundary: "X", polarity: "-", item: P("c") },
        { boundary: "X", polarity: "-", item: Q("c") },
      ],
      tracked: [],
    },
  ];
  for (const c of cases) {
    const b = new BoundarySystem();
    b.defineBoundary("X", { nativeRelations: [...(c.native ?? [])], handles: c.handles.map(h) });
    const observations: PiObservation[] = [
      { boundary: "X", polarity: "+", item: P("b") },
      { boundary: "X", polarity: "+", item: implies(P("b"), Q("b")) },
      { boundary: "X", polarity: "-", item: Q("b") },
      ...c.more,
    ];
    const e = new InquiryEngine(b);
    observations.forEach((o, i) =>
      o.polarity === "+" ? e.observePositive(o.boundary, o.item, `w${i}`) : e.observeNegative(o.boundary, o.item, `w${i}`),
    );
    c.tracked.forEach((item, i) => {
      e.observePositive("X", item, `t${i}`);
      e.retract(`t${i}`);
    });
    e.closeDomain("X");
    const ALL = universal(c.body);
    const plain = e.evaluate();
    const queried = e.evaluate([ALL]);
    assertConservative(plain, queried, c.kind);
    assert.equal(queried.localStatus("X", P("b")), "Grounded", `${c.kind}: (X, P(b))`);
    assert.equal(queried.authorityOf("X", "+", P("b")), "Live", `${c.kind}: +P(b)`);
    // The oracle reads every slot as the kernel does, the queried ones included.
    const model = evaluatePi({
      boundaries: b,
      observations,
      closedDomains: ["X"],
      queries: [ALL],
      historyItems: [...c.tracked],
    });
    for (const row of model.rows) {
      const where = `${c.kind}: (${row.boundary}, ${itemKey(row.item)})`;
      assert.equal(queried.localStatus(row.boundary, row.item), row.localStatus, `${where} local status`);
      for (const p of ["+", "-"] as const) {
        assert.equal(queried.authorityOf(row.boundary, p, row.item), row.authority[p], `${where} authority ${p}`);
      }
    }
  }
}

/**
 * The instances that conclude a queried item keep their premises anywhere in U(Σ, Q): a queried
 * compound is grounded through queried sub-items, a queried flip is excluded by a record of Σ, and a
 * queried universal is grounded generically or refuted by a counterexample.
 */
function test_queried_items_still_read_sigma(): void {
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [h("b"), h("c")] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P("b"), "wb");
  e.observePositive("X", P("c"), "wc");
  e.observeNegative("X", Q("c"), "wq");
  e.closeDomain("X");
  const PP = and(P("b"), P("c"));
  const nested = and(PP, P("b"));
  const twice = flip(flip(P("b")));
  const allP = forall("x", "X", P("x"));
  const allQ = forall("x", "X", Q("x"));
  const snap = e.evaluate([nested, twice, allP, allQ]);
  // ∧I from the queried P(b) ∧ P(c), and polarity flip from the queried ~P(b).
  assert.equal(snap.localStatus("X", nested), "Grounded");
  assert.equal(snap.authorityOf("X", "+", nested), "Live");
  assert.equal(snap.localStatus("X", twice), "Grounded");
  assert.equal(snap.authorityOf("X", "+", twice), "Live");
  assert.equal(snap.localStatus("X", flip(P("b"))), "Excluded");
  assert.equal(snap.localStatus("X", allP), "Grounded");
  assert.equal(snap.authorityOf("X", "+", allP), "Live");
  assert.equal(snap.localStatus("X", allQ), "Excluded");
  assert.equal(snap.authorityOf("X", "-", allQ), "Live");
}

/**
 * A Scoped Cut over an ambiguous pair that would conclude over U(Σ, ∅) from a queried conditional
 * is no instance, so it needs no meet; the same cut to a queried consequent still needs one.
 */
function test_an_ambiguous_cut_that_would_feed_back_needs_no_meet(): void {
  const b = new BoundarySystem();
  const one = [h("b")];
  b.defineBoundary("B", { handles: one });
  b.defineBoundary("B1", { parents: ["B"], handles: one });
  b.defineBoundary("B2", { parents: ["B"], handles: one });
  // Two maximal common sub-boundaries make B1 ⊓ B2 ambiguous (core.md §2 item 4).
  b.defineBoundary("B12", { parents: ["B1", "B2"], handles: one });
  b.defineBoundary("B12b", { parents: ["B1", "B2"], handles: one });
  const D = (x: string): Item => unary("D", x);
  const R = (x: string): Item => unary("R", x);
  const Z = (x: string): Item => unary("Z", x);
  const observations: PiObservation[] = [
    { boundary: "B2", polarity: "+", item: D("b") },
    { boundary: "B2", polarity: "-", item: D("b") },
    { boundary: "B1", polarity: "+", item: S("b") },
    { boundary: "B1", polarity: "-", item: R("b") },
  ];
  const e = new InquiryEngine(b);
  observations.forEach((o, i) =>
    o.polarity === "+" ? e.observePositive(o.boundary, o.item, `w${i}`) : e.observeNegative(o.boundary, o.item, `w${i}`),
  );
  e.closeDomain("B2");
  // With every obs atom false, -D(b) grounds the universal on B2 vacuously and +D(b) lets ∀E give
  // its instance S(b) → R(b), whose Scoped Cut with +S(b) on B1 would need B1 ⊓ B2.
  const toSigma = forall("x", "B2", implies(S("x"), R("x")), D("x"));
  const toQuery = forall("x", "B2", implies(S("x"), Z("x")), D("x"));
  const oracle = (queries: readonly Item[]) =>
    evaluatePi({ boundaries: b, observations, closedDomains: ["B2"], queries });
  assert.equal(e.evaluate([toSigma]).localStatus("B1", R("b")), "Excluded");
  assert.equal(oracle([toSigma]).at("B1", R("b")).localStatus, "Excluded");
  assert.throws(() => e.evaluate([toQuery]), /Scoped Cut needs the meet of "B1" and "B2", which is ambiguous/);
  assert.throws(() => oracle([toQuery]), /ambiguous/);
}

/**
 * evaluateAtStage and the prior evaluation of a reflection stratify by the items tracked at the
 * stage they evaluate. Here a later stage tracks repro-query-changes-sigma-slot's universal, which then closes the cycle
 * through Σ itself (audit-wfs-collision-over-report), while at the stage of repro-query-changes-sigma-slot it is only queried.
 */
function test_a_stage_is_stratified_by_the_items_it_tracks(): void {
  const e = r32();
  const ALL = universal((x) => flip(P(x)));
  const k = e.stage;
  e.observeNegative("X", ALL, "wa");
  e.retract("wa");
  const now = e.evaluate([ALL]);
  assert.equal(now.localStatus("X", P("b")), "Collision");
  assert.equal(now.authorityOf("X", "+", P("b")), "Undetermined");
  const then = e.evaluateAtStage(k, [ALL]);
  assert.equal(then.localStatus("X", P("b")), "Grounded");
  assert.equal(then.authorityOf("X", "+", P("b")), "Live");
  assert.equal(then.localStatus("X", ALL), "Open");
  // The reflection reads (X, ∀) at stage k with the universal queried there, so it holds.
  const R = reflStatus(0, k, "X", ALL, "Open");
  const reflected = e.evaluate([R]);
  assert.equal(reflected.localStatus("X", R), "Grounded");
  assert.equal(reflected.authorityOf("X", "+", R), "Live");
}

/**
 * A member of U(Σ, Q) that names a boundary outside 𝔅(Σ) other than ⊥_B at any depth has no domain
 * to take instances from and no boundary to carry a record, so an evaluation whose queries bring one
 * in is refused, at the stage evaluated. No transition puts such an item into Σ (core.md §2 item 7),
 * so only a query can (core.md §5 item 14, Universe).
 */
function test_a_query_that_names_an_undeclared_boundary_is_refused(): void {
  // audit-query-undeclared-boundary-divergence (repro-query-undeclared-boundary): an evaluation refuses a query member that
  // names a boundary outside 𝔅(Σ) of the stage it reads, other than ⊥_B, as the transitions refuse
  // items: the domain of a quantifier, the boundary of a congruence and the boundary of a
  // reflection, at any depth, the items of a reflection's judgment included.
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [h("b")] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P("b"), "wp");
  const k = e.stage;
  const naming = (name: string): readonly Item[] => [
    forall("x", name, P("x")),
    exists("x", name, P("x")),
    and(P("b"), flip(exists("x", name, P("x")))),
    forall("x", "X", P("x"), forall("y", name, P("y"))),
    equiv(name, "b", "b"),
    refl(1, name, "+", P("b"), 0),
    refl(1, "X", "+", forall("x", name, P("x")), 0),
    and(P("b"), flip(forall("x", "X", P("x"), equiv(name, "x", "x")))),
  ];
  const refused = (name: string, stage: number): RegExp =>
    new RegExp(`^Error: The query names the boundary "${name}" in .*, which 𝔅\\(Σ\\) does not declare at stage ${stage} `);
  for (const item of naming("Nowhere")) {
    assert.throws(() => e.evaluate([P("b"), item]), refused("Nowhere", k), itemKey(item));
    assert.throws(() => e.evaluateAtStage(k, [item, P("b")]), refused("Nowhere", k), itemKey(item));
    // The refusal leaves Σ as it was.
    assert.equal(e.stage, k);
    assert.equal(e.evaluate([P("b")]).localStatus("X", P("b")), "Grounded");
  }
  // ⊥_B keeps its reading: Dom(⊥_B) is empty, so a quantifier over it has no instance, and a
  // congruence or a reflection on it has no record.
  for (const item of naming(BOT_BOUNDARY)) {
    assert.equal(e.evaluate([item]).localStatus("X", item), "Open", itemKey(item));
  }
  assert.equal(e.evaluate([exists("x", TOP_BOUNDARY, P("x"))]).localStatus("X", exists("x", TOP_BOUNDARY, P("x"))), "Grounded");
  // A boundary declared after stage k is undeclared there, and declared at the stage of its Declare.
  b.defineBoundary("Later", { handles: [h("b")] });
  for (const item of naming("Later")) {
    assert.throws(() => e.evaluateAtStage(k, [item]), refused("Later", k), itemKey(item));
    assert.equal(e.evaluate([item]).localStatus("X", P("b")), "Grounded", itemKey(item));
  }
}

/**
 * MT-4 (3) asks that the items of the added observations already lie in U(Σ₀, ∅). An observation of
 * an item that was only queried moves it into the lower stratum, and the query-level answer it was
 * is read again there (formal-query-stratification-provisos): here a queried universal is glued
 * over a valid cover with a vacuous cell, passes to B1 by heredity, and gives W on B1 by ∀E. -W on
 * B2, disjoint from b, touches no record of Σ₀, but it puts W into U(Σ₁, ∅), where the ∀E instance
 * for W has a premise that is only queried, so W on B1 is no longer recorded. The items of Σ₀ keep
 * their readings on every boundary clear of B2 (queriedAll_refutes, formal/ULFormal/Pi/ExamplesMT4Q.lean).
 */
function test_mt4_selective_survival_needs_items_of_sigma(): void {
  const D = (x: string): Item => unary("D", x);
  const R = (x: string): Item => unary("R", x);
  const ALL = forall("x", "b", or(P("x"), R("x")), D("x"));
  const W = or(P("h"), R("h"));
  const observations: PiObservation[] = [
    { boundary: "c1", polarity: "+", item: P("h") },
    { boundary: "c2", polarity: "-", item: D("h") },
    { boundary: "B1", polarity: "+", item: D("h") },
  ];
  const extra: PiObservation = { boundary: "B2", polarity: "-", item: W };
  const build = (withExtra: boolean) => {
    const b = new BoundarySystem();
    b.defineBoundary("b", { handles: [h("h")] });
    b.defineBoundary("B1", { parents: ["b"] });
    b.defineBoundary("c1", { parents: ["B1"] });
    b.defineBoundary("c2", { parents: ["b"] });
    b.declareDisjoint("c1", "c2");
    b.defineBoundary("B2", { handles: [h("h")] });
    b.declareDisjoint("b", "B2");
    b.registerCover("b", ["c1", "c2"]);
    const e = new InquiryEngine(b);
    const all = withExtra ? [...observations, extra] : observations;
    all.forEach((o, i) =>
      o.polarity === "+" ? e.observePositive(o.boundary, o.item, `w${i}`) : e.observeNegative(o.boundary, o.item, `w${i}`),
    );
    e.closeDomain("b");
    return { b, e, all };
  };
  const s0 = build(false);
  const s1 = build(true);
  // The cover is valid: B1 overlaps c1, though its overlap with c2 is unknown.
  assert.equal(s0.b.judgeCover("b", ["c1", "c2"]).kind, "valid");
  assert.equal(s0.b.meetStatus("B1", "c2").kind, "unknown");
  const q0 = s0.e.evaluate([ALL]);
  const q1 = s1.e.evaluate([ALL]);
  assert.ok(q0.isCollisionFree() && q1.isCollisionFree());
  // W is a query-level item of Σ₀ and an item of Σ₁.
  assert.ok(!s0.e.evaluate().universe().some((i) => itemKey(i) === itemKey(W)));
  assert.ok(s1.e.evaluate().universe().some((i) => itemKey(i) === itemKey(W)));
  // Σ₀ grounds W on B1 through the universal; Σ₁ does not.
  assert.equal(q0.localStatus("B1", ALL), "Grounded");
  assert.equal(q0.localStatus("B1", W), "Grounded");
  assert.equal(q0.authorityOf("B1", "+", W), "Live");
  assert.equal(q1.localStatus("B1", ALL), "Grounded");
  assert.equal(q1.localStatus("B1", W), "Open");
  assert.equal(q1.authorityOf("B1", "+", W), null);
  // The items of Σ₀ read the same on every boundary clear of B2.
  for (const item of s0.e.evaluate().universe()) {
    for (const bd of ["b", "B1", "c1", "c2"]) {
      const where = `(${bd}, ${itemKey(item)})`;
      assert.equal(q1.localStatus(bd, item), q0.localStatus(bd, item), `${where} local status`);
      for (const p of ["+", "-"] as const) {
        assert.equal(q1.authorityOf(bd, p, item), q0.authorityOf(bd, p, item), `${where} authority ${p}`);
      }
    }
  }
  // The oracle reads every slot as the kernel does, in both states.
  for (const [s, q] of [[s0, q0], [s1, q1]] as const) {
    const model = evaluatePi({ boundaries: s.b, observations: s.all, closedDomains: ["b"], queries: [ALL] });
    for (const row of model.rows) {
      const where = `(${row.boundary}, ${itemKey(row.item)})`;
      assert.equal(q.localStatus(row.boundary, row.item), row.localStatus, `${where} local status`);
      for (const p of ["+", "-"] as const) {
        assert.equal(q.authorityOf(row.boundary, p, row.item), row.authority[p], `${where} authority ${p}`);
      }
    }
  }
}

test("a query reads Σ and supplies nothing to it", test_a_query_reads_sigma_and_supplies_nothing_to_it);
test("each kind of feedback from a query is left out", test_each_kind_of_feedback_from_a_query_is_left_out);
test("queried items still read Σ", test_queried_items_still_read_sigma);
test("an ambiguous cut that would feed back needs no meet", test_an_ambiguous_cut_that_would_feed_back_needs_no_meet);
test("a stage is stratified by the items it tracks", test_a_stage_is_stratified_by_the_items_it_tracks);
test("a query that names an undeclared boundary is refused", test_a_query_that_names_an_undeclared_boundary_is_refused);
test("MT-4 (3) needs the items of the added observations in U(Σ₀, ∅)", test_mt4_selective_survival_needs_items_of_sigma);
