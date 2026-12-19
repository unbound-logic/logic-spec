import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import {
  InquiryEngine,
  type EvaluationSnapshot,
  type M1RefinementRequest,
  type M1Result,
} from "../src/engine.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { and, atom, equiv, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";

// Standing admissibility: a refinement and a later transition run in both orders, the
// meet-replacement instance, the slot report of narrowing provenance, the sort check, and σ ∖ r
// where a record's own tracking erases the refutation M2 reads.

const rel =
  (relation: string) =>
  (handle: string): Item =>
    atom(relation, [{ role: "subject", handle }]);
const W = rel("W");
const H = rel("H");
const K = rel("K");
const A = rel("A");
const Q = rel("Q");
const Marked = rel("Marked");

const outcome = (r: M1Result): string => (r.ok ? "ok" : r.violation);
const standingCodes = (s: EvaluationSnapshot): string[] =>
  s.standingObligations().map((o) => `${o.fromBoundary}→${o.toBoundary}:${o.code}`);

/**
 * S = {a, b, c}; S_sub excises a. ∀(x : S) W(x) is refuted on S by -W(a); the criterion H excises a
 * by -H(a), and +H(b) is the witness M1(iii) asks for when the handles are contingent.
 */
function swans(kind: HandleSpec["kind"] = "contingent", witness = true): { b: BoundarySystem; e: InquiryEngine } {
  const b = new BoundarySystem();
  b.defineBoundary("S", { handles: ["a", "b", "c"].map((id) => ({ id, criterion: `I(${id})`, kind })) });
  b.defineBoundary("S_sub", { parents: ["S"], handleFilter: (h) => h.id !== "a" });
  const e = new InquiryEngine(b);
  e.observeNegative("S", W("a"), "w-a");
  e.observeNegative("S", H("a"), "h-a");
  if (witness) {
    e.observePositive("S", H("b"), "h-b");
  }
  return { b, e };
}

const swanRequest: M1RefinementRequest = {
  fromBoundary: "S",
  toBoundary: "S_sub",
  originalUniversal: forall("x", "S", W("x")),
  targetRelation: "W",
  criterionItem: H("x"),
};

type Cell = {
  readonly x: string;
  readonly y: string;
  readonly xStanding: readonly string[];
  readonly yStanding: readonly string[];
  readonly xRecords: number;
  readonly yRecords: number;
};

/** Order X is the refinement r then the transition t; order Y is t then r. */
function bothOrders(
  build: () => InquiryEngine,
  r: M1RefinementRequest,
  t: (e: InquiryEngine) => void,
): Cell {
  const x = build();
  const xr = x.refineBoundary(r);
  t(x);
  const y = build();
  t(y);
  const yr = y.refineBoundary(r);
  const xs = x.evaluate();
  const ys = y.evaluate();
  return {
    x: outcome(xr),
    y: outcome(yr),
    xStanding: standingCodes(xs),
    yStanding: standingCodes(ys),
    xRecords: xs.narrowingProvenanceOf(r.toBoundary, forall("x", r.toBoundary, W("x"))).length,
    yRecords: ys.narrowingProvenanceOf(r.toBoundary, forall("x", r.toBoundary, W("x"))).length,
  };
}

/** Admitted in X with the standing obligation (r, code); refused in Y with code. */
function assertStandingObligation(cell: Cell, code: string): void {
  assert.deepEqual(cell, {
    x: "ok",
    y: code,
    xStanding: [`S→S_sub:${code}`],
    yStanding: [],
    xRecords: 1,
    yRecords: 0,
  });
}

function test_an_alias_observed_after_the_refinement_leaves_the_standing_obligation_m1_circular(): void {
  const cell = bothOrders(() => swans().e, swanRequest, (e) =>
    e.observePositive("S", implies(H("b"), W("b")), "alias"),
  );
  assertStandingObligation(cell, "M1-circular");
}
test("an alias observed after the refinement leaves the standing obligation M1-circular", test_an_alias_observed_after_the_refinement_leaves_the_standing_obligation_m1_circular);

function test_an_incompatibility_constrained_after_the_refinement_leaves_the_standing_obligation_m1_circular(): void {
  const cell = bothOrders(() => swans().e, swanRequest, (e) => {
    e.addIncompatibility("S", H("b"), flip(W("b")), "inc");
  });
  assertStandingObligation(cell, "M1-circular");
}
test("an incompatibility constrained after the refinement leaves the standing obligation M1-circular", test_an_incompatibility_constrained_after_the_refinement_leaves_the_standing_obligation_m1_circular);

function test_retracting_the_witness_of_the_criterion_leaves_the_standing_obligation_m1_unwitnessed_proxy(): void {
  const cell = bothOrders(() => swans().e, swanRequest, (e) => {
    e.retract("h-b");
  });
  assertStandingObligation(cell, "M1-unwitnessed-proxy");
}
test("retracting the witness of +δ leaves the standing obligation M1-unwitnessed-proxy", test_retracting_the_witness_of_the_criterion_leaves_the_standing_obligation_m1_unwitnessed_proxy);

function test_a_snapshot_answers_its_standing_obligations_from_its_cache(): void {
  // A snapshot computes each record's standing obligations once and answers later reads from its
  // cache: a second read returns the same obligation objects, here and in the slot report.
  const { e } = swans();
  assert.equal(e.refineBoundary(swanRequest).ok, true);
  e.retract("h-b");
  const snap = e.evaluate();
  const first = snap.standingObligations();
  const second = snap.standingObligations();
  assert.deepEqual(first.map((o) => o.code), ["M1-unwitnessed-proxy"]);
  assert.equal(second.length, first.length);
  assert.equal(second[0], first[0]);
  const slot = forall("x", "S_sub", W("x"));
  const [entry] = snap.narrowingProvenanceOf("S_sub", slot);
  assert.equal(entry!.standing[0], first[0]);
  assert.equal(snap.narrowingProvenanceOf("S_sub", slot)[0]!.standing, entry!.standing);
}
test("a snapshot answers its standing obligations from its cache, the same objects on a second read", test_a_snapshot_answers_its_standing_obligations_from_its_cache);

function test_retracting_the_exclusion_of_an_excised_handle_leaves_the_standing_obligation_m1_unbound_criterion(): void {
  const cell = bothOrders(() => swans("structural").e, swanRequest, (e) => {
    e.retract("h-a");
  });
  assertStandingObligation(cell, "M1-unbound-criterion");
}
test("retracting the exclusion of an excised handle leaves the standing obligation M1-unbound-criterion", test_retracting_the_exclusion_of_an_excised_handle_leaves_the_standing_obligation_m1_unbound_criterion);

function test_retracting_the_counterexample_leaves_the_standing_obligation_m2_not_refuted(): void {
  const cell = bothOrders(() => swans().e, swanRequest, (e) => {
    e.retract("w-a");
  });
  assertStandingObligation(cell, "M2-not-refuted");
}
test("retracting the counterexample leaves the standing obligation M2-not-refuted", test_retracting_the_counterexample_leaves_the_standing_obligation_m2_not_refuted);

test("an unrelated transition leaves a refused request refused and an admitted one admitted, with no obligation", () => {
  const unrelated = (e: InquiryEngine): void => e.observePositive("S", K("c"), "k-c");
  const circular = { ...swanRequest, criterionItem: and(H("x"), W("x")) };
  assert.deepEqual(bothOrders(() => swans().e, circular, unrelated), {
    x: "M1-circular",
    y: "M1-circular",
    xStanding: [],
    yStanding: [],
    xRecords: 0,
    yRecords: 0,
  });
  assert.deepEqual(bothOrders(() => swans().e, swanRequest, unrelated), {
    x: "ok",
    y: "ok",
    xStanding: [],
    yStanding: [],
    xRecords: 1,
    yRecords: 1,
  });
});

function test_a_request_refused_before_its_witness_is_observed_leaves_no_record_and_no_obligation(): void {
  const cell = bothOrders(() => swans("contingent", false).e, swanRequest, (e) =>
    e.observePositive("S", H("b"), "h-b"),
  );
  assert.deepEqual(cell, {
    x: "M1-unwitnessed-proxy",
    y: "ok",
    xStanding: [],
    yStanding: [],
    xRecords: 0,
    yRecords: 1,
  });
}
test("a request refused before the witness is observed leaves no record and no obligation", test_a_request_refused_before_its_witness_is_observed_leaves_no_record_and_no_obligation);

test("a handle declared on ⊤_B after a refinement of ⊤_B makes its excision a standing obligation", () => {
  const b = new BoundarySystem();
  b.defineBoundary("S", { handles: ["a", "b", "c"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })) });
  b.defineBoundary("S_sub", { parents: ["S"], handleFilter: (h) => h.id !== "a" });
  const e = new InquiryEngine(b);
  e.observeNegative(TOP_BOUNDARY, W("a"), "w-a");
  e.observeNegative(TOP_BOUNDARY, H("a"), "h-a");
  const r = { ...swanRequest, fromBoundary: TOP_BOUNDARY, originalUniversal: forall("x", TOP_BOUNDARY, W("x")) };
  assert.equal(outcome(e.refineBoundary(r)), "ok");
  assert.deepEqual(standingCodes(e.evaluate()), []);
  b.defineBoundary("N", { handles: [{ id: "n", criterion: "I(n)", kind: "structural" }] });
  const s = e.evaluate();
  assert.deepEqual(standingCodes(s), [`${TOP_BOUNDARY}→S_sub:M1-unbound-criterion`]);
  // That δ(n) is tracked as if n had been declared before the refinement is not asserted here: an
  // untracked item also reads Open, and every declared handle is mentioned (tracked-set-discriminating-test).
});

function test_two_cross_wired_refinements_keep_a_different_one_in_each_order(): void {
  const P = rel("P");
  const Pq = rel("Q");
  const R = rel("R");
  const P2 = rel("P2");
  const Q2 = rel("Q2");
  const R2 = rel("R2");
  const A2 = rel("A2");
  const Z = forall("y", "X", flip(P("y")), flip(Pq("y")));
  const Z2 = forall("y", "X", flip(P2("y")), flip(Q2("y")));
  const U1 = forall("x", "X", A("x"));
  const U2 = forall("x", "X", A2("x"));
  const build = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("X", {
      nativeRelations: ["P", "Q", "R", "A", "P2", "Q2", "R2", "A2"],
      handles: [
        { id: "b", criterion: "I(b)", kind: "structural" },
        { id: "w", criterion: "I(c)", kind: "contingent" },
        { id: "u", criterion: "I(c)", kind: "contingent" },
      ],
    });
    b.defineBoundary("X1", { parents: ["X"], handleFilter: (h) => h.id !== "w" });
    b.defineBoundary("X2", { parents: ["X"], handleFilter: (h) => h.id !== "w" });
    const e = new InquiryEngine(b);
    for (const [p, q, s] of [[P, Pq, ""], [P2, Q2, "2"]] as const) {
      e.observePositive("X", p("b"), "wp" + s);
      e.observeNegative("X", q("b"), "wq" + s);
      e.recordTheorem("X", "+", q("b"), "t" + s, [], [{ boundary: "X", polarity: "+", item: p("b") }]);
      e.observePositive("X", q("w"), "qw" + s);
      e.observePositive("X", q("u"), "qu" + s);
    }
    e.closeDomain("X");
    e.addIncompatibility("X", P("b"), A("w"), "inc");
    e.addIncompatibility("X", P2("b"), A2("w"), "inc2");
    e.observeNegative("X", R("w"), "rw");
    e.observePositive("X", R("u"), "ru");
    e.observeNegative("X", R2("w"), "rw2");
    e.observePositive("X", R2("u"), "ru2");
    return e;
  };
  const r1 = { fromBoundary: "X", toBoundary: "X1", originalUniversal: U1, targetRelation: "A", criterionItem: and(R("x"), or(Z2, R("x"))) };
  const r2 = { fromBoundary: "X", toBoundary: "X2", originalUniversal: U2, targetRelation: "A2", criterionItem: and(R2("x"), or(Z, R2("x"))) };
  const run = (first: M1RefinementRequest, second: M1RefinementRequest): string[] => {
    const e = build();
    const a = outcome(e.refineBoundary(first));
    const b = outcome(e.refineBoundary(second));
    return [a, b, ...standingCodes(e.evaluate())];
  };
  // Each order admits its first refinement and refuses the second, and neither holds an obligation:
  // the orders differ by a record that carries no obligation.
  assert.deepEqual(run(r1, r2), ["ok", "M2-not-refuted"]);
  assert.deepEqual(run(r2, r1), ["ok", "M2-not-refuted"]);
}
test("two cross-wired refinements, each order keeping a different one", test_two_cross_wired_refinements_keep_a_different_one_in_each_order);

type Sys = { readonly b: BoundarySystem; readonly e: InquiryEngine };

/**
 * Order X is the refinement r then the transition t; order Y is t then r. Each order lists the verdict
 * of each step, a transition that throws by its message, then the standing obligations.
 */
function swap(build: () => Sys, r: M1RefinementRequest, t: (s: Sys) => void): { x: string[]; y: string[] } {
  const attempt = (s: Sys): string => {
    try {
      t(s);
      return "t";
    } catch (error) {
      return `t refused: ${(error as Error).message}`;
    }
  };
  const x = build();
  const xr = outcome(x.e.refineBoundary(r));
  const xt = attempt(x);
  const y = build();
  const yt = attempt(y);
  const yr = outcome(y.e.refineBoundary(r));
  return { x: [xr, xt, ...standingCodes(x.e.evaluate())], y: [yt, yr, ...standingCodes(y.e.evaluate())] };
}

test("an Observe⁻ refuting the witness handle leaves the standing obligation M1-unwitnessed-proxy", () => {
  assert.deepEqual(
    swap(swans, swanRequest, ({ e }) => e.observeNegative("S", W("b"), "w-b")),
    { x: ["ok", "t", "S→S_sub:M1-unwitnessed-proxy"], y: ["t", "M1-unwitnessed-proxy"] },
  );
});

test("withdrawing the collapse or the incompatibility that excludes an excised handle leaves the standing obligation M1-unbound-criterion", () => {
  const Invertible = rel("Invertible");
  const Ok = rel("Ok");
  const Zero = rel("Zero");
  const ring = (setup: (e: InquiryEngine) => void) => (): Sys => {
    const b = new BoundarySystem();
    b.defineBoundary("R", {
      nativeRelations: ["Invertible", "Ok", "Zero"],
      handles: [
        { id: "0", criterion: "I_R(add_id)", kind: "structural" },
        { id: "2", criterion: "I_R(2)", kind: "structural" },
      ],
    });
    b.defineBoundary("R_star", { parents: ["R"], handleFilter: (h) => h.id !== "0" });
    const e = new InquiryEngine(b);
    e.observeNegative("R", Invertible("0"), "zero-no-inverse");
    setup(e);
    return { b, e };
  };
  const r = { fromBoundary: "R", toBoundary: "R_star", originalUniversal: forall("x", "R", Invertible("x")), targetRelation: "Invertible", criterionItem: Ok("x") };
  const expected = { x: ["ok", "t", "R→R_star:M1-unbound-criterion"], y: ["t", "M1-unbound-criterion"] };
  const collapse = ring((e) => {
    e.addStructuralCollapse("R", Ok("0"), "col");
  });
  assert.deepEqual(swap(collapse, r, ({ e }) => assert.equal(e.withdraw("col"), true)), expected);
  const incompatibility = ring((e) => {
    e.observePositive("R", Zero("0"), "z");
    e.addIncompatibility("R", Zero("0"), Ok("0"), "inc");
  });
  assert.deepEqual(swap(incompatibility, r, ({ e }) => assert.equal(e.withdraw("inc"), true)), expected);
});

test("losing the premise of a derived counterexample leaves the standing obligation M2-not-refuted", () => {
  // -W(a) is derived from +K(a) and the incompatibility of K(a) and W(a), not observed.
  const derived = (): Sys => {
    const s = swans();
    s.e.retract("w-a");
    s.e.observePositive("S", K("a"), "k-a");
    s.e.addIncompatibility("S", K("a"), W("a"), "inc");
    return s;
  };
  const expected = { x: ["ok", "t", "S→S_sub:M2-not-refuted"], y: ["t", "M2-not-refuted"] };
  assert.deepEqual(swap(derived, swanRequest, ({ e }) => assert.equal(e.retract("k-a"), true)), expected);
  assert.deepEqual(swap(derived, swanRequest, ({ e }) => assert.equal(e.withdraw("inc"), true)), expected);
});

function test_a_boundary_declared_later_that_makes_an_excised_handle_contingent_leaves_the_standing_obligation_m1_contingent_excision(): void {
  const White = rel("White");
  const birds = (): Sys => {
    const b = new BoundarySystem();
    b.defineBoundary("Birds", {
      nativeRelations: ["White"],
      handles: [
        { id: "swan_402", criterion: "I_Birds", kind: "structural" },
        { id: "swan_101", criterion: "I_Birds", kind: "structural" },
      ],
    });
    b.defineBoundary("Rest", { parents: ["Birds"], handleFilter: (h) => h.id !== "swan_402" });
    const e = new InquiryEngine(b);
    e.observeNegative(TOP_BOUNDARY, White("swan_402"), "black");
    return { b, e };
  };
  const r = {
    fromBoundary: TOP_BOUNDARY,
    toBoundary: "Rest",
    originalUniversal: forall("x", TOP_BOUNDARY, White("x")),
    targetRelation: "White",
    criterionItem: flip(equiv(TOP_BOUNDARY, "x", "swan_402")),
  };
  const declareSwans = ({ b }: Sys): void => {
    b.defineBoundary("Swans", { nativeRelations: ["White"], handles: [{ id: "swan_402", criterion: "I_Swans", kind: "contingent" }] });
  };
  assert.deepEqual(swap(birds, r, declareSwans), {
    x: ["ok", "t", `${TOP_BOUNDARY}→Rest:M1-contingent-excision`],
    y: ["t", "M1-contingent-excision"],
  });
}
test("a boundary declared later that makes an excised handle of ⊤_B contingent leaves the standing obligation M1-contingent-excision", test_a_boundary_declared_later_that_makes_an_excised_handle_contingent_leaves_the_standing_obligation_m1_contingent_excision);

test("a meet that would re-kind a default kind is refused in both orders, and the refinement stands without an obligation", () => {
  const Ok = rel("Ok");
  const handles = [
    { id: "s", criterion: "I(s)", kind: "structural" as const },
    { id: "u", criterion: "I(u)", kind: "structural" as const },
  ];
  const build = (): Sys => {
    const b = new BoundarySystem();
    b.defineBoundary("X", { nativeRelations: ["A", "Ok"], handles });
    b.defineBoundary("Y", { nativeRelations: ["A", "Ok"], handles });
    b.defineBoundary("M", { parents: ["X", "Y"], handles: [{ ...handles[0]!, kind: "contingent" }, handles[1]!] });
    b.defineBoundary("B", { parents: ["X", "Y"] });
    b.defineBoundary("B_prime", { parents: ["B"], handleFilter: (h) => h.id !== "s" });
    const e = new InquiryEngine(b);
    e.observeNegative("B", A("s"), "s-not-A");
    e.observeNegative("B", Ok("s"), "s-not-ok");
    return { b, e };
  };
  const r = { fromBoundary: "B", toBoundary: "B_prime", originalUniversal: forall("x", "B", A("x")), targetRelation: "A", criterionItem: flip(equiv("B", "x", "s")) };
  const { x, y } = swap(build, r, ({ b }) => b.defineMeet("X", "Y", "M"));
  const refused = /^t refused: Cannot register "M" as the meet of "X" and "Y"/;
  assert.equal(x.length, 2);
  assert.equal(x[0], "ok");
  assert.match(x[1] ?? "", refused);
  assert.equal(y.length, 2);
  assert.match(y[0] ?? "", refused);
  assert.equal(y[1], "ok");
});

test("an alias and a theorem that weakens it onto B leave the standing obligation M1-circular", () => {
  const alias = forall("u", "B", implies(Marked("u"), A("u")));
  const build = (): Sys => {
    const b = new BoundarySystem();
    b.defineBoundary("P", {
      nativeRelations: ["A", "Marked"],
      handles: [
        { id: "c", criterion: "I(c)", kind: "structural" },
        { id: "h", criterion: "I(h)", kind: "structural" },
      ],
    });
    b.defineBoundary("B", { parents: ["P"] });
    b.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    const e = new InquiryEngine(b);
    e.observeNegative("B", A("c"), "c-not-A");
    e.observeNegative("B", Marked("c"), "c-not-marked");
    e.observePositive("B", Marked("h"), "h-marked");
    return { b, e };
  };
  const proof: ProofNode = { kind: "weaken-boundary", toBoundary: "B", proof: { kind: "live-ground", boundary: "P", polarity: "+", item: alias } };
  // M1(i) already sees the premise on P, so the theorem adds no link of its own: the pair is the step.
  const premiseAndTheorem = ({ e }: Sys): void => {
    e.observePositive("P", alias, "alias-on-P");
    assert.equal(admitVerifiedDerivation(e, proof, "t-alias").ok, true);
  };
  const r = { fromBoundary: "B", toBoundary: "B_star", originalUniversal: forall("x", "B", A("x")), targetRelation: "A", criterionItem: Marked("x") };
  assert.deepEqual(swap(build, r, premiseAndTheorem), { x: ["ok", "t", "B→B_star:M1-circular"], y: ["t", "M1-circular"] });
});

test("a meet that puts a boundary carrying an alias above B leaves the standing obligation M1-circular", () => {
  const handles = [
    { id: "c", criterion: "I(c)", kind: "structural" as const },
    { id: "h", criterion: "I(h)", kind: "structural" as const },
  ];
  const build = (): Sys => {
    const b = new BoundarySystem();
    b.defineBoundary("X", { nativeRelations: ["A", "Marked"], handles });
    b.defineBoundary("Y", { nativeRelations: ["A", "Marked"], handles });
    b.defineBoundary("M", { parents: ["X", "Y"] });
    b.defineBoundary("B", { parents: ["X", "Y"] });
    b.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    const e = new InquiryEngine(b);
    e.observePositive("M", forall("u", "M", implies(Marked("u"), A("u"))), "alias-on-M");
    e.observeNegative("B", A("c"), "c-not-A");
    e.observeNegative("B", Marked("c"), "c-not-marked");
    e.observePositive("B", Marked("h"), "h-marked");
    return { b, e };
  };
  const r = { fromBoundary: "B", toBoundary: "B_star", originalUniversal: forall("x", "B", A("x")), targetRelation: "A", criterionItem: Marked("x") };
  assert.deepEqual(swap(build, r, ({ b }) => b.defineMeet("X", "Y", "M")), {
    x: ["ok", "t", "B→B_star:M1-circular"],
    y: ["t", "M1-circular"],
  });
});

function test_a_guard_that_throws_in_the_replay_gives_the_standing_code_evaluation_error(): void {
  const { e } = swans();
  assert.equal(outcome(e.refineBoundary(swanRequest)), "ok");
  const snapshot = e.evaluate();
  const refines = BoundarySystem.prototype.refines;
  BoundarySystem.prototype.refines = () => {
    throw new Error("refines failed");
  };
  try {
    const standing = snapshot.standingObligations();
    assert.deepEqual(standing.map((o) => [o.code, o.message]), [["evaluation-error", "refines failed"]]);
    assert.throws(() => e.refineBoundary(swanRequest), /^Error: refines failed$/);
  } finally {
    BoundarySystem.prototype.refines = refines;
  }
  assert.deepEqual(standingCodes(e.evaluate()), []);
}
test("a guard that throws in the replay gives the standing code evaluation-error, and refineBoundary rethrows it", test_a_guard_that_throws_in_the_replay_gives_the_standing_code_evaluation_error);

function test_a_replaced_meet_leaves_the_standing_obligation_of_the_sub_boundary_pre_check(): void {
  const handles = ["h1", "h2"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const }));
  const b = new BoundarySystem();
  b.defineBoundary("a", { handles });
  b.defineBoundary("b", { handles });
  b.defineBoundary("m1", { parents: ["a", "b"] });
  b.defineBoundary("m2", { parents: ["a", "b"] });
  b.defineBoundary("x", { parents: ["a", "b"], handleFilter: (h) => h.id !== "h1" });
  b.defineMeet("a", "b", "m1");
  const e = new InquiryEngine(b);
  e.observeNegative("m1", W("h1"), "w-h1");
  e.observeNegative("m1", H("h1"), "h-h1");
  const r = { fromBoundary: "m1", toBoundary: "x", originalUniversal: forall("y", "m1", W("y")), targetRelation: "W", criterionItem: H("y") };
  assert.equal(b.refines("x", "m1"), true);
  assert.equal(outcome(e.refineBoundary(r)), "ok");
  assert.deepEqual(standingCodes(e.evaluate()), []);
  b.defineMeet("a", "b", "m2");
  assert.equal(b.refines("x", "m1"), false);
  const standing = e.evaluate().standingObligations();
  assert.deepEqual(standing.map((o) => o.code), ["pre-not-sub-boundary"]);
  assert.deepEqual(standing[0]?.request, { ...r, criterionVariable: "y" });
  assert.throws(() => e.refineBoundary(r), /Invalid refinement/);
}
test("meet replacement: a refinement whose sub-boundary relation a replaced meet removes is a standing obligation of its pre-check", test_a_replaced_meet_leaves_the_standing_obligation_of_the_sub_boundary_pre_check);

/**
 * The alias case of the slot report: C = {c, h, d}; B drops d; B_star drops c. ∀(x : B) A(x) is
 * refuted on B by -A(c), and Marked excises c.
 */
function aliasCase(): { b: BoundarySystem; e: InquiryEngine } {
  const b = new BoundarySystem();
  b.defineBoundary("C", { handles: ["c", "h", "k", "d"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })) });
  b.defineBoundary("B", { parents: ["C"], handleFilter: (h) => h.id !== "d" });
  b.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
  const e = new InquiryEngine(b);
  e.observeNegative("B", A("c"), "a-c");
  e.observeNegative("B", Marked("c"), "m-c");
  e.observePositive("B", Marked("h"), "m-h");
  e.observePositive("B", Marked("k"), "m-k");
  return { b, e };
}

const aliasRequest: M1RefinementRequest = {
  fromBoundary: "B",
  toBoundary: "B_star",
  originalUniversal: forall("x", "B", A("x")),
  targetRelation: "A",
  criterionItem: Marked("x"),
};
const readerSlot = forall("x", "B_star", A("x"));

function test_the_slot_report_lists_the_alias_case_refinement_on_the_reader_slot_with_its_standing_obligation(): void {
  const { e } = aliasCase();
  assert.equal(outcome(e.refineBoundary(aliasRequest)), "ok");
  e.closeDomain("B_star");
  const before = e.evaluate([readerSlot]).narrowingProvenanceOf("B_star", readerSlot);
  assert.equal(before.length, 1);
  assert.deepEqual(before[0]?.standing, []);
  e.observePositive("B", forall("u", "B", implies(Marked("u"), A("u"))), "alias");
  const s = e.evaluate([readerSlot]);
  assert.equal(s.localStatus("B_star", readerSlot), "Grounded");
  const entries = s.narrowingProvenanceOf("B_star", readerSlot);
  assert.equal(entries.length, 1);
  assert.deepEqual(entries[0]?.request, { ...aliasRequest, criterionVariable: "x" });
  assert.deepEqual(entries[0]?.standing.map((o) => o.code), ["M1-circular"]);
  assert.deepEqual(entries[0]?.kept, []);
  // Negative cases: an instance on B_star, the universal on B, and an unknown boundary.
  assert.deepEqual(s.narrowingProvenanceOf("B_star", A("h")), []);
  assert.deepEqual(s.narrowingProvenanceOf("B", forall("x", "B", A("x"))), []);
  assert.deepEqual(s.narrowingProvenanceOf("Nowhere", readerSlot), []);
  // α: the slot is read up to the names of bound variables, and the report is on evaluateAtStage too.
  assert.deepEqual(s.narrowingProvenanceOf("B_star", forall("y", "B_star", A("y"))), entries);
  const atStage = e.evaluateAtStage(e.stage).narrowingProvenanceOf("B_star", readerSlot);
  assert.deepEqual(atStage.map((x) => x.standing.map((o) => o.code)), [["M1-circular"]]);
}
test("slot report: the alias case reports the refinement on the reader's slot, with its standing obligation", test_the_slot_report_lists_the_alias_case_refinement_on_the_reader_slot_with_its_standing_obligation);

function test_a_universal_that_is_no_forall_is_out_of_sort_where_m2_would_pass(): void {
  assert.equal(outcome(aliasCase().e.refineBoundary({ ...aliasRequest, originalUniversal: A("c") })), "M2-out-of-sort");
}
test("sort check: a universal that is no ∀ is out of sort in the alias case, where M2 would pass", test_a_universal_that_is_no_forall_is_out_of_sort_where_m2_would_pass);

function test_the_slot_report_lists_an_alpha_variant_request_at_the_same_slot(): void {
  const { e } = aliasCase();
  const variant = { ...aliasRequest, originalUniversal: forall("y", "B", A("y")), criterionItem: Marked("y") };
  assert.equal(outcome(e.refineBoundary(variant)), "ok");
  const entries = e.evaluate().narrowingProvenanceOf("B_star", readerSlot);
  assert.deepEqual(entries.map((x) => x.request.criterionVariable), ["y"]);
}
test("slot report: an α-variant request is listed at the same slot", test_the_slot_report_lists_an_alpha_variant_request_at_the_same_slot);

function test_the_slot_report_keeps_a_stronger_universal_on_its_own_slot(): void {
  const { e } = aliasCase();
  e.observePositive("B", Q("c"), "q-c");
  const universal = forall("x", "B", implies(Q("x"), A("x")));
  assert.equal(outcome(e.refineBoundary({ ...aliasRequest, originalUniversal: universal })), "ok");
  const s = e.evaluate();
  assert.equal(s.narrowingProvenanceOf("B_star", forall("x", "B_star", implies(Q("x"), A("x")))).length, 1);
  assert.deepEqual(s.narrowingProvenanceOf("B_star", readerSlot), []);
}
test("slot report: Q(x) → A(x) is reported on its own slot, not on the reader's", test_the_slot_report_keeps_a_stronger_universal_on_its_own_slot);

function test_the_slot_report_lists_duplicate_and_alpha_variant_records_once_each(): void {
  const { e } = aliasCase();
  const variant = { ...aliasRequest, originalUniversal: forall("y", "B", A("y")), criterionItem: Marked("y") };
  assert.equal(outcome(e.refineBoundary(aliasRequest)), "ok");
  assert.equal(outcome(e.refineBoundary(aliasRequest)), "ok");
  assert.equal(outcome(e.refineBoundary(variant)), "ok");
  assert.deepEqual(standingCodes(e.evaluate()), []);
  e.retract("m-k");
  e.observeNegative("B", Marked("k"), "m-k-neg");
  const s = e.evaluate();
  const entries = s.narrowingProvenanceOf("B_star", readerSlot);
  assert.equal(entries.length, 3);
  assert.deepEqual(entries.map((x) => x.kept.map((o) => o.handle)), [["k"], ["k"], ["k"]]);
  assert.equal(s.refinementObligations().length, 3);
  // The standing verdict erases every record of a request, an α-variant among them: each record
  // gets the verdict of its request, read with none of the three.
  assert.deepEqual(
    entries.map((x) => x.standing.map((o) => o.code)),
    [["M1-unbound-criterion"], ["M1-unbound-criterion"], ["M1-unbound-criterion"]],
  );
}
test("slot report: duplicate and α-variant records are listed once each, with their own kept obligations", test_the_slot_report_lists_duplicate_and_alpha_variant_records_once_each);

function test_an_alpha_variant_beside_exact_duplicates_adds_no_standing_obligation(): void {
  // σ ∖ r erases every record of r's request, an α-variant among them. Here the records track the
  // same Marked instances, so their tracking changes no verdict either way: every record's verdict
  // equals the one it gets alone. test_an_alpha_variant_record_is_erased_with_its_request_in_the_standing_verdict
  // is the case where it would.
  const variant = { ...aliasRequest, originalUniversal: forall("y", "B", A("y")), criterionItem: Marked("y") };
  const run = (requests: readonly M1RefinementRequest[]): { before: string[]; after: string[] } => {
    const { e } = aliasCase();
    for (const r of requests) {
      assert.equal(outcome(e.refineBoundary(r)), "ok");
    }
    const report = (s: EvaluationSnapshot): string[] =>
      s
        .narrowingProvenanceOf("B_star", readerSlot)
        .map((x) => `${x.request.criterionVariable}:${x.standing.map((o) => o.code).join("+")}:${x.kept.map((o) => o.handle).join("+")}`);
    const before = report(e.evaluate());
    e.retract("m-k");
    e.observeNegative("B", Marked("k"), "m-k-neg");
    return { before, after: report(e.evaluate()) };
  };
  const exact = "x:M1-unbound-criterion:k";
  const alpha = "y:M1-unbound-criterion:k";
  assert.deepEqual(run([variant, aliasRequest, aliasRequest]), { before: ["y::", "x::", "x::"], after: [alpha, exact, exact] });
  assert.deepEqual(run([aliasRequest, aliasRequest, variant]), { before: ["x::", "x::", "y::"], after: [exact, exact, alpha] });
  // Without the variant, and without the duplicates, each record gets the same verdict.
  assert.deepEqual(run([aliasRequest, aliasRequest]).after, [exact, exact]);
  assert.deepEqual(run([aliasRequest]).after, [exact]);
  assert.deepEqual(run([variant]).after, [alpha]);
}
test("slot report: an α-variant recorded before or after exact duplicates adds no standing obligation", test_an_alpha_variant_beside_exact_duplicates_adds_no_standing_obligation);

function test_a_universal_over_top_or_another_boundary_or_no_forall_is_refused_before_m2(): void {
  // M2 outside Dom(B): -A(d) refutes A only outside Dom(B).
  const outside = (): InquiryEngine => {
    const { e } = aliasCase();
    e.retract("a-c");
    e.observeNegative("C", A("d"), "a-d");
    return e;
  };
  for (const u of [forall("x", TOP_BOUNDARY, A("x")), forall("x", "C", A("x")), A("d")]) {
    assert.equal(outcome(outside().refineBoundary({ ...aliasRequest, originalUniversal: u })), "M2-out-of-sort");
  }
  assert.equal(outcome(outside().refineBoundary(aliasRequest)), "M2-not-refuted");
  // A domain constraint keeps a ∀ over B in sort.
  const constrained = forall("x", "B", A("x"), Q("x"));
  assert.notEqual(outcome(aliasCase().e.refineBoundary({ ...aliasRequest, originalUniversal: constrained })), "M2-out-of-sort");
  // M1(iii) with a universal that is no ∀: contingent handles, the survivor h refuted.
  const contingent = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("B", { handles: ["c", "h"].map((id) => ({ id, criterion: `I(${id})`, kind: "contingent" as const })) });
    b.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    const e = new InquiryEngine(b);
    e.observeNegative("B", A("c"), "a-c");
    e.observeNegative("B", A("h"), "a-h");
    e.observeNegative("B", Marked("c"), "m-c");
    e.observePositive("B", Marked("h"), "m-h");
    return e;
  };
  for (const u of [A("c"), A("h")]) {
    assert.equal(outcome(contingent().refineBoundary({ ...aliasRequest, originalUniversal: u })), "M2-out-of-sort");
  }
  assert.equal(outcome(contingent().refineBoundary(aliasRequest)), "M1-unwitnessed-proxy");
}
test("sort check: a universal over ⊤_B or another boundary, or no ∀, is refused before M2", test_a_universal_over_top_or_another_boundary_or_no_forall_is_refused_before_m2);

// Σ ∖ r where a record's own tracking erases a refutation by a derived counterexample (the Σ of
// test/mt7-non-erasure.test.ts): X admits b (structural), w and u (contingent) and is closed, with
// +P(b), -Q(b) and a theorem +Q(b) grounded on +P(b). The counterexample -A(w) is derived from +P(b)
// through P(b) ⊥_X A(w), or observed. X1 excises w by -R(w), with the witness +R(u). The criterion
// R(x) ∧ (Z ∨ R(x)) carries Z = ∀(y : X ⊓ [~Q(y)]) ~P(y), and a record that tracks its instances
// erases the derived refutation of ∀(x : X) A(x); the criterion R(x) carries nothing more.
const P = rel("P");
const R = rel("R");
const Z = forall("y", "X", flip(P("y")), flip(Q("y")));
const universalX = forall("x", "X", A("x"));

function derivedCase(counterexample: "derived" | "observed"): InquiryEngine {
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
  return e;
}

/** The request whose criterion carries Z, its variable spelled `v`. */
const erasingRequest = (v = "x"): M1RefinementRequest => ({
  fromBoundary: "X",
  toBoundary: "X1",
  originalUniversal: forall(v, "X", A(v)),
  targetRelation: "A",
  criterionItem: and(R(v), or(Z, R(v))),
  criterionVariable: v,
});
/** The request whose criterion carries nothing more. */
const plainRequest: M1RefinementRequest = { ...erasingRequest(), criterionItem: R("x") };

const standingByCriterion = (s: EvaluationSnapshot): string[] =>
  s.standingObligations().map((o) => `${itemKey(o.request.criterionItem)}:${o.code}`);

function test_the_standing_verdict_erases_the_refinements_own_record(): void {
  // σ ∖ r drops r's own record. Its tracking erases the derived refutation that M2 reads, so a
  // replay that kept it would refuse r with M2-not-refuted.
  const e = derivedCase("derived");
  assert.equal(e.evaluate([universalX]).localStatus("X", universalX), "Excluded");
  assert.equal(outcome(e.refineBoundary(erasingRequest())), "ok");
  const s = e.evaluate();
  assert.equal(s.localStatus("X", universalX), "Open");
  assert.deepEqual(standingCodes(s), []);
}
test("the standing verdict erases the refinement's own record, whose tracking erases the refutation M2 reads", test_the_standing_verdict_erases_the_refinements_own_record);

function test_the_standing_verdict_keeps_the_records_of_other_requests(): void {
  // σ ∖ r keeps the records of other requests. Admitted after the plain request, the erasing one
  // erases the refutation the plain one's M2 reads, so the plain record stands with M2-not-refuted,
  // the refusal it gets at admission in the other order; the erasing record, read without its own
  // tracking, stands with none.
  const x = derivedCase("derived");
  assert.equal(outcome(x.refineBoundary(plainRequest)), "ok");
  assert.equal(outcome(x.refineBoundary(erasingRequest())), "ok");
  assert.deepEqual(standingByCriterion(x.evaluate()), [`${itemKey(R("x"))}:M2-not-refuted`]);
  const y = derivedCase("derived");
  assert.equal(outcome(y.refineBoundary(erasingRequest())), "ok");
  assert.equal(outcome(y.refineBoundary(plainRequest)), "M2-not-refuted");
  assert.deepEqual(standingByCriterion(y.evaluate()), []);
}
test("the standing verdict keeps the records of other requests: a later record's tracking can count against an earlier one", test_the_standing_verdict_keeps_the_records_of_other_requests);

function test_an_alpha_variant_record_is_erased_with_its_request_in_the_standing_verdict(): void {
  // Records whose requests differ only in the name of the bound variable are records of one request,
  // so σ ∖ r erases them together and neither's tracking counts against the other. Both are admitted
  // on an observed counterexample, which the incompatibility derives once the observation is
  // retracted; the tracking then erases the refutation.
  const run = (variables: readonly string[]): string[] => {
    const e = derivedCase("observed");
    for (const v of variables) {
      assert.equal(outcome(e.refineBoundary(erasingRequest(v))), "ok");
    }
    e.addIncompatibility("X", P("b"), A("w"), "inc");
    assert.equal(e.retract("cw"), true);
    const s = e.evaluate();
    assert.equal(s.localStatus("X", universalX), "Open");
    return s.standingObligations().map((o) => `${o.request.criterionVariable}:${o.code}`);
  };
  assert.deepEqual(run(["x"]), []);
  assert.deepEqual(run(["x", "x"]), []);
  assert.deepEqual(run(["x", "v"]), []);
  assert.deepEqual(run(["v", "x"]), []);
  // The plain request admitted beside them is another request: their tracking counts against it.
  const e = derivedCase("observed");
  for (const r of [erasingRequest("x"), erasingRequest("v"), plainRequest]) {
    assert.equal(outcome(e.refineBoundary(r)), "ok");
  }
  e.addIncompatibility("X", P("b"), A("w"), "inc");
  assert.equal(e.retract("cw"), true);
  assert.deepEqual(standingByCriterion(e.evaluate()), [`${itemKey(R("x"))}:M2-not-refuted`]);
}
test("an α-variant record is erased with its request in the standing verdict, so the two records flag neither", test_an_alpha_variant_record_is_erased_with_its_request_in_the_standing_verdict);

function test_each_records_standing_list_names_its_own_request_as_spelled(): void {
  // Two records whose criteria differ only in the order of an atom's roles are records of one
  // request, so they get one verdict; each list still names the request its own record holds.
  const roles = (order: readonly string[]) => (h: string): Item =>
    atom("R", order.map((role) => ({ role, handle: h })));
  const forward = roles(["subject", "mark"]);
  const backward = roles(["mark", "subject"]);
  const e = derivedCase("derived");
  e.observeNegative("X", forward("w"), "r2w");
  e.observePositive("X", forward("u"), "r2u");
  for (const criterionItem of [forward("x"), backward("x")]) {
    assert.equal(outcome(e.refineBoundary({ ...plainRequest, criterionItem })), "ok");
  }
  assert.equal(outcome(e.refineBoundary(erasingRequest())), "ok");
  const standing = e.evaluate().standingObligations();
  assert.deepEqual(
    standing.map((o) => o.code),
    ["M2-not-refuted", "M2-not-refuted"],
  );
  assert.deepEqual(
    standing.map((o) => o.request.criterionItem),
    [forward("x"), backward("x")],
  );
}
test("each record's standing list names its own request as it is spelled, roles in their order", test_each_records_standing_list_names_its_own_request_as_spelled);

function test_a_refinements_tracking_keeps_the_spelling_an_item_was_first_tracked_in(): void {
  // δ(w) of a criterion written with its roles in another order is the item -R(w) already tracks,
  // so U(Σ, ∅) keeps the observation's spelling of it rather than the refinement's.
  const roles = (order: readonly string[]) => (h: string): Item =>
    atom("R", order.map((role) => ({ role, handle: h })));
  const forward = roles(["subject", "mark"]);
  const backward = roles(["mark", "subject"]);
  const e = derivedCase("derived");
  e.observeNegative("X", forward("w"), "r2w");
  e.observePositive("X", forward("u"), "r2u");
  assert.equal(outcome(e.refineBoundary({ ...plainRequest, criterionItem: backward("x") })), "ok");
  const spelled = (it: Item): string[] => (it.kind === "atom" ? it.roles.map((r) => r.role) : []);
  const universe = e.evaluate().universe();
  for (const h of ["w", "u"]) {
    const found = universe.filter((it) => itemKey(it) === itemKey(forward(h)));
    assert.deepEqual(found.map(spelled), [["subject", "mark"]]);
  }
  assert.deepEqual(universe.filter((it) => itemKey(it) === itemKey(forward("b"))).map(spelled), [["mark", "subject"]]);
}
test("a refinement's tracking keeps the spelling an item was first tracked in", test_a_refinements_tracking_keeps_the_spelling_an_item_was_first_tracked_in);
