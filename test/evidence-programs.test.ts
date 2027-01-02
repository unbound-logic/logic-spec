/**
 * CORE-23 (spec/core.md §2 item 7): the three programs that the engine reads for a request, and what is
 * settled, certain and possible over them. Each test asks `evidenceReading` for the rule instances with the
 * programs that hold them (3 for EV, Π′ and ALL, 2 for Π′ and ALL, 1 for ALL alone), or for the three sets.
 */
import assert from "node:assert/strict";
import { mock, test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine, type EvaluationSnapshot, type GradedRule, type M1RefinementRequest, type RuleName } from "../src/engine.ts";
import { CONTESTS, isEvidenceAct, programsOf as placed, reflectionValues, SETTLES, SPEAKS, type ActKind, type Judged } from "../src/gate.ts";
import { guardError } from "../src/guards.ts";
import { and, atom, bottom, equiv, exists, forall, implies, itemKey, or, refl, reflStatus, substituteHandle, type Item, type Polarity } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { play, randomLinkCase } from "./random-links.ts";

const A = atom("A");
const C = atom("C");
const P = atom("P");
const Q = atom("Q");
const R = atom("R");
const Z = atom("Z");
const of = (relation: string, handle: string): Item => atom(relation, [{ role: "arg", handle }]);
const contingent = (...ids: readonly string[]) => ids.map((id) => ({ id, criterion: "I", kind: "contingent" as const }));

/**
 * `B ⊒ B1, B2, T`, where `T` is a refinement target without the handle `u`, and the target of every
 * request, with what `more` declares before the inquiry begins.
 */
function inquiry(more: (bounds: BoundarySystem) => void = () => {}): InquiryEngine {
  const bounds = new BoundarySystem();
  bounds.defineBoundary("B", { nativeRelations: ["F", "D"], handles: contingent("u", "v") });
  bounds.defineBoundary("B1", { parents: ["B"] });
  bounds.defineBoundary("B2", { parents: ["B"] });
  bounds.defineBoundary("T", { parents: ["B"], handleFilter: ({ id }) => id !== "u", refinementTarget: true });
  more(bounds);
  return new InquiryEngine(bounds);
}

function observe(e: InquiryEngine, boundary: string, polarity: Polarity, item: Item): void {
  const id = `${polarity}${itemKey(item)} on ${boundary}`;
  if (polarity === "+") {
    e.observePositive(boundary, item, id);
  } else {
    e.observeNegative(boundary, item, id);
  }
}

/** `inquiry()` with `observed` on `B`. */
function inquiryWith(...observed: readonly Item[]): InquiryEngine {
  const e = inquiry();
  for (const item of observed) observe(e, "B", "+", item);
  return e;
}

const claim = forall("x", "B", of("F", "x"));
const request = (criterionItem: Item = of("D", "x"), originalUniversal: Item = claim, fromBoundary = "B"): M1RefinementRequest => ({
  fromBoundary,
  toBoundary: "T",
  originalUniversal,
  targetRelation: "F",
  criterionItem,
  criterionVariable: "x",
});

type Judgment = readonly [boundary: string, polarity: Polarity, item: Item];
const rulesFor = (rules: readonly GradedRule[], rule: RuleName, [boundary, polarity, item]: Judgment): readonly GradedRule[] =>
  rules.filter(
    ({ rule: name, conclusion: c }) =>
      name === rule && c.boundary === boundary && c.polarity === polarity && itemKey(c.item) === itemKey(item),
  );
/** The boundaries of the premises of an instance, those of its choices included, each once. */
const premisesOn = ({ premises, choices }: GradedRule): readonly string[] =>
  [...new Set([...premises, ...choices.flat(2)].map(({ boundary }) => boundary))].sort();
/**
 * The programs that hold the instances of `rule` with this conclusion, each once; with `from`, those of the
 * instances whose premises stand on these boundaries, `from` being sorted.
 */
const programsOf = (e: InquiryEngine, rule: RuleName, conclusion: Judgment, req = request(), from?: readonly string[]): readonly number[] => [
  ...new Set(
    rulesFor(e.evidenceReading(req).rules, rule, conclusion)
      .filter((r) => from === undefined || premisesOn(r).join() === from.join())
      .map(({ programs }) => programs),
  ),
];
const setsOf = (e: InquiryEngine, req = request()): readonly EvaluationSnapshot[] => {
  const { settled, certain, possible } = e.evidenceReading(req).sets;
  return [settled, certain, possible];
};

// ---------------------------------------------------------------- the registry without the targets left out

function test_the_registry_without_a_boundary_keeps_what_does_not_name_it(): void {
  const bounds = new BoundarySystem();
  bounds.defineBoundary("B");
  for (const id of ["B1", "B2"]) bounds.defineBoundary(id, { parents: ["B"] });
  bounds.defineBoundary("G", { parents: ["B1", "B2"] });
  bounds.defineBoundary("X", { parents: ["G"] });
  bounds.defineMeet("B1", "B2", "G");
  bounds.defineBoundary("G2", { parents: ["B"] });
  bounds.declareDisjoint("G2", "B1");
  bounds.registerCover("B", ["B1", "B2"], "kept");
  bounds.registerCover("B", ["B1", "G"], "a cell");
  bounds.registerCover("G", ["X"], "the boundary covered");
  const without = bounds.withoutBoundaries(new Set(["G", "G2"]));

  assert.deepEqual(["B1", "B2", "B"].map((b) => without.refines("X", b)), [true, true, true], "an order through it stays");
  assert.deepEqual(without.meetStatus("B1", "B2"), { kind: "overlap", meet: "X" }, "a meet that names it is gone");
  assert.deepEqual(without.registeredCovers().map(({ id }) => id), ["kept"], "a cover that names it is gone");
  // Another boundary under the same name takes over nothing.
  without.defineBoundary("G2", { parents: ["B"] });
  assert.deepEqual(without.meetStatus("G2", "B1"), { kind: "unknown" }, "a disjointness that names it is gone");
  assert.deepEqual(bounds.meetStatus("G2", "B1"), { kind: "disjoint" }, "and the registry itself is as it was");
}

/**
 * `K` is the meet of `T` and `D`, and `L` lies below `K` by its parents `over`, or by that meet alone when
 * they are `T` and `D`. `L` is the meet of `K` and `X`, and `N` that of `L` and `Y`. `M1` and `N1` lie
 * below those pairs by their parents, so below `L` and `N` by the meets alone.
 */
function meetsOnMeets(over: readonly string[], x: string): BoundarySystem {
  const bounds = new BoundarySystem();
  bounds.defineBoundary("B");
  for (const id of ["T", "D", x, "Y"]) bounds.defineBoundary(id, { parents: ["B"] });
  bounds.defineBoundary("K", { parents: ["T", "D"] });
  bounds.defineBoundary("L", { parents: [...over, x] });
  bounds.defineMeet("T", "D", "K");
  bounds.defineBoundary("M1", { parents: ["K", x] });
  bounds.defineBoundary("N", { parents: ["K", x, "Y"] });
  bounds.defineMeet("K", x, "L");
  bounds.defineBoundary("N1", { parents: ["L", "Y"] });
  bounds.defineMeet("L", "Y", "N");
  bounds.registerCover("L", ["N"], "on the second meet");
  return bounds;
}

function test_a_cover_goes_with_the_order_of_a_cell(): void {
  const covers = (parents: readonly string[], gone: readonly string[]): readonly string[] => {
    const bounds = new BoundarySystem();
    bounds.defineBoundary("B");
    for (const id of ["T", "D"]) bounds.defineBoundary(id, { parents: ["B"] });
    for (const id of ["K", "L"]) bounds.defineBoundary(id, { parents: id === "K" ? ["T", "D"] : parents });
    bounds.defineBoundary("K1", { parents: ["K"] });
    bounds.defineMeet("T", "D", "K");
    bounds.registerCover("K", ["L"], "one cell");
    bounds.registerCover("K", ["K1", "L"], "the second of two");
    bounds.registerCover("K", ["K1"], "another cell");
    bounds.registerCover("B", ["K", "L"], "another boundary");
    const without = bounds.withoutBoundaries(new Set(gone));
    assert.equal(without.refines("L", "K"), without.registeredCovers().length === 4);
    assert.equal(bounds.registeredCovers().length, 4, "the registry itself is as it was");
    return without.registeredCovers().map(({ id }) => id);
  };
  const all = ["one cell", "the second of two", "another cell", "another boundary"];
  assert.deepEqual(covers(["T", "D"], ["T"]), ["another cell", "another boundary"]);
  assert.deepEqual(covers(["K"], ["T"]), all, "L was declared below K");
  assert.deepEqual(covers(["T", "D"], []), all, "the meet of T and D is there");
}

function test_a_meet_goes_with_the_order_to_either_boundary_of_its_pair(): void {
  // A pair is kept in the order of its names: the boundary that the meet no longer refines is the second one, or the first.
  for (const x of ["A", "X"]) {
    const orders = (over: readonly string[], gone: string): readonly boolean[] => {
      const without = meetsOnMeets(over, x).withoutBoundaries(new Set([gone]));
      return [without.refines("L", "K"), without.refines("L", x), without.refines("M1", "L")];
    };
    assert.deepEqual(orders(["T", "D"], "T"), [false, true, false], x);
    assert.deepEqual(orders(["K"], "T"), [true, true, true], `${x}: L was declared below K`);
    assert.deepEqual(orders(["T", "D"], "Y"), [true, true, true], `${x}: the meet of T and D is there`);
  }
}

function test_a_meet_that_goes_takes_what_needs_its_orders(): void {
  for (const x of ["A", "X"]) {
    const answers = (over: readonly string[]): readonly unknown[] => {
      const without = meetsOnMeets(over, x).withoutBoundaries(new Set(["T"]));
      return [without.refines("N", "L"), without.refines("N1", "N"), without.meetStatus("L", "Y"), without.registeredCovers().map(({ id }) => id)];
    };
    // N lies below L by the meet of K and X alone, so its own meet goes in the second place, and the cover with it.
    assert.deepEqual(answers(["T", "D"]), [false, false, { kind: "overlap", meet: "N1" }, []], x);
    assert.deepEqual(answers(["K"]), [true, true, { kind: "overlap", meet: "N" }, ["on the second meet"]], `${x}: L was declared below K`);
  }
}

// ---------------------------------------------------------------- the table

const same = (handle: string): Item => equiv("B", handle, handle);
/** The grounds of each instance of a theorem of `item` on `B`, with the programs that hold it. */
const groundsOf = (e: InquiryEngine, item: Item): readonly (readonly [number, readonly string[]])[] =>
  rulesFor(e.evidenceReading(request()).rules, "theorem", ["B", "+", item]).map((r) => [r.programs, r.premises.map((p) => itemKey(p.item))] as const);

function test_a_recorded_theorem_contests_and_supports_and_settles_nothing(): void {
  const programs = (more: (bounds: BoundarySystem) => void, covers: readonly string[][]): readonly number[] => {
    const e = inquiry(more);
    observe(e, "B", "+", P);
    e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "B", polarity: "+", item: P }], covers.map((cells) => ({ boundary: "B", cells })));
    return programsOf(e, "theorem", ["B", "+", Q]);
  };
  const cover = (bounds: BoundarySystem): void => void bounds.registerCover("B", ["B1", "B2"]);
  const cells = ["B1", "B2"];
  assert.deepEqual(programs(() => {}, []), [2], "it needs no cover");
  assert.deepEqual(programs((b) => (cover(b), b.defineBoundary("M", { parents: ["B1", "T"] })), [cells]), [2], "witnessed");
  assert.deepEqual(programs(cover, [cells]), [1], "it stands, and a target leaves it open");
  assert.deepEqual(programs(cover, [["B"], cells]), [1], "each cover counts");
  assert.deepEqual(programs((b) => (cover(b), b.declareDisjoint("T", "B1"), b.declareDisjoint("T", "B2")), [cells]), [1], "it stands, and a target refutes it");
  assert.deepEqual(programs(() => {}, [cells]), [], "nobody has registered it");
}

function test_the_reflections_a_proof_introduces_are_grounds_of_its_theorem(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, 1);
  e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "B", polarity: "+", item: P }], [], [{ boundary: "B", polarity: "+", item: seen }]);
  assert.deepEqual(groundsOf(e, Q), [[1, [itemKey(P)]], [2, [itemKey(P), itemKey(seen)]]]);
}

function test_the_identities_a_proof_introduces_are_grounds_of_its_theorem(): void {
  const e = inquiry();
  const law = implies(same("v"), Q);
  observe(e, "B", "+", law);
  const conditional: ProofNode = { kind: "live-ground", boundary: "B", polarity: "+", item: law };
  const identity: ProofNode = { kind: "equiv-refl", boundary: "B", term: "v" };
  assert.ok(admitVerifiedDerivation(e, { kind: "implies-elim", conditional, premise: identity }, "t").ok);
  assert.deepEqual(groundsOf(e, Q), [[1, [itemKey(law)]], [2, [itemKey(law), itemKey(same("v"))]]]);
  const live = (): readonly boolean[] => {
    const [, certain, possible] = setsOf(e);
    return [certain!.isLive("B", "+", Q), possible!.isLive("B", "+", Q), e.evaluate().isLive("B", "+", Q)];
  };
  assert.deepEqual(live(), [true, true, true]);
  observe(e, "B", "-", same("v"));
  assert.deepEqual(live(), [false, true, true], "it contests still, and no status reads the identity");

  // One over a variable counts as a ground for each handle in the domain of the variable; it gives no link.
  const all = (domain: string): Item => forall("x", domain, equiv("B", "x", "x"));
  const over = (domain: string): ProofNode => ({
    kind: "forall-intro",
    boundary: "B",
    variable: "x",
    domain,
    eigenvar: "y",
    templateBody: equiv("B", "x", "x"),
    body: { kind: "equiv-refl", boundary: "B", term: "y" },
  });
  const general = inquiry();
  // Both proofs name their variable `y`; it stands for `v` in the first, for `u` and `v` in the second.
  assert.ok(admitVerifiedDerivation(general, over("T"), "t").ok);
  assert.ok(admitVerifiedDerivation(general, over("B"), "b").ok);
  assert.deepEqual(groundsOf(general, all("T")), [[1, []], [2, [itemKey(same("v"))]]]);
  assert.deepEqual(groundsOf(general, all("B")), [[1, []], [2, [itemKey(same("u")), itemKey(same("v"))]]]);
  observe(general, "B", "-", same("u"));
  const [, certain] = setsOf(general);
  assert.deepEqual([all("T"), all("B")].map((item) => certain!.isLive("B", "+", item)), [true, false], "a theorem supports only while each of those grounds holds");
}

function test_an_evaluation_reads_a_theorem_by_the_grounds_it_requires(): void {
  const e = inquiry();
  observe(e, "B", "+", implies(same("v"), P));
  e.recordTheorem("B", "+", Q, "t", [], [], [], [{ boundary: "B", polarity: "+", item: same("v") }]);
  assert.ok(e.evaluate().isLive("B", "+", same("v")), "the identity is there to be read");
  assert.equal(e.evaluate().allGrounds("B", "+", Q).length, 1);
}

function test_only_the_reading_for_a_request_tracks_what_a_proof_introduces(): void {
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t", [], [], [], [{ boundary: "B", polarity: "+", item: same("v") }]);
  const holds = (snap: EvaluationSnapshot): readonly boolean[] => [
    snap.universe().some((item) => itemKey(item) === itemKey(same("v"))),
    snap.isLive("B", "+", same("v")),
  ];
  assert.deepEqual(setsOf(e).map(holds), [[true, false], [true, true], [true, true]], "nothing of a theorem settles");
  assert.deepEqual(holds(e.evaluate()), [false, false]);
  assert.equal(e.evaluate().localStatus("B", same("v")), "Open");
}

function test_an_introduced_ground_names_only_declared_boundaries(): void {
  const record = (over: { variable: string; domain: string }) => (): void =>
    inquiry().recordTheorem("B", "+", Q, "t", [], [], [], [{ boundary: "B", polarity: "+", item: equiv("B", "y", "y"), over }]);
  assert.doesNotThrow(record({ variable: "y", domain: "T" }));
  assert.throws(record({ variable: "y", domain: "Nowhere" }), /Theorem "t" names the boundary "Nowhere"/);
}

function test_a_theorem_with_a_ground_off_the_declared_boundaries_has_no_instance(): void {
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "Nowhere", polarity: "+", item: P }]);
  assert.deepEqual(programsOf(e, "theorem", ["B", "+", Q]), []);
}

function test_what_stands_on_a_boundary_left_out_settles_nothing(): void {
  const e = inquiry((b) => b.defineBoundary("Y", { parents: ["T"] }));
  for (const b of ["B", "T"]) observe(e, b, "+", P);
  observe(e, "B", "+", implies(P, Q));
  assert.deepEqual(programsOf(e, "base", ["B", "+", P]), [3]);
  assert.deepEqual(programsOf(e, "base", ["T", "+", P]), [2], "its own record");
  assert.deepEqual(programsOf(e, "down", ["T", "+", P]), [2], "a conclusion on it");
  assert.deepEqual(programsOf(e, "down", ["Y", "+", P], request(), ["B"]), [3]);
  assert.deepEqual(programsOf(e, "down", ["Y", "+", P], request(), ["T"]), [2], "a premise on it");
  assert.deepEqual(programsOf(e, "mp", ["Y", "+", Q], request(), ["B", "Y"]), [3]);
  assert.deepEqual(programsOf(e, "mp", ["Y", "+", Q], request(), ["T", "Y"]), [2], "one premise of two on it");

  const conflict = inquiry();
  observe(conflict, "B", "+", P);
  for (const p of ["+", "-"] as const) observe(conflict, "T", p, P);
  assert.deepEqual(setsOf(conflict).map((s) => s.isObstructed("B", P)), [false, true, true], "a conflict that comes from it");
  assert.deepEqual(setsOf(conflict).map((s) => s.isLive("B", "+", P)), [false, false, true], "it holds the record open, and settles nothing against it");
}

function test_a_rule_over_an_item_that_is_not_the_evidences_settles_nothing(): void {
  const named = exists("z", "T", of("D", "z"));
  const e = inquiry();
  observe(e, "B", "+", and(P, A));
  observe(e, "B", "+", named);
  for (const b of ["B", "T"]) observe(e, b, "+", C);
  observe(e, "T", "+", R);
  const id = "for a time";
  e.observePositive("B", Z, id);
  assert.ok(e.retract(id));
  e.recordTheorem("B", "+", Q, "t");
  e.addIncompatibility("B1", atom("I1"), atom("I2"));
  e.addIncompatibility("T", atom("J1"), atom("J2"));
  const down = (item: Item, req = request()): readonly number[] => programsOf(e, "down", ["B1", "+", item], req, ["B"]);
  assert.deepEqual(down(and(P, A)), [3], "observed on a boundary not left out");
  assert.deepEqual(down(P), [3], "a part of it");
  assert.deepEqual(programsOf(e, "bottom-excl", ["B", "-", bottom()]), [3], "⊥");
  assert.deepEqual(down(C), [3], "observed on such a boundary and on another");
  assert.deepEqual(down(Z), [3], "observed at some time");
  assert.deepEqual(down(atom("I2")), [3], "an incompatibility on such a boundary");
  assert.deepEqual(down(R), [2], "observed on a boundary left out alone");
  assert.deepEqual(down(atom("J2")), [2], "an incompatibility there");
  assert.deepEqual(down(Q), [2], "of a theorem");
  assert.deepEqual(programsOf(e, "base", ["B", "+", named]), [2], "it names a boundary left out");

  // An item that the query brings, and nothing or only a theorem tracks, may settle.
  assert.deepEqual(down(of("F", "v")), [3], "a part of the claim");
  assert.deepEqual(down(Q, request(Q)), [3], "a theorem's, once it is asked");
  assert.deepEqual(down(R, request(R)), [2], "but none that an act on a boundary left out has tracked");
  const asked = exists("z", "T", of("A", "z"));
  assert.deepEqual(down(asked, request(asked)), [2], "and none that names one");
}

function test_an_item_of_another_kind_settles_nothing_about_the_evidences(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const [stated, asked] = [and(P, R), and(P, Z)];
  e.recordTheorem("B", "+", stated, "t");
  const toP = (criterion?: Item): readonly number[] => programsOf(e, "and-elim-l", ["B", "+", P], request(criterion));
  assert.deepEqual(toP(), [2], "from a theorem's item");
  assert.deepEqual(toP(stated), [2], "which the query holds as well");
  assert.deepEqual(programsOf(inquiryWith(P), "and-elim-l", ["B", "+", P], request(asked)), [], "from an item of the query");
  assert.deepEqual(programsOf(inquiryWith(asked), "and-elim-l", ["B", "+", P], request(asked)), [3], "from the evidence's own");
}

function test_an_item_of_the_query_may_only_contest_other_tracked_items(): void {
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t");
  observe(e, "T", "+", R);
  const from = (item: Item): readonly number[] => programsOf(e, "and-elim-l", ["B", "+", item], request(and(item, Z)));
  assert.deepEqual(from(Q), [1], "to a theorem's item");
  assert.deepEqual(from(R), [1], "to the item of a boundary left out");
  assert.deepEqual(from(A), [3], "to another of the query");
}

function test_a_cover_counts_for_what_may_contest_until_it_is_refuted(): void {
  const either = or(P, R);
  /** The programs of the gluing and of the disjunction over `cells`, a cover of `B`, among others that `more` declares. */
  const over = (cells: readonly string[], more: (bounds: BoundarySystem) => void): readonly (readonly number[])[] => {
    const e = inquiry((b) => {
      more(b);
      b.registerCover("B", cells.includes("C1") ? ["B1", "B2"] : cells);
    });
    observe(e, "B1", "+", either);
    observe(e, "B2", "+", P);
    return [programsOf(e, "cover-glue", ["B", "+", P], request(), cells), programsOf(e, "or-cover", ["B", "+", either], request(), cells)];
  };
  const pair = ["B1", "B2"];
  const overlap = (b: BoundarySystem): void => b.defineBoundary("M", { parents: ["B1", "T"] });
  const parts = (b: BoundarySystem): void => {
    for (const id of ["C1", "C2"]) b.defineBoundary(id, { parents: ["B1"] });
    b.registerCover("B1", ["C1", "C2"]);
  };
  const ordinary = (b: BoundarySystem): void => b.defineBoundary("N", { parents: ["B"] });
  const refute = (id: string) => (b: BoundarySystem): void => pair.forEach((cell) => b.declareDisjoint(id, cell));
  const both = (...programs: readonly number[]) => [programs, programs];

  assert.deepEqual(over(pair, overlap), both(3), "witnessed, also without the target");
  assert.deepEqual(over([...pair, "T"], () => {}), both(2), "witnessed, and it names the target");
  assert.deepEqual(over(pair, () => {}), both(1), "the target leaves it open");
  assert.deepEqual(over(pair, refute("T")), both(1), "the target refutes it");
  assert.deepEqual(over(pair, (b) => (overlap(b), ordinary(b))), both(1), "another boundary leaves it open");
  assert.deepEqual(over(pair, (b) => (overlap(b), ordinary(b), refute("N")(b))), both(), "another boundary refutes it");
  // A derived cover counts like the registered one it comes from.
  const derived = ["B2", "C1", "C2"];
  assert.deepEqual(over(derived, (b) => (overlap(b), parts(b), b.defineBoundary("M2", { parents: ["C1", "M"] }))), both(3));
  assert.deepEqual(over(derived, parts), both(1));
  assert.deepEqual(over(derived, (b) => (parts(b), ordinary(b), refute("N")(b))), both());
  // One that is derived only through a cover of the target names no target, and still settles nothing.
  const through = inquiry((b) => {
    b.defineBoundary("T1", { parents: ["T"] });
    b.defineBoundary("M", { parents: pair });
    b.registerCover("B", ["B1", "T"]);
    b.registerCover("T", ["T1"]);
  });
  for (const b of ["B1", "T1"]) observe(through, b, "+", P);
  assert.deepEqual(programsOf(through, "cover-glue", ["B", "+", P], request(), ["B1", "T1"]), [2]);

  const e = inquiry((b) => b.registerCover("B", pair));
  for (const b of pair) observe(e, b, "+", P);
  assert.deepEqual(setsOf(e).map((s) => s.isLive("B", "+", P)), [false, false, true]);
}

function test_a_cover_of_a_target_counts_when_it_comes_from_one_that_stands(): void {
  /** `T` is covered by `D1` and `D2`, its meets with the cells of a cover of `B`, which `more` may refute. */
  const over = (more: (bounds: BoundarySystem) => void = () => {}): InquiryEngine => {
    const e = inquiry((b) => {
      b.defineBoundary("D1", { parents: ["B1", "T"] });
      b.defineBoundary("D2", { parents: ["B2", "T"] });
      b.registerCover("B", ["B1", "B2"]);
      more(b);
    });
    for (const b of ["D1", "D2"]) observe(e, b, "+", P);
    return e;
  };
  const refutedBy = (refinementTarget: boolean) => (b: BoundarySystem): void => {
    b.defineBoundary("N", { parents: ["B"], refinementTarget });
    for (const cell of ["B1", "B2"]) b.declareDisjoint("N", cell);
  };
  const glued = (e: InquiryEngine): readonly number[] => programsOf(e, "cover-glue", ["T", "+", P], request(), ["D1", "D2"]);
  assert.deepEqual(glued(over()), [2], "witnessed, on a boundary left out");
  assert.deepEqual(glued(over(refutedBy(true))), [1], "another target refutes the cover it comes from");
  assert.deepEqual(glued(over(refutedBy(false))), [], "another boundary refutes it");
  assert.deepEqual(setsOf(over(refutedBy(true))).map((s) => s.isLive("T", "+", P)), [false, false, true]);
}

function test_a_derived_cover_settles_in_whatever_order_its_cells_come(): void {
  const bounds = new BoundarySystem();
  bounds.defineBoundary("B");
  bounds.defineBoundary("E", { parents: ["B"] });
  for (const id of ["D1", "D2"]) bounds.defineBoundary(id, { parents: ["E"] });
  bounds.defineBoundary("T", { parents: ["B"], refinementTarget: true });
  bounds.declareDisjoint("T", "E");
  // The target refutes the second cover, so E takes its cells from the first; without the target only the second is left.
  bounds.registerCover("B", ["D1", "D2", "T"], "the first");
  bounds.registerCover("B", ["D2", "D1"], "the second");
  assert.deepEqual(bounds.witnessedCoversOf("E"), [["E"], ["D1", "D2"]]);
  assert.deepEqual(bounds.withoutBoundaries(new Set(["T"])).witnessedCoversOf("E"), [["E"], ["D2", "D1"]]);
  const e = new InquiryEngine(bounds);
  for (const b of ["D1", "D2"]) observe(e, b, "+", P);
  assert.deepEqual(programsOf(e, "cover-glue", ["E", "+", P], request(), ["D1", "D2"]), [3]);
  assert.deepEqual(setsOf(e).map((s) => s.isLive("E", "+", P)), [true, true, true]);
}

function test_only_a_refusal_leaves_the_evidence_the_identity_covers(): void {
  const { withoutBoundaries } = BoundarySystem.prototype;
  /** The programs of the gluing over a cover, when the closure of the covers without the targets throws `error`. */
  const reading = (error?: Error): readonly number[] => {
    const e = inquiry((b) => {
      b.defineBoundary("M", { parents: ["B1", "T"] });
      b.registerCover("B", ["B1", "B2"]);
    });
    for (const b of ["B1", "B2"]) observe(e, b, "+", P);
    const left = mock.method(BoundarySystem.prototype, "withoutBoundaries", function (this: BoundarySystem, gone: ReadonlySet<string>) {
      const made = withoutBoundaries.call(this, gone);
      if (error !== undefined) {
        made.witnessedCoversOf = () => {
          throw error;
        };
      }
      return made;
    });
    try {
      return programsOf(e, "cover-glue", ["B", "+", P], request(), ["B1", "B2"]);
    } finally {
      left.mock.restore();
    }
  };
  assert.deepEqual(reading(), [3]);
  assert.deepEqual(reading(guardError("G43", "a meet that is ambiguous there")), [2]);
  // An error of no guard is a fault, and no answer is read from it.
  const fault = new Error("a fault");
  assert.throws(() => reading(fault), (error) => error === fault);
}

/**
 * `M` and `X` lie below `B1`, `B2` and the target `S`. The registered meet of `B1` and `S` is `M`, so `X ⊑ M`
 * holds by that meet alone. `Y` lies below `B` through `S`, the only one of them with the relation `G`.
 */
const throughATarget = (b: BoundarySystem): void => {
  b.defineBoundary("S", { parents: ["B"], nativeRelations: ["G"], refinementTarget: true });
  b.defineBoundary("M", { parents: ["B1", "B2", "S"] });
  b.defineBoundary("X", { parents: ["B1", "B2", "S"] });
  b.defineMeet("B1", "S", "M");
  b.defineBoundary("Y", { parents: ["S"] });
};

function test_an_order_or_a_meet_through_a_boundary_left_out_settles_nothing(): void {
  const e = inquiry(throughATarget);
  observe(e, "B", "+", A);
  observe(e, "B", "+", implies(A, C));
  observe(e, "B", "+", implies(equiv("M", "u", "v"), of("F", "u")));
  e.addIncompatibility("M", P, Q);
  const from = (rule: RuleName, conclusion: Judgment, ...boundaries: readonly string[]) => programsOf(e, rule, conclusion, request(), boundaries);
  assert.deepEqual(from("down", ["X", "+", A], "B1"), [3]);
  assert.deepEqual(from("down", ["X", "+", A], "M"), [2], "an order by a meet with a target");
  assert.deepEqual(from("down", ["Y", "+", A], "B"), [3], "an order that runs through a target stays");
  assert.deepEqual(from("mp", ["M", "+", C], "B1", "M"), [3]);
  assert.deepEqual(from("mp", ["M", "+", C], "B1", "B2"), [2], "a meet that is ambiguous without the target");
  assert.deepEqual(from("mp", ["X", "+", C], "M", "X"), [2], "a meet that is unknown without it");
  assert.deepEqual(from("incompat", ["M", "-", Q], "M"), [3]);
  assert.deepEqual(from("incompat", ["X", "-", Q], "X"), [2], "the reach of an incompatibility");
  assert.deepEqual(from("congruence", ["M", "+", of("F", "v")], "M"), [3]);
  assert.deepEqual(from("congruence", ["X", "+", of("F", "v")], "X"), [2], "the reach of a congruence");

  // A conflict on `X` reaches `M` by the same order.
  for (const p of ["+", "-"] as const) observe(e, "X", p, R);
  const obstructed = (b: string) => setsOf(e).map((s) => s.isObstructed(b, R));
  assert.deepEqual(obstructed("B1"), [true, true, true]);
  assert.deepEqual(obstructed("M"), [false, true, true]);
}

function test_a_meet_that_is_another_boundary_without_the_target_settles_nothing(): void {
  // M lies below Y1 by the registered meet K of T and Y alone, and M1 lies below both by its parents.
  const e = inquiry((b) => {
    for (const id of ["Y", "Y1", "N"]) b.defineBoundary(id, { parents: ["B"] });
    b.defineBoundary("K", { parents: ["T", "Y", "Y1"] });
    b.defineMeet("T", "Y", "K");
    b.defineBoundary("M", { parents: ["T", "Y", "N"] });
    b.defineBoundary("M1", { parents: ["M", "Y1"] });
  });
  assert.deepEqual(e.boundaries.meetStatus("Y1", "N"), { kind: "overlap", meet: "M" });
  assert.deepEqual(e.boundaries.withoutBoundaries(new Set(["T"])).meetStatus("Y1", "N"), { kind: "overlap", meet: "M1" });
  observe(e, "Y1", "+", A);
  observe(e, "N", "+", implies(A, C));
  assert.deepEqual(programsOf(e, "mp", ["M", "+", C], request(), ["N", "Y1"]), [2]);
  assert.deepEqual(programsOf(e, "mp", ["M1", "+", C], request(), ["M1", "N"]), [3], "a meet that is the same without it");
  assert.deepEqual(setsOf(e).map((s) => s.isLive("M", "+", C)), [false, true, true]);
}

function test_a_licence_that_only_a_boundary_left_out_gives_settles_nothing(): void {
  const all = forall("x", TOP_BOUNDARY, of("F", "x"));
  const some = exists("x", TOP_BOUNDARY, of("F", "x"));
  // Dom(⊤) holds `w` only through the target `W`.
  const e = inquiry((b) => {
    throughATarget(b);
    b.defineBoundary("W", { handles: contingent("w"), refinementTarget: true });
  });
  for (const item of [all, some]) observe(e, "B", "+", item);
  for (const h of ["v", "w"]) observe(e, TOP_BOUNDARY, "+", implies(equiv(TOP_BOUNDARY, h, h), P));
  observe(e, "B", "+", implies(equiv("Y", "u", "v"), and(of("F", "u"), of("G", "u"))));
  e.closeDomain(TOP_BOUNDARY);
  assert.deepEqual(programsOf(e, "forall-elim", ["B", "+", of("F", "v")], request(), ["B"]), [3]);
  assert.deepEqual(programsOf(e, "forall-elim", ["B", "+", of("F", "w")]), [2], "the handle of a domain");
  assert.deepEqual(programsOf(e, "forall-counter", ["B", "-", all]).toSorted(), [2, 3], "each instance by its handle");
  assert.deepEqual(programsOf(e, "exists-intro", ["B", "+", some]).toSorted(), [2, 3]);
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", all]), [2], "a whole domain");
  assert.deepEqual(programsOf(e, "exists-excl", ["B", "-", some]), [2]);
  assert.deepEqual(programsOf(e, "equiv-refl", [TOP_BOUNDARY, "+", equiv(TOP_BOUNDARY, "v", "v")]), [3]);
  assert.deepEqual(programsOf(e, "equiv-refl", [TOP_BOUNDARY, "+", equiv(TOP_BOUNDARY, "w", "w")]), [2], "the handle of an identity");
  assert.deepEqual(programsOf(e, "congruence", ["Y", "+", of("F", "v")]), [3]);
  assert.deepEqual(programsOf(e, "congruence", ["Y", "+", of("G", "v")]), [2], "a native relation");
}

function test_only_a_closed_domain_that_is_no_target_settles_by_enumeration(): void {
  const e = inquiry();
  const some = exists("x", "B", of("F", "x"));
  const inTarget = forall("x", "T", of("F", "x"));
  observe(e, "B", "+", some);
  observe(e, "B", "+", claim);
  e.closeDomain("T");
  e.closeSlot("B", claim);
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [2], "a slot closure");
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", inTarget], request(of("D", "x"), inTarget)), [2], "a target's domain");
  e.closeDomain("B");
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [3]);
  assert.deepEqual(programsOf(e, "exists-excl", ["B", "-", some]), [3]);

  // A request from a boundary that was itself declared as a target: it is not left out, and it is a target.
  const nested = inquiry((b) => b.defineBoundary("T2", { parents: ["T"], refinementTarget: true }));
  observe(nested, "T", "+", inTarget);
  nested.closeDomain("T");
  const from = { ...request(of("D", "x"), inTarget, "T"), toBoundary: "T2" };
  assert.deepEqual(programsOf(nested, "base", ["T", "+", inTarget], from), [3]);
  assert.deepEqual(programsOf(nested, "forall-generic", ["T", "+", inTarget], from), [2]);
}

function test_a_choice_of_premises_settles_only_when_every_alternative_does(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "+", A);
  observe(e, "T", "+", R);
  const choice = (item: Item): readonly number[] => programsOf(e, "or-cover", ["B", "+", item], request(item), ["B"]);
  assert.deepEqual(choice(or(P, A)), [3]);
  assert.deepEqual(choice(or(P, R)), [2], "one alternative is no evidence");
  // An enumeration has one choice for each handle.
  observe(e, "B", "+", of("F", "v"));
  e.closeDomain("B");
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [3]);
  observe(e, "T", "+", of("F", "v"));
  assert.deepEqual(programsOf(e, "forall-generic", ["B", "+", claim]), [3]);
  const other = inquiry();
  observe(other, "T", "+", of("F", "v"));
  other.closeDomain("B");
  assert.deepEqual(programsOf(other, "forall-generic", ["B", "+", claim]), [2]);
}

// ---------------------------------------------------------------- the values of a reflection

/** The programs of the values `+` and `-` of `seen` on `B`. */
const valuesOf = (e: InquiryEngine, seen: Item): readonly (readonly number[])[] =>
  (["+", "-"] as const).map((p) => programsOf(e, "refl-eval", ["B", p, seen], request(seen)));

function test_a_judgment_not_settled_at_its_stage_gives_no_settled_value(): void {
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t");
  const seen = refl(0, "B", "+", Q, e.stage);
  observe(e, "B", "+", P);
  assert.deepEqual(valuesOf(e, seen), [[2], [1]], "certain at its stage by a theorem alone");
  const now = refl(0, "B", "+", P, e.stage);
  observe(e, "B", "+", R);
  assert.deepEqual(valuesOf(e, now), [[3], []], "settled at its stage");
}

function test_a_reflection_is_false_for_certain_only_when_its_judgment_was_not_possible(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  e.recordTheorem("B", "-", P, "t");
  const at = e.stage;
  observe(e, "B", "+", R);
  assert.deepEqual(valuesOf(e, refl(0, "B", "+", Q, at)), [[], [3]], "never possible");
  assert.deepEqual(valuesOf(e, refl(0, "B", "+", P, at)), [[1], [1]], "possible, and not certain");
}

function test_a_reflection_supports_nothing_until_the_evidence_closes_its_stage(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, e.stage);
  assert.deepEqual(valuesOf(e, seen), [[], []], "the present stage gives no value");
  e.recordTheorem("B", "+", Q, "t");
  assert.deepEqual(valuesOf(e, seen), [[1], []]);
  assert.deepEqual(valuesOf(e, refl(0, "B", "-", P, 1)), [[], [1]]);
  observe(e, "B", "+", R);
  assert.deepEqual(valuesOf(e, seen), [[3], []]);
  assert.deepEqual(valuesOf(e, refl(0, "B", "-", P, 1)), [[], [3]]);
}

function test_a_cover_is_withdrawn_by_the_evidence_when_it_names_no_target(): void {
  /** The values of a reflection once `withdraw` has taken back the cover `id`, one of two. */
  const after = (id: string, withdraw: (e: InquiryEngine, id: string) => boolean): readonly (readonly number[])[] => {
    const e = inquiry((b) => b.defineBoundary("T1", { parents: ["T"] }));
    e.witnessCover("B", ["B1", "B2"], "of B");
    e.witnessCover("T", ["T1"], "of T");
    observe(e, "B", "+", P);
    const seen = refl(0, "B", "+", P, e.stage);
    assert.ok(withdraw(e, id));
    return valuesOf(e, seen);
  };
  for (const withdraw of [(e: InquiryEngine, id: string) => e.withdraw(id), (e: InquiryEngine, id: string) => e.boundaries.withdrawCover(id)]) {
    assert.deepEqual(after("of B", withdraw), [[3], []]);
    assert.deepEqual(after("of T", withdraw), [[1], []]);
  }
}

function test_an_act_of_the_evidence_closes_no_stage_for_an_earlier_state(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, e.stage);
  e.recordTheorem("B", "+", Q, "t");
  const seenThen = refl(1, "B", "+", seen, e.stage);
  observe(e, "B", "+", R);
  assert.deepEqual(valuesOf(e, seen), [[3], []]);
  assert.deepEqual(valuesOf(e, seenThen), [[1], [1]], "at its stage only a theorem had followed");
}

function test_a_closed_stage_is_read_with_the_item_of_the_judgment(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "+", R);
  const seen = refl(0, "B", "+", and(P, R), e.stage);
  observe(e, "B", "+", A);
  assert.deepEqual(valuesOf(e, seen), [[3], []], "no act has tracked the conjunction");
}

function test_a_closed_stage_is_read_with_the_same_boundaries_left_out(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  for (const p of ["+", "-"] as const) observe(e, "T", p, P);
  const at = e.stage;
  observe(e, "B", "+", R);
  assert.deepEqual(valuesOf(e, refl(0, "B", "+", P, at)), [[1], [1]], "the conflict on the target was not settled there");
}

function test_a_judgment_on_a_status_is_read_from_every_choice_of_records(): void {
  type Status = NonNullable<Parameters<typeof reflectionValues>[0]>;
  const statusOf = (plus: boolean, minus: boolean): Status => (plus ? (minus ? "Collision" : "Grounded") : minus ? "Excluded" : "Open");
  const bits = [false, true];
  const sets: Judged[] = bits.flatMap((plus) => bits.map((minus) => ({ plus, minus, live: false })));
  const within = (low: Judged, high: Judged): boolean => (!low.plus || high.plus) && (!low.minus || high.minus);
  /** The statuses that a choice of records between `low` and `high` can give. */
  const statuses = (low: Judged, high: Judged): readonly Status[] =>
    sets.filter((s) => within(low, s) && within(s, high)).map(({ plus, minus }) => statusOf(plus, minus));
  let read = 0;
  for (const settled of sets) {
    for (const certain of sets.filter((s) => within(settled, s))) {
      for (const possible of sets.filter((s) => within(certain, s))) {
        for (const status of ["Open", "Grounded", "Excluded", "Collision"] as const) {
          const sure = (low: Judged): boolean => statuses(low, possible).every((s) => s === status);
          const may = statuses(settled, possible).includes(status);
          const expected = [sure(settled) ? 3 : sure(certain) ? 2 : may ? 1 : 0, !may ? 3 : sure(settled) ? 0 : 1];
          for (const closed of bits) {
            const values = reflectionValues(status, { settled, certain, possible }, closed);
            assert.deepEqual(values.map(({ polarity }) => polarity), ["+", "-"]);
            assert.deepEqual(values.map(({ programs }) => programs), closed ? expected : expected.map((n) => Math.min(n, 1)), JSON.stringify({ status, settled, certain, possible, closed }));
            read++;
          }
        }
      }
    }
  }
  assert.equal(read, 16 * 4 * 2);

  // On the engine: a theorem alone gives the record, so the slot may be open and is grounded for certain.
  const e = inquiry();
  e.recordTheorem("B", "+", Q, "t");
  const at = e.stage;
  observe(e, "B", "+", P);
  const status = (s: Status): readonly (readonly number[])[] => valuesOf(e, reflStatus(0, at, "B", Q, s));
  assert.deepEqual(status("Grounded"), [[2], [1]]);
  assert.deepEqual(status("Open"), [[1], [1]]);
  assert.deepEqual(status("Excluded"), [[], [3]]);
}

// ---------------------------------------------------------------- settled, certain and possible

const reads = (snap: EvaluationSnapshot, item: Item): readonly boolean[] => [
  snap.isLive("B", "+", item),
  snap.isLive("B", "-", item),
  snap.isCollided("B", item),
];

function test_a_conflict_is_settled_by_the_evidence_and_only_possible_by_a_theorem(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "-", P);
  observe(e, "B", "-", Q);
  e.recordTheorem("B", "+", Q, "t");
  const { settled, certain, possible } = e.evidenceReading(request()).sets;
  for (const set of [settled, certain, possible]) {
    assert.deepEqual(reads(set, P), [false, false, true]);
  }
  assert.deepEqual(reads(possible, Q), [true, true, true]);
  assert.deepEqual(reads(certain, Q), [false, false, true], "what a possible conflict touches is not certain");
  assert.equal(settled.isCollided("B", Q), false);
  assert.equal(settled.hasRecord("B", "-", Q), true);
}

function test_a_conflict_that_starts_from_a_theorem_never_settles_itself(): void {
  // Each of two observations excludes the other. Were the theorem to take P, Q would hold P's conflict up.
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "+", Q);
  e.addIncompatibility("B", P, Q);
  e.recordTheorem("B", "-", P, "t");
  assert.deepEqual(setsOf(e).map((s) => [P, Q].map((item) => s.isCollided("B", item))), [[false, false], [true, false], [true, true]]);
}

function test_a_settled_conflict_can_let_another_one_settle(): void {
  // P is in conflict by two observations. It alone spoke against Q, and Q speaks for `Q ∨ R`, which is observed false.
  const e = inquiry();
  observe(e, "B", "+", P);
  observe(e, "B", "-", P);
  observe(e, "B", "+", Q);
  e.addIncompatibility("B", P, Q);
  observe(e, "B", "-", or(Q, R));
  const [settled, certain, possible] = setsOf(e);
  assert.deepEqual([P, Q, or(Q, R)].map((item) => settled!.isCollided("B", item)), [true, false, true]);
  assert.equal(possible!.isLive("B", "-", or(Q, R)), false, "what is possible is read against every settled conflict");
  assert.equal(certain!.isLive("B", "+", Q), true);
}

function test_a_reading_without_the_rules_of_the_claim(): void {
  const e = inquiry();
  observe(e, "B", "+", claim);
  observe(e, "B", "-", of("F", "u"));
  const { sets, unclaimed } = e.evidenceReading(request());
  assert.deepEqual(reads(sets.possible, claim), [false, false, true]);
  assert.deepEqual(reads(unclaimed.certain, claim), [false, true, false]);
}

function test_a_reading_without_the_claim_adds_nothing_where_no_rule_has_a_premise(): void {
  const e = new InquiryEngine(new BoundarySystem());
  const everywhere = forall("x", TOP_BOUNDARY, of("F", "x"));
  const asked = { ...request(of("D", "x"), everywhere, TOP_BOUNDARY), toBoundary: TOP_BOUNDARY };
  const { rules, sets, unclaimed } = e.evidenceReading(asked);
  assert.deepEqual(rules.map(({ rule, premises, choices }) => [rule, premises.length + choices.length]), [["bottom-excl", 0]]);
  for (const { settled, certain, possible } of [sets, unclaimed]) {
    for (const snap of [settled, certain, possible]) {
      const records = ([item, polarity]: readonly [Item, Polarity]): boolean => snap.hasRecord(TOP_BOUNDARY, polarity, item);
      assert.deepEqual(([[bottom(), "+"], [bottom(), "-"], [everywhere, "+"], [everywhere, "-"]] as const).map(records), [false, true, false, false]);
    }
  }
}

function test_the_meets_that_all_needs_are_asked(): void {
  const e = inquiry();
  e.boundaries.defineBoundary("N1", { parents: ["B1", "B2"] });
  e.boundaries.defineBoundary("N2", { parents: ["B1", "B2"] });
  observe(e, "B1", "+", P);
  assert.doesNotThrow(() => e.evidenceReading(request()));
  observe(e, "B2", "-", P);
  assert.throws(() => e.evidenceReading(request()), /Ambiguous meet for "B1" and "B2"/);
  const cut = inquiry();
  cut.boundaries.defineBoundary("N1", { parents: ["B1", "B2"] });
  cut.boundaries.defineBoundary("N2", { parents: ["B1", "B2"] });
  observe(cut, "B1", "+", A);
  observe(cut, "B2", "+", implies(A, C));
  assert.throws(() => cut.evidenceReading(request()), /Scoped Cut needs the meet of "B1" and "B2"/);
}

/** On random states with theorems, targets and reflections, set by set. */
function test_the_programs_lie_in_each_other_on_random_states(): void {
  /** The records, the authorities and the conflicts that hold in `snap`, over the items of `items`. */
  const facts = (e: InquiryEngine, snap: EvaluationSnapshot, items: readonly Item[]): ReadonlySet<string> => {
    const found = new Set<string>();
    for (const b of e.boundaries.nonEmptyBoundaries()) {
      for (const it of items) {
        const at = `${b} ${itemKey(it)}`;
        for (const p of ["+", "-"] as const) {
          if (snap.hasRecord(b, p, it)) found.add(`record ${p} ${at}`);
          if (snap.isLive(b, p, it)) found.add(`live ${p} ${at}`);
        }
        if (snap.conflictOf(b, it) === "settled") found.add(`conflict ${at}`);
      }
    }
    return found;
  };
  const outside = (less: ReadonlySet<string>, more: ReadonlySet<string>): readonly string[] => [...less].filter((f) => !more.has(f));
  const strict = { settled: 0, certain: 0, state: 0 };
  const { seeds, replay } = suiteSeeds(58, 60);
  for (const seed of seeds) {
    const label = `evidence seed=${seed}; replay with UL_FUZZ_SEED=${seed}`;
    const rng = new Rng(seed);
    const c = randomLinkCase(rng, label);
    const { engine } = play(c, { boundary: rng.pick(["W", "B", "C", "M", "T"]), handle: "h1" }, [...c.base, ...c.links]);
    const { sets, unclaimed } = engine.evidenceReading(c.request);
    for (const { settled, certain, possible } of [sets, unclaimed]) {
      const [less, more, most] = [settled, certain, possible].map((snap) => facts(engine, snap, snap.universe()));
      assert.deepEqual(outside(less!, more!), [], label);
      assert.deepEqual(outside(more!, most!), [], label);
      strict.settled += less!.size < more!.size ? 1 : 0;
    }
    // Π(Σ, Q) with the query that the request asks.
    const { criterionItem, criterionVariable = "x", originalUniversal, fromBoundary } = c.request;
    const state = engine.evaluate([
      originalUniversal,
      ...engine.boundaries.handlesOf(fromBoundary).map((h) => substituteHandle(criterionItem, criterionVariable, h.id)),
    ]);
    const items = state.universe();
    const [certain, derived, possible] = [sets.certain, state, sets.possible].map((snap) => facts(engine, snap, items));
    assert.deepEqual(outside(certain!, derived!), [], label);
    assert.deepEqual(outside(derived!, possible!), [], label);
    strict.certain += certain!.size < derived!.size ? 1 : 0;
    strict.state += derived!.size < possible!.size ? 1 : 0;
  }
  assert.ok(replay || Object.values(strict).every((n) => n > 0), `each inclusion is strict on some state: ${JSON.stringify(strict)}`);
}

function test_a_kind_of_rule_without_a_row_may_only_contest(): void {
  const rows = { leftOut: [false], evidence: [true], readable: [true], tracked: [true] };
  assert.equal(placed(rows, "down", SETTLES, 0, [0], []), 3);
  assert.equal(placed(rows, "a kind nobody placed" as RuleName, SETTLES, 0, [0], []), 1);
}

function test_each_kind_of_rule_is_in_the_programs_of_its_row(): void {
  const rows = { leftOut: [false], evidence: [true], readable: [true], tracked: [true] };
  /** The kinds that a row of the table names, and the most programs for each; no row names the calculus's own. */
  const named: Partial<Record<RuleName, 2 | 3>> = {
    theorem: 2,
    "or-cover": 3, "cover-glue": 3,
    down: 3, mp: 3, "forall-elim": 3, "forall-counter": 3, "exists-intro": 3, incompat: 3, "equiv-refl": 3, congruence: 3,
    "forall-generic": 3, "exists-excl": 3,
    "refl-eval": 3,
  };
  const own: readonly RuleName[] = [
    "base", "bottom-excl", "struct-imposs", "flip", "flip-elim", "and-intro", "and-elim-l", "and-elim-r", "and-excl-l", "and-excl-r",
    "or-excl", "or-elim", "counter-implies", "imposs-excl", "equiv-sym", "equiv-trans",
  ];
  const held = (rule: RuleName): readonly number[] =>
    ([undefined, CONTESTS, SPEAKS, SETTLES] as const).map((basis) => placed(rows, rule, basis, 0, [0], []));
  for (const rule of own) assert.deepEqual(held(rule), [3, 3, 3, 3], rule);
  for (const [rule, most] of Object.entries(named)) assert.deepEqual(held(rule as RuleName), [1, 1, 2, most], rule);
}

function test_each_kind_of_act_is_the_evidences_or_not(): void {
  const acts: Readonly<Record<ActKind, "always" | "untargeted" | "never">> = {
    "observe-positive": "always", "observe-negative": "always", retract: "always",
    "constrain-incompatibility": "always", "withdraw-incompatibility": "always",
    "constrain-collapse": "always", "withdraw-collapse": "always",
    "witness-cover": "untargeted", "withdraw-cover": "untargeted", "declare-cover": "untargeted",
    "close-domain": "untargeted", "withdraw-closure": "untargeted",
    "declare-boundary": "untargeted", "declare-disjointness": "untargeted", "declare-meet": "untargeted",
    "close-slot": "never", "withdraw-slot-closure": "never", "record-theorem": "never", "refine-boundary": "never",
  };
  for (const [kind, when] of Object.entries(acts)) {
    const answers = [["B"], ["B", "T"]].map((names) => isEvidenceAct({ kind: kind as ActKind, names }, new Set(["T"])));
    assert.deepEqual(answers, when === "always" ? [true, true] : when === "untargeted" ? [true, false] : [false, false], kind);
  }
}

function test_a_claim_in_collision_is_not_said_to_be_refuted_by_the_rest_alone(): void {
  const e = inquiry();
  for (const [polarity, item] of [["-", of("D", "u")], ["+", of("D", "v")], ["-", of("F", "u")], ["+", claim]] as const) observe(e, "B", polarity, item);
  assert.equal(e.evaluate().localStatus("B", claim), "Collision");
  const answer = e.refineBoundary(request());
  assert.deepEqual(answer, { ok: true, fromBoundary: "B", toBoundary: "T", originalStatusBefore: "Collision" });
  const [entry] = e.evaluate().narrowingProvenanceOf("T", forall("x", "T", of("F", "x")));
  assert.deepEqual([entry!.standing, "refutedWithoutItsOwnWord" in entry!], [[], false]);
}

function test_the_sets_of_a_closed_stage_are_computed_once_for_one_request(): void {
  const e = inquiry();
  observe(e, "B", "+", P);
  const seen = refl(0, "B", "+", P, e.stage);
  observe(e, "B", "+", R);
  // [n: P] and its status at stage n, and [m: [n: P]], whose stage m reads stage n again.
  const asked = and(and(seen, reflStatus(0, 1, "B", P, "Grounded")), refl(1, "B", "+", seen, e.stage));
  observe(e, "B", "+", A);
  const covers = mock.method(BoundarySystem.prototype, "witnessedCoversOf");
  try {
    assert.deepEqual(valuesOf(e, seen), [[3], []]);
    covers.mock.resetCalls();
    e.evidenceReading(request(asked));
    // To place the rules of a stage, its registry is asked once for the covers of B, and so is each copy of it.
    const calls = new Map<unknown, number>();
    for (const { arguments: [target], this: registry } of covers.mock.calls) {
      if (target === "B") calls.set(registry, (calls.get(registry) ?? 0) + 1);
    }
    assert.ok(calls.size >= 3, "the present state and the two stages");
    assert.deepEqual([...new Set(calls.values())], [1], "none of them is asked again");
  } finally {
    covers.mock.restore();
  }
}

/** The boundary, the polarity and the item of a judgment as one text. */
const judged = ({ boundary, polarity, item }: GradedRule["conclusion"]): string => `${boundary} ${polarity} ${itemKey(item)}`;

function test_no_instance_draws_a_judgment_from_itself(): void {
  const e = inquiry((b) => void b.registerCover("B", ["B1", "B2"]));
  observe(e, "B", "+", P);
  observe(e, "B", "+", equiv("B", "u", "v"));
  observe(e, "B", "+", same("v"));
  const { rules } = e.evidenceReading(request());
  const from = (rule: RuleName, conclusion: Judgment): readonly (readonly string[])[] =>
    rulesFor(rules, rule, conclusion).map(({ premises }) => premises.map(judged)).sort();
  const p = itemKey(P);
  // Each of the three rules has instances here, over an order, over a cover and over an identity.
  assert.deepEqual(from("down", ["B1", "+", P]), [[`B + ${p}`], [`${TOP_BOUNDARY} + ${p}`]]);
  assert.deepEqual(from("cover-glue", ["B", "+", P]), [[`B1 + ${p}`, `B2 + ${p}`]]);
  assert.deepEqual(from("equiv-sym", ["B", "+", equiv("B", "v", "u")]), [[`B + ${itemKey(equiv("B", "u", "v"))}`]]);
  // A boundary refines itself, covers itself and v ≈ v is its own mirror image, and none of it is an instance.
  const own = rules.filter(({ conclusion, premises }) => premises.some((premise) => judged(premise) === judged(conclusion)));
  for (const rule of ["down", "cover-glue", "equiv-sym"] as const) {
    assert.deepEqual(own.filter((r) => r.rule === rule).map((r) => judged(r.conclusion)), [], rule);
  }
}

function test_a_disjunction_of_an_item_with_itself_leaves_no_choice(): void {
  const e = inquiryWith(or(A, A), or(P, A));
  const { rules } = e.evidenceReading(request());
  const parts = (item: Item): readonly unknown[] =>
    rulesFor(rules, "or-cover", ["B", "+", item]).map(({ premises, choices }) => [
      premises.map(judged),
      choices.map((alternatives) => alternatives.map((alternative) => alternative.map(judged))),
    ]);
  const [a, p] = [`B + ${itemKey(A)}`, `B + ${itemKey(P)}`];
  // B is its own only cover, so each disjunction has one instance on B.
  assert.deepEqual(parts(or(A, A)), [[[a], []]]);
  assert.deepEqual(parts(or(P, A)), [[[], [[[p], [a]]]]]);
}

test("CORE-23: the registry without a boundary keeps the orders through it and nothing that names it", test_the_registry_without_a_boundary_keeps_what_does_not_name_it);
test("CORE-23: without a refinement target a cover goes when one of its cells no longer refines what it covers", test_a_cover_goes_with_the_order_of_a_cell);
test("CORE-23: without a refinement target a registered meet goes when it no longer refines both boundaries of its pair", test_a_meet_goes_with_the_order_to_either_boundary_of_its_pair);
test("CORE-23: a meet that goes takes with it the meets and the covers that need an order it gave", test_a_meet_that_goes_takes_what_needs_its_orders);
test("CORE-23: the instance of a recorded theorem may contest while its covers stand, supports while they are witnessed, and settles nothing", test_a_recorded_theorem_contests_and_supports_and_settles_nothing);
test("CORE-23: the reflections that a proof introduces are grounds of its theorem where it supports, and not where it contests", test_the_reflections_a_proof_introduces_are_grounds_of_its_theorem);
test("CORE-23: the identities that a proof introduces are grounds of its theorem where it supports, and not where it contests", test_the_identities_a_proof_introduces_are_grounds_of_its_theorem);
test("CORE-23: an evaluation of the state reads a theorem by the grounds it requires", test_an_evaluation_reads_a_theorem_by_the_grounds_it_requires);
test("CORE-23: only the reading for a request tracks what a proof introduces", test_only_the_reading_for_a_request_tracks_what_a_proof_introduces);
test("CORE-23: what a derivation introduced names only declared boundaries", test_an_introduced_ground_names_only_declared_boundaries);
test("CORE-23: a theorem with a ground on no declared boundary has no instance", test_a_theorem_with_a_ground_off_the_declared_boundaries_has_no_instance);
test("CORE-23: what stands on a boundary left out may contest and support, and settles nothing", test_what_stands_on_a_boundary_left_out_settles_nothing);
test("CORE-23: a rule over an item that is not the evidence's settles nothing, except over an item of the query", test_a_rule_over_an_item_that_is_not_the_evidences_settles_nothing);
test("CORE-23: an item that is not the evidence's settles nothing about one that is, and an item of the query does not contest it either", test_an_item_of_another_kind_settles_nothing_about_the_evidences);
test("CORE-23: an item of the query may only contest a tracked item that is not the evidence's", test_an_item_of_the_query_may_only_contest_other_tracked_items);
test("CORE-23: a cover counts for what may contest until a boundary that is no refinement target refutes it", test_a_cover_counts_for_what_may_contest_until_it_is_refuted);
test("CORE-23: a derived cover of a refinement target counts like the cover it comes from, also when only another target refutes that one", test_a_cover_of_a_target_counts_when_it_comes_from_one_that_stands);
test("CORE-23: a derived cover settles in whatever order its cells come without a refinement target", test_a_derived_cover_settles_in_whatever_order_its_cells_come);
test("CORE-23: only a refusal in the closure of the covers without the targets leaves the evidence the identity covers, and any other error comes out", test_only_a_refusal_leaves_the_evidence_the_identity_covers);
test("CORE-23: an order or a meet that only a boundary left out gives licenses nothing that settles", test_an_order_or_a_meet_through_a_boundary_left_out_settles_nothing);
test("CORE-23: a pair whose meet is another boundary without the target gives nothing that settles", test_a_meet_that_is_another_boundary_without_the_target_settles_nothing);
test("CORE-23: a handle or a native relation that only a boundary left out gives licenses nothing that settles", test_a_licence_that_only_a_boundary_left_out_gives_settles_nothing);
test("CORE-23: only the closure of a whole domain that is no refinement target lets an enumeration settle", test_only_a_closed_domain_that_is_no_target_settles_by_enumeration);
test("CORE-23: a rule with a choice of premises settles only when every alternative does", test_a_choice_of_premises_settles_only_when_every_alternative_does);
test("CORE-23: a judgment that is certain at its stage and not settled there gives its reflection no settled value", test_a_judgment_not_settled_at_its_stage_gives_no_settled_value);
test("CORE-23: a reflection is false for certain only when its judgment was not possible at its stage", test_a_reflection_is_false_for_certain_only_when_its_judgment_was_not_possible);
test("CORE-23: a reflection supports and settles nothing until an act of the evidence has closed its stage", test_a_reflection_supports_nothing_until_the_evidence_closes_its_stage);
test("CORE-23: the withdrawal of a cover is an act of the evidence when that cover names no refinement target", test_a_cover_is_withdrawn_by_the_evidence_when_it_names_no_target);
test("CORE-23: an act of the evidence closes no stage for a state that lies before the act", test_an_act_of_the_evidence_closes_no_stage_for_an_earlier_state);
test("CORE-23: a closed stage is read with the item of the judgment as its query", test_a_closed_stage_is_read_with_the_item_of_the_judgment);
test("CORE-23: a closed stage is read with the same boundaries left out", test_a_closed_stage_is_read_with_the_same_boundaries_left_out);
test("CORE-23: a judgment on a status is read from every choice of records between what is settled and what is possible", test_a_judgment_on_a_status_is_read_from_every_choice_of_records);
test("CORE-23: a conflict in the evidence is settled, one with a theorem is possible", test_a_conflict_is_settled_by_the_evidence_and_only_possible_by_a_theorem);
test("CORE-23: a conflict that starts from a theorem never settles itself", test_a_conflict_that_starts_from_a_theorem_never_settles_itself);
test("CORE-23: a settled conflict can let another one settle", test_a_settled_conflict_can_let_another_one_settle);
test("CORE-23: the reading without the rules of the claim", test_a_reading_without_the_rules_of_the_claim);
test("CORE-23: where no rule has a premise, the reading without the rules of the claim records nothing more", test_a_reading_without_the_claim_adds_nothing_where_no_rule_has_a_premise);
test("CORE-23: an ambiguous meet that the reading needs is asked for", test_the_meets_that_all_needs_are_asked);
test("CORE-23: on random states what EV derives Π′ derives, what Π′ derives over the items of Π(Σ, Q) that program derives, and what Π(Σ, Q) derives ALL derives", test_the_programs_lie_in_each_other_on_random_states);
test("CORE-23: a kind of rule that has no row may only contest", test_a_kind_of_rule_without_a_row_may_only_contest);
test("CORE-23: each kind of rule is in the programs that its row of the table gives", test_each_kind_of_rule_is_in_the_programs_of_its_row);
test("CORE-23: each kind of act is the evidence's always, when it names no refinement target, or never", test_each_kind_of_act_is_the_evidences_or_not);
test("CORE-23: a claim whose status is a collision is not said to be refuted only without its own word", test_a_claim_in_collision_is_not_said_to_be_refuted_by_the_rest_alone);
test("the three sets of a closed stage are computed once for one request", test_the_sets_of_a_closed_stage_are_computed_once_for_one_request);
test("no instance of an order, a cover or an identity draws a judgment from itself", test_no_instance_draws_a_judgment_from_itself);
test("a disjunction of an item with itself has its premise and leaves no choice", test_a_disjunction_of_an_item_with_itself_leaves_no_choice);
