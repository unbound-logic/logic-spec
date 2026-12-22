/**
 * The clauses of CORE-10, CORE-11, CORE-12 and CORE-14 (spec/core.md) that summarize item 14, on the
 * kernel: named states that refute the readings each clause excludes, and random states of
 * test/differential-states.ts on which what it says holds at every slot. Each random check counts the
 * slots that meet its premise and fails when there is none, so no check passes on an empty premise.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine, type EvaluationSnapshot, type GroundEntry } from "../src/engine.ts";
import { alphaKey, and, atom, exists, flip, forall, implies, itemKey, or, substituteHandle, type Item, type Polarity } from "../src/syntax.ts";
import { ALPHA_SUITE, randomState, Rng, SUITES, suiteSeeds, UNDETERMINED_SUITE, type RandomState } from "./differential-states.ts";

const [A, C, E, Y] = [atom("A"), atom("C"), atom("E"), atom("Y")];
const unary = (relation: string) => (handle: string): Item => atom(relation, [{ role: "arg", handle }]);
const [D, P, R] = [unary("D"), unary("P"), unary("R")];
const h = (id: string): HandleSpec => ({ id, criterion: `I(${id})`, kind: "structural" });

/** One boundary "B" with two handles, k and m, and no closure. */
function single(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P"], handles: [h("k"), h("m")] });
  return new InquiryEngine(b);
}

/** The slots of `s` in Collision, settled or possible. */
function collisions(s: EvaluationSnapshot, boundaries: readonly string[]): string[] {
  return s.universe().flatMap((i) => boundaries.filter((b) => s.localStatus(b, i) === "Collision").map((b) => `${b}:${itemKey(i)}`));
}

// CORE-10: what counts for `Live` is the state after the collision, not the nodes of a DAG before it.

function test_a_dag_live_before_a_collision_need_not_keep_its_ground_live(): void {
  // +P on Mid, passed down to B1. B2 is disjoint from B1, and -P there obstructs the node on Mid.
  const mid = new BoundarySystem();
  mid.defineBoundary("Mid");
  mid.defineBoundary("B1", { parents: ["Mid"] });
  mid.defineBoundary("B2", { parents: ["Mid"] });
  mid.declareDisjoint("B1", "B2");
  const e = new InquiryEngine(mid);
  e.observePositive("Mid", A, "p");
  const before = e.evaluate();
  assert.deepEqual(collisions(before, ["Mid", "B1", "B2"]), []);
  assert.ok(before.isLive("Mid", "+", A) && before.isLive("B1", "+", A), "every node of the DAG is Live before");
  e.observeNegative("B2", A, "n");
  const after = e.evaluate();
  assert.deepEqual(collisions(after, ["Mid", "B1", "B2"]), [`B2:${itemKey(A)}`]);
  // Neither slot is in Collision, yet neither is Live: "uncollided" is not enough for a node.
  assert.equal(after.localStatus("Mid", A), "Grounded");
  assert.equal(after.localStatus("B1", A), "Grounded");
  assert.equal(after.authorityOf("Mid", "+", A), "Quarantined");
  assert.equal(after.authorityOf("B1", "+", A), "Quarantined");

  // A DAG of one Base node on B1, Live before; a counterexample on the disjoint B2 puts that very slot in Collision.
  const top = new BoundarySystem();
  top.defineBoundary("Top1", { nativeRelations: ["R"], handles: [h("k")] });
  top.defineBoundary("B1", { parents: ["Top1"], handleFilter: () => false });
  top.defineBoundary("B2", { parents: ["Top1"], handleFilter: () => false });
  top.declareDisjoint("B1", "B2");
  const all = forall("x", "Top1", R("x"), E);
  const f = new InquiryEngine(top);
  f.observePositive("Top1", or(A, C), "ac");
  f.observePositive("Top1", implies(A, E), "ae");
  f.observePositive("Top1", implies(C, E), "ce");
  f.observeNegative("Top1", E, "ne");
  f.observeNegative("B1", all, "nall");
  f.closeDomain("Top1");
  const base = f.evaluate();
  assert.ok(base.isLive("B1", "-", all));
  assert.ok(base.liveGrounds("B1", "-", all).some((g) => g.provenance.kind === "base"), "its DAG is a Base node");
  f.observeNegative("B2", or(A, C), "nac");
  assert.equal(f.evaluate().localStatus("B1", all), "Collision");
}

function test_a_second_dag_keeps_a_ground_live_while_its_nodes_stay_live(): void {
  const e = single();
  e.observePositive("B", A, "a");
  e.observePositive("B", implies(A, Y), "ay");
  e.observePositive("B", C, "c");
  e.observePositive("B", implies(C, Y), "cy");
  assert.ok(e.evaluate().isLive("B", "+", Y));
  e.observeNegative("B", A, "na");
  const one = e.evaluate();
  assert.equal(one.localStatus("B", A), "Collision");
  assert.ok(one.isLive("B", "+", Y), "the DAG through C is Live in the state after the collision");
  e.observeNegative("B", C, "nc");
  assert.equal(e.evaluate().isLive("B", "+", Y), false, "no DAG is");
}

// CORE-11: which transitions take Live authority away.

type Loss = { readonly before: EvaluationSnapshot; readonly after: EvaluationSnapshot };

/** The Live records of `before` that `after` no longer holds as Live, over the items of both states. */
function lost({ before, after }: Loss, boundaries: readonly string[]): string[] {
  const items = new Map([...before.universe(), ...after.universe()].map((i) => [alphaKey(i), i]));
  const live = (s: EvaluationSnapshot): string[] =>
    [...items.values()].flatMap((i) => boundaries.flatMap((b) => (["+", "-"] as const).filter((p) => s.isLive(b, p, i)).map((p) => `${b}:${p}:${itemKey(i)}`)));
  const kept = new Set(live(after));
  return live(before).filter((x) => !kept.has(x));
}

function test_no_single_kind_of_transition_marks_a_loss_of_live_authority(): void {
  const step = (e: InquiryEngine, queries: readonly Item[], move: () => void): Loss => {
    const before = e.evaluate(queries);
    move();
    return { before, after: e.evaluate(queries) };
  };

  // Information is added, and a Live record and the record derived from it are gone.
  const added = single();
  added.observePositive("B", A, "a");
  added.observePositive("B", implies(A, C), "ac");
  const s1 = step(added, [], () => added.observeNegative("B", A, "na"));
  assert.ok(s1.before.isLive("B", "+", A) && s1.before.isLive("B", "+", C));
  assert.equal(s1.after.localStatus("B", A), "Collision");
  assert.equal(s1.after.isLive("B", "+", A) || s1.after.isLive("B", "-", A), false);
  assert.equal(s1.after.localStatus("B", C), "Open");

  // A new Collision, and nothing is lost: its slot had no Live record.
  const sub = new BoundarySystem();
  sub.defineBoundary("B");
  sub.defineBoundary("Sub", { parents: ["B"] });
  const quiet = new InquiryEngine(sub);
  quiet.observePositive("B", A, "p");
  quiet.observeNegative("Sub", A, "n");
  const s2 = step(quiet, [], () => quiet.observeNegative("B", A, "n2"));
  assert.deepEqual([s2.before.localStatus("B", A), s2.after.localStatus("B", A)], ["Grounded", "Collision"]);
  assert.deepEqual(lost(s2, ["B", "Sub"]), []);

  // A Retract, and nothing is lost: another observation gives the same ground.
  const twice = single();
  twice.observePositive("B", A, "a1");
  twice.observePositive("B", A, "a2");
  const s3 = step(twice, [], () => assert.equal(twice.retract("a1"), true));
  assert.ok(s3.after.isLive("B", "+", A));
  assert.deepEqual(lost(s3, ["B"]), []);
  // A Retract of the last observation of the ground takes its Live authority away.
  const s3b = step(twice, [], () => assert.equal(twice.retract("a2"), true));
  assert.ok(s3b.before.isLive("B", "+", A));
  assert.equal(s3b.after.localStatus("B", A), "Open");

  // A loss with neither: a Withdraw ends the closure a universal rests on.
  const all = forall("x", "B", P("x"));
  const closed = single();
  closed.observePositive("B", P("k"), "pk");
  closed.observePositive("B", P("m"), "pm");
  closed.closeDomain("B", "cl");
  const s4 = step(closed, [all], () => assert.equal(closed.withdraw("cl"), true));
  assert.ok(s4.before.isLive("B", "+", all));
  assert.equal(s4.after.localStatus("B", all), "Open");
  assert.deepEqual(collisions(s4.after, ["B"]), []);

  // A Withdraw, and nothing is lost: another closure of the same domain stands.
  closed.closeDomain("B", "c1");
  closed.closeDomain("B", "c2");
  const s4b = step(closed, [all], () => assert.equal(closed.withdraw("c1"), true));
  assert.ok(s4b.before.isLive("B", "+", all) && s4b.after.isLive("B", "+", all));
  assert.deepEqual(lost(s4b, ["B"]), []);

  // A loss with neither: an observation on a disjoint boundary brings P(h) ∨ R(h) into U(Σ, ∅), whose record on B1
  // rested on a universal that is only queried (formal/ULFormal/Pi/ExamplesMT4Q.lean, queriedAll_refutes).
  const { e, all: queried } = onlyQueried(or(P("x"), R("x")));
  e.observePositive("c1", P("h"), "w0");
  const w = or(P("h"), R("h"));
  const s5 = step(e, [queried], () => e.observeNegative("B2", w, "w3"));
  assert.ok(s5.before.isLive("B1", "+", w));
  assert.equal(s5.after.localStatus("B1", w), "Open");
  assert.deepEqual(collisions(s5.after, ["b", "B1", "c1", "c2", "B2"]), []);
}

/**
 * ∀(x : b ⊓ [D(x)]) body(x), for a query to glue over the cover {c1, c2} ▷ b once body(h) is Live on c1: -D(h) grounds it
 * on c2. On B1, whose sub-boundary c1 is, +D(h) lets ∀E conclude body(h). B2 is disjoint from b.
 */
function onlyQueried(body: Item): { readonly e: InquiryEngine; readonly all: Item } {
  const b = new BoundarySystem();
  b.defineBoundary("b", { handles: [h("h")] });
  b.defineBoundary("B1", { parents: ["b"] });
  b.defineBoundary("c1", { parents: ["B1"] });
  b.defineBoundary("c2", { parents: ["b"] });
  b.declareDisjoint("c1", "c2");
  b.defineBoundary("B2", { handles: [h("h")] });
  b.declareDisjoint("b", "B2");
  const e = new InquiryEngine(b);
  e.witnessCover("b", ["c1", "c2"], "cov");
  e.observeNegative("c2", D("h"), "w1");
  e.observePositive("B1", D("h"), "w2");
  e.closeDomain("b", "cl");
  return { e, all: forall("x", "b", body, D("x")) };
}

// CORE-12: the lines introduce a compound and eliminate it where item 14 does; none defines it.

function test_a_compound_can_be_a_ground_without_what_its_line_asks(): void {
  const [allP, exP] = [forall("x", "B", P("x")), exists("x", "B", P("x"))];
  const parts = [A, C, P("k"), P("m")];
  const observed = (p: Polarity, item: Item): EvaluationSnapshot => {
    const e = single();
    if (p === "+") {
      e.observePositive("B", item, "w");
    } else {
      e.observeNegative("B", item, "w");
    }
    const s = e.evaluate(parts);
    assert.ok(s.isLive("B", p, item));
    return s;
  };
  // An observed compound is a Live ground, and no part has a record.
  for (const [p, item] of [["-", and(A, C)], ["+", or(A, C)], ["-", or(A, C)], ["-", allP], ["+", allP], ["+", exP], ["-", exP]] as const) {
    const s = observed(p, item);
    const gives = p === "+" && item === allP; // ∀E, the one elimination among these.
    for (const part of parts) {
      const elim = gives && (itemKey(part) === itemKey(P("k")) || itemKey(part) === itemKey(P("m")));
      assert.equal(s.localStatus("B", part), elim ? "Grounded" : "Open", `${p}${itemKey(item)}: ${itemKey(part)}`);
    }
  }
  // The two lines with an elimination give their parts.
  const both = observed("+", and(A, C));
  assert.ok(both.isLive("B", "+", A) && both.isLive("B", "+", C));
  assert.ok(observed("+", flip(A)).isLive("B", "-", A));
  assert.ok(observed("-", flip(A)).isLive("B", "+", A));

  // ∧E asks for a Live compound.
  const contested = single();
  contested.observePositive("B", and(A, C), "w");
  contested.observeNegative("B", and(A, C), "n");
  assert.deepEqual([contested.evaluate().localStatus("B", and(A, C)), contested.evaluate().localStatus("B", A)], ["Collision", "Open"]);

  // The introduction gives a record, which a base -(A ∧ C) keeps from being Live.
  const refuted = single();
  refuted.observePositive("B", A, "a");
  refuted.observePositive("B", C, "c");
  refuted.observeNegative("B", and(A, C), "n");
  const r = refuted.evaluate();
  assert.ok(r.isLive("B", "+", A) && r.isLive("B", "+", C) && r.hasRecord("B", "+", and(A, C)));
  assert.equal(r.isLive("B", "+", and(A, C)), false);
}

function test_a_compound_can_be_concluded_by_another_rule(): void {
  const parts = [A, C];
  const none = (s: EvaluationSnapshot, b: string, p: Polarity): void => {
    for (const part of parts) {
      assert.equal(s.hasRecord(b, p, part), false, `${p}${itemKey(part)} on ${b}`);
    }
  };
  // A recorded theorem: +(C ∨ A) from a Live +(A ∨ C), with neither disjunct Live on B, whose one cover is {B}.
  const e = single();
  e.observePositive("B", or(A, C), "ac");
  e.recordTheorem("B", "+", or(C, A), "swap", [], [{ boundary: "B", polarity: "+", item: or(A, C) }]);
  const theorem = e.evaluate(parts);
  assert.ok(theorem.isLive("B", "+", or(C, A)));
  none(theorem, "B", "+");

  // A Scoped Cut: +(A ∨ C) from +E and +(E → (A ∨ C)), with neither disjunct a record.
  const cut = single();
  cut.observePositive("B", E, "e");
  cut.observePositive("B", implies(E, or(A, C)), "eac");
  const byCut = cut.evaluate(parts);
  assert.ok(byCut.isLive("B", "+", or(A, C)));
  none(byCut, "B", "+");

  // Inherited: Sub has the compound observed on B, and neither part.
  const wide = new BoundarySystem();
  wide.defineBoundary("B");
  wide.defineBoundary("Sub", { parents: ["B"] });
  const i = new InquiryEngine(wide);
  i.observeNegative("B", and(A, C), "nac");
  const inherited = i.evaluate(parts);
  assert.ok(inherited.isLive("Sub", "-", and(A, C)));
  none(inherited, "Sub", "-");

  // Glued: -(A ∧ C) on B from -A on one cell and -C on the other, with neither exclusion on B.
  const split = new BoundarySystem();
  split.defineBoundary("B");
  split.defineBoundary("B1", { parents: ["B"] });
  split.defineBoundary("B2", { parents: ["B"] });
  const g = new InquiryEngine(split);
  g.witnessCover("B", ["B1", "B2"], "cov");
  g.observeNegative("B1", A, "a");
  g.observeNegative("B2", C, "c");
  const glued = g.evaluate([and(A, C)]);
  assert.ok(glued.isLive("B", "-", and(A, C)));
  none(glued, "B", "-");
}

function test_each_introduction_needs_all_its_line_asks(): void {
  const all = (constraint?: Item): Item => forall("x", "B", P("x"), constraint);
  const some = (constraint?: Item): Item => exists("x", "B", P("x"), constraint);
  type Part = readonly [Polarity, Item];
  type Line = { readonly p: Polarity; readonly compound: Item; readonly live?: readonly Part[]; readonly records?: readonly Part[]; readonly closure?: true };
  // One introduction of each compound: the parts its line asks for as Live, those it asks for as records, and CloseDomain(B).
  const lines: readonly Line[] = [
    { p: "+", compound: and(A, C), live: [["+", A], ["+", C]] },
    { p: "-", compound: and(A, C), records: [["-", A]] },
    { p: "-", compound: and(A, C), records: [["-", C]] },
    { p: "+", compound: or(A, C), live: [["+", A]] },
    { p: "+", compound: or(A, C), live: [["+", C]] },
    { p: "-", compound: or(A, C), records: [["-", A], ["-", C]] },
    { p: "-", compound: implies(A, C), live: [["+", A]], records: [["-", C]] },
    { p: "+", compound: flip(A), records: [["-", A]] },
    { p: "-", compound: flip(A), records: [["+", A]] },
    { p: "+", compound: all(), live: [["+", P("k")], ["+", P("m")]], closure: true },
    { p: "+", compound: all(D("x")), live: [["-", D("k")], ["+", P("m")], ["+", D("m")]], closure: true },
    { p: "-", compound: all(), records: [["-", P("k")]] },
    { p: "-", compound: all(D("x")), records: [["-", P("k")]], live: [["+", D("k")]] },
    { p: "+", compound: some(), live: [["+", P("k")]] },
    { p: "+", compound: some(D("x")), live: [["+", P("k")], ["+", D("k")]] },
    { p: "-", compound: some(), records: [["-", P("k")], ["-", P("m")]], closure: true },
    { p: "-", compound: some(D("x")), records: [["-", P("m")]], live: [["-", D("k")]], closure: true },
  ];
  for (const { p, compound, live = [], records = [], closure } of lines) {
    const parts = [...live, ...records];
    const concludes = (given: readonly Part[], close = closure === true): boolean => {
      const e = single();
      for (const [k, [q, part]] of given.entries()) {
        if (q === "+") {
          e.observePositive("B", part, `w${k}`);
        } else {
          e.observeNegative("B", part, `w${k}`);
        }
      }
      if (close) {
        e.closeDomain("B");
      }
      return e.evaluate([compound]).hasRecord("B", p, compound);
    };
    const label = `${p}${itemKey(compound)}`;
    const against = ([q, part]: Part): Part => [q === "+" ? "-" : "+", part];
    assert.ok(concludes(parts), label);
    for (const part of parts) {
      const name = `${part[0]}${itemKey(part[1])}`;
      assert.equal(concludes(parts.filter((x) => x !== part)), false, `${label} without ${name}`);
      // A contested part is a record that is not Live.
      assert.equal(concludes([...parts, against(part)]), records.includes(part), `${label} with ${name} contested`);
    }
    if (closure) {
      assert.equal(concludes(parts, false), false, `${label} without a closure`);
    }
  }

  // The eliminations likewise: the compound Live, and for ∀E the constraint of the handle.
  const gives = (given: readonly Part[], [p, part]: Part): boolean => {
    const e = single();
    given.forEach(([q, item], k) => (q === "+" ? e.observePositive("B", item, `w${k}`) : e.observeNegative("B", item, `w${k}`)));
    return e.evaluate([part]).hasRecord("B", p, part);
  };
  for (const [compound, constraint, part] of [[and(A, C), [], A], [and(A, C), [], C], [all(), [], P("k")], [all(D("x")), [["+", D("k")]], P("k")]] as const) {
    assert.ok(gives([["+", compound], ...constraint], ["+", part]), itemKey(compound));
    assert.equal(gives([["+", compound], ["-", compound], ...constraint], ["+", part]), false, `${itemKey(compound)} contested`);
  }
  assert.equal(gives([["+", all(D("x"))]], ["+", P("k")]), false, "∀E without +δ(k)");
}

function test_an_only_queried_compound_eliminates_nothing_over_the_tracked_items(): void {
  const conj = and(P("x"), R("x"));
  const cases: readonly { readonly body: Item; readonly instance: Item; readonly observe: (e: InquiryEngine) => void; readonly part: readonly [Polarity, Item] }[] = [
    { body: conj, instance: and(P("h"), R("h")), observe: (e) => [P("h"), R("h")].forEach((i, k) => e.observePositive("c1", i, `c${k}`)), part: ["+", P("h")] },
    { body: flip(P("x")), instance: flip(P("h")), observe: (e) => e.observeNegative("c1", P("h"), "c"), part: ["-", P("h")] },
  ];
  for (const { body, instance, observe, part: [p, part] } of cases) {
    const { e, all } = onlyQueried(body);
    observe(e);
    const queried = e.evaluate([all]);
    assert.ok(queried.isLive("B1", "+", instance), itemKey(instance));
    assert.equal(queried.localStatus("B1", part), "Open", `${itemKey(instance)} is only queried`);
    // Tracked, by an observation retracted since: the same compound eliminates.
    e.observeNegative("c2", all, "track");
    assert.equal(e.retract("track"), true);
    assert.ok(e.evaluate().isLive("B1", p, part), `${itemKey(instance)} is tracked`);
  }
}

// Random states: CORE-12's lines, and CORE-10's and CORE-14's reading of Live.

/** The states of the random suites with no ambiguous meet, each with its answer to its own queries. */
function* states(offset: number, count: number): Generator<{ readonly label: string; readonly st: RandomState; readonly s: EvaluationSnapshot; readonly tracked: ReadonlySet<string> }> {
  for (const suite of [...Object.values(SUITES), ALPHA_SUITE, UNDETERMINED_SUITE]) {
    for (const seed of suiteSeeds(suite.id + offset, count).seeds) {
      const st = randomState(new Rng(seed), suite.profile);
      let s: EvaluationSnapshot;
      try {
        s = st.engine.evaluate(st.queries);
      } catch (error) {
        assert.match(String(error), /ambiguous/i, `${suite.name} seed=${seed}`);
        continue;
      }
      yield { label: `${suite.name} seed=${seed}; replay with UL_FUZZ_SEED=${seed}`, st, s, tracked: new Set(st.engine.evaluate().universe().map(alphaKey)) };
    }
  }
}

const REPLAY = suiteSeeds(0, 1).replay;

function test_the_connective_lines_hold_at_every_slot(): void {
  const met = new Map<string, number>();
  const refuted = new Map<string, number>();
  const count = (m: Map<string, number>, k: string): void => void m.set(k, (m.get(k) ?? 0) + 1);
  for (const { label, st, s, tracked } of states(700, 60)) {
    const closed = new Set(st.closedDomains);
    for (const i of s.universe()) {
      for (const b of st.boundaries.nonEmptyBoundaries()) {
        const rec = (p: Polarity, x: Item): boolean => s.hasRecord(b, p, x);
        const live = (p: Polarity, x: Item): boolean => s.isLive(b, p, x);
        /** A line's claim: where `premise` holds, so does `conclusion`. */
        const line = (name: string, premise: boolean, conclusion: () => boolean): void => {
          if (premise) {
            count(met, name);
            assert.ok(conclusion(), `[${label}] ${name} at (${b}, ${itemKey(i)})`);
          }
        };
        /** What the line does not claim: that its compound is a ground only by it. */
        const only = (name: string, compound: boolean, parts: boolean): void => {
          if (compound && !parts) {
            count(refuted, name);
          }
        };
        // Item 14, Atoms: a queried item supplies no record to an item of U(Σ, ∅).
        const eliminates = (part: Item): boolean => tracked.has(alphaKey(i)) || !tracked.has(alphaKey(part));
        if (i.kind === "flip") {
          for (const [p, q] of [["+", "-"], ["-", "+"]] as const) {
            line(`${p}(~A) if ${q}A`, rec(q, i.inner), () => rec(p, i));
            line(`${q}A if ${p}(~A)`, rec(p, i) && eliminates(i.inner), () => rec(q, i.inner));
          }
        } else if (i.kind === "and") {
          line("+(A ∧ C) if both Live", live("+", i.left) && live("+", i.right), () => rec("+", i));
          for (const part of [i.left, i.right]) {
            line("∧E", live("+", i) && eliminates(part), () => rec("+", part));
          }
          line("-(A ∧ C) if one", rec("-", i.left) || rec("-", i.right), () => rec("-", i));
          only("-(A ∧ C)", rec("-", i), rec("-", i.left) || rec("-", i.right));
        } else if (i.kind === "or") {
          line("+(A ∨ C) by a cover", st.boundaries.witnessedCoversOf(b).some((cells) => cells.every((c) => s.isLive(c, "+", i.left) || s.isLive(c, "+", i.right))), () => rec("+", i));
          line("-(A ∨ C) if both", rec("-", i.left) && rec("-", i.right), () => rec("-", i));
          only("-(A ∨ C)", rec("-", i), rec("-", i.left) && rec("-", i.right));
        } else if (i.kind === "implies") {
          line("-(A → C) by a counterexample", live("+", i.antecedent) && rec("-", i.consequent), () => rec("-", i));
        } else if ((i.kind === "forall" || i.kind === "exists") && i.domain !== BOT_BOUNDARY) {
          const handles = st.boundaries.handlesOf(i.domain).map((x) => x.id);
          const at = (w: string): Item => substituteHandle(i.body, i.variable, w);
          const delta = (w: string): Item | undefined => i.domainConstraint && substituteHandle(i.domainConstraint, i.variable, w);
          const inside = (w: string): boolean => {
            const d = delta(w);
            return d === undefined || live("+", d);
          };
          const outside = (w: string): boolean => {
            const d = delta(w);
            return d !== undefined && live("-", d);
          };
          const isClosed = closed.has(i.domain);
          if (i.kind === "forall") {
            const counterexample = handles.some((w) => rec("-", at(w)) && inside(w));
            line("-∀ by a counterexample", counterexample, () => rec("-", i));
            only("-∀", rec("-", i), counterexample);
            const slotClosed = st.closedSlots.some((u) => alphaKey(u) === alphaKey(i));
            line("+∀ by enumeration", (isClosed || slotClosed) && handles.every((w) => outside(w) || (live("+", at(w)) && inside(w))), () => rec("+", i));
          } else {
            const witness = handles.some((w) => live("+", at(w)) && inside(w));
            line("+∃ by a witness", witness, () => rec("+", i));
            only("+∃", rec("+", i), witness);
            const excluded = isClosed && handles.every((w) => outside(w) || rec("-", at(w)));
            line("-∃ by enumeration", excluded, () => rec("-", i));
            only("-∃", rec("-", i), excluded);
          }
        }
      }
    }
  }
  if (!REPLAY) {
    assert.equal(met.size, 14, `every line's premise is met: ${[...met].map(([k, n]) => `${k} ${n}`).join("; ")}`);
    assert.equal(refuted.size, 5, `read as equivalences, five lines fail: ${[...refuted].map(([k, n]) => `${k} ${n}`).join("; ")}`);
  }
}

function test_a_record_is_live_exactly_when_a_dag_of_live_premises_reaches_an_unobstructed_slot(): void {
  const seen: Record<"live" | "obstructed" | "premises", number> = { live: 0, obstructed: 0, premises: 0 };
  for (const { label, st, s } of states(800, 60)) {
    const boundaries = st.boundaries.nonEmptyBoundaries();
    const slots = s.universe().flatMap((item) =>
      boundaries.flatMap((b) => {
        // Item 10: no non-empty sub-boundary of b, b itself included, has the item in Collision.
        const free = st.boundaries.nonEmptySubBoundaries(b).every((sub) => s.localStatus(sub, item) !== "Collision");
        return (["+", "-"] as const).map((p) => ({ b, p, item, free, grounds: s.allGrounds(b, p, item) }));
      }),
    );
    const premisesOf = (g: GroundEntry): readonly string[] => (g.provenance.kind === "derived" ? g.provenance.depEntryIds : []);
    // The least set of grounds on unobstructed slots whose premises are in the set: what a finite acyclic DAG of such nodes derives.
    const founded = new Set<string>();
    for (let size = -1; size !== founded.size; ) {
      size = founded.size;
      for (const { free, grounds } of slots) {
        for (const g of free ? grounds : []) {
          if (premisesOf(g).every((id) => founded.has(id))) {
            founded.add(g.entryId);
          }
        }
      }
    }
    for (const { b, p, item, free, grounds } of slots) {
      const dag = grounds.some((g) => premisesOf(g).every((id) => founded.has(id)));
      assert.equal(s.isLive(b, p, item), free && dag, `[${label}] (${b}, ${p}${itemKey(item)})`);
      if (free && dag) {
        seen.live += 1;
      } else if (grounds.length > 0) {
        seen[free ? "premises" : "obstructed"] += 1;
      }
    }
  }
  if (!REPLAY) {
    assert.ok(seen.live > 0, "some record is Live");
    assert.ok(seen.obstructed > 0, "some record is not Live because its slot is obstructed");
    assert.ok(seen.premises > 0, "some record on an unobstructed slot is not Live because no DAG of it has only Live premises");
  }
}

test("CORE-10: a DAG whose nodes were all Live before a collision need not keep its ground Live", test_a_dag_live_before_a_collision_need_not_keep_its_ground_live);
test("CORE-10: a second DAG keeps a ground Live while its nodes are Live in the state after", test_a_second_dag_keeps_a_ground_live_while_its_nodes_stay_live);
test("CORE-11: neither a new Collision nor the kind of a transition marks a loss of Live authority", test_no_single_kind_of_transition_marks_a_loss_of_live_authority);
test("CORE-12: a compound can be a ground without what its line asks of its parts", test_a_compound_can_be_a_ground_without_what_its_line_asks);
test("CORE-12: a theorem, a larger boundary, a cover or a Scoped Cut can give a compound without its parts", test_a_compound_can_be_concluded_by_another_rule);
test("CORE-12: each introduction and each elimination needs all its line asks", test_each_introduction_needs_all_its_line_asks);
test("CORE-12: a compound that is only queried eliminates nothing over U(Σ, ∅)", test_an_only_queried_compound_eliminates_nothing_over_the_tracked_items);
test("CORE-12: the introductions and eliminations of the lines hold at every slot of random states", test_the_connective_lines_hold_at_every_slot);
test("CORE-10, CORE-14: a record is Live exactly when its slot is unobstructed and a DAG of it has only Live premises", test_a_record_is_live_exactly_when_a_dag_of_live_premises_reaches_an_unobstructed_slot);
