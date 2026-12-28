// The closure of the covers (core.md §2 item 5) is built on the first read of a witnessed cover and kept
// until the registry changes. These tests hold what the kept closure may never do: answer for covers the
// registry no longer has, keep what a refused or an interrupted build left, or change through an array that
// was answered.
// They count how often the closure is built, and measure no time.

import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { guardOf } from "../src/guards.ts";
import { atom, forall } from "../src/syntax.ts";

/** A registry that counts the calls of nonEmptySubBoundaries on it: a build of the closure makes some for every registered cover. */
class Counting extends BoundarySystem {
  #calls = 0;
  override nonEmptySubBoundaries(target: string): readonly string[] {
    this.#calls++;
    return super.nonEmptySubBoundaries(target);
  }
  /** How many of those calls use makes. */
  callsOf(use: () => unknown): number {
    const before = this.#calls;
    use();
    return this.#calls - before;
  }
}

const HANDLES = [{ id: "0", criterion: "c", kind: "structural" }] as const;

/** T covered by n regions R0, R1, ..., each covered by two parts; the regions, and the parts of each, are disjoint. */
function register<B extends BoundarySystem>(b: B, n: number, handles: readonly HandleSpec[] = HANDLES): B {
  b.defineBoundary("T", { handles });
  const regions = Array.from({ length: n }, (_, i) => `R${i}`);
  for (const [i, r] of regions.entries()) {
    b.defineBoundary(r, { parents: ["T"] });
    for (const earlier of regions.slice(0, i)) b.declareDisjoint(earlier, r);
    for (const part of ["a", "b"]) b.defineBoundary(`${r}${part}`, { parents: [r] });
    b.declareDisjoint(`${r}a`, `${r}b`);
    b.registerCover(r, [`${r}a`, `${r}b`]);
  }
  b.registerCover("T", regions);
  return b;
}

/** The witnessed covers of every non-empty boundary, by boundary. */
const answers = (b: BoundarySystem) => Object.fromEntries(b.nonEmptyBoundaries().map((id) => [id, b.witnessedCoversOf(id)]));

function test_every_edit_drops_the_kept_closure(): void {
  // Below T: P with M and O, Q, W with M, and V with O. S is covered by S1. Each edit changes the covers of
  // the boundary beside it, which was defined before the edit.
  const start = (): BoundarySystem => {
    const b = new BoundarySystem();
    for (const id of ["T", "S"]) b.defineBoundary(id);
    b.defineBoundary("S1", { parents: ["S"] });
    for (const id of ["P", "Q", "V", "W"]) b.defineBoundary(id, { parents: ["T"] });
    b.defineBoundary("M", { parents: ["P", "W"] });
    b.defineBoundary("O", { parents: ["P", "V"] });
    b.registerCover("S", ["S1"]);
    return b;
  };
  const edits: readonly (readonly [string, string, readonly (readonly string[])[], (b: BoundarySystem) => void])[] = [
    ["registerCover", "T", [["T"], ["P", "Q"]], (b) => b.registerCover("T", ["P", "Q"], "c")],
    ["declareDisjoint", "V", [["V"], ["O"]], (b) => b.declareDisjoint("Q", "V")],
    ["defineMeet", "W", [["W"], ["M"]], (b) => b.defineMeet("Q", "W", BOT_BOUNDARY)],
    ["withdrawCover", "T", [["T"]], (b) => b.withdrawCover("c")],
    ["defineBoundary", "S", [["S"]], (b) => b.defineBoundary("S2", { parents: ["S"] })],
  ];
  const asked = start();
  for (const [i, [name, target, covers, edit]] of edits.entries()) {
    assert.notDeepEqual(answers(asked)[target], covers, name);
    edit(asked);
    assert.deepEqual(asked.witnessedCoversOf(target), covers, name);
    // The same registry, asked for the first time, answers the same for every boundary.
    const first = start();
    for (const [, , , earlier] of edits.slice(0, i + 1)) earlier(first);
    assert.deepEqual(answers(asked), answers(first), name);
  }
}

function test_restore_replaces_the_kept_closure(): void {
  const b = register(new BoundarySystem(), 2);
  const snapshot = b.clone();
  const before = answers(snapshot);
  b.defineBoundary("late", { parents: ["R0"] });
  const after = answers(b);
  assert.notDeepEqual(after["R0"], before["R0"]);
  b.restore(snapshot);
  assert.deepEqual(answers(b), before);
  // The snapshot is a registry of its own: it keeps what it answers when b is edited again.
  b.defineBoundary("late", { parents: ["R0"] });
  assert.deepEqual(answers(b), after);
  assert.deepEqual(answers(snapshot), before);
}

function test_a_copy_starts_without_the_closure_of_the_registry_it_copies(): void {
  // restore reads the snapshot through the same copy that clone and defineMeet make.
  const b = register(new Counting(), 2);
  const build = b.callsOf(() => b.witnessedCoversOf("T"));
  assert.ok(build > 0);
  assert.equal(b.callsOf(() => b.witnessedCoversOf("T")), 0);
  const c = new Counting();
  c.restore(b);
  assert.equal(c.callsOf(() => c.witnessedCoversOf("T")), build);
  assert.equal(b.callsOf(() => b.witnessedCoversOf("T")), 0);
}

function test_a_refused_build_keeps_nothing(): void {
  const refusal = (b: BoundarySystem, target: string): { readonly message: string; readonly guard: unknown } => {
    try {
      b.witnessedCoversOf(target);
    } catch (error) {
      return { message: (error as Error).message, guard: guardOf(error) };
    }
    return assert.fail(`the covers of ${target} were answered`);
  };
  // G53: a cover of seventeen cells. C16 lies below C0, so the cover is valid.
  const wide = new BoundarySystem();
  const cells = Array.from({ length: 17 }, (_, i) => `C${i}`);
  wide.defineBoundary("T");
  for (const c of cells) wide.defineBoundary(c, { parents: [c === "C16" ? "C0" : "T"] });
  const wideCover = wide.registerCover("T", cells);
  // G21: the cover of T needs the meet of Lab and Field, which have two candidates for it.
  const ambiguous = new BoundarySystem();
  ambiguous.defineBoundary("T");
  for (const id of ["Lab", "Field"]) ambiguous.defineBoundary(id, { parents: ["T"] });
  for (const id of ["X", "Y"]) ambiguous.defineBoundary(id, { parents: ["Lab", "Field"] });
  const ambiguousCover = ambiguous.registerCover("T", ["Field"]);
  for (const [guard, b, other, cover] of [["G53", wide, "C1", wideCover], ["G21", ambiguous, "X", ambiguousCover]] as const) {
    const first = refusal(b, "T");
    assert.equal(first.guard, guard);
    // The next read builds the closure again and refuses alike, for T and for a boundary the cover is not of.
    assert.deepEqual(refusal(b, "T"), first);
    assert.deepEqual(refusal(b, other), first);
    b.withdrawCover(cover);
    assert.deepEqual(b.witnessedCoversOf("T"), [["T"]]);
    assert.deepEqual(b.witnessedCoversOf(other), [[other]]);
  }
}

function test_an_edit_during_a_build_leaves_nothing_kept(): void {
  // The build calls nonEmptySubBoundaries, which is public, so an override can change the registry meanwhile.
  let during: (() => void) | undefined;
  class Editing extends BoundarySystem {
    override nonEmptySubBoundaries(target: string): readonly string[] {
      const use = during;
      during = undefined;
      use?.();
      return super.nonEmptySubBoundaries(target);
    }
  }
  const start = () => {
    const b = new Editing();
    b.defineBoundary("T");
    for (const id of ["P", "Q"]) b.defineBoundary(id, { parents: ["T"] });
    const bare = b.clone();
    return { b, bare, cover: b.registerCover("T", ["P", "Q"]) };
  };
  const changes: readonly (readonly [string, (at: ReturnType<typeof start>) => void])[] = [
    ["withdrawCover", ({ b, cover }) => b.withdrawCover(cover)],
    ["restore", ({ b, bare }) => b.restore(bare)],
  ];
  for (const [name, change] of changes) {
    const at = start();
    during = () => change(at);
    at.b.witnessedCoversOf("T");
    assert.equal(during, undefined, `${name} ran during the build`);
    assert.deepEqual(at.b.witnessedCoversOf("T"), [["T"]], name);
  }
}

function test_writing_to_an_answer_changes_no_later_answer(): void {
  const b = register(new BoundarySystem(), 2);
  const before = structuredClone(answers(b));
  for (const target of b.nonEmptyBoundaries()) {
    // The cells of each cover first, then the list of the covers.
    const covers = b.witnessedCoversOf(target) as string[][];
    for (const cells of covers) {
      cells[0] = "written";
      cells.push("written");
    }
    assert.deepEqual(answers(b), before);
    covers.length = 0;
    covers.push(["written"]);
    assert.deepEqual(answers(b), before);
  }
}

function test_an_evaluation_builds_one_closure(): void {
  // An evaluation asks for the covers of every boundary, and judges each registered cover once, with one call
  // of its own. The first one after the edits makes the calls of one build besides, however many there are.
  for (const n of [1, 2, 3, 4]) {
    const single = register(new Counting(), n);
    const build = single.callsOf(() => single.witnessedCoversOf("T"));
    const b = register(new Counting(), n);
    const e = new InquiryEngine(b);
    e.observePositive("R0a", atom("A", [{ role: "r", handle: "0" }]), "o", { handle: "0", criterion: "c" });
    const judged = b.registeredCovers().length;
    assert.equal(judged, n + 1);
    assert.ok(build > judged);
    assert.equal(b.callsOf(() => e.evaluate([])), build + judged, `${n} regions`);
    // A second evaluation of the same registry builds none.
    assert.equal(b.callsOf(() => e.evaluate([])), judged, `${n} regions, again`);
  }
}

/**
 * How many closures use builds, on every registry. A request also asks copies of the registry, which are
 * plain ones, so this counts on the class: the reads of the covers in the course of which
 * nonEmptySubBoundaries is called, which a read of a kept closure never does.
 */
function buildsOf(use: () => unknown): number {
  const { nonEmptySubBoundaries, witnessedCoversOf } = BoundarySystem.prototype;
  let calls = 0;
  let builds = 0;
  BoundarySystem.prototype.nonEmptySubBoundaries = function (target) {
    calls++;
    return nonEmptySubBoundaries.call(this, target);
  };
  BoundarySystem.prototype.witnessedCoversOf = function (target) {
    const before = calls;
    const covers = witnessedCoversOf.call(this, target);
    if (calls > before) builds++;
    return covers;
  };
  try {
    use();
  } finally {
    Object.assign(BoundarySystem.prototype, { nonEmptySubBoundaries, witnessedCoversOf });
  }
  return builds;
}

function test_the_closures_of_one_request_do_not_grow_with_the_boundaries(): void {
  const on = (relation: string, handle: string) => atom(relation, [{ role: "r", handle }]);
  for (const n of [1, 2, 4]) {
    // Each region has a second split, which divides its part b. N excludes the counterexample c.
    const b = register(new BoundarySystem(), n, ["c", "h"].map((id) => ({ id, criterion: "I", kind: "contingent" })));
    for (let i = 0; i < n; i++) {
      for (const half of ["b1", "b2"]) b.defineBoundary(`R${i}${half}`, { parents: [`R${i}b`] });
      b.declareDisjoint(`R${i}b1`, `R${i}b2`);
      b.registerCover(`R${i}`, [`R${i}a`, `R${i}b1`, `R${i}b2`]);
    }
    b.defineBoundary("N", { parents: ["R0a"], handleFilter: (h) => h.id !== "c" });
    const e = new InquiryEngine(b);
    e.observeNegative("T", on("A", "c"), "ac");
    e.observeNegative("T", on("M", "c"), "mc");
    e.observePositive("T", on("M", "h"), "mh");
    // One of the registry itself, one of the registry without N, and one with every cover that stands.
    const builds = buildsOf(() => {
      const { ok } = e.refineBoundary({ fromBoundary: "T", toBoundary: "N", originalUniversal: forall("x", "T", on("A", "x")), targetRelation: "A", criterionItem: on("M", "x"), criterionVariable: "x" });
      assert.ok(ok);
    });
    assert.equal(builds, 3, `${n} regions`);
  }
}

test("every edit drops the kept closure", test_every_edit_drops_the_kept_closure);
test("restore replaces the kept closure", test_restore_replaces_the_kept_closure);
test("a copy starts without the closure of the registry it copies", test_a_copy_starts_without_the_closure_of_the_registry_it_copies);
test("a refused build keeps nothing", test_a_refused_build_keeps_nothing);
test("an edit during a build leaves nothing kept", test_an_edit_during_a_build_leaves_nothing_kept);
test("writing to an answer changes no later answer", test_writing_to_an_answer_changes_no_later_answer);
test("an evaluation builds one closure, however many boundaries are covered", test_an_evaluation_builds_one_closure);
test("the closures one request builds do not grow with the number of covered boundaries", test_the_closures_of_one_request_do_not_grow_with_the_boundaries);
