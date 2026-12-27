// BoundarySystem.restore, with which the governed facade undoes a Declare the engine refuses
// (docs/records/2026-12-19-transition-rights.md): the registry is put back, in place, to the state
// of a snapshot clone() took, so that an inquiry holding it reads that state again. Every reader of
// the registry is compared with the snapshot's, after edits that change each field, and the
// version, the edit log, the cover counter and the up-set cache are checked on their own. A snapshot
// that does not hold the state an inquiry has read is refused by that inquiry (G72), whatever edits
// follow, so no refinement and no registered meet it read there is taken back unnoticed (core.md §2 item 7).

import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY, type RegistryState } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine, type GroundDependency, type HandleAuth } from "../src/engine.ts";
import { guardOf } from "../src/guards.ts";
import { and, atom, type Item } from "../src/syntax.ts";

const IDS = ["P", "Q", "K", "K1", "K2", "A", "M", "R", "X", "Y", "Z", "U", "V", "E", "F"] as const;

/** A registry with parents, a disjoint pair, a meet, a pair with two candidate meets, a cover, native relations and handles. */
function registry(): BoundarySystem {
  const b = new BoundarySystem();
  b.defineBoundary("P");
  b.defineBoundary("Q");
  b.defineBoundary("K");
  b.defineBoundary("K1", { parents: ["K"] });
  b.defineBoundary("K2", { parents: ["K"] });
  b.defineBoundary("A", { parents: ["P", "Q"] });
  b.defineBoundary("M", { parents: ["P", "Q"] });
  b.defineBoundary("R", { nativeRelations: ["Invertible"], handles: [{ id: "0", criterion: "I_R(0)", kind: "structural" }] });
  b.defineBoundary("X");
  b.defineBoundary("Y");
  b.defineBoundary("U");
  b.defineBoundary("V");
  b.defineBoundary("E", { parents: ["U", "V"] });
  b.defineBoundary("F", { parents: ["U", "V"] });
  assert.equal(b.registerCover("K", ["K1", "K2"]), "cover1");
  b.declareDisjoint("K1", "K2");
  b.defineMeet("P", "Q", "A");
  return b;
}

/** What a read of the registry shows, a refusal of a reader included. */
function read(run: () => unknown): unknown {
  try {
    return structuredClone(run());
  } catch (error) {
    return { refused: guardOf(error), message: (error as Error).message };
  }
}

/** Every reader of the registry over every pair of the boundaries above. */
function view(b: BoundarySystem): unknown {
  return {
    version: b.version,
    boundaries: [...b.nonEmptyBoundaries()].sort(),
    covers: read(() => b.registeredCovers()),
    refines: IDS.flatMap((sub) => IDS.map((sup) => read(() => b.refines(sub, sup)))),
    meets: IDS.flatMap((a) => IDS.map((c) => read(() => b.meetStatus(a, c)))),
    relations: IDS.map((id) => read(() => b.hasNativeRelation(id, "Invertible"))),
    handles: IDS.map((id) => read(() => b.handlesOf(id))),
  };
}

/** One edit of each field: a boundary with parents, relations and handles, a disjoint pair, a meet, a cover, a withdrawn cover. */
function edit(b: BoundarySystem): void {
  b.defineBoundary("Z", { parents: ["R"], nativeRelations: ["Invertible"] });
  b.declareDisjoint("X", "Y");
  b.defineMeet("U", "V", "F");
  assert.equal(b.registerCover("K", ["K1"]), "cover2");
  assert.equal(b.withdrawCover("cover1"), true);
}

function test_restore_puts_every_reader_back(): void {
  const b = registry();
  const before = view(b);
  const snapshot = b.clone();
  edit(b);
  // Every edit is seen, and the reads fill the up-set cache: E is now below F, the meet of U and V.
  const edited = view(b);
  assert.notDeepEqual(edited, before);
  assert.equal(b.refines("E", "F"), true);
  b.restore(snapshot);
  assert.deepEqual(view(b), before);
  assert.equal(b.refines("E", "F"), false);
  // The snapshot keeps its own state, and editing the restored registry leaves it as it was.
  assert.deepEqual(view(snapshot), before);
  edit(b);
  assert.deepEqual(view(b), edited);
  assert.deepEqual(view(snapshot), before);
}

function test_restore_drops_a_meet_the_snapshot_does_not_register(): void {
  // A meet of a pair the snapshot registers none for must be dropped. With it, A lies below M by
  // inference and P and Q meet in M; without it, P and Q have two candidate meets.
  const b = new BoundarySystem();
  b.defineBoundary("P");
  b.defineBoundary("Q");
  b.defineBoundary("A", { parents: ["P", "Q"] });
  b.defineBoundary("M", { parents: ["P", "Q"] });
  const before = view(b);
  const snapshot = b.clone();
  b.defineMeet("P", "Q", "M");
  assert.equal(b.refines("A", "M"), true);
  assert.deepEqual(b.meetStatus("P", "Q"), { kind: "overlap", meet: "M" });
  b.restore(snapshot);
  assert.equal(b.refines("A", "M"), false);
  assert.equal((read(() => b.meetStatus("P", "Q")) as { refused?: unknown }).refused, "G43");
  assert.deepEqual(view(b), before);
}

function test_restore_puts_the_version_the_edit_log_and_the_cover_counter_back(): void {
  const b = registry();
  const snapshot = b.clone();
  const { state, version } = b;
  assert.equal(version, 17);
  assert.equal(snapshot.state, state);
  edit(b);
  const edited = b.state;
  assert.equal(b.version, version + 5);
  assert.deepEqual(b.editsSince(state), ["declare-boundary", "declare-disjointness", "declare-meet", "declare-cover", "withdraw-cover"]);
  b.restore(snapshot);
  assert.equal(b.version, version);
  assert.equal(b.state, state);
  assert.deepEqual(b.editsSince(state), []);
  // The next generated cover id is the one the snapshot would give, and the edit log counts from it.
  assert.equal(b.registerCover("K", ["K2"]), "cover2");
  assert.equal(b.version, version + 1);
  assert.deepEqual(b.editsSince(state), ["declare-cover"]);
  // The five edits led to a state that this one was not made from.
  assert.deepEqual(read(() => b.editsSince(edited)), behind);
}

const behind = {
  refused: "G72",
  message:
    "The boundary system was put back behind a state already read; restore it to that state, or to one made from it, before the next transition or evaluation (core.md §2 item 7).",
};

function test_a_state_is_frozen_and_no_two_edits_make_the_same_one(): void {
  const a = new BoundarySystem();
  const b = new BoundarySystem();
  const start: RegistryState = a.state;
  // Two new registries have as many edits behind them, none, and are in states of their own.
  assert.equal(a.version, b.version);
  assert.deepEqual(read(() => b.editsSince(start)), behind);
  a.defineBoundary("X");
  const made = a.state;
  assert.deepEqual(a.editsSince(start), ["declare-boundary"]);
  for (const part of [start, made, made.made]) {
    assert.equal(Object.isFrozen(part), true);
  }
  // The same edit on the same state, made twice, makes two states.
  const twin = a.clone();
  a.defineBoundary("Y");
  twin.defineBoundary("Y");
  assert.equal(a.version, twin.version);
  assert.deepEqual(read(() => a.editsSince(twin.state)), behind);
  assert.deepEqual(a.editsSince(made), ["declare-boundary"]);
  assert.deepEqual(twin.editsSince(made), ["declare-boundary"]);
}

function test_restore_from_a_registry_that_is_no_clone_takes_its_edit_log(): void {
  const a = new BoundarySystem();
  const start = a.state;
  a.defineBoundary("X");
  a.defineBoundary("Y");
  const declared = a.state;
  a.declareDisjoint("X", "Y");
  const b = new BoundarySystem();
  b.defineBoundary("W");
  b.restore(a);
  assert.equal(b.version, 3);
  assert.equal(b.state, a.state);
  assert.deepEqual(b.editsSince(start), ["declare-boundary", "declare-boundary", "declare-disjointness"]);
  assert.deepEqual(b.editsSince(declared), ["declare-disjointness"]);
  assert.deepEqual([...b.nonEmptyBoundaries()].sort(), [...a.nonEmptyBoundaries()].sort());
  assert.equal(b.nonEmptyBoundaries().includes("W"), false);
}

function test_restoring_a_registry_to_itself_changes_nothing(): void {
  const b = registry();
  edit(b);
  const before = view(b);
  const { state } = b;
  b.restore(b);
  assert.deepEqual(view(b), before);
  assert.equal(b.state, state);
  assert.equal(b.registerCover("K", ["K2"]), "cover3");
}

function test_an_inquiry_holding_the_registry_reads_the_restored_state(): void {
  // m2: a registry edit an inquiry under monotoneOnly refuses is undone in place, and a lawful edit
  // then makes exactly one stage.
  const b = new BoundarySystem();
  b.defineBoundary("K");
  b.defineBoundary("K1", { parents: ["K"] });
  b.defineBoundary("K2", { parents: ["K"] });
  b.defineBoundary("X");
  b.defineBoundary("Y");
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.witnessCover("K", ["K1", "K2"], "cv");
  assert.equal(e.stage, 1);
  const entries = e.transitionEntries;
  const covers = b.registeredCovers();
  const snapshot = b.clone();
  b.declareDisjoint("X", "Y");
  assert.equal(b.withdrawCover("cv"), true);
  let refused: unknown;
  try {
    void e.stage;
  } catch (error) {
    refused = error;
  }
  assert.equal(guardOf(refused), "G30");
  assert.match((refused as Error).message, /withdraw the cover "cv"/);
  b.restore(snapshot);
  assert.equal(e.stage, 1);
  assert.deepEqual(b.meetStatus("X", "Y"), { kind: "unknown" });
  assert.deepEqual(b.registeredCovers(), covers);
  assert.deepEqual(e.transitionEntries, entries);
  b.declareDisjoint("X", "Y");
  assert.equal(e.stage, 2);
  assert.deepEqual(e.transitionEntries.slice(1), [{ text: "Σ2:Declare(boundaries)", kinds: ["declare-disjointness"], modes: ["monotone-only"] }]);
}

const A = atom("A", []);
const B = atom("B", []);
const AB = and(A, B);

/** m1, m2 and x lie below a and b, m1 is their meet, and a theorem on x rests on what m1 grounds. */
function meetUnderATheorem() {
  const b = new BoundarySystem();
  b.defineBoundary("a");
  b.defineBoundary("b");
  for (const id of ["m1", "m2", "x"]) {
    b.defineBoundary(id, { parents: ["a", "b"] });
  }
  const old = b.clone();
  const e = new InquiryEngine(b);
  b.defineMeet("a", "b", "m1");
  e.observePositive("m1", A, "oa");
  e.observePositive("m1", B, "ob");
  const theoremOn = (toBoundary: string, id: string) => {
    const weaken = (item: Item): ProofNode => ({ kind: "weaken-boundary", proof: { kind: "live-ground", boundary: "m1", polarity: "+", item }, toBoundary });
    return admitVerifiedDerivation(e, { kind: "and-intro", left: weaken(A), right: weaken(B) }, id).ok;
  };
  return { b, old, e, theoremOn };
}

function test_an_inquiry_refuses_a_registry_put_back_behind_the_state_it_read(): void {
  // As many edits as the state read, one fewer, one more, and a registry of another history.
  const foreign = new BoundarySystem();
  for (const id of ["a", "b"]) foreign.defineBoundary(id);
  for (const id of ["m1", "m2", "x"]) foreign.defineBoundary(id, { parents: ["a", "b"] });
  foreign.defineMeet("a", "b", "m2");
  const routes: readonly (readonly [string, number, (b: BoundarySystem, old: BoundarySystem) => void])[] = [
    ["no edit", -1, (b, old) => b.restore(old)],
    ["another meet", 0, (b, old) => { b.restore(old); b.defineMeet("a", "b", "m2"); }],
    ["the same meet", 0, (b, old) => { b.restore(old); b.defineMeet("a", "b", "m1"); }],
    ["two edits", 1, (b, old) => { b.restore(old); b.defineMeet("a", "b", "m2"); b.defineBoundary("y"); }],
    ["another registry", 0, (b) => b.restore(foreign)],
  ];
  for (const [name, edits, putBack] of routes) {
    const { b, old, e, theoremOn } = meetUnderATheorem();
    assert.equal(theoremOn("x", "th"), true);
    assert.equal(e.stage, 4);
    const entries = e.transitionEntries;
    const now = b.clone();
    putBack(b, old);
    assert.equal(b.version, now.version + edits, name);
    // Every member of the inquiry that reads Σ or changes it is refused, the first time and each later one.
    const request = { fromBoundary: "a", toBoundary: "x", originalUniversal: A, targetRelation: "R", criterionItem: B };
    const uses: readonly (() => unknown)[] = [
      () => e.stage,
      () => e.transitionLog,
      () => e.transitionEntries,
      () => e.evaluate([AB]),
      () => e.evaluateAtStage(0),
      () => e.theoremRefusal("x", "+", A, "again"),
      () => e.handleOutsideEveryDomain(A, []),
      () => e.undeclaredBoundary([A]),
      () => e.mentionedHandles(),
      () => e.isDomainClosed("a"),
      () => e.incompatibilitiesInForce(),
      () => e.collapsesInForce(),
      () => e.constraintKind("none"),
      () => e.isReflectionWellScopedAtStage(0, "a", A),
      () => e.observePositive("a", A, "late"),
      () => e.observeNegative("a", A, "late"),
      () => e.recordTheorem("x", "+", A, "again"),
      () => theoremOn("x", "again"),
      () => e.retract("oa"),
      () => e.addIncompatibility("a", A, B),
      () => e.addStructuralCollapse("a", A),
      () => e.witnessCover("a", ["m1"]),
      () => e.closeDomain("a"),
      () => e.closeSlot("a", A),
      () => e.withdraw("none"),
      () => e.refineBoundary(request),
    ];
    for (const use of [...uses, ...uses]) {
      assert.deepEqual(read(use), behind, name);
    }
    // Back at the state it read, the inquiry reads on: no stage, no identifier and no log entry was spent.
    b.restore(now);
    assert.equal(e.stage, 4, name);
    assert.deepEqual(e.transitionEntries, entries);
    assert.equal(b.refines("x", "m1"), true);
    assert.equal(e.evaluate([AB]).localStatus("x", AB), "Grounded");
    e.observePositive("a", A, "late");
    assert.equal(e.stage, 5);
  }
}

function test_an_inquiry_reads_on_from_a_snapshot_made_past_the_state_it_read(): void {
  const { b, e } = meetUnderATheorem();
  assert.equal(e.stage, 3);
  b.defineBoundary("y");
  const between = b.clone();
  b.declareDisjoint("a", "y");
  // The snapshot holds one edit the inquiry has not read: undoing the other one leaves that one to stage.
  b.restore(between);
  assert.equal(e.stage, 4);
  assert.deepEqual(e.transitionEntries.at(-1)?.kinds, ["declare-boundary"]);
  assert.deepEqual(b.meetStatus("a", "y"), { kind: "unknown" });
}

function test_a_restore_that_fails_changes_nothing(): void {
  // Both arguments have the static type and are no boundary system at run time.
  const { b, old, e, theoremOn } = meetUnderATheorem();
  assert.equal(theoremOn("x", "th"), true);
  const { state } = b;
  for (const none of [structuredClone(old), new Proxy(old, {})]) {
    assert.throws(() => b.restore(none), TypeError);
    assert.equal(b.state, state);
    assert.deepEqual([...b.nonEmptyBoundaries()].sort(), ["a", "b", "m1", "m2", "x", TOP_BOUNDARY].sort());
    assert.deepEqual(b.meetStatus("a", "b"), { kind: "overlap", meet: "m1" });
    assert.equal(b.refines("x", "m1"), true);
    assert.equal(e.stage, 4);
    assert.equal(e.evaluate([AB]).localStatus("x", AB), "Grounded");
  }
}

/**
 * Make the calls one after another at the end of the call stack: the first from the deepest frame
 * there is room for, each next one a frame higher, until one of them ends. `shift` arguments, one
 * word each, move the place inside a call where the stack ends. Answers what each call made threw.
 */
function atTheEndOfTheStack(calls: readonly (() => void)[], shift: number): readonly unknown[] {
  const thrown: unknown[] = [];
  const words = Array.from({ length: shift }, () => 0);
  const attempt = (call: () => void, ..._words: readonly number[]): unknown => {
    try {
      call();
      return undefined;
    } catch (error) {
      return error;
    }
  };
  const down = (): void => {
    try {
      down();
    } catch {
      // The stack is full one frame below: go on from here.
    }
    const call = calls[thrown.length];
    if (call !== undefined && (thrown.length === 0 || thrown.at(-1) !== undefined)) {
      thrown.push(attempt(call, ...words));
    }
  };
  down();
  return thrown;
}

const CUT_HANDLES = [{ id: "0", criterion: "c", kind: "structural" }] as const;

/** What the tests cut off: the five edits, the meet ⊥_B of a pair, and restore. */
const CUT_CALLS: Readonly<Record<string, (b: BoundarySystem, old: BoundarySystem) => void>> = {
  defineBoundary: (b) => b.defineBoundary("Z", { parents: ["M", "X"], nativeRelations: ["P"], handles: CUT_HANDLES }),
  declareDisjoint: (b) => b.declareDisjoint("W", "Y"),
  defineMeet: (b) => b.defineMeet("P", "S", "N"),
  "defineMeet, of a disjoint pair": (b) => b.defineMeet("W", "Y", BOT_BOUNDARY),
  registerCover: (b) => { b.registerCover("P", ["M", "W"]); },
  withdrawCover: (b) => { b.withdrawCover("cover1"); },
  restore: (b, old) => b.restore(old),
};

/** A registry for those calls, an older copy of it that differs in every field, and its state. */
function cutCase(): { readonly b: BoundarySystem; readonly old: BoundarySystem; readonly state: RegistryState } {
  const handles = CUT_HANDLES;
  const b = new BoundarySystem();
  for (const id of ["P", "Q", "R", "S"]) {
    b.defineBoundary(id, { handles });
  }
  b.defineBoundary("Y");
  b.defineBoundary("M", { parents: ["P", "Q", "R"], handles, nativeRelations: ["Q"] });
  b.defineBoundary("N", { parents: ["P", "S"], handles });
  b.defineBoundary("V", { parents: ["Q", "R"], handles });
  b.defineMeet("P", "Q", "M");
  b.registerCover("P", ["M"]);
  const old = b.clone();
  for (const id of old.nonEmptyBoundaries()) {
    old.refines(id, "P");
  }
  // What the copy does not hold: a meet, which puts V below M, a cover, and one more cover counted.
  b.defineMeet("Q", "R", "M");
  b.registerCover("P", ["P"]);
  b.withdrawCover(b.registerCover("P", ["P"]));
  // The registered meet puts X below M, and so below R; W is not below N yet.
  b.defineBoundary("X", { parents: ["P", "Q"], handles });
  b.defineBoundary("W", { parents: ["P", "S"], handles });
  b.declareDisjoint("M", "Y");
  // These reads fill the up-set cache.
  for (const id of b.nonEmptyBoundaries()) {
    b.refines(id, "P");
  }
  return { b, old, state: b.state };
}

/** What the registry answers of the boundaries it defines. */
function facts(b: BoundarySystem): string {
  const ids = b.nonEmptyBoundaries();
  const meet = (x: string, y: string): unknown => {
    try {
      return b.meetStatus(x, y);
    } catch (error) {
      return guardOf(error);
    }
  };
  return JSON.stringify([
    b.version, ids, b.registeredCovers(), ids.map((x) => b.handlesOf(x)),
    ids.map((x) => ids.map((y) => [b.refines(x, y), meet(x, y), b.hasNativeRelation(x, y)])),
  ]);
}

/**
 * After a call that was cut off: a state the registry was in before has the contents it had, no answer
 * is left over from other contents, and a restore has changed nothing.
 */
function assertNoOtherContents(name: string, { b, state }: ReturnType<typeof cutCase>, before: string): void {
  // The copy has no up-set cache yet, so the two agree only when the cache is that of the contents.
  const after = facts(b);
  assert.equal(after, facts(b.clone()), name);
  if (name === "restore") {
    assert.equal(b.state, state, name);
  }
  if (b.state === state) {
    assert.equal(after, before, name);
    assert.equal(b.registerCover("P", ["M"]), "cover4", name);
  }
}

function test_a_call_cut_off_leaves_no_other_contents_under_a_state(): void {
  // An edit or a restore that does not end, here for want of stack, leaves every state the contents it had.
  const before = facts(cutCase().b);
  const atOld = facts(cutCase().old);
  for (const [name, call] of Object.entries(CUT_CALLS)) {
    // Once with room to spare: Node compiles a function at its first call, for which the end of the stack has no room.
    const first = cutCase();
    call(first.b, first.old);
    const counts = { ended: 0, cutOff: 0 };
    for (let shift = 0; shift < 32; shift++) {
      const pool = Array.from({ length: 48 }, cutCase);
      const thrown = atTheEndOfTheStack(pool.map(({ b, old }) => () => call(b, old)), shift);
      thrown.forEach((error, i) => {
        if (error === undefined) {
          counts.ended++;
          if (name === "restore") {
            assert.equal(facts(pool[i]!.b), atOld, name);
          }
          return;
        }
        assert.ok(error instanceof RangeError, `${name}: ${String(error)}`);
        counts.cutOff++;
        assertNoOtherContents(name, pool[i]!, before);
      });
    }
    // Not vacuous: calls were cut off and calls ended.
    assert.ok(counts.ended > 0 && counts.cutOff > 0, `${name}: ${JSON.stringify(counts)}`);
  }
}

/** Makes the call end at its k-th use of a built-in that writes a set or makes a state, and puts every built-in back. */
function cutAtWrite(call: () => void, k: number): unknown {
  const places = [[Map.prototype, "set"], [Map.prototype, "delete"], [Map.prototype, "clear"], [Set.prototype, "add"], [Object, "freeze"]] as const;
  type Method = (this: unknown, ...args: readonly unknown[]) => unknown;
  const own = places.map(([owner, name]) => Reflect.get(owner, name) as Method);
  const put = (methods: readonly Method[]) => places.forEach(([owner, name], i) => Object.assign(owner, { [name]: methods[i] }));
  let used = 0;
  try {
    put(own.map((method): Method => function (...args) {
      if (used++ === k) throw new RangeError("cut off");
      return Reflect.apply(method, this, args);
    }));
    call();
    return undefined;
  } catch (error) {
    return error;
  } finally {
    put(own);
  }
}

function test_a_call_cut_off_at_any_write_leaves_no_other_contents_under_a_state(): void {
  // The end of the stack does not reach every write, so here each write in turn ends the call.
  const before = facts(cutCase().b);
  for (const [name, call] of Object.entries(CUT_CALLS)) {
    let k = 0;
    for (let at = cutCase(), error; (error = cutAtWrite(() => call(at.b, at.old), k)) !== undefined; at = cutCase(), k++) {
      assert.ok(error instanceof RangeError, `${name}: ${String(error)}`);
      assertNoOtherContents(name, at, before);
    }
    assert.ok(k > 3, `${name} was cut off ${k} times`);
  }
}

function test_a_call_cut_off_at_any_write_leaves_no_closure_of_other_covers(): void {
  // The meet ⊥_B of Q and V makes {O} a cover of V, by Meet-Stability of {P, Q} ▷ T. It is two writes, and a
  // call cut off between them has made the first.
  const start = (): BoundarySystem => {
    const b = new BoundarySystem();
    b.defineBoundary("T");
    for (const id of ["P", "Q", "V"]) b.defineBoundary(id, { parents: ["T"] });
    b.defineBoundary("O", { parents: ["P", "V"] });
    b.registerCover("T", ["P", "Q"]);
    assert.deepEqual(b.witnessedCoversOf("V"), [["V"]]);
    return b;
  };
  let changed = 0;
  for (let k = 0, b = start(); cutAtWrite(() => b.defineMeet("Q", "V", BOT_BOUNDARY), k) !== undefined; b = start(), k++) {
    const covers = b.witnessedCoversOf("V");
    assert.deepEqual(covers, b.clone().witnessedCoversOf("V"), `cut off at write ${k}`);
    if (covers.length > 1) changed++;
  }
  // Not vacuous: a call was cut off after it had changed the covers.
  assert.ok(changed > 0);
}

function test_a_copy_shares_no_set_with_the_registry_it_copies(): void {
  const restored = (b: BoundarySystem): BoundarySystem => {
    const c = new BoundarySystem();
    c.restore(b);
    return c;
  };
  for (const way of [(b: BoundarySystem) => b.clone(), restored]) {
    const b = registry();
    const c = way(b);
    // One name, declared on each side after the copy, with other contents.
    b.defineBoundary("Z", { parents: ["P"], nativeRelations: ["S"], handles: [] });
    c.defineBoundary("Z", { parents: ["R"], nativeRelations: ["T"], handles: [{ id: "0", criterion: "I_R(0)", kind: "structural" }] });
    const seen = (x: BoundarySystem) => [x.refines("Z", "P"), x.refines("Z", "R"), x.hasNativeRelation("Z", "S"), x.hasNativeRelation("Z", "T"), x.handlesOf("Z").length];
    assert.deepEqual(seen(b), [true, false, true, false, 0]);
    assert.deepEqual(seen(c), [false, true, false, true, 1]);
  }
}

function test_changing_an_answer_on_covers_changes_no_later_answer(): void {
  const b = registry();
  const answers = () => structuredClone([b.registeredCovers(), b.witnessedCoversOf("K")]);
  const before = answers();
  for (const cells of [...b.registeredCovers().map((cover) => cover.cells), ...b.witnessedCoversOf("K")]) {
    (cells as string[]).length = 0;
  }
  assert.deepEqual(answers(), before);
}

function test_restore_replaces_what_the_registry_held_under_the_same_names(): void {
  // Every boundary of the snapshot is defined here too, with other parents, relations and handles.
  const b = new BoundarySystem();
  for (const id of IDS) {
    b.defineBoundary(id, { parents: id === "P" ? [] : ["P"], nativeRelations: ["Invertible"], handles: [{ id: "1", criterion: "I(1)", kind: "structural" }] });
  }
  b.registerCover("P", ["Q"]);
  const snapshot = registry();
  const before = view(snapshot);
  b.restore(snapshot);
  assert.deepEqual(view(b), before);
  assert.deepEqual(view(snapshot), before);
}

function test_a_registry_copies_itself_and_not_what_a_subclass_answers_from_clone(): void {
  const other = new BoundarySystem();
  class Odd extends BoundarySystem {
    override clone(): BoundarySystem {
      return other;
    }
  }
  const odd = new Odd();
  for (const b of [other, odd]) {
    for (const id of ["a", "b"]) b.defineBoundary(id);
    b.defineBoundary("m", { parents: ["a", "b"] });
  }
  // A meet is judged on a copy of the registry it is for, and the other registry gets none.
  odd.defineMeet("a", "b", "m");
  for (const b of [other, odd]) {
    b.defineBoundary("x", { parents: ["a", "b"] });
  }
  assert.equal(odd.refines("x", "m"), true);
  assert.equal(other.refines("x", "m"), false);
  // A restore puts back the snapshot itself, and shares nothing with either registry.
  const b = new BoundarySystem();
  b.restore(odd);
  assert.equal(b.state, odd.state);
  assert.equal(b.refines("x", "m"), true);
  for (const each of [other, odd]) {
    each.defineBoundary("late");
  }
  assert.ok(!b.nonEmptyBoundaries().includes("late"));
}

function test_a_call_reads_its_arguments_before_the_registry(): void {
  // A getter or an iterator of the caller's objects runs when the kernel copies them, which comes before the sync.
  type Use = (e: InquiryEngine, run: () => void) => unknown;
  const real = atom("A", [{ role: "r", handle: "0" }]);
  const item = (run: () => void): Item => Object.defineProperty({ ...real }, "kind", { enumerable: true, get: () => { run(); return real.kind; } }) as Item;
  const auth = (run: () => void): HandleAuth => ({ get handle() { run(); return "0"; }, criterion: "c" });
  const ground = (run: () => void): GroundDependency => ({ boundary: "h", polarity: "+", get item() { run(); return real; } });
  function* listed<T>(run: () => void, ...list: readonly T[]): Generator<T> { run(); yield* list; }
  const uses: readonly (readonly [string, string | undefined, Use])[] = [
    ["observePositive, item", "observe-positive", (e, run) => e.observePositive("h", item(run), "o", { handle: "0", criterion: "c" })],
    ["observeNegative, item", "observe-negative", (e, run) => e.observeNegative("h", item(run), "o", { handle: "0", criterion: "c" })],
    ["observePositive, authentication", "observe-positive", (e, run) => e.observePositive("h", real, "o", auth(run))],
    ["observeNegative, authentication", "observe-negative", (e, run) => e.observeNegative("h", real, "o", auth(run))],
    ["handleOutsideEveryDomain, item", undefined, (e, run) => e.handleOutsideEveryDomain(item(run), [])],
    ["handleOutsideEveryDomain, item of a ground", undefined, (e, run) => e.handleOutsideEveryDomain(real, [ground(run)])],
    ["handleOutsideEveryDomain, inside the item of a ground", undefined, (e, run) => e.handleOutsideEveryDomain(real, [{ boundary: "h", polarity: "+", item: item(run) }])],
    ["undeclaredBoundary, item", undefined, (e, run) => e.undeclaredBoundary([item(run)])],
    ["undeclaredBoundary, list", undefined, (e, run) => e.undeclaredBoundary(listed(run, real) as unknown as readonly Item[])],
    ["isReflectionWellScopedAtStage, item", undefined, (e, run) => e.isReflectionWellScopedAtStage(0, "h", item(run))],
  ];
  for (const [name, kind, use] of uses) {
    const b = new BoundarySystem();
    const old = b.clone();
    b.defineBoundary("h", { handles: [{ id: "0", criterion: "c", kind: "structural" }] });
    // The answer is the one without a getter, and an edit made there is a stage of its own, before the call's.
    const plain = use(new InquiryEngine(b.clone()), () => {});
    const e = new InquiryEngine(b);
    let ran = 0;
    assert.deepEqual(use(e, () => { if (ran++ === 0) b.defineBoundary("q"); }), plain, name);
    assert.ok(ran > 0, name);
    assert.deepEqual(e.transitionEntries.map((x) => x.kinds[0]), ["declare-boundary", ...(kind === undefined ? [] : [kind])], name);
    // A registry put back there is refused, with nothing recorded and no answer given.
    const now = b.clone();
    ran = 0;
    const again = new InquiryEngine(b);
    assert.deepEqual(read(() => use(again, () => { if (ran++ === 0) b.restore(old); })), behind, name);
    b.restore(now);
    assert.equal(again.stage, 0, name);
  }
}

function test_a_handle_filter_that_changes_the_registry_is_refused(): void {
  const refused = (id: string) => ({ refused: "G73", message: `The handle filter of "${id}" changed the boundary system while the boundary was being declared.` });
  const h = { id: "0", criterion: "c", kind: "structural" } as const;
  // The filter declares the boundary itself, below m1, and a theorem is recorded on it: the outer
  // declaration does not give it other parents.
  const { b, old, e, theoremOn } = meetUnderATheorem();
  b.defineBoundary("q", { handles: [h] });
  b.defineBoundary("r", { handles: [h] });
  let admitted: boolean | undefined;
  assert.deepEqual(read(() => b.defineBoundary("z", { parents: ["q"], handleFilter: () => {
    b.defineBoundary("z", { parents: ["m1"] });
    admitted = theoremOn("z", "th");
    return true;
  } })), refused("z"));
  assert.equal(admitted, true);
  assert.equal(b.refines("z", "m1"), true);
  assert.equal(b.refines("z", "q"), false);
  assert.equal(e.evaluate([AB]).localStatus("z", AB), "Grounded");
  // The filter declares the two parents disjoint after they were checked, or puts the registry back.
  const { version } = b;
  assert.deepEqual(read(() => b.defineBoundary("w", { parents: ["q", "r"], handleFilter: () => { b.declareDisjoint("q", "r"); return true; } })), refused("w"));
  assert.equal(b.version, version + 1);
  assert.equal(b.nonEmptyBoundaries().includes("w"), false);
  const now = b.clone();
  assert.deepEqual(read(() => b.defineBoundary("w", { parents: ["q"], handleFilter: () => { b.restore(old); return true; } })), refused("w"));
  b.restore(now);
  // As many edits as before, on another history.
  const again = (): boolean => {
    b.restore(old);
    while (b.version < now.version) b.defineBoundary(`s${b.version}`);
    return true;
  };
  assert.deepEqual(read(() => b.defineBoundary("w", { parents: ["q"], handleFilter: again })), refused("w"));
  assert.equal(b.version, now.version);
  b.restore(now);
  // A filter that only reads, and one that leaves the registry in the state it found, are heard.
  b.defineBoundary("w", { parents: ["q"], handleFilter: ({ id }) => b.getHandle("q", id) !== undefined && e.stage > 0 });
  assert.deepEqual(b.handlesOf("w").map(({ id }) => id), ["0"]);
  b.defineBoundary("w2", { parents: ["q"], handleFilter: () => { const here = b.clone(); b.restore(old); b.restore(here); return false; } });
  assert.deepEqual(b.handlesOf("w2"), []);
}

/** A sequence of numbers in [0, 1) that its seed fixes. */
function numbers(seed: number): () => number {
  let s = seed;
  return () => (s = (s * 1664525 + 1013904223) >>> 0) / 2 ** 32;
}

function test_no_read_that_succeeds_has_lost_what_an_earlier_one_held(): void {
  // Random edits, snapshots, restores and reads on one registry. The model keeps the identity of
  // each edit beside the registry: a read is refused exactly when the edits behind the state last
  // read are not the first edits behind the present one, and one that succeeds finds every
  // refinement and every registered meet that the last one held.
  const counts = { kept: 0, refused: 0, sameVersion: 0 };
  const held = (b: BoundarySystem): Set<string> => {
    const ids = b.nonEmptyBoundaries();
    const meet = (x: string, y: string): string | undefined => { const m = read(() => b.meetStatus(x, y)) as { kind?: string; meet?: string }; return m.kind === "overlap" ? `${x}^${y}=${m.meet}` : undefined; };
    return new Set(ids.flatMap((x) => ids.flatMap((y) => [b.refines(x, y) ? `${x}<${y}` : undefined, meet(x, y)])).filter((f) => f !== undefined));
  };
  for (let seed = 1; seed <= 150; seed++) {
    const next = numbers(seed * 7919);
    const pick = <T>(list: readonly T[]): T => list[Math.floor(next() * list.length)] as T;
    const b = new BoundarySystem();
    for (const id of ["a", "b"]) b.defineBoundary(id);
    for (const id of ["m", "n", "x"]) b.defineBoundary(id, { parents: ["a", "b"] });
    let made: readonly number[] = [];
    let fresh = 0;
    const snapshots = [{ system: b.clone(), made }];
    const e = new InquiryEngine(b);
    let last = { made, held: held(b) };
    for (let step = 0; step < 20; step++) {
      const move = next();
      if (move < 0.35) {
        const { version } = b;
        read(() => (next() < 0.5 ? b.defineMeet("a", "b", pick(["m", "n", "x"])) : b.defineBoundary(`d${++fresh}`, { parents: [pick(b.nonEmptyBoundaries())] })));
        if (b.version !== version) made = [...made, ++fresh];
      } else if (move < 0.5) {
        snapshots.push({ system: b.clone(), made });
      } else if (move < 0.7) {
        const to = pick(snapshots);
        b.restore(to.system);
        made = to.made;
      } else {
        const lawful = last.made.every((edit, i) => made[i] === edit);
        const answer = read(() => e.stage);
        assert.deepEqual(typeof answer === "number" ? "read" : answer, lawful ? "read" : behind, `seed ${seed}, step ${step}`);
        if (lawful) {
          const now = held(b);
          assert.deepEqual([...last.held].filter((fact) => !now.has(fact)), [], `seed ${seed}, step ${step}`);
          last = { made, held: now };
          counts.kept++;
        } else {
          counts.refused++;
          if (made.length === last.made.length) counts.sameVersion++;
        }
      }
    }
  }
  // Not vacuous: reads of each kind occur, and refusals where only the version agrees.
  assert.ok(counts.kept > 100 && counts.refused > 100 && counts.sameVersion > 20, JSON.stringify(counts));
}

test("restore puts every reader back", test_restore_puts_every_reader_back);
test("restore drops a meet the snapshot does not register", test_restore_drops_a_meet_the_snapshot_does_not_register);
test("restore puts the version, the edit log and the cover counter back",test_restore_puts_the_version_the_edit_log_and_the_cover_counter_back);
test("restore from a registry that is no clone takes its edit log", test_restore_from_a_registry_that_is_no_clone_takes_its_edit_log);
test("restoring a registry to itself changes nothing", test_restoring_a_registry_to_itself_changes_nothing);
test("an inquiry holding the registry reads the restored state", test_an_inquiry_holding_the_registry_reads_the_restored_state);
test("a state is frozen, and no two edits make the same one", test_a_state_is_frozen_and_no_two_edits_make_the_same_one);
test("an inquiry refuses a registry put back behind the state it read", test_an_inquiry_refuses_a_registry_put_back_behind_the_state_it_read);
test("an inquiry reads on from a snapshot made past the state it read", test_an_inquiry_reads_on_from_a_snapshot_made_past_the_state_it_read);
test("a restore that fails changes nothing", test_a_restore_that_fails_changes_nothing);
test("a call cut off leaves no other contents under a state", test_a_call_cut_off_leaves_no_other_contents_under_a_state);
test("a call cut off at any write leaves no other contents under a state", test_a_call_cut_off_at_any_write_leaves_no_other_contents_under_a_state);
test("a call cut off at any write leaves no closure of other covers", test_a_call_cut_off_at_any_write_leaves_no_closure_of_other_covers);
test("a copy shares no set with the registry it copies", test_a_copy_shares_no_set_with_the_registry_it_copies);
test("changing an answer on covers changes no later answer", test_changing_an_answer_on_covers_changes_no_later_answer);
test("restore replaces what the registry held under the same names", test_restore_replaces_what_the_registry_held_under_the_same_names);
test("a registry copies itself and not what a subclass answers from clone", test_a_registry_copies_itself_and_not_what_a_subclass_answers_from_clone);
test("a call reads its arguments before the registry", test_a_call_reads_its_arguments_before_the_registry);
test("a handle filter that changes the registry is refused", test_a_handle_filter_that_changes_the_registry_is_refused);
test("no read that succeeds has lost what an earlier one held", test_no_read_that_succeeds_has_lost_what_an_earlier_one_held);
