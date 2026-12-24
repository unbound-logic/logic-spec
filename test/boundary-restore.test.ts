// BoundarySystem.restore, with which the governed facade undoes a Declare the engine refuses
// (docs/records/2026-12-19-transition-rights.md): the registry is put back, in place, to the state
// of a snapshot clone() took, so that an inquiry holding it reads that state again. Every reader of
// the registry is compared with the snapshot's, after edits that change each field, and the
// version, the edit log, the cover counter and the up-set cache are checked on their own.

import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { guardOf } from "../src/guards.ts";

const IDS = ["P", "Q", "K", "K1", "K2", "A", "M", "R", "X", "Y", "Z"] as const;

/** A registry with parents, a disjoint pair, a meet and a second candidate, a cover, native relations and handles. */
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
  b.defineMeet("P", "Q", "M");
  assert.equal(b.registerCover("K", ["K1"]), "cover2");
  assert.equal(b.withdrawCover("cover1"), true);
}

function test_restore_puts_every_reader_back(): void {
  const b = registry();
  const before = view(b);
  const snapshot = b.clone();
  edit(b);
  // Every edit is seen, and the reads fill the up-set cache: A is now below M, the new meet of P and Q.
  const edited = view(b);
  assert.notDeepEqual(edited, before);
  assert.equal(b.refines("A", "M"), true);
  b.restore(snapshot);
  assert.deepEqual(view(b), before);
  assert.equal(b.refines("A", "M"), false);
  // The snapshot keeps its own state, and editing the restored registry leaves it as it was.
  assert.deepEqual(view(snapshot), before);
  edit(b);
  assert.deepEqual(view(b), edited);
  assert.deepEqual(view(snapshot), before);
}

function test_restore_drops_a_meet_the_snapshot_does_not_register(): void {
  // The edits above replace the meet of a pair the snapshot registers one for, which restore
  // overwrites; a meet of a pair the snapshot registers none for must be dropped. With it, A lies
  // below M by inference and P and Q meet in M; without it, P and Q have two candidate meets.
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
  const version = b.version;
  assert.equal(version, 13);
  edit(b);
  assert.equal(b.version, version + 5);
  b.restore(snapshot);
  assert.equal(b.version, version);
  assert.deepEqual(b.editsSince(version), []);
  // The next generated cover id is the one the snapshot would give, and the edit log counts from it.
  assert.equal(b.registerCover("K", ["K2"]), "cover2");
  assert.equal(b.version, version + 1);
  assert.deepEqual(b.editsSince(version), ["declare-cover"]);
  assert.deepEqual(b.editsSince(0), ["declare-cover"]);
}

function test_restore_from_a_registry_that_is_no_clone_takes_its_edit_log(): void {
  const a = new BoundarySystem();
  a.defineBoundary("X");
  a.defineBoundary("Y");
  a.declareDisjoint("X", "Y");
  const b = new BoundarySystem();
  b.defineBoundary("W");
  b.restore(a);
  assert.equal(b.version, 3);
  assert.deepEqual(b.editsSince(0), ["declare-boundary", "declare-boundary", "declare-disjointness"]);
  assert.deepEqual(b.editsSince(2), ["declare-disjointness"]);
  assert.deepEqual([...b.nonEmptyBoundaries()].sort(), [...a.nonEmptyBoundaries()].sort());
  assert.equal(b.nonEmptyBoundaries().includes("W"), false);
}

function test_restoring_a_registry_to_itself_changes_nothing(): void {
  const b = registry();
  edit(b);
  const before = view(b);
  const edits = b.editsSince(0);
  b.restore(b);
  assert.deepEqual(view(b), before);
  assert.deepEqual(b.editsSince(0), edits);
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

function test_changing_an_answer_on_covers_changes_no_later_answer(): void {
  const b = registry();
  const answers = () => structuredClone([b.registeredCovers(), b.witnessedCoversOf("K")]);
  const before = answers();
  for (const cells of [...b.registeredCovers().map((cover) => cover.cells), ...b.witnessedCoversOf("K")]) {
    (cells as string[]).length = 0;
  }
  assert.deepEqual(answers(), before);
}

test("restore puts every reader back", test_restore_puts_every_reader_back);
test("restore drops a meet the snapshot does not register", test_restore_drops_a_meet_the_snapshot_does_not_register);
test("restore puts the version, the edit log and the cover counter back",test_restore_puts_the_version_the_edit_log_and_the_cover_counter_back);
test("restore from a registry that is no clone takes its edit log", test_restore_from_a_registry_that_is_no_clone_takes_its_edit_log);
test("restoring a registry to itself changes nothing", test_restoring_a_registry_to_itself_changes_nothing);
test("an inquiry holding the registry reads the restored state", test_an_inquiry_holding_the_registry_reads_the_restored_state);
test("changing an answer on covers changes no later answer", test_changing_an_answer_on_covers_changes_no_later_answer);
