import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem } from "../src/boundary.ts";
import { andAll, EvaluationSnapshot, InquiryEngine, isWellFoundedGraph, orAll, type RecordedRefinement } from "../src/engine.ts";
import { and, atom, bottom, exists, forall, implies, itemKey, or, refl, type Item } from "../src/syntax.ts";

const P = atom("P");
const Q = atom("Q");

/** A map that counts the lookups of each node, to show that shared sub-derivations are checked once. */
class CountingMap extends Map<string, readonly string[]> {
  readonly gets = new Map<string, number>();

  override get(key: string): readonly string[] | undefined {
    this.gets.set(key, (this.gets.get(key) ?? 0) + 1);
    return super.get(key);
  }
}

function test_well_founded_graph_leaves_cycles_and_shared_nodes(): void {
  assert.equal(isWellFoundedGraph(new Map([["A", ["D"]]]), new Set(["D"]), "A"), true);
  assert.equal(isWellFoundedGraph(new Map([["A", ["D"]]]), new Set(), "A"), false);
  // An empty dependency list is a leaf: it holds exactly when the leaf is active.
  assert.equal(isWellFoundedGraph(new Map([["A", []]]), new Set(), "A"), false);
  assert.equal(isWellFoundedGraph(new Map([["A", []]]), new Set(["A"]), "A"), true);
  assert.equal(isWellFoundedGraph(new Map([["A", ["B"]], ["B", ["A"]]]), new Set(), "A"), false);
  // A diamond: E is reached through B and through C, and is verified once.
  const diamond = new CountingMap([
    ["A", ["B", "C"]],
    ["B", ["E"]],
    ["C", ["E"]],
    ["E", ["D"]],
  ]);
  assert.equal(isWellFoundedGraph(diamond, new Set(["D"]), "A"), true);
  assert.equal(diamond.gets.get("E"), 1);
}

function test_snapshot_queries_outside_the_universe(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w");
  const snap = e.evaluate();
  const off = atom("Off");
  assert.equal(snap.universe().some((it) => itemKey(it) === itemKey(off)), false);
  for (const [boundary, item] of [
    ["B", off],
    ["Nowhere", P],
    [BOT_BOUNDARY, P],
  ] as const) {
    assert.equal(snap.localStatus(boundary, item), "Open");
    assert.deepEqual(snap.allGrounds(boundary, "+", item), []);
    assert.deepEqual(snap.liveGrounds(boundary, "+", item), []);
    assert.equal(snap.authorityOf(boundary, "+", item), null);
    assert.equal(snap.isLive(boundary, "+", item), false);
    assert.equal(snap.hasRecord(boundary, "+", item), false);
    assert.equal(snap.isCollided(boundary, item), false);
    assert.equal(snap.isObstructed(boundary, item), false);
  }
  assert.equal(snap.localStatus("B", P), "Grounded");
}

function test_snapshot_built_without_obligations_reports_none(): void {
  const report = {
    boundaries: [],
    universe: [],
    rec: [new Uint8Array(0), new Uint8Array(0)],
    live: [new Uint8Array(0), new Uint8Array(0)],
    coll: new Uint8Array(0),
    obs: new Uint8Array(0),
    entries: [],
    liveEntryIds: new Set<string>(),
  } as const;
  const empty = new EvaluationSnapshot(report);
  assert.deepEqual(empty.refinementObligations(), []);
  assert.deepEqual(empty.overlapObligations(), []);
  assert.deepEqual(empty.coverObligations(), []);
  assert.deepEqual(empty.revisionObligations(), []);
  assert.equal(empty.isCollisionFree(), true);
  const Px = atom("P", [{ role: "subject", handle: "x" }]);
  const universal = forall("x", "B", Px);
  assert.deepEqual(empty.standingObligations(), []);
  assert.deepEqual(empty.narrowingProvenanceOf("B1", forall("x", "B1", Px)), []);
  // Given a standing function and no records, a snapshot has no record to ask it about: the
  // function is called once per record, so it is never called and no obligation is reported.
  const asked: RecordedRefinement[] = [];
  const standingOnly = new EvaluationSnapshot(report, {
    standing: (r) => {
      asked.push(r);
      return [];
    },
  });
  assert.deepEqual(standingOnly.standingObligations(), []);
  assert.deepEqual(asked, []);
  // Given the records of refinements and nothing else, a snapshot reports each record's narrowing
  // provenance with no standing and no M1(iv) obligation. The slot of a record is (B', u[B']): the
  // domain of a ∀ is replaced by B', and any other universal is kept as it is.
  const record = (originalUniversal: Item): RecordedRefinement => ({
    fromBoundary: "B",
    toBoundary: "B1",
    originalUniversal,
    targetRelation: "P",
    criterionItem: atom("Q", [{ role: "subject", handle: "x" }]),
    criterionVariable: "x",
  });
  const some = exists("x", "B", Px);
  const recordsOnly = new EvaluationSnapshot(report, { refinements: [record(universal), record(some)] });
  assert.deepEqual(recordsOnly.standingObligations(), []);
  const Py = atom("P", [{ role: "subject", handle: "y" }]);
  assert.deepEqual(recordsOnly.narrowingProvenanceOf("B1", forall("y", "B1", Py)), [
    { request: record(universal), standing: [], kept: [] },
  ]);
  assert.deepEqual(recordsOnly.narrowingProvenanceOf("B1", universal), []);
  assert.deepEqual(recordsOnly.narrowingProvenanceOf("B1", some), [{ request: record(some), standing: [], kept: [] }]);
  assert.deepEqual(recordsOnly.narrowingProvenanceOf("B1", exists("x", "B1", Px)), []);
  // Given a function of the revision obligations, a snapshot asks it once per record, at the first
  // read, and answers every later read from what it gave, in the order of the records.
  const kept: RecordedRefinement[] = [];
  const records = [record(universal), record(some)];
  const withKept = new EvaluationSnapshot(report, {
    refinements: records,
    kept: (r) => {
      kept.push(r);
      return [{ fromBoundary: r.fromBoundary, toBoundary: r.toBoundary, handle: r.originalUniversal.kind, criterionKey: "k" }];
    },
  });
  assert.deepEqual(kept, []);
  assert.deepEqual(withKept.narrowingProvenanceOf("B1", some).map((x) => x.kept.map((o) => o.handle)), [["exists"]]);
  assert.deepEqual(kept, [records[1]]);
  const obligations = withKept.refinementObligations();
  assert.deepEqual(obligations.map((o) => o.handle), ["forall", "exists"]);
  assert.deepEqual(kept, [records[1], records[0]]);
  assert.equal(withKept.refinementObligations()[0], obligations[0]);
  assert.equal(withKept.narrowingProvenanceOf("B1", some)[0]?.kept[0], obligations[1]);
  assert.equal(kept.length, 2);
}

function test_every_transition_stages_a_pending_declare_first(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B1", { parents: ["B"] });
  b.defineBoundary("B2", { parents: ["B"] });
  const e = new InquiryEngine(b);
  const log = (): readonly string[] => e.transitionLog;

  b.defineBoundary("D1");
  assert.deepEqual(log(), ["Σ1:Declare(boundaries)"]);

  b.defineBoundary("D2");
  e.recordTheorem("B", "+", P, "t1");
  assert.deepEqual(log().slice(1), ["Σ2:Declare(boundaries)", `Σ3:Theorem+(B, ${itemKey(P)}, t1)`]);

  e.observePositive("B", Q, "w1");
  b.defineBoundary("D3");
  assert.equal(e.retract("w1"), true);
  assert.deepEqual(log().slice(3), [`Σ4:Observe+(B, ${itemKey(Q)}, w1)`, "Σ5:Declare(boundaries)", "Σ6:Retract(w1)"]);

  b.defineBoundary("D4");
  assert.equal(e.addIncompatibility("B", P, Q), "c1");
  assert.deepEqual(log().slice(6), ["Σ7:Declare(boundaries)", `Σ8:Constrain(${itemKey(P)} ⊥_B ${itemKey(Q)})`]);

  b.defineBoundary("D5");
  assert.equal(e.addStructuralCollapse("B", Q), "c2");
  assert.deepEqual(log().slice(8), ["Σ9:Declare(boundaries)", `Σ10:Collapse(B ⊓ [${itemKey(Q)}] = ⊥_B)`]);

  b.defineBoundary("D6");
  assert.equal(e.witnessCover("B", ["B1", "B2"]), "c3");
  assert.deepEqual(log().slice(10), ["Σ11:Declare(boundaries)", "Σ12:WitnessCover({B1, B2} ▷ B)"]);

  b.defineBoundary("D7");
  assert.equal(e.closeDomain("B"), "c4");
  assert.deepEqual(log().slice(12), ["Σ13:Declare(boundaries)", "Σ14:CloseDomain(B)"]);

  b.defineBoundary("D8");
  assert.equal(e.withdraw("c1"), true);
  assert.deepEqual(log().slice(14), ["Σ15:Declare(boundaries)", "Σ16:Withdraw(c1)"]);

  b.defineBoundary("D9");
  const slot = forall("x", "B", P);
  assert.equal(e.closeSlot("B", slot), "c5");
  assert.deepEqual(log().slice(16), ["Σ17:Declare(boundaries)", `Σ18:CloseSlot(B, ${itemKey(slot)})`]);

  b.defineBoundary("D10");
  assert.equal(e.evaluateAtStage(19).localStatus("B", P), "Grounded");
  assert.equal(e.stage, 19);
  assert.equal(log().length, 19);
}

function test_failed_retract_leaves_the_stage(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w");
  assert.equal(e.retract("absent"), false);
  assert.equal(e.stage, 1);
  assert.equal(e.transitionLog.length, 1);
}

function test_a_refused_theorem_stages_a_pending_declare_first(): void {
  // audit-boundary-sync-reads: a theorem refused for an unknown boundary reads the boundary system,
  // so it applies the pending Declare first, as an observation refused so does; a later edit is a
  // Declare of its own.
  const refusals = [
    (e: InquiryEngine) => e.recordTheorem("Nowhere", "+", P, "t"),
    (e: InquiryEngine) => e.observePositive("Nowhere", P, "w"),
  ];
  for (const refuse of refusals) {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    const e = new InquiryEngine(b);
    b.defineBoundary("D1");
    assert.throws(() => refuse(e), /Unknown boundary "Nowhere"/);
    b.defineBoundary("D2");
    assert.deepEqual(e.transitionLog, ["Σ1:Declare(boundaries)", "Σ2:Declare(boundaries)"]);
  }
}

function test_an_observation_refused_on_bottom_stages_a_pending_declare_first(): void {
  // audit-boundary-sync-reads: Observe± applies the pending Declare before it refuses ⊥_B or a
  // positive witness of ⊥, as recordTheorem does above, so a later edit is a Declare of its own.
  const refusals: readonly [(e: InquiryEngine) => void, RegExp][] = [
    [(e) => e.observePositive(BOT_BOUNDARY, P, "w"), /Non-Witnessing Law violation/],
    [(e) => e.observePositive("B", bottom(), "w"), /Unsatisfiable item "⊥"/],
    [(e) => e.observeNegative(BOT_BOUNDARY, P, "n"), /Cannot record base observation on "⊥_B"/],
  ];
  for (const [refuse, reason] of refusals) {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    const e = new InquiryEngine(b);
    b.defineBoundary("D1");
    assert.throws(() => refuse(e), reason);
    b.defineBoundary("D2");
    assert.deepEqual(e.transitionLog, ["Σ1:Declare(boundaries)", "Σ2:Declare(boundaries)"]);
  }
}

function test_transitions_refuse_bottom_and_unknown_boundaries(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  assert.throws(() => e.observeNegative(BOT_BOUNDARY, P, "n1"), /Cannot record base observation on "⊥_B"/);
  assert.throws(() => e.recordTheorem(BOT_BOUNDARY, "+", P, "t1"), /Non-Witnessing Law violation/);
  assert.throws(() => e.recordTheorem(BOT_BOUNDARY, "-", P, "t2"), /Cannot record theorem on "⊥_B"/);
  assert.throws(() => e.recordTheorem("B", "+", bottom(), "t3"), /admits no positive witness on non-empty boundary "B"/);
  assert.throws(() => e.recordTheorem("Nowhere", "+", P, "t4"), /Unknown boundary "Nowhere"/);
  assert.throws(() => e.addIncompatibility(BOT_BOUNDARY, P, Q), /Cannot add material incompatibility on "⊥_B"/);
  assert.throws(() => e.addIncompatibility("Nowhere", P, Q), /Unknown boundary "Nowhere"/);
  assert.throws(() => e.addStructuralCollapse(BOT_BOUNDARY, P), /Cannot add structural collapse on "⊥_B"/);
  assert.throws(() => e.addStructuralCollapse("Nowhere", P), /Unknown boundary "Nowhere"/);
  e.observePositive("B", P, "w1");
  // The boundary is checked before the identifier.
  assert.throws(() => e.observePositive("Nowhere", Q, "w1"), /Unknown boundary "Nowhere"/);
  assert.equal(e.stage, 1);
  // A negative theorem may conclude ⊥.
  e.recordTheorem("B", "-", bottom(), "t5");
  assert.equal(e.stage, 2);
  assert.equal(e.evaluate().authorityOf("B", "-", bottom()), "Live");
}

function test_theorem_grounds_are_tracked(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const G = atom("G");
  e.recordTheorem("B", "+", Q, "t", [], [{ boundary: "B", polarity: "+", item: G }]);
  assert.equal(e.stage, 1);
  const keys = e.evaluate().universe().map(itemKey);
  assert.equal(keys.includes(itemKey(G)), true);
  assert.equal(e.evaluate().localStatus("B", Q), "Open");
}

function test_universe_lists_tracked_items_in_the_order_transitions_name_them(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.addStructuralCollapse("B", P);
  assert.deepEqual(e.evaluate().universe().map(itemKey), [itemKey(bottom()), itemKey(P), itemKey(implies(P, bottom()))]);
  assert.deepEqual(e.evaluateAtStage(0).universe().map(itemKey), [itemKey(bottom())]);
}

function test_cover_registered_on_the_boundary_system_cannot_reuse_a_constraint_id(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.addIncompatibility("B", P, Q, "k1");
  assert.equal(e.withdraw("k1"), true);
  b.registerCover("B", ["B"], "k1");
  assert.throws(() => e.evaluate(), /The cover "k1" registered on the boundary system reuses a constraint identifier/);
}

function test_constraint_identifiers_skip_used_ones(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  assert.equal(e.addIncompatibility("B", P, Q), "c1");
  assert.equal(e.addIncompatibility("B", Q, P, "c2"), "c2");
  assert.equal(e.addStructuralCollapse("B", P), "c3");
  assert.deepEqual(
    e.collapsesInForce().map((c) => c.id),
    ["c3"],
  );
}

function test_withdraw_removes_the_named_collapse(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const R = atom("R");
  e.addStructuralCollapse("B", P, "k1");
  e.addStructuralCollapse("B", Q, "k2");
  e.addStructuralCollapse("B", R, "k3");
  assert.deepEqual(
    e.collapsesInForce().map((c) => [c.id, c.boundary, itemKey(c.item)]),
    [
      ["k1", "B", itemKey(P)],
      ["k2", "B", itemKey(Q)],
      ["k3", "B", itemKey(R)],
    ],
  );
  assert.equal(e.withdraw("k2"), true);
  assert.deepEqual(
    e.collapsesInForce().map((c) => c.id),
    ["k1", "k3"],
  );
  assert.equal(e.constraintKind("k2"), undefined);
  assert.equal(e.evaluate([Q]).localStatus("B", Q), "Open");
  assert.equal(e.evaluate([R]).localStatus("B", R), "Excluded");
}

function test_reflection_scope_checks_the_stage_and_its_boundaries(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w1"); // Σ1
  b.defineBoundary("C"); // Σ2 on the next sync
  e.observePositive("B", Q, "w2"); // Σ3
  assert.equal(e.stage, 3);
  assert.equal(e.isReflectionWellScopedAtStage(0, "B", P), true);
  assert.equal(e.isReflectionWellScopedAtStage(3, "B", P), true);
  assert.equal(e.isReflectionWellScopedAtStage(3, "C", P), true);
  assert.equal(e.isReflectionWellScopedAtStage(1, "C", P), false);
  assert.equal(e.isReflectionWellScopedAtStage(4, "B", P), false);
  assert.equal(e.isReflectionWellScopedAtStage(-1, "B", P), false);
  assert.equal(e.isReflectionWellScopedAtStage(1.5, "B", P), false);
  assert.equal(e.isReflectionWellScopedAtStage(0, BOT_BOUNDARY, P), false);
  assert.equal(e.isReflectionWellScopedAtStage(0, "Nowhere", P), false);
  // Boundaries named inside the target item must exist at the stage as well.
  assert.equal(e.isReflectionWellScopedAtStage(3, "B", refl(0, "C", "+", P, 1)), true);
  assert.equal(e.isReflectionWellScopedAtStage(1, "B", refl(0, "C", "+", P, 0)), false);
}

function test_evaluate_at_stage_syncs_and_checks_the_stage(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  b.defineBoundary("C");
  // The pending Declare becomes stage 1 before the stage is checked.
  assert.equal(e.evaluateAtStage(1).localStatus("C", P), "Open");
  for (const bad of [1.5, -1, 2]) {
    assert.throws(() => e.evaluateAtStage(bad), /Invalid stage .*; expected integer in \[0, 1\]/);
  }
  assert.equal(e.evaluateAtStage(0).universe().every((it) => typeof it.kind === "string"), true);
  assert.equal(e.evaluate().universe().every((it) => typeof it.kind === "string"), true);
  assert.deepEqual(e.evaluate().universe().map(itemKey), [itemKey(bottom())]);
}

function test_and_all_and_or_all_fold_from_the_left(): void {
  const R = atom("R");
  assert.throws(() => andAll([]), /andAll requires at least one item/);
  assert.throws(() => orAll([]), /orAll requires at least one item/);
  assert.deepEqual(andAll([P]), P);
  assert.deepEqual(orAll([P]), P);
  assert.deepEqual(andAll([P, Q]), and(P, Q));
  assert.deepEqual(orAll([P, Q]), or(P, Q));
  assert.deepEqual(andAll([P, Q, R]), and(and(P, Q), R));
  assert.deepEqual(orAll([P, Q, R]), or(or(P, Q), R));
}

test("well-founded graph: leaves, cycles and shared nodes", test_well_founded_graph_leaves_cycles_and_shared_nodes);
test("snapshot queries outside the universe", test_snapshot_queries_outside_the_universe);
test("snapshot built without obligations reports none", test_snapshot_built_without_obligations_reports_none);
test("every transition stages a pending Declare first", test_every_transition_stages_a_pending_declare_first);
test("failed retract leaves the stage", test_failed_retract_leaves_the_stage);
test("a refused theorem stages a pending Declare first", test_a_refused_theorem_stages_a_pending_declare_first);
test(
  "an observation refused on ⊥_B stages a pending Declare first",
  test_an_observation_refused_on_bottom_stages_a_pending_declare_first,
);
test("transitions refuse ⊥_B and unknown boundaries", test_transitions_refuse_bottom_and_unknown_boundaries);
test("theorem grounds are tracked", test_theorem_grounds_are_tracked);
test(
  "universe lists tracked items in the order transitions name them",
  test_universe_lists_tracked_items_in_the_order_transitions_name_them,
);
test(
  "cover registered on the boundary system cannot reuse a constraint identifier",
  test_cover_registered_on_the_boundary_system_cannot_reuse_a_constraint_id,
);
test("constraint identifiers skip used ones", test_constraint_identifiers_skip_used_ones);
test("withdraw removes the named collapse", test_withdraw_removes_the_named_collapse);
test("reflection scope checks the stage and its boundaries", test_reflection_scope_checks_the_stage_and_its_boundaries);
test("evaluateAtStage syncs and checks the stage", test_evaluate_at_stage_syncs_and_checks_the_stage);
test("andAll and orAll fold from the left", test_and_all_and_or_all_fold_from_the_left);
