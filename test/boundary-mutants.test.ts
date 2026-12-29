import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";

// Behaviour of the boundary system (core.md §2 items 4-6) that the other suites leave open: each
// test pins a result, a refusal or a returned status, matching an error by the words that name the
// rule it enforces rather than by its whole text.

/** Each cover as its sorted cells joined, the list sorted: covers compared as sets of sets. */
function coverSet(covers: readonly (readonly string[])[]): string[] {
  return covers.map((c) => [...c].sort().join(",")).sort();
}

function test_reserved_names_and_redefinition_are_refused(): void {
  const b = new BoundarySystem();
  // ⊤_B and ⊥_B are reserved names, refused as such, not as names already taken.
  assert.throws(() => b.defineBoundary(TOP_BOUNDARY), /reserved/);
  assert.throws(() => b.defineBoundary(BOT_BOUNDARY), /reserved/);
  assert.throws(() => b.defineBoundary("⊥_B"), /reserved/);
  b.defineBoundary("A", { nativeRelations: ["R"] });
  assert.throws(() => b.defineBoundary("A", { parents: [BOT_BOUNDARY] }), /already defined/);
  assert.throws(() => b.defineBoundary("A"), /already defined/);
  assert.equal(b.hasNativeRelation("A", "R"), true);
  // ⊥_B is no parent of a non-empty boundary.
  assert.throws(() => b.defineBoundary("Under", { parents: [BOT_BOUNDARY] }), /as a parent/);
  assert.throws(() => b.defineBoundary("Under", { parents: ["A", BOT_BOUNDARY] }), /as a parent/);
  assert.throws(() => b.refines("Under", "A"), /Unknown boundary "Under"/);
}

function test_every_entry_point_refuses_an_undefined_boundary(): void {
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("B");
  b.defineBoundary("A1", { parents: ["A"] });
  const unknown = (name: string) => new RegExp(`Unknown boundary "${name}"`);

  assert.throws(() => b.defineBoundary("X", { parents: ["ghost"] }), unknown("ghost"));
  assert.throws(() => b.refines("X", "A"), unknown("X"));
  assert.throws(() => b.declareDisjoint("ghost", BOT_BOUNDARY), unknown("ghost"));
  assert.throws(() => b.declareDisjoint(BOT_BOUNDARY, "ghost"), unknown("ghost"));
  // defineMeet checks its pair, in order, before the meet's refinements.
  assert.throws(() => b.defineMeet("ghost1", "ghost2", "A"), unknown("ghost1"));
  assert.throws(() => b.defineMeet("A", "ghost", "B"), unknown("ghost"));
  assert.throws(() => b.defineMeet("A", "B", "ghost"), unknown("ghost"));
  assert.throws(() => b.refines("A", "ghost"), unknown("ghost"));
  assert.throws(() => b.refines(BOT_BOUNDARY, "ghost"), unknown("ghost"));
  assert.throws(() => b.meetStatus("ghost", BOT_BOUNDARY), unknown("ghost"));
  assert.throws(() => b.meetStatus(BOT_BOUNDARY, "ghost"), unknown("ghost"));
  assert.throws(() => b.nonEmptySubBoundaries("ghost"), unknown("ghost"));
  assert.throws(() => b.isAtomic("ghost"), unknown("ghost"));
  assert.throws(() => b.declaredParents("ghost"), unknown("ghost"));
  assert.throws(() => b.registerCover("ghost", []), unknown("ghost"));
  assert.throws(() => b.registerCover("A", ["ghost"]), unknown("ghost"));
  assert.throws(() => b.judgeCover("ghostT", ["ghostC"]), unknown("ghostT"));
  assert.throws(() => b.judgeCover("A", ["A", "ghost"]), unknown("ghost"));
  assert.throws(() => b.judgeCover(BOT_BOUNDARY, ["ghost"]), unknown("ghost"));
  assert.throws(() => b.witnessedCoversOf("ghost"), unknown("ghost"));
  assert.throws(() => b.isWitnessedCover("ghost", []), unknown("ghost"));
  assert.throws(() => b.isWitnessedCover("A", ["A1", "ghost"]), unknown("ghost"));
  assert.throws(() => b.isWitnessedCover(BOT_BOUNDARY, ["ghost"]), unknown("ghost"));
  assert.throws(() => b.handlesOf("ghost"), unknown("ghost"));
  assert.throws(() => b.getHandle("ghost", "h"), unknown("ghost"));
  assert.throws(() => b.isAdmissibleHandle("ghost", "h"), unknown("ghost"));
  assert.throws(() => b.hasNativeRelation("ghost", "R"), unknown("ghost"));
}

function test_native_relations_are_inherited_from_every_parent(): void {
  const b = new BoundarySystem();
  b.defineBoundary("P", { nativeRelations: ["R"] });
  b.defineBoundary("Q", { nativeRelations: ["S"] });
  b.defineBoundary("C", { parents: ["P", "Q"], nativeRelations: ["T"] });
  b.defineBoundary("D", { parents: ["C"] });
  for (const r of ["R", "S", "T"]) {
    assert.equal(b.hasNativeRelation("C", r), true);
    assert.equal(b.hasNativeRelation("D", r), true);
  }
  assert.equal(b.hasNativeRelation("P", "S"), false);
  assert.equal(b.hasNativeRelation("P", "T"), false);
  assert.equal(b.hasNativeRelation(TOP_BOUNDARY, "R"), false);
  // A boundary declared without native relations has only its parents'. The probes include the
  // placeholder that Stryker's ArrayDeclaration mutator writes into an empty array.
  b.defineBoundary("Plain");
  for (const r of ["R", "", "Stryker was here"]) {
    assert.equal(b.hasNativeRelation("Plain", r), false);
  }
}

function test_top_and_bottom_keep_empty_registries(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  for (const x of [TOP_BOUNDARY, BOT_BOUNDARY]) {
    assert.deepEqual(b.handlesOf(x), []);
    assert.equal(b.getHandle(x, "a"), undefined);
    assert.equal(b.isAdmissibleHandle(x, "a"), false);
    assert.equal(b.hasNativeRelation(x, "R"), false);
  }
  b.defineBoundary("A", { handles: [h("a")], nativeRelations: ["R"] });
  b.defineBoundary("A1", { parents: ["A"] });
  assert.deepEqual(b.handlesOf(TOP_BOUNDARY), [h("a")]);
  assert.deepEqual(b.getHandle(TOP_BOUNDARY, "a"), h("a"));
  assert.equal(b.isAdmissibleHandle(TOP_BOUNDARY, "a", "I(a)"), true);
  assert.deepEqual(b.handlesOf("A1"), [h("a")]);
  assert.deepEqual(b.handlesOf(BOT_BOUNDARY), []);
  assert.equal(b.getHandle(BOT_BOUNDARY, "a"), undefined);
  assert.equal(b.isAdmissibleHandle(BOT_BOUNDARY, "a"), false);
  assert.equal(b.hasNativeRelation(TOP_BOUNDARY, "R"), false);
  assert.equal(b.hasNativeRelation(BOT_BOUNDARY, "R"), false);
  assert.equal(b.refines("A1", "A"), true);
  const c = b.clone();
  assert.deepEqual(c.handlesOf(TOP_BOUNDARY), [h("a")]);
  assert.equal(c.hasNativeRelation(BOT_BOUNDARY, "R"), false);
}

function test_clone_keeps_meets_and_native_relations(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Lab", { nativeRelations: ["R"] });
  b.defineBoundary("Field");
  b.defineBoundary("X", { parents: ["Lab", "Field"] });
  b.defineBoundary("Y", { parents: ["Lab", "Field"] });
  b.defineBoundary("M", { parents: ["Lab", "Field"] });
  b.defineMeet("Lab", "Field", "M");
  const c = b.clone();
  assert.deepEqual(c.meetStatus("Lab", "Field"), { kind: "overlap", meet: "M" });
  assert.equal(c.refines("X", "M"), true);
  assert.equal(c.hasNativeRelation("Lab", "R"), true);
  assert.equal(c.hasNativeRelation("Y", "R"), true);
  assert.equal(c.version, b.version);
}

function test_disjointness_is_refused_for_the_rule_it_breaks(): void {
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("Sub", { parents: ["A"] });
  b.defineBoundary("B");
  b.defineBoundary("M", { parents: ["A", "B"] });
  b.defineMeet("A", "B", "M");
  b.defineBoundary("C");
  b.defineBoundary("D");

  assert.throws(() => b.declareDisjoint("A", "A"), /disjoint from itself/);
  assert.throws(() => b.declareDisjoint("Sub", "A"), /one refines the other/);
  assert.throws(() => b.declareDisjoint("A", "Sub"), /one refines the other/);
  assert.throws(() => b.declareDisjoint("A", "B"), /explicit non-empty meet "M"/);
  // ⊥_B is disjoint from every boundary, itself included.
  b.declareDisjoint(BOT_BOUNDARY, BOT_BOUNDARY);
  b.declareDisjoint("A", BOT_BOUNDARY);
  b.declareDisjoint(BOT_BOUNDARY, "A");
  b.defineMeet(BOT_BOUNDARY, BOT_BOUNDARY, BOT_BOUNDARY);
  b.defineMeet("C", BOT_BOUNDARY, BOT_BOUNDARY);
  // A pair whose registered meet is ⊥_B may be declared disjoint again.
  b.defineMeet("C", "D", BOT_BOUNDARY);
  b.declareDisjoint("C", "D");
  b.declareDisjoint("D", "C");
  assert.equal(b.meet("C", "D"), BOT_BOUNDARY);
}

function test_defined_meet_must_refine_both_and_a_refused_meet_restores_the_previous(): void {
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("B");
  b.defineBoundary("A1", { parents: ["A"] });
  assert.throws(() => b.defineMeet("A", "B", "A1"), /must refine both/);
  assert.throws(() => b.defineMeet("B", "A", "A1"), /must refine both/);
  assert.deepEqual(b.meetStatus("A", "B"), { kind: "unknown" });

  // Two maximal common sub-boundaries leave the meet ambiguous until M1 is registered; a refused
  // re-registration keeps M1, so the pair does not fall back to ambiguous.
  b.defineBoundary("M1", { parents: ["A", "B"] });
  b.defineBoundary("M1p", { parents: ["A", "B"] });
  b.defineBoundary("M2", { parents: ["M1"] });
  assert.throws(() => b.meetStatus("A", "B"), /Ambiguous meet/);
  b.defineMeet("A", "B", "M1");
  const version = b.version;
  assert.throws(() => b.defineMeet("A", "B", "M2"), /already registered as "M1"/);
  assert.deepEqual(b.meetStatus("A", "B"), { kind: "overlap", meet: "M1" });
  assert.equal(b.refines("M1p", "M1"), true);
  assert.equal(b.version, version);
}

function test_inferred_refinement_below_disjoint_boundaries_is_refused(): void {
  // Registering M as A ⊓ B puts X below M, and M is disjoint from Z, which X also refines.
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("B");
  b.defineBoundary("Z");
  b.defineBoundary("X", { parents: ["A", "B", "Z"] });
  b.defineBoundary("M", { parents: ["A", "B"] });
  b.declareDisjoint("M", "Z");
  assert.throws(() => b.defineMeet("A", "B", "M"), /"X" would lie below the disjoint boundaries "M" and "Z"/);
  // The refused meet is not kept: X and M stay two maximal common sub-boundaries of A and B.
  assert.equal(b.refines("X", "M"), false);
  assert.throws(() => b.meetStatus("A", "B"), /Ambiguous meet/);
}

function test_a_meet_that_would_put_a_declared_member_below_its_own_partner_is_refused_in_either_name_order(): void {
  // Registering Z as a ⊓ b would put the lower boundary, a common sub-boundary of a and b, below Z,
  // its own declared partner (core.md §2 item 4). Its name sorts before Z in one case and after it in
  // the other; the refusal names the pair in key order either way.
  const cases = [
    { lower: "X", pair: `"X" and "Z"` },
    { lower: "ZZ", pair: `"Z" and "ZZ"` },
  ];
  for (const { lower, pair } of cases) {
    const b = new BoundarySystem();
    b.defineBoundary("a");
    b.defineBoundary("b");
    b.defineBoundary(lower, { parents: ["a", "b"] });
    b.defineBoundary("Z", { parents: ["a", "b"] });
    b.declareDisjoint(lower, "Z");
    const version = b.version;
    assert.throws(() => b.defineMeet("a", "b", "Z"), {
      guard: "G29",
      message: `Cannot register "Z" as the meet of "a" and "b": "${lower}" would lie below the disjoint boundaries ${pair}.`,
    });
    // The refused meet is not kept.
    assert.equal(b.refines(lower, "Z"), false);
    assert.equal(b.version, version);
  }
}

function test_a_definition_under_both_members_of_a_declared_pair_is_refused_in_either_name_order(): void {
  // The parents come in one order, the declared member first; its name sorts before Z in one case
  // and after it in the other.
  for (const lower of ["X", "ZZ"]) {
    const b = new BoundarySystem();
    b.defineBoundary(lower);
    b.defineBoundary("Z");
    b.declareDisjoint(lower, "Z");
    assert.throws(() => b.defineBoundary("W", { parents: [lower, "Z"] }), {
      guard: "G27",
      message: /under disjoint parents/,
    });
  }
}

function test_a_disjoint_pair_of_top_and_bottom_blocks_no_meet(): void {
  // declareDisjoint admits ⊤_B with ⊥_B, and the up-set of ⊥_B holds both; the inferred-refinement
  // check of a later meet skips ⊥_B, the empty boundary, so the pair blocks no ordinary meet.
  const b = new BoundarySystem();
  b.declareDisjoint(TOP_BOUNDARY, BOT_BOUNDARY);
  b.defineBoundary("a");
  b.defineBoundary("c");
  b.defineBoundary("m", { parents: ["a", "c"] });
  b.defineMeet("a", "c", "m");
  assert.deepEqual(b.meetStatus("a", "c"), { kind: "overlap", meet: "m" });
}

function test_a_bottom_meet_with_bottom_stores_no_disjoint_pair(): void {
  // A stored pair of a and ⊥_B would refuse the definition as one under disjoint parents.
  for (const [x, y] of [["a", BOT_BOUNDARY], [BOT_BOUNDARY, "a"]] as const) {
    const b = new BoundarySystem();
    b.defineBoundary("a");
    b.defineMeet(x, y, BOT_BOUNDARY);
    assert.throws(() => b.defineBoundary("W", { parents: ["a", BOT_BOUNDARY] }), /as a parent/);
  }
}

function test_meets_infer_refinement_through_chained_meets(): void {
  // N = M ⊓ C is registered before M = A ⊓ B, so placing X below N needs M first.
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("B");
  b.defineBoundary("C");
  b.defineBoundary("M", { parents: ["A", "B"] });
  b.defineBoundary("N", { parents: ["M", "C"] });
  b.defineMeet("M", "C", "N");
  b.defineMeet("A", "B", "M");
  b.defineBoundary("X", { parents: ["A", "B", "C"] });
  assert.equal(b.refines("X", "M"), true);
  assert.equal(b.refines("X", "N"), true);
}

function test_a_boundary_with_no_parents_still_refines_top(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Root", { parents: [] });
  assert.equal(b.refines("Root", TOP_BOUNDARY), true);
  assert.equal(b.refines(TOP_BOUNDARY, "Root"), false);
  assert.deepEqual(b.meetStatus("Root", TOP_BOUNDARY), { kind: "overlap", meet: "Root" });
}

function test_bottom_has_no_sub_boundaries_and_one_empty_cover(): void {
  const b = new BoundarySystem();
  b.defineBoundary("A");
  assert.deepEqual(b.nonEmptySubBoundaries(BOT_BOUNDARY), []);
  assert.equal(b.isAtomic(BOT_BOUNDARY), false);
  assert.deepEqual(b.witnessedCoversOf(BOT_BOUNDARY), [[]]);
  assert.deepEqual(b.judgeCover(BOT_BOUNDARY, []), { kind: "valid" });
  assert.deepEqual(b.judgeCover(BOT_BOUNDARY, ["A"]), { kind: "valid" });
  const id = b.registerCover(BOT_BOUNDARY, []);
  assert.deepEqual(b.coverValidity(id), { kind: "valid" });
  assert.equal(b.isWitnessedCover(BOT_BOUNDARY, []), true);
  assert.equal(b.isWitnessedCover(BOT_BOUNDARY, [BOT_BOUNDARY]), true);
  assert.equal(b.isWitnessedCover(BOT_BOUNDARY, ["A"]), false);
  // A registered cover of ⊥_B witnesses nothing above it.
  assert.deepEqual(b.witnessedCoversOf("A"), [["A"]]);
}

function test_registered_covers_drop_bottom_cells_and_keep_identifiers_unique(): void {
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("C1", { parents: ["T"] });
  b.defineBoundary("C2", { parents: ["T"] });
  b.declareDisjoint("C1", "C2");
  assert.throws(() => b.registerCover("T", [BOT_BOUNDARY]), /Non-Vacuity/);

  const taken = b.registerCover("T", ["C1", BOT_BOUNDARY, "C2"], "cover1");
  assert.equal(taken, "cover1");
  assert.throws(() => b.registerCover("T", ["C1", "C2"], "cover1"), /already registered/);
  const fresh = b.registerCover("T", ["C2", "C1"]);
  assert.notEqual(fresh, taken);
  assert.deepEqual(
    b.registeredCovers().map((c) => [c.id, c.target, c.cells]),
    [
      ["cover1", "T", ["C1", "C2"]],
      [fresh, "T", ["C2", "C1"]],
    ],
  );
  assert.equal(b.isWitnessedCover("T", ["C2", BOT_BOUNDARY, "C1"]), true);
  assert.equal(b.isWitnessedCover("T", ["C1", BOT_BOUNDARY]), false);

  assert.throws(() => b.coverValidity("none"), /No registered cover "none"/);
  const version = b.version;
  assert.equal(b.withdrawCover("none"), false);
  assert.equal(b.version, version);
  assert.equal(b.withdrawCover(taken), true);
  assert.notEqual(b.version, version);
}

function test_every_change_takes_a_version_never_held_before(): void {
  // The engine stages the registry by comparing versions for equality, so a version that came back
  // to an earlier value would hide a change.
  const b = new BoundarySystem();
  const seen = new Set<number>([b.version]);
  const change = (f: () => unknown): void => {
    f();
    assert.equal(seen.has(b.version), false);
    seen.add(b.version);
  };
  change(() => b.defineBoundary("A"));
  change(() => b.defineBoundary("B"));
  change(() => b.declareDisjoint("A", "B"));
  change(() => b.defineBoundary("C"));
  change(() => b.defineBoundary("D"));
  change(() => b.defineMeet("C", "D", BOT_BOUNDARY));
  change(() => b.defineBoundary("E"));
  change(() => b.defineBoundary("E1", { parents: ["E"] }));
  change(() => b.defineMeet("E", "E1", "E1"));
  change(() => b.defineBoundary("F"));
  const id = b.registerCover("F", ["F"]);
  seen.add(b.version);
  change(() => b.withdrawCover(id));
  change(() => b.defineBoundary("G"));
}

function test_judging_a_cover_needs_its_ambiguous_meets(): void {
  // Lab ⊓ Field is ambiguous (X and Y), and Lab, a sub-boundary of Lab, overlaps no other cell.
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("Lab", { parents: ["T"] });
  b.defineBoundary("Field", { parents: ["T"] });
  b.defineBoundary("X", { parents: ["Lab", "Field"] });
  b.defineBoundary("Y", { parents: ["Lab", "Field"] });
  assert.throws(() => b.judgeCover("Lab", ["Field"]), /Ambiguous meet for "Field" and "Lab": candidates \[X, Y\]; judging the cover of "Lab"/);
  // A registered cover that needs the meet stops the closure, but an empty candidate cover is
  // refused without it.
  b.registerCover("T", ["Field"]);
  assert.throws(() => b.witnessedCoversOf("T"), /Ambiguous meet/);
  assert.equal(b.isWitnessedCover("T", []), false);
}

function test_witnessed_covers_close_under_transitivity_without_extra_cells(): void {
  // {C1, C2} ▷ B, {E1, E2} ▷ C2 and {C1, X} ▷ C1: replacing one cell by a witnessed cover of it
  // yields exactly the replaced cover, also when the replacing cover holds the cell itself.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  b.defineBoundary("E1", { parents: ["C2"] });
  b.defineBoundary("E2", { parents: ["C2"] });
  b.declareDisjoint("E1", "E2");
  b.defineBoundary("X", { parents: ["C1"] });
  b.registerCover("B", ["C1", "C2"]);
  b.registerCover("C2", ["E1", "E2"]);
  b.registerCover("C1", ["C1", "X"]);
  assert.deepEqual(coverSet(b.witnessedCoversOf("B")), [
    "B",
    "C1,C2",
    "C1,C2,X",
    "C1,E1,E2",
    "C1,E1,E2,X",
  ]);
  assert.deepEqual(coverSet(b.witnessedCoversOf("C1")), ["C1", "C1,X"]);
  assert.equal(b.isWitnessedCover("B", ["C1", "E1", "E2", "C2"]), false);
}

function test_identity_and_registered_self_cover_are_one_cover(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C", { parents: ["B"] });
  b.registerCover("B", ["B"]);
  assert.deepEqual(b.witnessedCoversOf("B"), [["B"]]);
}

function test_base_change_reaches_single_cell_covers_and_covers_holding_their_target(): void {
  // {C} ▷ B, with D ⊓ C = E, base-changes to {E} ▷ D; {B2, X} ▷ B2, with S ⊓ X = T, base-changes
  // to {S, T} ▷ S. Neither derived cover has another derivation.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C", { parents: ["B"] });
  b.defineBoundary("D", { parents: ["B"] });
  b.defineBoundary("E", { parents: ["C", "D"] });
  b.registerCover("B", ["C"]);
  b.defineBoundary("B2");
  b.defineBoundary("X", { parents: ["B2"] });
  b.defineBoundary("S", { parents: ["B2"] });
  b.defineBoundary("T", { parents: ["X", "S"] });
  b.registerCover("B2", ["B2", "X"]);
  assert.equal(b.isWitnessedCover("D", ["E"]), true);
  assert.equal(b.isWitnessedCover("S", ["S", "T"]), true);
  assert.deepEqual(coverSet(b.witnessedCoversOf("D")), ["D", "E"]);
  assert.deepEqual(coverSet(b.witnessedCoversOf("S")), ["S", "S,T"]);
}

function test_closure_runs_until_no_pass_adds_a_cover(): void {
  // Transitivity alone: {C1, C2, C3} ▷ B with {Di} ▷ Ci needs one more replaced cell each pass.
  const t = new BoundarySystem();
  t.defineBoundary("B");
  for (const i of [1, 2, 3]) {
    t.defineBoundary(`C${i}`, { parents: ["B"] });
    t.defineBoundary(`D${i}`, { parents: [`C${i}`] });
    t.registerCover(`C${i}`, [`D${i}`]);
  }
  t.registerCover("B", ["C1", "C2", "C3"]);
  assert.equal(t.isWitnessedCover("B", ["D1", "D2", "D3"]), true);
  assert.equal(coverSet(t.witnessedCoversOf("B")).length, 9);

  // Base change alone in the first pass: X is defined before M and lies below it only through the
  // meet M = A ⊓ B, so {X1, X2} ▷ X comes from M's cover after X was visited, and {Y1, X2} ▷ X
  // needs a second pass.
  const m = new BoundarySystem();
  m.defineBoundary("A");
  m.defineBoundary("B");
  m.defineBoundary("X", { parents: ["A", "B"] });
  m.defineBoundary("M", { parents: ["A", "B"] });
  m.defineMeet("A", "B", "M");
  m.defineBoundary("M1", { parents: ["M"] });
  m.defineBoundary("M2", { parents: ["M"] });
  m.declareDisjoint("M1", "M2");
  m.defineBoundary("X1", { parents: ["X", "M1"] });
  m.defineBoundary("X2", { parents: ["X", "M2"] });
  m.defineBoundary("Y1", { parents: ["X1"] });
  m.registerCover("M", ["M1", "M2"]);
  m.registerCover("X1", ["Y1"]);
  assert.equal(m.isWitnessedCover("X", ["X1", "X2"]), true);
  assert.equal(m.isWitnessedCover("X", ["Y1", "X2"]), true);
}

function test_cover_closure_refuses_covers_above_sixteen_cells(): void {
  const cells = (n: number) => Array.from({ length: n }, (_, i) => `C${i}`);
  // C16 lies below C0, so every sub-boundary of T overlaps a cell of either cover.
  const b = new BoundarySystem();
  b.defineBoundary("T");
  for (const c of cells(16)) {
    b.defineBoundary(c, { parents: ["T"] });
  }
  b.defineBoundary("C16", { parents: ["C0"] });
  b.registerCover("T", cells(16));
  assert.equal(b.isWitnessedCover("T", cells(16)), true);
  b.registerCover("T", cells(17));
  assert.throws(() => b.witnessedCoversOf("T"), /17 cells, above the limit of 16/);
}

function test_cover_signatures_keep_cell_names_apart(): void {
  // {ab, c} and {a, bc} join to the same characters; the first is witnessed, the second invalid.
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("ab", { parents: ["T"] });
  b.defineBoundary("c", { parents: ["T"] });
  b.declareDisjoint("ab", "c");
  b.defineBoundary("a", { parents: ["ab"] });
  b.defineBoundary("w", { parents: ["ab"] });
  b.declareDisjoint("a", "w");
  b.defineBoundary("bc", { parents: ["c"] });
  b.registerCover("T", ["ab", "c"]);
  assert.equal(b.isWitnessedCover("T", ["ab", "c"]), true);
  assert.deepEqual(b.judgeCover("T", ["a", "bc"]), { kind: "invalid", witnesses: ["w"] });
  assert.equal(b.isWitnessedCover("T", ["a", "bc"]), false);
}

function test_a_boundary_declared_without_parents_has_top_as_its_parent(): void {
  const b = new BoundarySystem();
  assert.deepEqual(b.declaredParents(TOP_BOUNDARY), []);
  const before = b.state;
  b.defineBoundary("B");
  assert.deepEqual(b.declaredParents("B"), [TOP_BOUNDARY]);
  // The edit names the parent too.
  assert.deepEqual(b.namedEditsSince(before), [{ kind: "declare-boundary", names: ["B", TOP_BOUNDARY] }]);
}

function test_a_derived_cover_is_asked_for_no_ambiguous_meet_while_covers_stand(): void {
  // {C1, C2} ▷ B and {D1, D2} ▷ C2 give {C1, D1, D2} ▷ B. No cell of it is known to overlap S, a
  // sub-boundary of B, and D1 ⊓ S is ambiguous (X and Y); C2 overlaps S in M.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  for (const name of ["C1", "C2", "S"]) {
    b.defineBoundary(name, { parents: ["B"] });
  }
  b.defineBoundary("D1", { parents: ["C2"] });
  b.defineBoundary("D2", { parents: ["C2"] });
  b.registerCover("B", ["C1", "C2"]);
  b.registerCover("C2", ["D1", "D2"]);
  b.defineBoundary("M", { parents: ["S", "C2"] });
  b.defineBoundary("X", { parents: ["S", "D1", "M"] });
  b.defineBoundary("Y", { parents: ["S", "D1", "M"] });
  b.defineMeet("S", "C2", "M");
  assert.deepEqual(coverSet(b.withCoversStanding(new Set(["M"])).witnessedCoversOf("B")), ["B", "C1,C2", "C1,D1,D2"]);
}

test("reserved names and redefinition are refused", test_reserved_names_and_redefinition_are_refused);
test("every entry point refuses an undefined boundary", test_every_entry_point_refuses_an_undefined_boundary);
test("native relations are inherited from every parent", test_native_relations_are_inherited_from_every_parent);
test("top and bottom keep empty registries", test_top_and_bottom_keep_empty_registries);
test("clone keeps meets and native relations", test_clone_keeps_meets_and_native_relations);
test("disjointness is refused for the rule it breaks", test_disjointness_is_refused_for_the_rule_it_breaks);
test("a defined meet must refine both, and a refused meet restores the previous", test_defined_meet_must_refine_both_and_a_refused_meet_restores_the_previous);
test("inferred refinement below disjoint boundaries is refused", test_inferred_refinement_below_disjoint_boundaries_is_refused);
test("a meet that would put a declared member below its own partner is refused in either name order", test_a_meet_that_would_put_a_declared_member_below_its_own_partner_is_refused_in_either_name_order);
test("a definition under both members of a declared pair is refused in either name order", test_a_definition_under_both_members_of_a_declared_pair_is_refused_in_either_name_order);
test("a disjoint pair of top and bottom blocks no meet", test_a_disjoint_pair_of_top_and_bottom_blocks_no_meet);
test("a ⊥_B meet with ⊥_B stores no disjoint pair", test_a_bottom_meet_with_bottom_stores_no_disjoint_pair);
test("meets infer refinement through chained meets", test_meets_infer_refinement_through_chained_meets);
test("a boundary with no parents still refines top", test_a_boundary_with_no_parents_still_refines_top);
test("bottom has no sub-boundaries and one empty cover", test_bottom_has_no_sub_boundaries_and_one_empty_cover);
test("registered covers drop bottom cells and keep identifiers unique", test_registered_covers_drop_bottom_cells_and_keep_identifiers_unique);
test("every change takes a version never held before", test_every_change_takes_a_version_never_held_before);
test("judging a cover needs its ambiguous meets", test_judging_a_cover_needs_its_ambiguous_meets);
test("witnessed covers close under transitivity without extra cells", test_witnessed_covers_close_under_transitivity_without_extra_cells);
test("identity and a registered self-cover are one cover", test_identity_and_registered_self_cover_are_one_cover);
test("base change reaches single-cell covers and covers holding their target", test_base_change_reaches_single_cell_covers_and_covers_holding_their_target);
test("closure runs until no pass adds a cover", test_closure_runs_until_no_pass_adds_a_cover);
test("cover closure refuses covers above sixteen cells", test_cover_closure_refuses_covers_above_sixteen_cells);
test("cover signatures keep cell names apart", test_cover_signatures_keep_cell_names_apart);
test("a boundary declared without parents has ⊤_B as its parent", test_a_boundary_declared_without_parents_has_top_as_its_parent);
test("a derived cover is asked for no ambiguous meet while covers stand", test_a_derived_cover_is_asked_for_no_ambiguous_meet_while_covers_stand);
