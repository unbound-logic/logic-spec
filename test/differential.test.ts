/**
 * Differential comparison of the reference kernel (src/engine.ts) with the clean-room
 * oracle of the evaluation program Π(Σ) (test/oracle/pi-sigma.ts, spec/core.md §5 item 14).
 *
 * Each seeded state uses the boundaries B, B1 ⊑ B and B2 ⊑ B (plus ⊤_B) in a random topology
 * (a diamond with B12 ⊑ B1, B2, an ambiguous diamond with a second maximal common sub-boundary
 * B12b, siblings of unknown overlap, or declared disjoint siblings),
 * sometimes with an unrelated C, a sub-boundary X ⊑ B whose overlap with B1 and B2 is declared
 * disjoint, settled by a registered common sub-boundary, or left unknown, and a nested D1 ⊑ B1.
 * States carry monotone random handle sets, positive and negative observations (some later
 * retracted), conditionals, incompatibilities, congruences, structural collapses, covers that
 * the topology may leave valid, unverified or invalid (core.md §2 item 5), domain closures, and
 * a Withdraw of some constraint (item 7), with queries built from atoms, `∧`, `∨`, `~`, `→` and
 * quantifiers over closed and unclosed domains. For every state the kernel and the oracle must
 * agree on U(Σ, Q); for every slot of 𝔅(Σ) × U(Σ, Q) (the queried slots included) on the local
 * status, the authority of each polarity, obstruction, the conflict a slot in Collision holds
 * (settled or possible) and the revision obligations; on the
 * OverlapUnknown and cover obligations; and on the ⊆-minimal witnessed covers of every boundary.
 * Where a meet the program needs is ambiguous, both must report an error (core.md §5 item 14,
 * Role); where no rule needs it, both must evaluate. Whatever handles the items name, the kernel must
 * also be query-conservative (item 14), which the states of the undetermined suite that plant repro-query-changes-sigma-slot's
 * shape put to the test (audit-query-conservativity-cycles). On the first states of each suite, a
 * query that names a boundary outside 𝔅(Σ), by each kind of reference, must be refused by both
 * (item 14, Universe; audit-undeclared-boundary-queries).
 * Recorded theorems and reflection values are not generated, since the oracle omits those two
 * rows (AMBIGUITIES.md reading-no-theorem-reflection-values).
 *
 * Item 14 tracks ⊥ and every item named by a past transition but those of a RefineBoundary and
 * the universal of a slot closure, retracted observations and withdrawn constraints included.
 * The kernel keeps those items itself; the oracle receives them
 * through PiState.historyItems (AMBIGUITIES.md reading-past-transition-items and reading-withdrawn-constraints) and tracks ⊥ on its own (reading-bottom-always-tracked), so both
 * are compared on the same universe. A withdrawn cover leaves the shared boundary system, which
 * both read.
 *
 * The states come from test/differential-states.ts. UL_FUZZ_MULTIPLIER scales the number of
 * states; UL_FUZZ_SEED replays a single state.
 */

import assert from "node:assert/strict";
import { test } from "node:test";
import type { InquiryEngine } from "../src/engine.ts";
import { alphaKey, itemKey, type Item } from "../src/syntax.ts";
import {
  ALPHA_SUITE,
  QUERY_CONSERVATIVITY_SEEDS,
  randomState,
  Rng,
  SUITES,
  suiteSeeds,
  undeclaredBoundaryQueries,
  UNDETERMINED_SUITE,
  type Profile,
  type RandomState,
  type Suite,
} from "./differential-states.ts";
import { evaluatePi } from "./oracle/pi-sigma.ts";

type Coverage = {
  states: number;
  retractions: number;
  undetermined: number;
  undeterminedNegative: number;
  /** States that evaluate (no ambiguous meet needed). */
  evaluated: number;
  /** Evaluated states with some Undetermined record. */
  undeterminedStates: number;
  /** rec, live, coll and obs atoms of the rows, and those undefined in the well-founded model. */
  slotAtoms: number;
  undefinedSlotAtoms: number;
  undefinedCollisions: number;
  /** Slots in Collision with coll true: a settled conflict, where coll undefined is a possible one. */
  settledCollisions: number;
  quarantined: number;
  collisions: number;
  closedUniversalGrounded: number;
  /** ∀ rows whose slot, and not whose domain, is closed, and that are Grounded. */
  slotClosedUniversalGrounded: number;
  closedExistentialExcluded: number;
  overlapObligations: number;
  invalidCovers: number;
  unverifiedCovers: number;
  withdrawals: number;
  allValidCoverStates: number;
  ambiguousErrors: number;
  ambiguousEvaluated: number;
  queryConservative: number;
  /** States checked for query conservativity that plant repro-query-changes-sigma-slot's shape. */
  queryCycles: number;
  alphaVariants: number;
};

/** The items and their sub-items outside quantifiers: the spellings a state names directly. */
function spellings(items: readonly Item[]): Item[] {
  const out: Item[] = [];
  const visit = (item: Item): void => {
    out.push(item);
    if (item.kind === "flip") {
      visit(item.inner);
    } else if (item.kind === "and" || item.kind === "or") {
      visit(item.left);
      visit(item.right);
    } else if (item.kind === "implies") {
      visit(item.antecedent);
      visit(item.consequent);
    }
  };
  items.forEach(visit);
  return out;
}

/** Assert kernel/oracle agreement on one state and accumulate what it exercised. */
function compareState(state: RandomState, ctx: string, coverage: Coverage): void {
  // A state that names two spellings of one item (audit-alpha-equivalent-items).
  const spelled = spellings([
    ...state.observations.map((o) => o.item),
    ...state.incompatibilities.flatMap((c) => [c.left, c.right]),
    ...state.collapses.map((c) => c.item),
    ...state.historyItems,
    ...state.queries,
  ]);
  if (new Set(spelled.map(alphaKey)).size < new Set(spelled.map(itemKey)).size) {
    coverage.alphaVariants += 1;
  }
  // An ambiguous meet the program needs is an error in both; one that nothing needs is in neither.
  const attempt = <T>(run: () => T): { readonly value?: T; readonly error?: string } => {
    try {
      return { value: run() };
    } catch (error) {
      return { error: error instanceof Error ? error.message : String(error) };
    }
  };
  const kernel = attempt(() => state.engine.evaluate(state.queries));
  const oracle = attempt(() =>
    evaluatePi({
      boundaries: state.boundaries,
      observations: state.observations,
      incompatibilities: state.incompatibilities,
      collapses: state.collapses,
      closedDomains: state.closedDomains,
      closedSlots: state.closedSlots,
      queries: state.queries,
      historyItems: state.historyItems,
    }),
  );
  if (kernel.error !== undefined || oracle.error !== undefined) {
    assert.ok(
      kernel.error !== undefined && oracle.error !== undefined,
      `${ctx} kernel and oracle both report an error or neither does (kernel: ${kernel.error ?? "none"}; oracle: ${oracle.error ?? "none"})`,
    );
    assert.match(kernel.error, /ambiguous/i, `${ctx} kernel error is an ambiguous meet`);
    assert.match(oracle.error, /ambiguous/i, `${ctx} oracle error is an ambiguous meet`);
    coverage.ambiguousErrors += 1;
    coverage.states += 1;
    return;
  }
  const snap = kernel.value as ReturnType<InquiryEngine["evaluate"]>;
  const model = oracle.value as ReturnType<typeof evaluatePi>;

  // Query conservativity (core.md §5 item 14): whatever handles the items name, the queried items
  // add slots and change neither the local status nor the authority of any slot of U(Σ, ∅), nor
  // No-Gluts.
  const plain = state.engine.evaluate();
  for (const item of plain.universe()) {
    for (const b of model.boundaries) {
      const where = `${ctx} query conservativity at (${b}, ${itemKey(item)})`;
      assert.equal(snap.localStatus(b, item), plain.localStatus(b, item), `${where} local status`);
      for (const p of ["+", "-"] as const) {
        assert.equal(snap.authorityOf(b, p, item), plain.authorityOf(b, p, item), `${where} authority ${p}`);
      }
    }
  }
  assert.equal(snap.isCollisionFree(), plain.isCollisionFree(), `${ctx} query conservativity of No-Gluts`);
  coverage.queryConservative += 1;
  if (state.queryCycle) {
    coverage.queryCycles += 1;
  }
  if (state.ambiguous) {
    coverage.ambiguousEvaluated += 1;
  }

  // A retracted observation supplies no record but keeps its item in U(Σ, Q), which shows it by
  // one of its spellings.
  const kernelKeys = new Set(snap.universe().map(alphaKey));
  for (const item of state.historyItems) {
    assert.ok(kernelKeys.has(alphaKey(item)), `${ctx} retracted item ${itemKey(item)} stays tracked`);
  }
  if (state.historyItems.length > 0) {
    coverage.retractions += 1;
  }

  const kernelUniverse = snap.universe().map(itemKey).sort();
  const oracleUniverse = model.universe.map(itemKey).sort();
  assert.deepEqual(kernelUniverse, oracleUniverse, `${ctx} U(Σ, Q)`);

  const queried = new Set(state.queries.map(itemKey));
  const slotKeys = new Set(state.closedSlots.map(alphaKey));
  let undeterminedHere = false;
  for (const row of model.rows) {
    const atoms = [row.rec["+"], row.rec["-"], row.live["+"], row.live["-"], row.coll, row.obs];
    coverage.slotAtoms += atoms.length;
    coverage.undefinedSlotAtoms += atoms.filter((t) => t === "undefined").length;
    if (row.coll === "undefined") {
      coverage.undefinedCollisions += 1;
    } else if (row.coll === "true") {
      coverage.settledCollisions += 1;
    }
    const label = `${ctx} (${row.boundary}, ${itemKey(row.item)})${queried.has(itemKey(row.item)) ? " [queried]" : ""}`;
    assert.equal(snap.localStatus(row.boundary, row.item), row.localStatus, `${label} local status`);
    for (const p of ["+", "-"] as const) {
      const authority = snap.authorityOf(row.boundary, p, row.item);
      assert.equal(authority, row.authority[p], `${label} authority ${p}`);
      assert.equal(snap.isLive(row.boundary, p, row.item), row.authority[p] === "Live", `${label} isLive ${p}`);
      if (authority === "Undetermined") {
        coverage.undetermined += 1;
        undeterminedHere = true;
        if (p === "-") {
          coverage.undeterminedNegative += 1;
        }
      } else if (authority === "Quarantined") {
        coverage.quarantined += 1;
      }
    }
    assert.equal(snap.isObstructed(row.boundary, row.item), row.obs !== "false", `${label} obstruction`);
    assert.equal(snap.conflictOf(row.boundary, row.item), row.conflict, `${label} conflict`);
    // coll has one rule, coll(B, A) ← rec(B, +, A), rec(B, -, A), so a conflict is settled
    // exactly when both records are present, in the kernel and in the oracle alike.
    assert.equal(
      snap.conflictOf(row.boundary, row.item) === "settled",
      snap.hasRecord(row.boundary, "+", row.item) && snap.hasRecord(row.boundary, "-", row.item),
      `${label} settled exactly when both records are present: kernel`,
    );
    assert.equal(row.conflict === "settled", row.present["+"] && row.present["-"], `${label} settled exactly when both records are present: oracle`);
    if (row.localStatus === "Collision") {
      coverage.collisions += 1;
    }
    const closed =
      (row.item.kind === "forall" || row.item.kind === "exists") &&
      state.closedDomains.includes(row.item.domain);
    if (closed && row.item.kind === "forall" && row.localStatus === "Grounded") {
      coverage.closedUniversalGrounded += 1;
    }
    if (!closed && slotKeys.has(alphaKey(row.item)) && row.localStatus === "Grounded") {
      coverage.slotClosedUniversalGrounded += 1;
    }
    if (closed && row.item.kind === "exists" && row.localStatus === "Excluded") {
      coverage.closedExistentialExcluded += 1;
    }
  }
  coverage.evaluated += 1;
  if (undeterminedHere) {
    coverage.undeterminedStates += 1;
  }

  const kernelRev = snap
    .revisionObligations()
    .map((r) => `${r.boundary} ${r.itemKey}`)
    .sort();
  const oracleRev = model.revisionObligations.map((r) => `${r.boundary} ${itemKey(r.item)}`).sort();
  assert.deepEqual(kernelRev, oracleRev, `${ctx} revision obligations`);

  // OverlapUnknown (item 14): opposite present records across an unknown overlap, each unordered
  // pair once.
  const pairKey = (a: string, b: string, k: string): string => `${[a, b].sort().join(" ")} ${k}`;
  const kernelOverlap = snap
    .overlapObligations()
    .map((o) => pairKey(o.left, o.right, o.itemKey))
    .sort();
  const oracleOverlap = model.overlapObligations.map((o) => pairKey(o.left, o.right, itemKey(o.item))).sort();
  assert.deepEqual(kernelOverlap, oracleOverlap, `${ctx} OverlapUnknown obligations`);
  coverage.overlapObligations += kernelOverlap.length;

  // Cover obligations (item 5): each invalid or unverified registered cover, with the
  // sub-boundaries that refute it or leave it unsettled.
  const kernelCover = snap
    .coverObligations()
    .map((o) => `${o.coverId} ${o.validity} ${[...o.witnesses].sort().join(",")}`)
    .sort();
  const oracleCover = model.coverObligations
    .map((o) => `${o.id} ${o.validity} ${[...o.subBoundaries].sort().join(",")}`)
    .sort();
  assert.deepEqual(kernelCover, oracleCover, `${ctx} cover obligations`);
  for (const o of snap.coverObligations()) {
    if (o.validity === "invalid") {
      coverage.invalidCovers += 1;
    } else {
      coverage.unverifiedCovers += 1;
    }
  }

  // Witnessed covers (item 5): the ⊆-minimal covers of each boundary, which give every cover rule
  // instance of Π(Σ); the oracle lists only those (AMBIGUITIES.md reading-minimal-witnessed-covers).
  const signature = (cells: readonly string[]): string => [...cells].sort().join(",");
  for (const b of model.boundaries) {
    const all = state.boundaries.witnessedCoversOf(b).map((cells) => [...new Set(cells)]);
    const minimal = all.filter(
      (cells) => !all.some((other) => other.length < cells.length && other.every((c) => cells.includes(c))),
    );
    const kernelCovers = [...new Set(minimal.map(signature))].sort();
    const oracleCovers = model.witnessedCovers
      .filter((w) => w.boundary === b)
      .map((w) => signature(w.cells))
      .sort();
    assert.deepEqual(kernelCovers, oracleCovers, `${ctx} minimal witnessed covers of ${b}`);
  }
  // With every registered cover valid, every witnessed cover is valid (item 5): registered meets are
  // greatest lower bounds, and disjoint boundaries share no non-empty sub-boundary (item 4).
  if (state.boundaries.registeredCovers().length > 0 && snap.coverObligations().length === 0) {
    for (const b of model.boundaries) {
      for (const cells of state.boundaries.witnessedCoversOf(b)) {
        assert.equal(
          state.boundaries.judgeCover(b, cells).kind,
          "valid",
          `${ctx} {${cells.join(", ")}} ▷ ${b} derived from valid registered covers is valid`,
        );
      }
    }
    coverage.allValidCoverStates += 1;
  }
  if (state.withdrawn !== undefined) {
    coverage.withdrawals += 1;
  }
  coverage.states += 1;
}

function emptyCoverage(): Coverage {
  return {
    states: 0,
    retractions: 0,
    undetermined: 0,
    undeterminedNegative: 0,
    evaluated: 0,
    undeterminedStates: 0,
    slotAtoms: 0,
    undefinedSlotAtoms: 0,
    undefinedCollisions: 0,
    settledCollisions: 0,
    quarantined: 0,
    collisions: 0,
    closedUniversalGrounded: 0,
    slotClosedUniversalGrounded: 0,
    closedExistentialExcluded: 0,
    overlapObligations: 0,
    invalidCovers: 0,
    unverifiedCovers: 0,
    withdrawals: 0,
    allValidCoverStates: 0,
    ambiguousErrors: 0,
    ambiguousEvaluated: 0,
    queryConservative: 0,
    queryCycles: 0,
    alphaVariants: 0,
  };
}

function runSuite({ id, name, count, profile }: Suite): Coverage {
  const coverage = emptyCoverage();
  const { seeds, replay } = suiteSeeds(id, count);
  for (const seed of seeds) {
    const ctx = `[suite=${name} seed=${seed}]`;
    compareState(randomState(new Rng(seed), profile), ctx, coverage);
  }
  if (!replay) {
    assert.equal(coverage.states, seeds.length, `[suite=${name}] every state compared`);
  }
  return coverage;
}

function test_differential_general_states(): void {
  const coverage = runSuite(SUITES.general);
  if (coverage.states > 1) {
    assert.ok(coverage.collisions > 0, "[suite=general] some state reaches Collision");
    assert.ok(coverage.quarantined > 0, "[suite=general] some record is Quarantined");
    assert.ok(coverage.retractions > 0, "[suite=general] some state retracts an observation");
    assert.ok(coverage.overlapObligations > 0, "[suite=general] some state records OverlapUnknown");
    assert.ok(coverage.invalidCovers > 0, "[suite=general] some registered cover is invalid");
    assert.ok(coverage.unverifiedCovers > 0, "[suite=general] some registered cover is unverified");
    assert.ok(coverage.withdrawals > 0, "[suite=general] some state withdraws a constraint");
    assert.ok(coverage.allValidCoverStates > 0, "[suite=general] some state has only valid registered covers");
    assert.ok(coverage.ambiguousEvaluated > 0, "[suite=general] some state with an ambiguous meet evaluates");
    assert.ok(coverage.ambiguousErrors > 0, "[suite=general] some state needs an ambiguous meet");
    assert.ok(coverage.queryConservative > 0, "[suite=general] some state is checked for query conservativity");
  }
}

function test_differential_conflict_heavy_states(): void {
  const coverage = runSuite(SUITES.conflicts);
  if (coverage.states > 1) {
    assert.ok(coverage.undetermined > 0, "[suite=conflicts] some authority is Undetermined");
    assert.ok(coverage.collisions > 0, "[suite=conflicts] some state reaches Collision");
    assert.ok(coverage.settledCollisions > 0, "[suite=conflicts] some slot is in Collision with coll true");
    assert.ok(coverage.undefinedCollisions > 0, "[suite=conflicts] some slot is in Collision with coll undefined");
    assert.ok(coverage.retractions > 0, "[suite=conflicts] some state retracts an observation");
  }
}

function test_differential_quantifiers_over_closed_and_unclosed_domains(): void {
  const coverage = runSuite(SUITES.quantifiers);
  if (coverage.states > 1) {
    assert.ok(coverage.closedUniversalGrounded > 0, "[suite=quantifiers] some closed ∀ is Grounded");
    assert.ok(coverage.slotClosedUniversalGrounded > 0, "[suite=quantifiers] some ∀ closed slot by slot is Grounded");
    assert.ok(coverage.closedExistentialExcluded > 0, "[suite=quantifiers] some closed ∃ is Excluded");
  }
}

function test_differential_alpha_variant_states(): void {
  const coverage = runSuite(ALPHA_SUITE);
  if (coverage.states > 1) {
    assert.ok(coverage.alphaVariants > 0, "[suite=alpha-variants] some state spells one item two ways");
    assert.ok(coverage.collisions > 0, "[suite=alpha-variants] some state reaches Collision");
    assert.ok(coverage.closedUniversalGrounded > 0, "[suite=alpha-variants] some closed ∀ is Grounded");
  }
}

/**
 * Most states of this suite plant negation cycles, so the comparison reaches three-valued models.
 * The thresholds keep it there: at least half of the states that evaluate hold an Undetermined
 * record (about 0.87 when written), and at least 2% of the rec, live, coll and obs atoms of the
 * rows are undefined (about 7.4%; at most 0.21% in any other suite).
 */
function test_differential_undetermined_states(): void {
  const coverage = runSuite(UNDETERMINED_SUITE);
  if (coverage.states > 1) {
    assert.ok(
      2 * coverage.undeterminedStates >= coverage.evaluated,
      `[suite=undetermined] at least half of the evaluated states hold an Undetermined record (${coverage.undeterminedStates} of ${coverage.evaluated})`,
    );
    assert.ok(
      50 * coverage.undefinedSlotAtoms >= coverage.slotAtoms,
      `[suite=undetermined] at least 2% of the slot atoms are undefined (${coverage.undefinedSlotAtoms} of ${coverage.slotAtoms})`,
    );
    assert.ok(coverage.undeterminedNegative > 0, "[suite=undetermined] some record of polarity - is Undetermined");
    assert.ok(coverage.undefinedCollisions > 0, "[suite=undetermined] some slot is in Collision with coll undefined");
    assert.ok(coverage.settledCollisions > 0, "[suite=undetermined] some slot is in Collision with coll true");
    assert.ok(coverage.quarantined > 0, "[suite=undetermined] some record is Quarantined");
    assert.ok(coverage.queryCycles > 0, "[suite=undetermined] some state plants a query that would close a cycle through Σ");
  }
}

/**
 * The ten states of v0.6.0's generator that broke query conservativity at UL_FUZZ_MULTIPLIER=100
 * (audit-query-conservativity-cycles): each holds a query that closed a negative cycle through the
 * slots of Σ. They are replayed as they were drawn, without the shape the undetermined suite now
 * plants.
 */
function test_differential_query_conservativity_seeds(): void {
  const coverage = emptyCoverage();
  for (const { suite, seeds } of QUERY_CONSERVATIVITY_SEEDS) {
    const profile: Profile = { ...suite.profile, queryCycle: 0 };
    for (const seed of seeds) {
      const state = randomState(new Rng(seed), profile);
      assert.equal(state.queryCycle, false);
      compareState(state, `[suite=${suite.name} seed=${seed}]`, coverage);
    }
  }
  assert.equal(coverage.queryConservative, 10, "every replayed state is checked for query conservativity");
}

/**
 * audit-undeclared-boundary-queries (repro-query-undeclared-boundary): on the first ten states of each suite, a query
 * that names a boundary outside 𝔅(Σ) at a random depth, by each kind of reference item 14 refuses,
 * is refused by the kernel and by the oracle alike, beside the state's own queries or alone, and
 * the kernel's refusal leaves Σ as it was.
 */
function test_differential_undeclared_boundary_queries(): void {
  let refused = 0;
  let planted = 0;
  for (const suite of [...Object.values(SUITES), ALPHA_SUITE, UNDETERMINED_SUITE]) {
    for (const seed of suiteSeeds(suite.id, 10).seeds) {
      const ctx = `[suite=${suite.name} seed=${seed}]`;
      const state = randomState(new Rng(seed), suite.profile);
      const stage = state.engine.stage;
      for (const item of undeclaredBoundaryQueries(new Rng(seed ^ 0x5bd1e995), state)) {
        planted += 1;
        for (const queries of [[...state.queries, item], [item]]) {
          const label = `${ctx} ${itemKey(item)}`;
          assert.throws(() => state.engine.evaluate(queries), /names the boundary "Undeclared"/, `${label}: kernel`);
          assert.throws(
            () =>
              evaluatePi({
                boundaries: state.boundaries,
                observations: state.observations,
                incompatibilities: state.incompatibilities,
                collapses: state.collapses,
                closedDomains: state.closedDomains,
                closedSlots: state.closedSlots,
                queries,
                historyItems: state.historyItems,
              }),
            /names the boundary "Undeclared"/,
            `${label}: oracle`,
          );
          assert.equal(state.engine.stage, stage, `${label}: Σ is unchanged`);
          refused += 1;
        }
      }
    }
  }
  assert.equal(refused, 2 * planted, "every planted query is refused by both, with and without the state's queries");
}

test("differential: general random states", test_differential_general_states);
test("differential: conflict-heavy random states", test_differential_conflict_heavy_states);
test(
  "differential: quantifiers over closed and unclosed domains",
  test_differential_quantifiers_over_closed_and_unclosed_domains,
);
test("differential: items spelled with different bound variables", test_differential_alpha_variant_states);
test("differential: states with negation cycles", test_differential_undetermined_states);
test("differential: the states that broke query conservativity", test_differential_query_conservativity_seeds);
test("differential: queries that name an undeclared boundary", test_differential_undeclared_boundary_queries);
