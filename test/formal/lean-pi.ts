/**
 * Three-way comparison of Π(Σ) (spec/core.md §5 item 14): the Lean translation and evaluation
 * against the clean-room oracle and the kernel.
 *
 * For every seeded state of the differential suites (test/differential-states.ts: SUITES,
 * UNDETERMINED_SUITE, whose negation cycles make most models three-valued, and ALPHA_SUITE, whose
 * states spell items with different bound variables), the state Σ and its
 * queries go to the Lean `pieval` executable (formal/PiMain.lean) as JSON. `pieval` builds the
 * program with its own translation (`ULFormal.Pi.evalPi`, formal/ULFormal/Pi/Program.lean) and
 * computes its well-founded model with `ULFormal.wfs`. Then
 *
 * - U(Σ, Q) of Lean and of the oracle must be the same set of α-classes, and for every row of the
 *   oracle the Lean values of rec(B, ±, A), live(B, ±, A), coll(B, A) and obs(B, A) must equal the
 *   oracle's;
 * - the local status, the authority of each polarity, obstruction and the revision obligations
 *   read from the Lean values must equal the kernel's (src/engine.ts) for every slot;
 * - the boundaries and the covers must meet the eight laws of items 4 and 5 that the Lean theorems
 *   take as hypotheses (reflexivity and transitivity of ⊑ on 𝔅(Σ), a known meet lies in 𝔅(Σ) and
 *   refines both boundaries, no boundary refines two disjoint ones, and the covers' Refinement,
 *   Validity and Meet-Stability), by the checks `pieval` prints, each proved to imply its law
 *   (`BoundaryAlgebra.lawsB`, formal/ULFormal/Pi/Cover.lean).
 *
 * Items are matched by α-class. Lean's items are locally nameless, so items that differ only in
 * the names of their bound variables are one Lean item (`audit-alpha-equivalent-items`); each
 * oracle row is matched to the Lean item of its α-class, under a key that sorts every atom's roles
 * itself and so does not depend on how either side orders them. The oracle and the kernel identify
 * α-equivalent items (A43), so a class has one row, named by one of its members. The states of
 * ALPHA_SUITE name two members of one α-class, and the script fails unless some compared state
 * does.
 *
 * Queries are evaluated above Σ (item 14, Atoms; audit-query-conservativity-cycles). The states of
 * the undetermined suite that plant R32's shape without its theorem, and the ten states of v0.6.0's
 * generator that broke query conservativity (QUERY_CONSERVATIVITY_SEEDS), hold a query that closes a
 * negative cycle through Σ when the program is one stratum, so a Lean evaluator left unstratified
 * would disagree with the kernel and the oracle there. The script fails unless some planted state
 * and all ten replayed states are compared.
 *
 * On the first ten states of each suite, the queries of `undeclaredBoundaryQueries` name a boundary
 * outside 𝔅(Σ), one for each kind of reference item 14 refuses
 * (audit-query-undeclared-boundary-divergence). The kernel and the oracle must refuse each, and Lean
 * must report the error `itemBoundary` for it, naming the same boundary.
 *
 * The boundaries reach Lean through the `BoundaryAlgebra` interface as tables read from the
 * kernel's boundary system: 𝔅(Σ) (A1), refinement, the overlap of every pair of 𝔅(Σ) with its meet,
 * or ambiguous (A26, A31), Dom of every declared boundary (A25, A42), the native relations of the
 * relations the items name (A7), and the witnessed covers. The covers are the oracle's ⊆-minimal
 * witnessed covers (PiModel.witnessedCovers): judging covers, and the meets that judgment and base
 * changes need, stay behind the interface (formal-lean-sealing). Where the oracle stops at an
 * ambiguous meet before it reports its covers, the kernel's witnessed covers stand in; on every
 * other state the script checks that the two agree.
 *
 * A state that needs an ambiguous meet is an error in the kernel and the oracle (A31). By where the
 * oracle meets it:
 *
 * - a Scoped Cut instance: Lean must report the same error, naming the same pair among the Scoped
 *   Cut instances it finds need the meet;
 * - the reporting of OverlapUnknown: Lean, which does not report, must find no Scoped Cut that needs
 *   a meet, and there is no model to compare;
 * - judging a cover or a base change: Lean has no covers to evaluate with; the state is skipped.
 *
 * A state whose program has more rules than UL_PI_MAX_RULES (default 200000) is skipped: a
 * requirement with several alternatives yields one rule instance per choice in Lean. Every skip is
 * counted with its reason and printed, and the script fails if the comparison is vacuous: no state
 * compared, no undefined atom, fewer than half of the undetermined suite's compared states with an
 * undefined atom, or no ambiguous Scoped Cut matched.
 *
 * Usage: node test/formal/lean-pi.ts <pieval executable>
 * (formal/.lake/build/bin/pieval after `lake build` in formal/). UL_FUZZ_MULTIPLIER and
 * UL_FUZZ_SEED act as in test/differential.test.ts. Exits with 1 at the first disagreement.
 */

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { BOT_BOUNDARY, type BoundarySystem } from "../../src/boundary.ts";
import type { Authority, LocalStatus } from "../../src/engine.ts";
import { itemKey, type Item } from "../../src/syntax.ts";
import {
  ALPHA_SUITE,
  QUERY_CONSERVATIVITY_SEEDS,
  randomState,
  Rng,
  SUITES,
  suiteSeeds,
  undeclaredBoundaryQueries,
  UNDETERMINED_SUITE,
  type RandomState,
} from "../differential-states.ts";
import { evaluatePi, type PiModel, type Truth } from "../oracle/pi-sigma.ts";

const MAX_RULES = Number(process.env.UL_PI_MAX_RULES ?? 200000);
/** The checks of the laws of items 4 and 5 that `pieval` prints (`BoundaryAlgebra.lawsB`). */
const LAWS = 8;

// ---------------------------------------------------------------- α-classes

/** A locally nameless item as `pieval` writes it: a bound position is `{"bound": i}`. */
type LnTerm = { readonly handle: string } | { readonly bound: number };
type LnItem = { readonly kind: string; readonly [field: string]: unknown };

function lnTerm(h: string, bound: readonly string[]): LnTerm {
  const i = bound.indexOf(h);
  return i >= 0 ? { bound: i } : { handle: h };
}

/** The locally nameless form of an item of src/syntax.ts under the variables `bound`, innermost first. */
function toLn(item: Item, bound: readonly string[] = []): LnItem {
  switch (item.kind) {
    case "atom":
      return {
        kind: "atom",
        relation: item.relation,
        roles: item.roles.map((r) => ({ role: r.role, ...lnTerm(r.handle, bound) })),
      };
    case "bottom":
      return { kind: "bottom" };
    case "equiv":
      return { kind: "equiv", boundary: item.boundary, left: lnTerm(item.left, bound), right: lnTerm(item.right, bound) };
    case "flip":
      return { kind: "flip", inner: toLn(item.inner, bound) };
    case "and":
    case "or":
      return { kind: item.kind, left: toLn(item.left, bound), right: toLn(item.right, bound) };
    case "implies":
      return { kind: "implies", antecedent: toLn(item.antecedent, bound), consequent: toLn(item.consequent, bound) };
    case "forall":
    case "exists": {
      const inner = [item.variable, ...bound];
      return {
        kind: item.kind,
        domain: item.domain,
        body: toLn(item.body, inner),
        ...(item.domainConstraint !== undefined ? { domainConstraint: toLn(item.domainConstraint, inner) } : {}),
      };
    }
    case "refl":
      // A status reflection asserts a status, not a polarity; itemKey leaves its polarity out.
      return {
        kind: "refl",
        reflectedLevel: item.reflectedLevel,
        targetBoundary: item.targetBoundary,
        ...(item.targetStatus !== undefined ? { targetStatus: item.targetStatus } : { targetPolarity: item.targetPolarity }),
        targetItem: toLn(item.targetItem, bound),
        ...(item.targetStage !== undefined ? { targetStage: item.targetStage } : {}),
      };
    case "ref":
      return { kind: "ref", name: item.name };
  }
}

function termKey(t: unknown): unknown {
  const term = t as { handle?: string; bound?: number };
  return term.bound !== undefined ? ["bound", term.bound] : ["handle", term.handle];
}

/** A canonical form of a locally nameless item: every atom's roles sorted, every field in a fixed order. */
function canon(ln: unknown): unknown {
  const x = ln as LnItem & Record<string, unknown>;
  switch (x.kind) {
    case "atom": {
      const roles = (x.roles as { role: string }[]).map((r) => JSON.stringify([r.role, termKey(r)])).sort();
      return ["atom", x.relation, roles];
    }
    case "bottom":
      return ["bottom"];
    case "equiv":
      return ["equiv", x.boundary, termKey(x.left), termKey(x.right)];
    case "flip":
      return ["flip", canon(x.inner)];
    case "and":
    case "or":
      return [x.kind, canon(x.left), canon(x.right)];
    case "implies":
      return ["implies", canon(x.antecedent), canon(x.consequent)];
    case "forall":
    case "exists":
      return [x.kind, x.domain, canon(x.body), x.domainConstraint === undefined ? null : canon(x.domainConstraint)];
    case "refl":
      return [
        "refl",
        x.reflectedLevel,
        x.targetStage ?? null,
        x.targetBoundary,
        x.targetStatus === undefined ? x.targetPolarity : null,
        x.targetStatus ?? null,
        canon(x.targetItem),
      ];
    case "ref":
      return ["ref", x.name];
    default:
      throw new Error(`lean-pi: unknown item kind ${String(x.kind)}`);
  }
}

/** The key of an item's α-class. */
function alphaKey(item: Item): string {
  return JSON.stringify(canon(toLn(item)));
}

function lnKey(ln: unknown): string {
  return JSON.stringify(canon(ln));
}

// ---------------------------------------------------------------- Σ for Lean

type Covers = ReadonlyMap<string, readonly (readonly string[])[]>;

function relationsOf(item: Item, out: Set<string>): void {
  switch (item.kind) {
    case "atom":
      out.add(item.relation);
      break;
    case "flip":
      relationsOf(item.inner, out);
      break;
    case "and":
    case "or":
      relationsOf(item.left, out);
      relationsOf(item.right, out);
      break;
    case "implies":
      relationsOf(item.antecedent, out);
      relationsOf(item.consequent, out);
      break;
    case "forall":
    case "exists":
      relationsOf(item.body, out);
      if (item.domainConstraint !== undefined) {
        relationsOf(item.domainConstraint, out);
      }
      break;
    case "refl":
      relationsOf(item.targetItem, out);
      break;
    case "bottom":
    case "equiv":
    case "ref":
      break;
  }
}

function stateItems(state: RandomState): Item[] {
  return [
    ...state.observations.map((o) => o.item),
    ...state.incompatibilities.flatMap((c) => [c.left, c.right]),
    ...state.collapses.map((c) => c.item),
    ...state.historyItems,
    ...state.queries,
  ];
}

/** The overlap of a pair as the kernel reports it, an ambiguous meet included (A26, A31). */
function meetOf(bs: BoundarySystem, b1: string, b2: string): Record<string, string> {
  try {
    const status = bs.meetStatus(b1, b2);
    return status.kind === "overlap" ? { left: b1, right: b2, kind: "overlap", meet: status.meet } : { left: b1, right: b2, kind: status.kind };
  } catch {
    return { left: b1, right: b2, kind: "ambiguous" };
  }
}

function sigmaJson(state: RandomState, covers: Covers): string {
  const bs = state.boundaries;
  const bounds = [...bs.nonEmptyBoundaries()];
  const declared = [...bounds, BOT_BOUNDARY];
  const relations = new Set<string>();
  for (const item of stateItems(state)) {
    relationsOf(item, relations);
  }
  return JSON.stringify({
    algebra: {
      bounds,
      bot: BOT_BOUNDARY,
      declared,
      refines: bounds.flatMap((sub) => declared.filter((sup) => bs.refines(sub, sup)).map((sup) => [sub, sup])),
      meets: bounds.flatMap((b1) => bounds.map((b2) => meetOf(bs, b1, b2))),
      handles: declared.map((d) => ({ boundary: d, handles: bs.handlesOf(d).map((h) => h.id) })),
      native: declared.map((d) => ({ boundary: d, relations: [...relations].filter((r) => bs.hasNativeRelation(d, r)) })),
      covers: bounds.map((b) => ({ boundary: b, cells: covers.get(b) ?? [] })),
    },
    observations: state.observations.map((o) => ({ boundary: o.boundary, polarity: o.polarity, item: o.item })),
    incompatibilities: state.incompatibilities.map((c) => ({ boundary: c.boundary, left: c.left, right: c.right })),
    collapses: state.collapses.map((c) => ({ boundary: c.boundary, item: c.item })),
    closedDomains: state.closedDomains,
    history: state.historyItems,
    queries: state.queries,
    maxRules: MAX_RULES,
  });
}

type LeanCut = { readonly b1: string; readonly b2: string };
type LeanOutput =
  | {
      readonly ok: {
        readonly boundaries: string[];
        readonly universe: unknown[];
        readonly rules: number;
        readonly values: string[];
        readonly laws: Readonly<Record<string, boolean>>;
      };
    }
  | { readonly error: { readonly kind: string; readonly message: string; readonly cuts?: LeanCut[] } }
  | { readonly skipped: { readonly reason: string; readonly rules: number; readonly limit: number } };

function runLean(exe: string, input: string, ctx: string): LeanOutput {
  const run = spawnSync(exe, [], { input, encoding: "utf8", maxBuffer: 1 << 28 });
  if (run.error !== undefined) {
    throw run.error;
  }
  assert.equal(run.status, 0, `${ctx} pieval exits with 0 (stderr: ${run.stderr.trim()})`);
  return JSON.parse(run.stdout) as LeanOutput;
}

/** The ⊆-minimal members of a list of covers. */
function minimal(covers: readonly (readonly string[])[]): string[] {
  const sets = covers.map((c) => [...new Set(c)].sort());
  return sets
    .filter((c) => !sets.some((o) => o.length < c.length && o.every((x) => c.includes(x))))
    .map((c) => JSON.stringify(c))
    .filter((k, i, all) => all.indexOf(k) === i)
    .sort();
}

/** The kernel's witnessed covers of every boundary of 𝔅(Σ); undefined when judging them needs an ambiguous meet. */
function kernelCovers(bs: BoundarySystem): Map<string, readonly (readonly string[])[]> | undefined {
  try {
    return new Map(bs.nonEmptyBoundaries().map((b) => [b, bs.witnessedCoversOf(b)] as const));
  } catch (error) {
    assert.match(String(error), /ambiguous/i, "the kernel's covers fail only on an ambiguous meet");
    return undefined;
  }
}

// ---------------------------------------------------------------- comparison

type Tally = {
  compared: number;
  rules: number;
  slots: number;
  values: Record<"t" | "f" | "u", number>;
  ambiguousCut: number;
  overlapUnknown: number;
  skipped: Map<string, number>;
  /** Compared states with some undefined atom. */
  threeValued: number;
  /** Compared states that spell one item two ways (audit-alpha-equivalent-items). */
  alphaVariants: number;
  /** Compared states that plant a query closing a cycle through Σ (audit-query-conservativity-cycles). */
  queryCycles: number;
};

/** Whether the state names two items, or sub-items, that differ only in their bound variables. */
function spellsTwoWays(state: RandomState): boolean {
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
  [
    ...state.observations.map((o) => o.item),
    ...state.incompatibilities.flatMap((c) => [c.left, c.right]),
    ...state.collapses.map((c) => c.item),
    ...state.historyItems,
    ...state.queries,
  ].forEach(visit);
  return new Set(out.map(alphaKey)).size < new Set(out.map(itemKey)).size;
}

function skip(tally: Tally, reason: string): void {
  tally.skipped.set(reason, (tally.skipped.get(reason) ?? 0) + 1);
}

const LETTER: Record<Truth, string> = { true: "t", false: "f", undefined: "u" };

function readLetters(s: string): {
  readonly localStatus: LocalStatus;
  readonly authority: { readonly "+": Authority | null; readonly "-": Authority | null };
  readonly obstructed: boolean;
  readonly revision: boolean;
} {
  const [recP, recN, liveP, liveN, coll, obs] = [...s];
  const authority = (rec: string | undefined, live: string | undefined): Authority | null =>
    rec !== "t" ? null : live === "t" ? "Live" : live === "u" ? "Undetermined" : "Quarantined";
  return {
    localStatus: coll !== "f" ? "Collision" : recP === "t" ? "Grounded" : recN === "t" ? "Excluded" : "Open",
    authority: { "+": authority(recP, liveP), "-": authority(recN, liveN) },
    obstructed: obs !== "f",
    revision: coll !== "f",
  };
}

function compareModel(
  model: PiModel,
  snap: ReturnType<RandomState["engine"]["evaluate"]>,
  lean: Extract<LeanOutput, { ok: unknown }>["ok"],
  ctx: string,
  tally: Tally,
): void {
  assert.deepEqual([...lean.boundaries].sort(), [...model.boundaries].sort(), `${ctx} 𝔅(Σ): Lean and the oracle`);
  const leanKeys = lean.universe.map(lnKey);
  const index = new Map(leanKeys.map((k, i) => [k, i] as const));
  assert.equal(index.size, leanKeys.length, `${ctx} Lean's U(Σ, Q) holds each α-class once`);
  const oracleKeys = new Set(model.universe.map(alphaKey));
  assert.deepEqual([...index.keys()].sort(), [...oracleKeys].sort(), `${ctx} U(Σ, Q) as α-classes: Lean and the oracle`);

  const nu = lean.universe.length;
  const bIndex = new Map(lean.boundaries.map((b, i) => [b, i] as const));
  const letters = (b: string, item: Item): string => {
    const s = lean.values[(bIndex.get(b) ?? -1) * nu + (index.get(alphaKey(item)) ?? -1)];
    assert.ok(s !== undefined && s.length === 6, `${ctx} Lean has a slot (${b}, ${itemKey(item)})`);
    return s;
  };

  const leanRevision = new Set<string>();
  const byClass = new Map<string, string>();
  for (const row of model.rows) {
    const label = `${ctx} (${row.boundary}, ${itemKey(row.item)})`;
    const s = letters(row.boundary, row.item);
    const oracle = [row.rec["+"], row.rec["-"], row.live["+"], row.live["-"], row.coll, row.obs].map((t) => LETTER[t]).join("");
    // Should the oracle list two members of one α-class, they must agree before either meets Lean.
    const slot = JSON.stringify([row.boundary, alphaKey(row.item)]);
    assert.equal(byClass.get(slot) ?? oracle, oracle, `${label} the oracle gives the members of one α-class the same values`);
    byClass.set(slot, oracle);
    assert.equal(s, oracle, `${label} rec+ rec- live+ live- coll obs: Lean and the oracle`);
    const read = readLetters(s);
    assert.equal(snap.localStatus(row.boundary, row.item), read.localStatus, `${label} local status: kernel and Lean`);
    for (const p of ["+", "-"] as const) {
      assert.equal(snap.authorityOf(row.boundary, p, row.item), read.authority[p], `${label} authority ${p}: kernel and Lean`);
    }
    assert.equal(snap.isObstructed(row.boundary, row.item), read.obstructed, `${label} obstruction: kernel and Lean`);
    if (read.revision) {
      leanRevision.add(JSON.stringify([row.boundary, alphaKey(row.item)]));
    }
  }
  // The kernel names an obligation's item by its itemKey; the oracle's universe gives its α-class.
  const byItemKey = new Map(model.universe.map((item) => [itemKey(item), alphaKey(item)] as const));
  const kernelRevision = snap.revisionObligations().map((r) => {
    const key = byItemKey.get(r.itemKey);
    assert.ok(key !== undefined, `${ctx} the kernel's obligation on ${r.itemKey} names an item of U(Σ, Q)`);
    return JSON.stringify([r.boundary, key]);
  });
  assert.deepEqual([...new Set(kernelRevision)].sort(), [...leanRevision].sort(), `${ctx} revision obligations: kernel and Lean`);

  // The laws of items 4 and 5 that the Lean theorems take as hypotheses hold of these boundaries
  // and covers, by checks proved to imply them (BoundaryAlgebra.lawsB, formal/ULFormal/Pi/Cover.lean).
  assert.equal(Object.keys(lean.laws).length, LAWS, `${ctx} Lean checks ${LAWS} laws`);
  for (const [law, holds] of Object.entries(lean.laws)) {
    assert.equal(holds, true, `${ctx} the boundaries and the oracle's covers meet ${law}`);
  }

  tally.compared += 1;
  tally.rules += lean.rules;
  tally.slots += lean.values.length;
  for (const s of lean.values) {
    for (const c of s) {
      tally.values[c as "t" | "f" | "u"] += 1;
    }
  }
  if (lean.values.some((s) => s.includes("u"))) {
    tally.threeValued += 1;
  }
}

function checkState(exe: string, state: RandomState, ctx: string, tally: Tally): void {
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
      queries: state.queries,
      historyItems: state.historyItems,
    }),
  );

  if (kernel.error === undefined && oracle.error === undefined) {
    const model = oracle.value as PiModel;
    const covers = new Map<string, string[][]>();
    for (const c of model.witnessedCovers) {
      covers.set(c.boundary, [...(covers.get(c.boundary) ?? []), [...c.cells]]);
    }
    const fromKernel = kernelCovers(state.boundaries);
    assert.ok(fromKernel !== undefined, `${ctx} the kernel's covers need no ambiguous meet where the oracle's do not`);
    for (const b of model.boundaries) {
      assert.deepEqual(minimal(fromKernel.get(b) ?? []), minimal(covers.get(b) ?? []), `${ctx} minimal witnessed covers of ${b}: kernel and oracle`);
    }
    const lean = runLean(exe, sigmaJson(state, covers), ctx);
    if ("skipped" in lean) {
      skip(tally, `more than ${lean.skipped.limit} rules`);
      return;
    }
    assert.ok("ok" in lean, `${ctx} Lean evaluates the state as the oracle does (Lean: ${"error" in lean ? lean.error.message : "?"})`);
    compareModel(model, kernel.value as ReturnType<RandomState["engine"]["evaluate"]>, lean.ok, ctx, tally);
    if (spellsTwoWays(state)) {
      tally.alphaVariants += 1;
    }
    if (state.queryCycle) {
      tally.queryCycles += 1;
    }
    return;
  }

  assert.ok(
    kernel.error !== undefined && oracle.error !== undefined,
    `${ctx} kernel and oracle both report an error or neither does (kernel: ${kernel.error ?? "none"}; oracle: ${oracle.error ?? "none"})`,
  );
  const message = oracle.error;
  assert.match(message, /ambiguous/i, `${ctx} oracle error is an ambiguous meet`);
  const cut = /^Π\(Σ\) oracle: Scoped Cut from .* needs the meet of "([^"]*)" and "([^"]*)"/su.exec(message);
  const reporting = /^Π\(Σ\) oracle: reporting OverlapUnknown needs the meet/u.test(message);
  if (cut === null && !reporting) {
    const judging = /^Π\(Σ\) oracle: judging the cover /u.test(message);
    assert.ok(judging || /^Π\(Σ\) oracle: the base change of /u.test(message), `${ctx} the oracle needs the meet at a known place (${message})`);
    skip(tally, judging ? "ambiguous meet needed to judge a cover" : "ambiguous meet needed by a base change of a cover");
    return;
  }
  const covers = kernelCovers(state.boundaries);
  if (covers === undefined) {
    skip(tally, "ambiguous meet needed by the kernel's covers");
    return;
  }
  const lean = runLean(exe, sigmaJson(state, covers), ctx);
  if ("skipped" in lean) {
    skip(tally, `more than ${lean.skipped.limit} rules`);
    return;
  }
  if (cut !== null) {
    assert.ok(
      "error" in lean && lean.error.kind === "ambiguousMeet",
      `${ctx} Lean reports the Scoped Cut that needs an ambiguous meet, as the oracle does (${message})`,
    );
    assert.ok(
      (lean.error.cuts ?? []).some((c) => c.b1 === cut[1] && c.b2 === cut[2]),
      `${ctx} Lean's Scoped Cut instances that need a meet include the oracle's, from ${cut[1]} to ${cut[2]}`,
    );
    tally.ambiguousCut += 1;
  } else {
    assert.ok("ok" in lean, `${ctx} no Scoped Cut needs an ambiguous meet in Lean where the oracle reaches its reporting`);
    tally.overlapUnknown += 1;
  }
}

/**
 * The planted queries of `undeclaredBoundaryQueries` on `state`: the kernel and the oracle refuse
 * each, and Lean reports `itemBoundary` for the same boundary. Returns how many were checked.
 */
function checkUndeclared(exe: string, state: RandomState, rng: Rng, ctx: string): number {
  const planted = undeclaredBoundaryQueries(rng, state);
  for (const item of planted) {
    const label = `${ctx} ${itemKey(item)}`;
    const queries = [...state.queries, item];
    assert.throws(() => state.engine.evaluate(queries), /names the boundary "Undeclared"/, `${label}: kernel`);
    assert.throws(
      () =>
        evaluatePi({
          boundaries: state.boundaries,
          observations: state.observations,
          incompatibilities: state.incompatibilities,
          collapses: state.collapses,
          closedDomains: state.closedDomains,
          queries,
          historyItems: state.historyItems,
        }),
      /names the boundary "Undeclared"/,
      `${label}: oracle`,
    );
    const lean = runLean(exe, sigmaJson({ ...state, queries }, new Map()), label);
    assert.ok(
      "error" in lean && lean.error.kind === "itemBoundary" && lean.error.message.includes("Undeclared"),
      `${label}: Lean reports itemBoundary for Undeclared (Lean: ${JSON.stringify(lean)})`,
    );
  }
  return planted.length;
}

function main(): void {
  const exe = process.argv[2];
  if (exe === undefined) {
    console.error("usage: node test/formal/lean-pi.ts <pieval executable>");
    process.exit(2);
  }
  const fresh = (): Tally => ({
    compared: 0,
    rules: 0,
    slots: 0,
    values: { t: 0, f: 0, u: 0 },
    ambiguousCut: 0,
    overlapUnknown: 0,
    skipped: new Map(),
    threeValued: 0,
    alphaVariants: 0,
    queryCycles: 0,
  });
  // SUITES, the undetermined suite and the alpha-variant suite are tallied apart, so the figures
  // of each stay comparable from run to run.
  const tally = fresh();
  const cycles = fresh();
  const alpha = fresh();
  const counts = new Map<Tally, number>([
    [tally, 0],
    [cycles, 0],
    [alpha, 0],
  ]);
  let replay = false;
  for (const suite of [...Object.values(SUITES), UNDETERMINED_SUITE, ALPHA_SUITE]) {
    const part = suite === UNDETERMINED_SUITE ? cycles : suite === ALPHA_SUITE ? alpha : tally;
    const seeds = suiteSeeds(suite.id, suite.count);
    replay ||= seeds.replay;
    for (const seed of seeds.seeds) {
      counts.set(part, (counts.get(part) ?? 0) + 1);
      checkState(exe, randomState(new Rng(seed), suite.profile), `[suite=${suite.name} seed=${seed}]`, part);
    }
  }
  // The states that broke query conservativity, replayed as test/differential.test.ts replays them.
  const conservativity = fresh();
  let replayed = 0;
  for (const { suite, seeds } of QUERY_CONSERVATIVITY_SEEDS) {
    for (const seed of seeds) {
      replayed += 1;
      const state = randomState(new Rng(seed), { ...suite.profile, queryCycle: 0 });
      checkState(exe, state, `[query-conservativity suite=${suite.name} seed=${seed}]`, conservativity);
    }
  }
  assert.equal(conservativity.compared, replayed, "every state that broke query conservativity is compared");
  // Queries that name an undeclared boundary, planted on the first ten states of each suite.
  let undeclared = 0;
  for (const suite of [...Object.values(SUITES), UNDETERMINED_SUITE, ALPHA_SUITE]) {
    for (const seed of suiteSeeds(suite.id, 10).seeds) {
      const state = randomState(new Rng(seed), suite.profile);
      undeclared += checkUndeclared(exe, state, new Rng(seed ^ 0x5bd1e995), `[undeclared suite=${suite.name} seed=${seed}]`);
    }
  }
  assert.ok(undeclared > 0, "some query that names an undeclared boundary is checked");
  // The comparison is not vacuous: states are compared, their models are three-valued, most of
  // the undetermined suite's are, an ambiguous Scoped Cut is matched, and a planted query cycle is
  // compared.
  if (!replay) {
    assert.ok(tally.compared > 0, "some state of SUITES is compared");
    assert.ok(tally.values.u > 0, "some atom is undefined in some state of SUITES");
    assert.ok(
      2 * cycles.threeValued >= cycles.compared,
      `at least half of the undetermined suite's compared states have an undefined atom (${cycles.threeValued} of ${cycles.compared})`,
    );
    assert.ok(tally.ambiguousCut + cycles.ambiguousCut > 0, "some state needs an ambiguous meet for a Scoped Cut");
    assert.ok(alpha.alphaVariants > 0, "some compared state of the alpha-variant suite spells one item two ways");
    assert.ok(cycles.queryCycles > 0, "some compared state of the undetermined suite plants a query cycle through Σ");
  }
  const line = (t: Tally, n: number): string => {
    const skipped = [...t.skipped].map(([reason, k]) => `${k} ${reason}`);
    return (
      `${t.compared} of ${n} states agree and meet the ${LAWS} laws (${t.rules} rules, ${t.slots} slots; atom values ` +
      `${t.values.t} true, ${t.values.f} false, ${t.values.u} undefined; ${t.threeValued} states with an undefined atom); ` +
      `${t.ambiguousCut} report the same ambiguous Scoped Cut; ` +
      `${t.overlapUnknown} need an ambiguous meet only to report OverlapUnknown, with no Scoped Cut needing one in Lean; ` +
      `${t.alphaVariants} compared states spell one item two ways; ` +
      `${t.queryCycles} plant a query cycle through Σ; ` +
      `skipped: ${skipped.length === 0 ? "none" : skipped.join(", ")}`
    );
  };
  console.log(`lean-pi: SUITES: ${line(tally, counts.get(tally) ?? 0)}`);
  console.log(`lean-pi: ${UNDETERMINED_SUITE.name}: ${line(cycles, counts.get(cycles) ?? 0)}`);
  console.log(`lean-pi: ${ALPHA_SUITE.name}: ${line(alpha, counts.get(alpha) ?? 0)}`);
  console.log(`lean-pi: query-conservativity seeds: ${line(conservativity, replayed)}`);
  console.log(`lean-pi: ${undeclared} queries that name an undeclared boundary are refused by all three`);
}

main();
