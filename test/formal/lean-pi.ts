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
 * other state the script checks that the two agree. Each cover goes with item 5's judgment that it is
 * witnessed, as the kernel gives it (`isWitnessedCover`); `evalPi` refuses a cover not judged witnessed
 * (`unwitnessedCover`), the condition the Lean MT-4 (3) takes as `CoversWitnessed`.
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
 * The states of these suites hold no recorded theorem, as the oracle reads none (A15). The theorem
 * suite compares Lean with the kernel alone on states that hold them (test/random-derivations.ts):
 * random base observations on boundaries whose overlaps are all known, derivations built from every
 * rule kind of UL-Core and admitted by the proof checker (`admitVerifiedDerivation`), and then
 * sometimes `Retract` of a base observation a theorem names with its fact observed again under a new
 * identifier, `Withdraw` of a cover a theorem names, or an observation that obstructs a theorem in
 * force; with them the three states of
 * `crossingTheoremStates`, the twin of formal/ULFormal/Pi/ExamplesThm.lean, whose theorem on `K1`
 * has a premise on the disjoint `K2`. A derivation may use refl-intro, so Σ can hold stage-indexed
 * reflections, and the kernel gives each the value its judgment has at that stage. Each state goes
 * to `pieval` with its theorems, the base observations each names with their identifiers, the
 * minimal covers and the covers the theorems name that the kernel judges witnessed, and the
 * reflection values, read off the kernel's model (its
 * premise-free `refl-eval` entries, on every boundary). Then
 *
 * - every theorem the kernel recorded is chained, in Lean (`RecordedTheorem.chained`, and `evalPi`
 *   accepts the state) and by the same moves read from the kernel's boundaries (`isChained`);
 * - Lean's `inForce` is the kernel's: every named base observation in G±, every named cover witnessed;
 * - Lean's `live`, `ThmLive` of formal/ULFormal/Pi/MT8b.lean, is whether the kernel's model holds a
 *   `Live` entry of the theorem's own rule (rule `theorem`, leaf `@thm:<id>`), as `isEntryLive` reads it;
 * - U(Σ, ∅) is the kernel's as α-classes, and the local status, the authority of each polarity,
 *   obstruction and the revision obligations read from the Lean values are the kernel's on every slot;
 * - the observations sent in the reverse order give the same values and the same theorem verdicts
 *   (MT-8b, Order Independence).
 *
 * The script fails unless some theorem is `Live`, some is out of force, some is in force and not
 * `Live`, some has a premise on a boundary disjoint from its own, some reflection item has a value,
 * some random state retracts a named
 * base and observes its fact again, and some withdraws a named cover.
 *
 * The refinement suite compares the `M1 + M2` check of formal/ULFormal/Pi/Refine.lean
 * (`m1m2Refusal`) with the kernel's `refineBoundary`, against the kernel alone, on the cases of
 * test/random-refinements.ts: the named requests of the specification and of the audit rows on M1
 * (the attempts of spec/worked-examples.md §2, Corollary (a) and (b) of MT-7, R24, R28 in both
 * declaration orders, and R40 to R43 of audit-mt7-statement), and random cases, each a sequence of
 * observations, retractions, incompatibilities and two to four requests. Before each request, Σ goes
 * to `pieval` in refinement mode with the refinements admitted so far, the kinds of handles
 * (`BoundaryAlgebra.contingent`) and the request. Then
 *
 * - Lean's verdict is the kernel's; a criterion that names both a handle outside Dom(B) and a
 *   contingent one may read either, since the kernel reports the first it collects, and Lean's
 *   default-deny `linkNotClosed` must never occur;
 * - past the checks before M2, the status of the universal that M2 reads is the kernel's;
 * - after an admitted request, `State.refine` gives the kernel's U(Σ', ∅) as α-classes and the
 *   kernel's status of the universal;
 * - the revision obligations against refinements (`refinementObligations`) are the kernel's before
 *   each request, after each admission, and after every other step of a named case or in the last
 *   state of a random one.
 *
 * The script fails unless some request is admitted with its universal in Collision and some is
 * refused by a path of M1(i) through a conditional alone; and, unless a seed is replayed, some request
 * gives each reason of the check, some admitted request excises a contingent handle and so passes
 * M1(iii), some is refused by a path of M1(i) through an incompatibility alone, some criterion names
 * both kinds of handle, and some obligation is compared.
 *
 * The definitions suite compares the formation check of MT-2 in formal/ULFormal/Pi/Defs.lean
 * (`checkDefs`, which `checkDefs_ok_iff` proves to admit exactly the systems meeting MT-2's
 * conditions with CORE-3's level cover) with the kernel's `checkRecursiveDefinitionSystem`, on the
 * systems of test/random-definitions.ts: the named ones (the four vectors, cross-stage reflection
 * and the systems of the audit of MT-2's statement) and random ones, all in one run of `pieval`.
 * Lean's result must be the kernel's: the same acceptance, the same label for a refusal and the same
 * `minLevel` for an acceptance. Unless a seed is replayed, the script fails unless each label and
 * acceptance occur at least 50 times in 1,500 random systems (scaled by UL_FUZZ_MULTIPLIER) and at
 * least a fifth of them are accepted.
 *
 * Usage: node test/formal/lean-pi.ts <pieval executable>
 * (formal/.lake/build/bin/pieval after `lake build` in formal/). UL_FUZZ_MULTIPLIER and
 * UL_FUZZ_SEED act as in test/differential.test.ts. Exits with 1 at the first disagreement.
 */

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { BOT_BOUNDARY, type BoundarySystem } from "../../src/boundary.ts";
import type { Authority, LocalStatus, M1RefinementRequest } from "../../src/engine.ts";
import { checkRecursiveDefinitionSystem, itemKey, type Item, type Polarity } from "../../src/syntax.ts";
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
import {
  crossingTheoremStates,
  isChained,
  isInForce,
  randomTheoremState,
  type ObservationRecord,
  type TheoremRecord,
  type TheoremState,
} from "../random-derivations.ts";
import { namedDefinitionSystems, randomDefinitionSystem, type DefinitionSystem } from "../random-definitions.ts";
import {
  bindVariable,
  criterionInstance,
  namedRefineCases,
  randomRefineCase,
  RefineWorld,
  type RefineCase,
  type Verdict,
} from "../random-refinements.ts";

const MAX_RULES = Number(process.env.UL_PI_MAX_RULES ?? 200000);
/** The checks of the laws of items 4 and 5 that `pieval` prints (`BoundaryAlgebra.lawsB`). */
const LAWS = 8;
/** The random refinement cases, before UL_FUZZ_MULTIPLIER. */
const REFINE_CASES = 30;
/** The random definition systems, before UL_FUZZ_MULTIPLIER. */
const DEFINITION_CASES = 1500;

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

/**
 * Item 5's judgment of each cover `pieval` reads, from the kernel (`BoundarySystem.isWitnessedCover`):
 * `evalPi` refuses a cover in `covers` that `witnessed` does not list (`unwitnessedCover`), so a cover the
 * kernel does not judge witnessed fails the comparison.
 */
function judgedCovers(bs: BoundarySystem, covers: Covers): { boundary: string; cells: string[] }[] {
  return [...covers].flatMap(([b, cs]) => cs.filter((cells) => bs.isWitnessedCover(b, cells)).map((cells) => ({ boundary: b, cells: [...cells] })));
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
      witnessed: judgedCovers(bs, covers),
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
        readonly theorems: readonly { readonly inForce: boolean; readonly chained: boolean; readonly live: boolean }[];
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

// ---------------------------------------------------------------- recorded theorems

type TheoremTally = {
  states: number;
  compared: number;
  slots: number;
  theorems: number;
  live: number;
  notLive: number;
  outOfForce: number;
  /** Theorems in force whose record is not Live: their slot or a premise is obstructed or not Live. */
  inForceNotLive: number;
  crossing: number;
  /** Reflection values sent to Lean, read off the kernel's model. */
  reflections: number;
  reobserved: number;
  withdrawn: number;
  skipped: Map<string, number>;
};

/**
 * The kernel's reflection values: the premise-free `refl-eval` entries of its model, which it gives
 * a reflection item on every boundary of 𝔅(Σ) or on none.
 */
function kernelReflections(
  snap: ReturnType<TheoremState["engine"]["evaluate"]>,
  boundaries: readonly string[],
  ctx: string,
): { readonly polarity: Polarity; readonly item: Item }[] {
  const out: { readonly polarity: Polarity; readonly item: Item }[] = [];
  for (const item of snap.universe()) {
    for (const polarity of ["+", "-"] as const) {
      const on = boundaries.filter((b) =>
        snap.allGrounds(b, polarity, item).some((e) => e.provenance.kind === "structural" && e.provenance.rule === "refl-eval"),
      );
      assert.ok(on.length === 0 || on.length === boundaries.length, `${ctx} the kernel gives the value ${polarity} of ${itemKey(item)} on every boundary or none`);
      if (on.length > 0) {
        assert.equal(item.kind, "refl", `${ctx} only a reflection item has a reflection value`);
        out.push({ polarity, item });
      }
    }
  }
  return out;
}

function theoremSigmaJson(
  state: TheoremState,
  covers: Covers,
  reflections: readonly { readonly polarity: Polarity; readonly item: Item }[],
  reversed: boolean,
): string {
  const bs = state.boundaries;
  const bounds = [...bs.nonEmptyBoundaries()];
  const declared = [...bounds, BOT_BOUNDARY];
  const items = [
    ...state.observed.map((o) => o.item),
    ...state.incompatibilities.flatMap((c) => [c.left, c.right]),
    ...state.theorems.flatMap((t) => [t.item, ...t.requiredGrounds.map((g) => g.item)]),
  ];
  const relations = new Set<string>();
  for (const item of items) {
    relationsOf(item, relations);
  }
  const observation = (o: ObservationRecord) => ({ boundary: o.boundary, polarity: o.polarity, item: o.item, id: o.id });
  const current = state.observed.filter((o) => state.current.has(o.baseId)).map(observation);
  const named = new Map<string, { boundary: string; cells: string[] }>();
  for (const c of judgedCovers(bs, covers)) {
    named.set(JSON.stringify([c.boundary, ...c.cells]), c);
  }
  for (const c of state.theorems.flatMap((t) => t.requiredCovers)) {
    if (bs.isWitnessedCover(c.boundary, c.cells)) {
      named.set(JSON.stringify([c.boundary, ...c.cells]), { boundary: c.boundary, cells: [...c.cells] });
    }
  }
  const base = (id: string): ObservationRecord => {
    const o = state.observed.find((x) => x.baseId === id);
    assert.ok(o !== undefined, `the base observation ${id} a theorem names was made`);
    return o;
  };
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
      witnessed: [...named.values()],
    },
    observations: reversed ? current.reverse() : current,
    incompatibilities: state.incompatibilities.map((c) => ({ boundary: c.boundary, left: c.left, right: c.right })),
    collapses: [],
    closedDomains: [],
    history: state.observed.map((o) => o.item),
    queries: [],
    maxRules: MAX_RULES,
    reflections,
    theorems: state.theorems.map((t) => ({
      boundary: t.boundary,
      polarity: t.polarity,
      item: t.item,
      bases: t.requiredBaseIds.map((id) => observation(base(id))),
      grounds: t.requiredGrounds.map((g) => ({ boundary: g.boundary, polarity: g.polarity, item: g.item })),
      covers: t.requiredCovers.map((c) => ({ boundary: c.boundary, cells: [...c.cells] })),
    })),
  });
}

/** Whether the kernel's model holds a Live entry of the theorem's own rule. */
function kernelTheoremLive(snap: ReturnType<TheoremState["engine"]["evaluate"]>, t: TheoremRecord): boolean {
  return snap
    .liveGrounds(t.boundary, t.polarity, t.item)
    .some((g) => g.provenance.kind === "derived" && g.provenance.rule === "theorem" && g.provenance.baseLeaves.includes(`@thm:${t.theoremId}`));
}

/** The Lean values by slot, keyed by boundary and α-class, with the theorem verdicts. */
function leanReading(lean: Extract<LeanOutput, { ok: unknown }>["ok"]): unknown {
  const nu = lean.universe.length;
  const slots = lean.boundaries.flatMap((b, i) => lean.universe.map((item, a) => [JSON.stringify([b, lnKey(item)]), lean.values[i * nu + a]] as const));
  return { slots: slots.sort(([x], [y]) => (x < y ? -1 : x > y ? 1 : 0)), theorems: lean.theorems };
}

function checkTheoremState(exe: string, state: TheoremState, ctx: string, tally: TheoremTally, expectLive?: boolean): void {
  tally.states += 1;
  const covers = kernelCovers(state.boundaries);
  assert.ok(covers !== undefined, `${ctx} the theorem world judges its covers with no ambiguous meet`);
  const minimalCovers = new Map([...covers].map(([b, cs]) => [b, minimal(cs).map((c) => JSON.parse(c) as string[])] as const));
  const snap = state.engine.evaluate([]);
  const reflections = kernelReflections(snap, state.boundaries.nonEmptyBoundaries(), ctx);
  const lean = runLean(exe, theoremSigmaJson(state, minimalCovers, reflections, false), ctx);
  if ("skipped" in lean) {
    tally.skipped.set(`more than ${lean.skipped.limit} rules`, (tally.skipped.get(`more than ${lean.skipped.limit} rules`) ?? 0) + 1);
    return;
  }
  assert.ok("ok" in lean, `${ctx} Lean accepts the state the kernel holds (Lean: ${"error" in lean ? lean.error.message : "?"})`);
  const out = lean.ok;

  // U(Σ, ∅) and every slot, against the kernel.
  const leanKeys = out.universe.map(lnKey);
  const index = new Map(leanKeys.map((k, i) => [k, i] as const));
  assert.equal(index.size, leanKeys.length, `${ctx} Lean's U(Σ, ∅) holds each α-class once`);
  const universe = snap.universe();
  assert.deepEqual([...index.keys()].sort(), [...new Set(universe.map(alphaKey))].sort(), `${ctx} U(Σ, ∅) as α-classes: Lean and the kernel`);
  const nu = out.universe.length;
  const leanRevision = new Set<string>();
  out.boundaries.forEach((b, i) => {
    for (const item of universe) {
      const label = `${ctx} (${b}, ${itemKey(item)})`;
      const letters = out.values[i * nu + (index.get(alphaKey(item)) ?? -1)];
      assert.ok(letters !== undefined && letters.length === 6, `${label} Lean has the slot`);
      const read = readLetters(letters);
      assert.equal(snap.localStatus(b, item), read.localStatus, `${label} local status: kernel and Lean`);
      for (const p of ["+", "-"] as const) {
        assert.equal(snap.authorityOf(b, p, item), read.authority[p], `${label} authority ${p}: kernel and Lean`);
      }
      assert.equal(snap.isObstructed(b, item), read.obstructed, `${label} obstruction: kernel and Lean`);
      if (read.revision) {
        leanRevision.add(JSON.stringify([b, alphaKey(item)]));
      }
      tally.slots += 1;
    }
  });
  const byItemKey = new Map(universe.map((item) => [itemKey(item), alphaKey(item)] as const));
  const kernelRevision = snap.revisionObligations().map((r) => JSON.stringify([r.boundary, byItemKey.get(r.itemKey)]));
  assert.deepEqual([...new Set(kernelRevision)].sort(), [...leanRevision].sort(), `${ctx} revision obligations: kernel and Lean`);
  for (const [law, holds] of Object.entries(out.laws)) {
    assert.equal(holds, true, `${ctx} the theorem world meets ${law}`);
  }

  // Every theorem: chained, in force and Live as the kernel holds it.
  assert.equal(out.theorems.length, state.theorems.length, `${ctx} Lean reads every theorem`);
  state.theorems.forEach((t, i) => {
    const label = `${ctx} theorem ${t.theoremId} (${t.boundary} ⊩${t.polarity} ${itemKey(t.item)})`;
    const verdict = out.theorems[i];
    assert.ok(verdict !== undefined, `${label} has a Lean verdict`);
    assert.equal(verdict.chained, true, `${label} is chained in Lean`);
    assert.equal(isChained(state.boundaries, state.observed, t), true, `${label} is chained on the kernel's boundaries`);
    assert.equal(verdict.inForce, isInForce(state, t), `${label} in force: kernel and Lean`);
    const live = kernelTheoremLive(snap, t);
    assert.equal(verdict.live, live, `${label} Live: the kernel's entry and Lean's ThmLive`);
    if (expectLive !== undefined) {
      assert.equal(live, expectLive, `${label} Live as expected`);
    }
    const premises = [
      ...t.requiredBaseIds.map((id) => state.observed.find((o) => o.baseId === id)?.boundary ?? t.boundary),
      ...t.requiredGrounds.map((g) => g.boundary),
    ];
    if (premises.some((b) => meetOf(state.boundaries, t.boundary, b).kind === "disjoint")) {
      tally.crossing += 1;
    }
    tally.theorems += 1;
    if (live) {
      tally.live += 1;
    } else {
      tally.notLive += 1;
    }
    if (!verdict.inForce) {
      tally.outOfForce += 1;
    } else if (!live) {
      tally.inForceNotLive += 1;
    }
  });

  // The observations in the reverse order give the same answer.
  const reversed = runLean(exe, theoremSigmaJson(state, minimalCovers, reflections, true), `${ctx} reversed`);
  assert.ok("ok" in reversed, `${ctx} Lean accepts the state with its observations reversed`);
  assert.deepEqual(leanReading(reversed.ok), leanReading(out), `${ctx} the observations in the reverse order give the same values and verdicts`);

  tally.compared += 1;
  tally.reflections += reflections.length;
  if (state.reobserved) {
    tally.reobserved += 1;
  }
  if (state.withdrewNamedCover) {
    tally.withdrawn += 1;
  }
}

function theoremSuite(exe: string): { readonly tally: TheoremTally; readonly replay: boolean } {
  const tally: TheoremTally = {
    states: 0,
    compared: 0,
    slots: 0,
    theorems: 0,
    live: 0,
    notLive: 0,
    outOfForce: 0,
    inForceNotLive: 0,
    crossing: 0,
    reflections: 0,
    reobserved: 0,
    withdrawn: 0,
    skipped: new Map(),
  };
  for (const { label, state, live } of crossingTheoremStates()) {
    checkTheoremState(exe, state, `[${label}]`, tally, live);
  }
  const { seeds, replay } = suiteSeeds(45, 40);
  for (const seed of seeds) {
    checkTheoremState(exe, randomTheoremState(new Rng(seed), { reflections: true }), `[theorems seed=${seed}; replay with UL_FUZZ_SEED=${seed}]`, tally);
  }
  return { tally, replay };
}

// ---------------------------------------------------------------- refinements (MT-7)

type LeanObligation = { readonly from: string; readonly to: string; readonly handle: string; readonly instance: unknown };
type LeanRequest = {
  readonly verdict: Verdict;
  readonly reason: string;
  readonly foreign: boolean;
  readonly contingent: boolean;
  readonly statusBefore: LocalStatus | null;
  readonly after?: { readonly universe: unknown[]; readonly status: LocalStatus | null; readonly obligations: LeanObligation[] };
};
type LeanRefine = { readonly refine: { readonly obligations: LeanObligation[]; readonly request?: LeanRequest } };

/** The verdicts given before M2 evaluates the universal. */
const BEFORE_M2: ReadonlySet<Verdict> = new Set(["notSubBoundary", "outsideDomains", "undeclaredBoundary", "targetAbsent", "emptyExcision"]);

/** The reasons of `m1m2Refusal` that some compared request must give, `admitted` included. */
const REASONS = [
  "admitted",
  "notSubBoundary",
  "outsideDomains",
  "undeclaredBoundary",
  "targetAbsent",
  "emptyExcision",
  "notRefuted",
  "circularDirect",
  "circularLink",
  "namesHandle",
  "vacuousExcision",
  "survivorExcluded",
  "noWitness",
  "unbound",
];

type RefineTally = {
  cases: number;
  requests: number;
  reasons: Map<string, number>;
  /** Criteria that name both a handle outside Dom(B) and a contingent one, where either verdict is the kernel's. */
  bothKinds: number;
  /** Admitted requests that excise a contingent handle, and so pass M1(iii). */
  admittedContingent: number;
  /** Admitted requests whose universal was in Collision. */
  admittedCollision: number;
  /** Refusals by a path of M1(i) in a state with no incompatibility, and in one with no conditional. */
  linkByConditional: number;
  linkByIncompatibility: number;
  /** States whose revision obligations against refinements were compared, and the obligations among them. */
  obligationStates: number;
  obligations: number;
  statusKept: number;
  statusChanged: number;
};

const requestJson = (r: M1RefinementRequest, variable: string) => ({
  from: r.fromBoundary,
  to: r.toBoundary,
  universal: r.originalUniversal,
  target: r.targetRelation,
  criterion: r.criterionItem,
  variable,
});

/** Σ of a refinement world for `pieval`, in refinement mode, with the request when given. */
function refineSigmaJson(world: RefineWorld, request: M1RefinementRequest | undefined): string {
  const bs = world.boundaries;
  const bounds = [...bs.nonEmptyBoundaries()];
  const declared = [...bounds, BOT_BOUNDARY];
  const relations = new Set<string>();
  for (const item of [...world.tracked, ...(request !== undefined ? [request.originalUniversal, request.criterionItem] : [])]) {
    relationsOf(item, relations);
  }
  const covers = kernelCovers(bs);
  assert.ok(covers !== undefined, "a refinement world judges its covers with no ambiguous meet");
  const minimalCovers = new Map([...covers].map(([b, cs]) => [b, minimal(cs).map((c) => JSON.parse(c) as string[])] as const));
  return JSON.stringify({
    algebra: {
      bounds,
      bot: BOT_BOUNDARY,
      declared,
      refines: bounds.flatMap((sub) => declared.filter((sup) => bs.refines(sub, sup)).map((sup) => [sub, sup])),
      meets: bounds.flatMap((b1) => bounds.map((b2) => meetOf(bs, b1, b2))),
      handles: declared.map((d) => ({ boundary: d, handles: bs.handlesOf(d).map((h) => h.id) })),
      native: declared.map((d) => ({ boundary: d, relations: [...relations].filter((r) => bs.hasNativeRelation(d, r)) })),
      covers: bounds.map((b) => ({ boundary: b, cells: minimalCovers.get(b) ?? [] })),
      witnessed: judgedCovers(bs, minimalCovers),
      contingent: declared.map((d) => ({ boundary: d, handles: bs.handlesOf(d).filter((h) => h.kind === "contingent").map((h) => h.id) })),
    },
    observations: world.inForce().map((o) => ({ boundary: o.boundary, polarity: o.polarity, item: o.item, id: o.id })),
    incompatibilities: world.incompatibilities,
    collapses: [],
    closedDomains: [],
    history: world.tracked,
    queries: [],
    refinements: world.refinements.map((r) => requestJson(r.request, r.variable)),
    refine: request !== undefined ? { request: requestJson(request, bindVariable(request)) } : {},
  });
}

function runRefine(exe: string, world: RefineWorld, request: M1RefinementRequest | undefined, ctx: string): LeanRefine["refine"] {
  const out = runLean(exe, refineSigmaJson(world, request), ctx) as unknown as LeanRefine;
  assert.ok(out.refine !== undefined, `${ctx} pieval answers in refinement mode`);
  return out.refine;
}

/** The kernel's and Lean's revision obligations against refinements agree, as multisets keyed by α-class. */
function compareObligations(world: RefineWorld, snap: ReturnType<RefineWorld["engine"]["evaluate"]>, lean: readonly LeanObligation[], ctx: string, tally: RefineTally): void {
  const classes = new Map<string, string>();
  for (const r of world.refinements) {
    for (const h of world.boundaries.handlesOf(r.request.toBoundary)) {
      const instance = criterionInstance(r.request, h.id);
      classes.set(itemKey(instance), alphaKey(instance));
    }
  }
  const kernel = snap.refinementObligations().map((o) => JSON.stringify([o.fromBoundary, o.toBoundary, o.handle, classes.get(o.criterionKey) ?? o.criterionKey]));
  const ours = lean.map((o) => JSON.stringify([o.from, o.to, o.handle, lnKey(o.instance)]));
  assert.deepEqual(ours.sort(), kernel.sort(), `${ctx} revision obligations against refinements: Lean and the kernel`);
  tally.obligationStates += 1;
  tally.obligations += kernel.length;
}

/**
 * Run a refinement case step by step, comparing every request with Lean, and the revision
 * obligations before each request, after each admission, and after every other step
 * (`everyStep`) or in the last state.
 */
function checkRefineCase(exe: string, c: RefineCase, tally: RefineTally, everyStep: boolean): void {
  const world = new RefineWorld(c.boundaries());
  tally.cases += 1;
  c.steps.forEach((step, i) => {
    const ctx = `[${c.label}] step ${i}`;
    if (step.kind !== "request") {
      world.apply(step);
      if (world.refinements.length > 0 && everyStep) {
        compareObligations(world, world.engine.evaluate([]), runRefine(exe, world, undefined, ctx).obligations, ctx, tally);
      }
      return;
    }
    const r = step.request;
    const out = runRefine(exe, world, r, ctx);
    if (world.refinements.length > 0) {
      compareObligations(world, world.engine.evaluate([]), out.obligations, `${ctx} before the request`, tally);
    }
    const lean = out.request;
    assert.ok(lean !== undefined, `${ctx} Lean checks the request`);
    const kernelBefore = BEFORE_M2.has(lean.verdict) ? undefined : world.engine.evaluate([r.originalUniversal]).localStatus(r.fromBoundary, r.originalUniversal);
    const answer = world.apply(step);
    assert.ok(answer !== undefined, `${ctx} the kernel answers the request`);
    if (step.expect !== undefined) {
      assert.equal(answer.verdict, step.expect, `${ctx} the kernel's verdict as the case expects (${answer.message})`);
    }
    if (lean.foreign && lean.contingent) {
      // The kernel reports the first offending handle of δ, in the order it collects them.
      assert.ok(answer.verdict === "foreignHandle" || answer.verdict === "contingentExcision", `${ctx} a criterion naming both kinds of handle: the kernel says ${answer.verdict} (${answer.message})`);
      tally.bothKinds += 1;
    } else {
      assert.equal(lean.verdict, answer.verdict, `${ctx} the verdict: Lean (${lean.reason}) and the kernel (${answer.message})`);
    }
    tally.requests += 1;
    tally.reasons.set(lean.reason, (tally.reasons.get(lean.reason) ?? 0) + 1);
    if (kernelBefore !== undefined) {
      assert.equal(lean.statusBefore, kernelBefore, `${ctx} the status of the universal on ${r.fromBoundary} that M2 reads: Lean and the kernel`);
    }
    if (lean.reason === "circularLink") {
      const conditional = world.tracked.some((item) => item.kind === "implies");
      if (world.incompatibilities.length === 0) {
        tally.linkByConditional += 1;
      } else if (!conditional) {
        tally.linkByIncompatibility += 1;
      }
    }
    if (answer.verdict !== "admitted") {
      assert.equal(lean.after, undefined, `${ctx} Lean gives no state after a refused request`);
      return;
    }
    assert.equal(lean.statusBefore, answer.statusBefore ?? null, `${ctx} the status M2 read: Lean and the kernel's M1Result`);
    const after = lean.after;
    assert.ok(after !== undefined, `${ctx} Lean gives the state after the admitted request`);
    const snap = world.engine.evaluate([]);
    assert.deepEqual([...new Set(after.universe.map(lnKey))].sort(), [...new Set(snap.universe().map(alphaKey))].sort(), `${ctx} U(Σ', ∅) as α-classes: Lean's State.refine and the kernel`);
    const statusAfter = snap.localStatus(r.fromBoundary, r.originalUniversal);
    assert.equal(after.status, statusAfter, `${ctx} the status of the universal after RefineBoundary: Lean and the kernel`);
    compareObligations(world, snap, after.obligations, `${ctx} after RefineBoundary`, tally);
    if (statusAfter === answer.statusBefore) {
      tally.statusKept += 1;
    } else {
      tally.statusChanged += 1;
    }
    if (answer.statusBefore === "Collision") {
      tally.admittedCollision += 1;
    }
    const kept = new Set(world.boundaries.handlesOf(r.toBoundary).map((h) => h.id));
    if (world.boundaries.handlesOf(r.fromBoundary).some((h) => h.kind === "contingent" && !kept.has(h.id))) {
      tally.admittedContingent += 1;
    }
  });
  const last = c.steps[c.steps.length - 1];
  if (!everyStep && world.refinements.length > 0 && last !== undefined) {
    const ctx = `[${c.label}] the last state`;
    compareObligations(world, world.engine.evaluate([]), runRefine(exe, world, undefined, ctx).obligations, ctx, tally);
  }
}

function refineSuite(exe: string): { readonly tally: RefineTally; readonly replay: boolean } {
  const tally: RefineTally = {
    cases: 0,
    requests: 0,
    reasons: new Map(),
    bothKinds: 0,
    admittedContingent: 0,
    admittedCollision: 0,
    linkByConditional: 0,
    linkByIncompatibility: 0,
    obligationStates: 0,
    obligations: 0,
    statusKept: 0,
    statusChanged: 0,
  };
  for (const c of namedRefineCases()) {
    checkRefineCase(exe, c, tally, true);
  }
  const { seeds, replay } = suiteSeeds(46, REFINE_CASES);
  for (const seed of seeds) {
    checkRefineCase(exe, randomRefineCase(new Rng(seed), `refinements seed=${seed}; replay with UL_FUZZ_SEED=${seed}`), tally, false);
  }
  return { tally, replay };
}

// ---------------------------------------------------------------- definition systems (MT-2)

type DefinitionTally = {
  systems: number;
  random: number;
  results: Map<string, number>;
  byCount: Map<number, number>;
  withReflection: number;
  withConstraint: number;
  withCycle: number;
};

/** Visits every node of an item, the item included. */
function walkItem(item: Item, visit: (node: Item) => void): void {
  visit(item);
  switch (item.kind) {
    case "flip":
      walkItem(item.inner, visit);
      break;
    case "and":
    case "or":
      walkItem(item.left, visit);
      walkItem(item.right, visit);
      break;
    case "implies":
      walkItem(item.antecedent, visit);
      walkItem(item.consequent, visit);
      break;
    case "forall":
    case "exists":
      walkItem(item.body, visit);
      if (item.domainConstraint !== undefined) walkItem(item.domainConstraint, visit);
      break;
    case "refl":
      walkItem(item.targetItem, visit);
      break;
    default:
      break;
  }
}

/** Whether some definition's body holds a node that `test` accepts. */
function holds(sys: DefinitionSystem, test: (node: Item) => boolean): boolean {
  let found = false;
  for (const d of sys.defs) {
    walkItem(d.body, (node) => {
      found ||= test(node);
    });
  }
  return found;
}

/** Whether the dependency graph of the defined names has a directed cycle. */
function hasCycle(sys: DefinitionSystem): boolean {
  const defined = new Set(sys.defs.map((d) => d.name));
  const edges = new Map<string, Set<string>>();
  for (const d of sys.defs) {
    const out = edges.get(d.name) ?? new Set<string>();
    walkItem(d.body, (node) => {
      if (node.kind === "ref" && defined.has(node.name)) out.add(node.name);
    });
    edges.set(d.name, out);
  }
  const reaches = (from: string, to: string): boolean => {
    const seen = new Set<string>();
    const stack = [...(edges.get(from) ?? [])];
    while (stack.length > 0) {
      const n = stack.pop() as string;
      if (n === to) return true;
      if (seen.has(n)) continue;
      seen.add(n);
      stack.push(...(edges.get(n) ?? []));
    }
    return false;
  };
  return [...defined].some((n) => reaches(n, n));
}

function definitionSuite(exe: string): { readonly tally: DefinitionTally; readonly replay: boolean } {
  const systems = namedDefinitionSystems();
  const { seeds, replay } = suiteSeeds(47, DEFINITION_CASES);
  for (const seed of seeds) {
    systems.push(randomDefinitionSystem(new Rng(seed), `definitions seed=${seed}; replay with UL_FUZZ_SEED=${seed}`));
  }
  const input = JSON.stringify({ definitions: systems.map((sys) => ({ defs: sys.defs, external: [...sys.external] })) });
  const run = spawnSync(exe, [], { input, encoding: "utf8", maxBuffer: 1 << 28 });
  if (run.status !== 0) {
    throw new Error(`pieval failed on the definition systems (exit ${run.status}): ${run.stderr}`);
  }
  const out = (JSON.parse(run.stdout) as { definitions: unknown[] }).definitions;
  assert.equal(out.length, systems.length, "pieval gives one result per definition system");
  const tally: DefinitionTally = {
    systems: 0,
    random: seeds.length,
    results: new Map(),
    byCount: new Map(),
    withReflection: 0,
    withConstraint: 0,
    withCycle: 0,
  };
  systems.forEach((sys, i) => {
    const kernel = checkRecursiveDefinitionSystem(sys.defs, sys.external);
    const expected = kernel.ok ? { ok: true, minLevel: kernel.minLevel } : { ok: false, violation: kernel.violation };
    assert.deepEqual(out[i], expected, `[${sys.label}] Lean's formation check gives the kernel's result`);
    if (i < systems.length - seeds.length) return;
    const key = kernel.ok ? "accepted" : kernel.violation;
    tally.systems += 1;
    tally.results.set(key, (tally.results.get(key) ?? 0) + 1);
    tally.byCount.set(sys.defs.length, (tally.byCount.get(sys.defs.length) ?? 0) + 1);
    if (holds(sys, (node) => node.kind === "refl")) tally.withReflection += 1;
    if (holds(sys, (node) => (node.kind === "forall" || node.kind === "exists") && node.domainConstraint !== undefined)) {
      tally.withConstraint += 1;
    }
    if (hasCycle(sys)) tally.withCycle += 1;
  });
  return { tally, replay };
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
  // Recorded theorems, against the kernel alone.
  const theorems = theoremSuite(exe);
  replay ||= theorems.replay;
  const th = theorems.tally;
  assert.ok(th.compared > 0 && th.live > 0 && th.notLive > 0, `some theorem is Live and some is not (${th.live} and ${th.notLive})`);
  assert.ok(th.crossing > 0, "some theorem has a premise on a boundary disjoint from its own");
  assert.ok(th.reflections > 0, "some state gives a reflection item a value");
  assert.ok(th.outOfForce > 0 && th.inForceNotLive > 0, `some theorem is out of force, and some in force is not Live (${th.outOfForce} and ${th.inForceNotLive})`);
  // RefineBoundary requests, against the kernel alone.
  const refinements = refineSuite(exe);
  replay ||= refinements.replay;
  const rf = refinements.tally;
  assert.ok(rf.admittedCollision > 0, "some admitted request finds its universal in Collision");
  assert.ok(rf.linkByConditional > 0, "some request is refused by a path of M1(i) through a conditional alone");
  // Definition systems, against the kernel alone.
  const definitions = definitionSuite(exe);
  replay ||= definitions.replay;
  const df = definitions.tally;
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
    const missing = REASONS.filter((reason) => !rf.reasons.has(reason));
    assert.deepEqual(missing, [], "some request gives each reason of the M1 + M2 check");
    assert.ok(rf.admittedContingent > 0, "some admitted request excises a contingent handle");
    assert.ok(rf.linkByIncompatibility > 0, "some request is refused by a path of M1(i) through an incompatibility alone");
    assert.ok(rf.bothKinds > 0, "some criterion names a handle outside Dom(B) and a contingent one");
    assert.ok(rf.obligations > 0, `some revision obligation against a refinement is compared (${rf.obligations} in ${rf.obligationStates} states)`);
    const least = Math.min(50, Math.floor(df.random / 30));
    for (const key of ["accepted", "left-of-implies", "polarity-flip", "boundary-promotion", "stratification-violation"]) {
      assert.ok((df.results.get(key) ?? 0) >= least, `at least ${least} random definition systems give ${key} (${df.results.get(key) ?? 0})`);
    }
    assert.ok(5 * (df.results.get("accepted") ?? 0) >= df.systems, `at least a fifth of the random definition systems are accepted`);
    assert.ok(th.reobserved > 1 && th.withdrawn > 1, `some random state retracts a named base and observes its fact again (${th.reobserved - 1}), and some withdraws a named cover (${th.withdrawn - 1})`);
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
  const thSkipped = [...th.skipped].map(([reason, k]) => `${k} ${reason}`);
  console.log(
    `lean-pi: recorded theorems: ${th.compared} of ${th.states} states agree with the kernel on ${th.slots} slots, in the reverse order too; ` +
      `${th.theorems} theorems chained, ${th.live} Live, ${th.notLive} not (${th.outOfForce} out of force, ${th.inForceNotLive} in force), ${th.crossing} with a premise on a disjoint boundary; ${th.reflections} reflection values; ` +
      `${th.reobserved} states retract a named base and observe its fact again, ${th.withdrawn} withdraw a named cover; ` +
      `skipped: ${thSkipped.length === 0 ? "none" : thSkipped.join(", ")}`,
  );
  const reasons = [...rf.reasons].sort(([a], [b]) => (a < b ? -1 : 1)).map(([reason, k]) => `${k} ${reason}`);
  console.log(
    `lean-pi: refinements: ${rf.requests} requests of ${rf.cases} cases get the kernel's verdict from the M1 + M2 check (${reasons.join(", ")}), ` +
      `${rf.bothKinds} naming both kinds of handle; ${rf.admittedContingent} admitted past M1(iii), ${rf.admittedCollision} in Collision; ` +
      `${rf.linkByConditional} M1(i) paths through conditionals alone, ${rf.linkByIncompatibility} through incompatibilities alone; ` +
      `after RefineBoundary the status is kept ${rf.statusKept} times, changed ${rf.statusChanged}; ` +
      `${rf.obligations} revision obligations in ${rf.obligationStates} states agree`,
  );
  const results = [...df.results].sort(([a], [b]) => (a < b ? -1 : 1)).map(([key, k]) => `${k} ${key}`);
  const perCount = [...df.byCount].sort(([a], [b]) => a - b).map(([n, k]) => `${k} with ${n}`);
  console.log(
    `lean-pi: definitions: the named systems and ${df.systems} random ones get the kernel's result from the formation check (${results.join(", ")}); ` +
      `definitions per system: ${perCount.join(", ")}; ${df.withReflection} hold a reflection, ${df.withConstraint} a domain constraint, ${df.withCycle} a cycle`,
  );
}

main();
