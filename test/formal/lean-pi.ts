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
 * - the local status, the authority of each polarity, obstruction, the conflict a slot in
 *   Collision holds (settled or possible) and the revision obligations read from the Lean values
 *   must equal the kernel's (src/engine.ts) for every slot, and that conflict also the oracle's;
 * - the boundaries and the covers must meet every law of items 4 and 5 that the Lean theorems
 *   take as hypotheses (reflexivity and transitivity of ⊑ on 𝔅(Σ), a known meet lies in 𝔅(Σ) and
 *   refines both boundaries, no boundary refines two disjoint ones, the covers' Refinement,
 *   Validity and Meet-Stability, and B ⊓ B = B), by the checks `pieval` prints, each proved to
 *   imply its law (`BoundaryAlgebra.lawsB`, formal/ULFormal/Pi/Cover.lean); `pieval` must print
 *   exactly the checks named in `LAW_NAMES`, so a law added, renamed or dropped in Lean fails here.
 *
 * Items are matched by α-class. Lean's items are locally nameless, so items that differ only in
 * the names of their bound variables are one Lean item (`audit-alpha-equivalent-items`); each
 * oracle row is matched to the Lean item of its α-class, under a key that sorts every atom's roles
 * itself and so does not depend on how either side orders them. The oracle and the kernel identify
 * α-equivalent items (reading-alpha-equivalent-items), so a class has one row, named by one of its members. The states of
 * ALPHA_SUITE name two members of one α-class, and the script fails unless some compared state
 * does.
 *
 * Queries are evaluated above Σ (item 14, Atoms; audit-query-conservativity-cycles). The states of
 * the undetermined suite that plant repro-query-changes-sigma-slot's shape without its theorem, and the ten states of v0.6.0's
 * generator that broke query conservativity (QUERY_CONSERVATIVITY_SEEDS), hold a query that closes a
 * negative cycle through Σ when the program is one stratum, so a Lean evaluator left unstratified
 * would disagree with the kernel and the oracle there. The script fails unless some planted state
 * and all ten replayed states are compared.
 *
 * On the first ten states of each suite, the queries of `undeclaredBoundaryQueries` name a boundary
 * outside 𝔅(Σ), one for each kind of reference item 14 refuses
 * (audit-undeclared-boundary-queries). The kernel and the oracle must refuse each, and Lean
 * must report the error `itemBoundary` for it, naming the same boundary.
 *
 * Slot closures, `CloseSlot(D, u)` (spec/core.md §2 item 7), reach `pieval` as `closedSlots`: those
 * of the random states, and those in force in a refinement case, which `RefineWorld.closedSlots`
 * reads. A fixed state (`checkSlotClosures`) closes the slot of a universal over an empty domain in
 * the kernel, and hands the oracle and `pieval` that slot and one listed for ⊥_B, which the kernel
 * refuses (G67): all three must agree, the slot must ground its universal alone, and the one for
 * ⊥_B nothing (reading-bottom-closure-ignored). The script fails unless some compared state of
 * SUITES closes a slot.
 *
 * The boundaries reach Lean through the `BoundaryAlgebra` interface as tables read from the
 * kernel's boundary system: 𝔅(Σ) (reading-top-in-boundary-set), refinement, the overlap of every pair of 𝔅(Σ) with its meet,
 * or ambiguous (reading-overlap-from-meet-status and reading-ambiguous-meet-error), Dom of every declared boundary (reading-domain-from-boundary-system and reading-top-domain-and-closures), the native relations of the
 * relations the items name (reading-congruence-relational-atoms), and the witnessed covers. The covers are the oracle's ⊆-minimal
 * witnessed covers (PiModel.witnessedCovers): judging covers, and the meets that judgment and base
 * changes need, stay behind the interface ([[lean-binder-encoding]]). Where the oracle stops at an
 * ambiguous meet before it reports its covers, the kernel's witnessed covers stand in; on every
 * other state the script checks that the two agree. Each cover goes with item 5's judgment that it is
 * witnessed, as the kernel gives it (`isWitnessedCover`); `evalPi` refuses a cover not judged witnessed
 * (`unwitnessedCover`), the condition the Lean MT-4 (3) takes as `CoversWitnessed`.
 *
 * A state that needs an ambiguous meet is an error in the kernel and the oracle (reading-ambiguous-meet-error). By where the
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
 * undefined atom, no ambiguous Scoped Cut matched, or no settled or no possible conflict compared.
 *
 * The states of these suites hold no recorded theorem, as the oracle reads none (reading-no-theorem-reflection-values). The theorem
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
 *   obstruction, the kind of each conflict and the revision obligations read from the Lean values are
 *   the kernel's on every slot;
 * - the observations sent in the reverse order give the same values and the same theorem verdicts
 *   (MT-8b, Order Independence).
 *
 * The script fails unless some theorem is `Live`, some is out of force, some is in force and not
 * `Live`, some has a premise on a boundary disjoint from its own, some reflection item has a value,
 * some random state retracts a named
 * base and observes its fact again, some withdraws a named cover, and some slot holds a settled
 * and some a possible conflict.
 *
 * The refinement suite compares the `M1 + M2` check of formal/ULFormal/Pi/Refine.lean
 * (`m1m2Refusal`) with the kernel's `refineBoundary`, against the kernel alone, on the cases of
 * test/random-refinements.ts: the named requests of the specification and of the audit rows on M1
 * (the attempts of spec/worked-examples.md §2, Corollary (a) and (b) of MT-7, repro-m1-guard-bypasses and repro-top-refinement-handle-kind in both
 * declaration orders, and repro-refinement-stays-in-collision, repro-later-observe-collides, repro-derived-counterexample-vanishes and repro-refinement-keeps-counterexample of audit-mt7-statement), random cases, each a sequence of
 * observations, retractions, incompatibilities and two to four requests, and random cases with later
 * transitions among those steps (Declares of boundaries, disjointness, meets and covers, witnessed
 * covers, collapses, closures, Withdraws, recorded theorems and derivations), which the kernel may
 * refuse. A case with later transitions is run only if each state it passes through, replayed by the
 * kernel first, has a ground program of at most UL_PI_LATER_MAX_RULES (default 3000) rules by the oracle's count
 * (the alternating fixpoint of formal/ULFormal/AltFixpoint.lean costs more than linearly in that
 * count, and the few largest cases, up to fifteen thousand rules, took most of the suite's time);
 * the others are skipped and counted, and a replayed seed is run whatever its size. A runner job may
 * raise the bound to run the skipped cases, given a timeout to match. The suite also
 * runs two cases of this script (`ownRefineCases`): one where a Declare grows Dom(⊤_B) under an
 * admitted refinement and one that admits a request in two spellings of its bound variable. And it
 * runs the links that M1(i) follows (CORE-22): for each kind of link, on the target and on the source,
 * a request before the laws and after them (`linkCases`), the same for paths through two laws, `⊥`, a
 * named reference, covers and what the criterion touches through another item, and the random cases
 * of test/random-links.ts, played the same way. Last, it runs the states of CORE-23, the named ones
 * (`evidenceCases`): a reflection that may settle, speak or only contest, on a stage that the evidence
 * closed and on one that it did not; certain records beside possible ones; a closure and a cover that
 * rest on a refinement target; a target left out beside the request's own; what a proof introduces; and
 * a record whose obligations cannot be read, for each reason; and random ones (`randomEvidenceCase`) that
 * mix these acts around one request, counted apart: at the default seeds they must reach each part of the
 * rule that `EVIDENCE_FLOORS` names at least as often as it says.
 * Before each request, Σ goes to `pieval` in refinement mode with the refinements admitted so far,
 * the kinds of handles (`BoundaryAlgebra.contingent`), every witnessed cover, the values of the
 * reflection items and the request; it carries no tracked item for
 * a refinement, as in Lean, where a refinement tracks nothing. With each record and with the request
 * goes what CORE-23 reads beside Σ for that check, its gate (`ULFormal.Pi.Gate`). The data differ in how
 * far the comparison checks them:
 *
 * - data of the state: the marked targets, the parents of each boundary, the boundary on which each past
 *   item was named, and what the proof of a theorem introduces, as the proof checker reports it. Lean
 *   works on them by its own definitions. `unclosed`, the reflections on a past stage that no act of the
 *   evidence followed, is worked out here from the acts of the case and not asked of the kernel, so a
 *   wrong reading of the acts on either side shows as a difference;
 * - readings of the registry: `without`, the boundary system without the targets that the check leaves
 *   out, and `loose`, the covers that stand while no boundary but a target refutes them. They come from
 *   the operations of src/boundary.ts that the kernel itself uses, so a mistake in one of those shows
 *   only where Lean's use of the rest contradicts it;
 * - results of the kernel, which Lean cannot check: the values of the reflections and the three lists of
 *   those that may settle, speak and contest (`evidenceReading`), the reflections whose stage has no
 *   evaluation (`failed`), and which literals of a criterion touched what a reflection of a closed stage
 *   judges (`State.reflectionLinks`, from `closedReflectionLinks`), asked for each record and for the
 *   request. For these the comparison is no second check.
 *
 * Then
 *
 * - Lean's verdict is the kernel's; a criterion that names both a handle outside Dom(B) and a
 *   contingent one may read either, since the kernel reports the first it collects, and Lean's
 *   default-deny `linkNotClosed` must never occur;
 * - past the checks before M2, the status of the universal that M2 reads is the kernel's;
 * - after an admitted request, `State.refine` gives the kernel's U(Σ', ∅) as α-classes and the
 *   kernel's status of the universal when it is queried, which is the status before the request;
 * - the revision obligations against refinements (`refinementObligations`), read for each record alone,
 *   are the kernel's, and a record whose obligations the kernel cannot read is one that Lean lists in
 *   `unread` with the same reason (a target with more than one parent, a reflection on a stage without an
 *   evaluation, an ambiguous meet): before
 *   each request, after each admission, after each admitted later transition, after every other
 *   step of a named case, and in the last state; the state an admitted later transition leaves is
 *   compared by the run before the request that follows it at once, if one does, and otherwise by a
 *   run of its own before the next step;
 * - in the same states but those right after an admission, the standing obligations
 *   (`standingObligations`: each record's request checked again in Σ without that request) are the
 *   kernel's, verdict by verdict in record order, and the narrowing provenance of each record's slot
 *   (B', u[B']) is the kernel's `narrowingProvenanceOf`: for each record with that slot, in record
 *   order, its standing verdict and the handles it owes a revision on. Lean writes a slot once for
 *   each record that has it, and the kernel is asked once for each record too, with the slot's item
 *   and again with an α-variant of it.
 *
 * The kernel and Lean both find "the same request", which `Σ ∖ r` erases, up to the names of bound
 * variables: the kernel by a key of α-normal items, Lean by the locally nameless record. They still
 * differ on an atom's roles, which the kernel takes in any order and Lean in the order given. A state
 * with two records that the kernel counts as one request and Lean as two is kept out of the standing
 * and provenance comparisons, and counted (`requestIdentityGap`). No verdict depends on it, since no
 * check reads a recorded refinement (CORE-18); which reading CORE-16 means for role order is an open
 * point (todo `request-identity-role-order`).
 *
 * No edit of a boundary system removes a refinement, so a recorded theorem stays chained on its
 * boundaries (`isChained`) under every later step. The script checks this after every admitted later
 * transition, and Lean's `checkState` refuses a state that breaks it (`unchainedTheorem`).
 *
 * The script fails unless some request is admitted with its universal in Collision, some is
 * refused by a path of M1(i) through each link kind of CORE-22 alone and some only through a link on
 * the target, some path needs the move up a cover, each kind of value, target, cover and introduced
 * ground of CORE-23 is in some gate, each reason leaves some record unread, some standing obligation and some
 * provenance slot are compared, the slot through an α-variant too, and some state and some
 * admission are compared after a Declare grew a record's refined boundary; and, unless a seed is
 * replayed, some request gives each reason of the check, some admitted request excises a contingent
 * handle and so passes M1(iii),
 * some criterion names both kinds of handle, some obligation is compared, and some run of `pieval`
 * follows each kind of later transition admitted in its case.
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
 * The derivations suite compares the proof checker model of MT-8a in formal/ULFormal/ND/Check.lean
 * (`verify`, `admit`) with the kernel's `verifyDerivation` and `admitVerifiedDerivation`. Each
 * derivation goes to `pieval` with its `Env`, the kernel's answers on the names it uses: the
 * declared boundaries, refinement and meets, closed under known meets; the witnessed covers; the
 * admissible handles, native relations, handles of the domains and handles of Σ; the Live grounds of
 * the snapshot the kernel takes; the value of each reflection by the kernel's refl-intro; monotoneOnly
 * and No-Gluts. The derivations are every candidate that `randomTheoremState` builds in a monotone
 * state, accepted or refused (its `onAttempt` hook); one mutation of each accepted one that is not a
 * bare live-ground (the polarity of a ground, another boundary, a reused assumption identifier, a
 * dropped constraint proof, a cell outside the cover, ex falso on it, a reflection on a stage not yet
 * reached, a variable that is a handle of Σ); the reproductions repro-retract-state-all-live, repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-strong-negation-is-flip, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal of the review of MT-8a; and an
 * open assumption.
 * In each of the three modes Lean's verdict must be the kernel's: the same refusal, or the same
 * boundary, polarity and item (as an α-class) with the same base identifiers, grounds and covers (as
 * sets). Each admission the kernel makes, in the random states (UL-Core) and in the reproductions,
 * must be Lean's, the refusal of a closed +⊥ that `recordTheorem` would refuse included
 * (`unrecordable-theorem`). A kernel exception,
 * and the known difference on a variable that a quantified item binds by name (the kernel's freshness
 * test counts it, the model's locally nameless items have no such name), are skipped and counted.
 * Unless a seed is replayed, every rule kind occurs in some derivation the kernel accepts and concludes
 * some it refuses.
 *
 * Usage: node test/formal/lean-pi.ts <pieval executable>
 * (formal/.lake/build/bin/pieval after `lake build` in formal/). UL_FUZZ_MULTIPLIER and
 * UL_FUZZ_SEED act as in test/differential.test.ts. Exits with 1 at the first disagreement.
 * As each suite finishes, one `lean-pi: progress:` line gives its time and its runs of `pieval`, so a
 * run cancelled midway shows how far it got; the line of the cases with later transitions also names
 * the slowest of them, with seed, runs of `pieval` and time.
 */

import assert from "node:assert/strict";
import { spawnSync, type SpawnSyncReturns } from "node:child_process";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../../src/boundary.ts";
import { isEvidenceAct, scopeOf } from "../../src/gate.ts";
import { admitVerifiedDerivation, verifyDerivation, type DeductionMode, type DerivationResult, type ProofNode } from "../../src/deduction.ts";
import { InquiryEngine, type Authority, type Conflict, type LocalStatus, type M1RefinementRequest } from "../../src/engine.ts";
import {
  and,
  atom,
  bottom,
  checkRecursiveDefinitionSystem,
  collectBoundaryRefs,
  computeItemLevel,
  collectHandles,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  or,
  ref,
  refl,
  reflStatus,
  signedLiterals,
  substituteHandle,
  type Item,
  type Polarity,
} from "../../src/syntax.ts";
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
  proofKinds,
  randomTheoremState,
  RULE_KINDS,
  type ObservationRecord,
  type OnAttempt,
  type TheoremRecord,
  type TheoremState,
} from "../random-derivations.ts";
import { namedDefinitionSystems, randomDefinitionSystem, type DefinitionSystem } from "../random-definitions.ts";
import { KNOWN, randomLinkCase, randomNotKnownCase } from "../random-links.ts";
import {
  bindVariable,
  criterionInstance,
  namedRefineCases,
  randomRefineCase,
  RefineWorld,
  standingVerdict,
  type ObservedRecord,
  type RecordedTheoremStep,
  type RefineCase,
  type RefineStep,
  type Verdict,
} from "../random-refinements.ts";

const MAX_RULES = Number(process.env.UL_PI_MAX_RULES ?? 200000);
/** The checks of the laws of items 4 and 5 that `pieval` prints (`BoundaryAlgebra.lawsB`), by name. */
const LAW_NAMES: readonly string[] = [
  "reflOn",
  "transOn",
  "meetBelow",
  "disjointBelow",
  "cellsBelow",
  "meetIn",
  "valid",
  "meetStable",
  "meetSelf",
];

/** Every check of `LAW_NAMES`, and no other, is printed in `laws` and holds; `meets` says what does. */
function assertLaws(laws: Readonly<Record<string, boolean>>, ctx: string, meets: string): void {
  assert.deepEqual(Object.keys(laws).sort(), [...LAW_NAMES].sort(), `${ctx} Lean checks the laws of LAW_NAMES`);
  for (const [law, holds] of Object.entries(laws)) {
    assert.equal(holds, true, `${ctx} ${meets} ${law}`);
  }
}
/** The random refinement cases, before UL_FUZZ_MULTIPLIER. */
const REFINE_CASES = 30;
/**
 * The seeds of random refinement cases with later transitions, before UL_FUZZ_MULTIPLIER, and the
 * most ground rules, by the oracle's count, that a state of one may have to be run. Of the 82 seeds,
 * 29 cases are run; among them each kind of later transition is admitted, followed by a run of
 * `pieval` and compared right after, a derive is refused and a Withdraw is a no-op.
 */
const REFINE_LATER_CASES = 82;
const REFINE_LATER_MAX_RULES = laterMaxRules(process.env.UL_PI_LATER_MAX_RULES);

/** UL_PI_LATER_MAX_RULES as a non-negative integer, 3000 when unset; any other value is refused. */
function laterMaxRules(value: string | undefined): number {
  if (value === undefined) {
    return 3000;
  }
  if (!/^[0-9]+$/.test(value) || !Number.isSafeInteger(Number(value))) {
    throw new Error(`lean-pi: UL_PI_LATER_MAX_RULES must be a non-negative integer, not ${JSON.stringify(value)}`);
  }
  return Number(value);
}
/**
 * The seeds of each generator of test/random-links.ts, before UL_FUZZ_MULTIPLIER, and the most slots,
 * items of U(Σ, Q) times boundaries, that the last state of a case may have to be run.
 */
const LINK_CASES = 40;
const LINK_MAX_SLOTS = 200;
/**
 * The seeds of the random states of CORE-23 (`randomEvidenceCase`), before UL_FUZZ_MULTIPLIER, and the most
 * ground rules, by the oracle's count, that a state of one may have to be run.
 */
const EVIDENCE_CASES = 40;
const EVIDENCE_MAX_RULES = 1500;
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

/** The overlap of a pair as the kernel reports it, an ambiguous meet included (reading-overlap-from-meet-status and reading-ambiguous-meet-error). */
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

/** The slot closures as `pieval` reads them (`closedSlots`): each a pair of the domain and the universal. */
function slotsJson(slots: readonly Item[]): [string, Item][] {
  return slots.map((u) => {
    assert.ok(u.kind === "forall", `a slot closure closes a universal, not ${itemKey(u)}`);
    return [u.domain, u];
  });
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
    closedSlots: slotsJson(state.closedSlots),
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

/** The runs of `pieval` so far. */
let pievalRuns = 0;

/** One run of `pieval` on `input`, counted. */
function spawnPieval(exe: string, input: string): SpawnSyncReturns<string> {
  pievalRuns += 1;
  return spawnSync(exe, [], { input, encoding: "utf8", maxBuffer: 1 << 28 });
}

/** The clock and the runs of `pieval` at some point, which `progress` measures from. */
type Mark = { readonly ms: number; readonly runs: number };

function mark(): Mark {
  return { ms: performance.now(), runs: pievalRuns };
}

function seconds(ms: number): string {
  return (ms / 1000).toFixed(1);
}

/** One line on stdout as a suite finishes, so that a run cancelled midway shows how far it got. */
function progress(suite: string, since: Mark, detail = ""): void {
  console.log(`lean-pi: progress: ${suite} done in ${seconds(performance.now() - since.ms)} s, ${pievalRuns - since.runs} runs of pieval${detail}`);
}

function runLean(exe: string, input: string, ctx: string): LeanOutput {
  const run = spawnPieval(exe, input);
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
  /** Compared slots in Collision, by the conflict they hold. */
  conflicts: Record<Conflict, number>;
  ambiguousCut: number;
  overlapUnknown: number;
  skipped: Map<string, number>;
  /** Compared states with some undefined atom. */
  threeValued: number;
  /** Compared states that spell one item two ways (audit-alpha-equivalent-items). */
  alphaVariants: number;
  /** Compared states that plant a query closing a cycle through Σ (audit-query-conservativity-cycles). */
  queryCycles: number;
  /** Compared states with a slot closure, `CloseSlot(D, u)` (spec/core.md §2 item 7). */
  slotClosures: number;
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
  readonly conflict: Conflict | null;
  readonly revision: boolean;
} {
  const [recP, recN, liveP, liveN, coll, obs] = [...s];
  const authority = (rec: string | undefined, live: string | undefined): Authority | null =>
    rec !== "t" ? null : live === "t" ? "Live" : live === "u" ? "Undetermined" : "Quarantined";
  return {
    localStatus: coll !== "f" ? "Collision" : recP === "t" ? "Grounded" : recN === "t" ? "Excluded" : "Open",
    authority: { "+": authority(recP, liveP), "-": authority(recN, liveN) },
    obstructed: obs !== "f",
    conflict: coll === "t" ? "settled" : coll === "u" ? "possible" : null,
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
    assert.equal(snap.conflictOf(row.boundary, row.item), read.conflict, `${label} conflict: kernel and Lean`);
    assert.equal(row.conflict, read.conflict, `${label} conflict: the oracle and Lean`);
    if (read.conflict !== null) {
      tally.conflicts[read.conflict] += 1;
    }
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
  assertLaws(lean.laws, ctx, "the boundaries and the oracle's covers meet");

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
      closedSlots: state.closedSlots,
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
    if (state.closedSlots.length > 0) {
      tally.slotClosures += 1;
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
          closedSlots: state.closedSlots,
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
  /** Slots whose conflict Lean and the kernel agree on, by kind. */
  conflicts: { settled: number; possible: number };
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
      assert.equal(snap.conflictOf(b, item), read.conflict, `${label} conflict: kernel and Lean`);
      if (read.conflict !== null) {
        tally.conflicts[read.conflict] += 1;
      }
      if (read.revision) {
        leanRevision.add(JSON.stringify([b, alphaKey(item)]));
      }
      tally.slots += 1;
    }
  });
  const byItemKey = new Map(universe.map((item) => [itemKey(item), alphaKey(item)] as const));
  const kernelRevision = snap.revisionObligations().map((r) => JSON.stringify([r.boundary, byItemKey.get(r.itemKey)]));
  assert.deepEqual([...new Set(kernelRevision)].sort(), [...leanRevision].sort(), `${ctx} revision obligations: kernel and Lean`);
  assertLaws(out.laws, ctx, "the theorem world meets");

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
    conflicts: { settled: 0, possible: 0 },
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
  readonly after?: { readonly universe: unknown[]; readonly status: LocalStatus | null; readonly obligations: LeanObligation[]; readonly unread: LeanStanding[] };
};
/** A record by its boundaries, with the verdict and the reason of its standing refusal: `admitted` for a record that stands. */
type LeanStanding = { readonly from: string; readonly to: string; readonly verdict: Verdict; readonly reason: string };
/** The narrowing provenance of one record's slot: an entry for every record with that slot, with the handles it owes a revision on. */
type LeanSlot = {
  readonly boundary: string;
  readonly item: unknown;
  readonly entries: readonly (LeanStanding & { readonly owed: readonly string[] })[];
};
type LeanRefine = {
  readonly refine: {
    readonly obligations: LeanObligation[];
    /** The records whose obligations cannot be read, each with the reason. */
    readonly unread: LeanStanding[];
    readonly standing: LeanStanding[];
    readonly provenance: LeanSlot[];
    readonly request?: LeanRequest;
  };
};
type RefineSnapshot = ReturnType<InquiryEngine["evaluate"]>;

/** The verdicts given before M2 evaluates the universal, the checks of its sort and of the targets' parents included. */
const BEFORE_M2: ReadonlySet<Verdict> = new Set(["notSubBoundary", "outsideDomains", "undeclaredBoundary", "targetAbsent", "emptyExcision", "outOfSort", "targetParents"]);

/** The reasons of `m1m2Refusal` that some compared request must give, `admitted` included. */
const REASONS = [
  "admitted",
  "notSubBoundary",
  "outsideDomains",
  "undeclaredBoundary",
  "targetAbsent",
  "emptyExcision",
  "outOfSort",
  "notRefuted",
  "circularDirect",
  "circularLink",
  "namesHandle",
  "vacuousExcision",
  "survivorExcluded",
  "noWitness",
  "unbound",
  "targetParents",
  "evalError",
  "crossedMeet",
  "failedStage",
];

/** The reasons for which the obligations of a record cannot be read, each of which some compared state must give. */
const UNREAD_REASONS = ["targetParents", "evalError", "crossedMeet", "failedStage"];

/**
 * Whether a step is a later transition: any but an observation, a Retract, an incompatibility and a
 * request. The kernel may refuse one, and the case goes on in the state it was in, as
 * `runRefineCase` of test/random-refinements.ts runs it.
 */
function laterTransition(step: RefineStep): boolean {
  return !(step.kind === "observe" || step.kind === "retract" || step.kind === "incompatibility" || step.kind === "request");
}

/** A later transition's kind, a Declare's with what it declares. */
function laterKind(step: RefineStep): string {
  return step.kind === "declare" ? `declare ${step.edit.op}` : step.kind;
}

/** Every kind of later transition that `randomRefineCase` draws with `later`. */
const LATER_KINDS = ["declare boundary", "declare disjoint", "declare meet", "declare cover", "witness", "collapse", "close", "close-slot", "withdraw", "theorem", "derive"];

/**
 * Later transitions of one kind: admitted, refused and no-ops (a Withdraw that names nothing in
 * force); the states compared right after an admitted one, by a run of their own or by the run
 * before the request that follows; and the runs of `pieval` in a state that follows an admitted one
 * in its case.
 */
type LaterTally = { admitted: number; refused: number; noop: number; compared: number; followed: number };

/**
 * Where the kernel and Lean read "the same request" differently. `Σ ∖ r` erases every record of `r`'s
 * request; the kernel finds them by a key of α-normal items (`recordedRequestKey`: the bound
 * variables by position, the criterion's variable among them, an atom's roles in any order), Lean by
 * equality of the locally nameless record (`Refinement.sameRequest`: the bound variables by position,
 * the roles in the order given). Two records that differ only in the name of a bound variable are one
 * request to both, and are compared; two whose atoms list the same roles in another order are one
 * request to the kernel and two to Lean (`roles`). Which reading CORE-16 means for role order is an
 * open point that this script does not settle.
 */
type IdentityGap = "roles";
const IDENTITY_GAPS: readonly IdentityGap[] = ["roles"];

/**
 * What the gates given to `pieval` hold (CORE-23), one gate for each record of a state and one for its
 * request: the gates that leave a target out beside the one of their own request, that have a reflection no evidence closed, one with a status
 * among their values, one whose stage has no evaluation, and a cover that stands and is not witnessed; the
 * values that may settle, those that may speak and not settle, and those that may only contest; and, by state, the reflections and the
 * identities that the proofs of its theorems introduce.
 */
type GateTally = {
  gates: number;
  leavingOut: number;
  unclosed: number;
  withStatus: number;
  failed: number;
  looseCovers: number;
  settling: number;
  speakingOnly: number;
  contestingOnly: number;
  introducedReflections: number;
  introducedIdentities: number;
};

type RefineTally = {
  gate: GateTally;
  /** Records whose obligations cannot be read, by Lean's reason. */
  unread: Map<string, number>;
  /** Requests that the well-founded model alone would answer otherwise, by its answer and the kernel's (`wellFoundedVerdict`). */
  turned: Map<string, number>;
  cases: number;
  requests: number;
  reasons: Map<string, number>;
  /** Criteria that name both a handle outside Dom(B) and a contingent one, where either verdict is the kernel's. */
  bothKinds: number;
  /** Admitted requests that excise a contingent handle, and so pass M1(iii). */
  admittedContingent: number;
  /** Admitted requests whose universal was in Collision. */
  admittedCollision: number;
  /** Refusals by a path of M1(i) in a state whose links are all of one kind, by that kind. */
  linkAlone: Map<LinkKind, number>;
  /** Refusals by a path of M1(i) in a state whose links lie on the target alone, and in one whose links all lie on cells below it. */
  linkOnTarget: number;
  linkOnCell: number;
  /** Random cases of test/random-links.ts that were run, and skipped past LINK_MAX_SLOTS. */
  linkCases: number;
  linkSkipped: number;
  /** The reflection items of a closed stage that the kernel gives links of, by whether some literal of the criterion is linked. */
  closedReflections: { linked: number; unlinked: number };
  /** States whose revision obligations against refinements were compared, and the obligations among them. */
  obligationStates: number;
  obligations: number;
  /** Admitted requests, after each of which the universal has the status it had before. */
  admitted: number;
  /** States whose standing obligations and provenance were compared, and the standing obligations among them by Lean's reason. */
  standingStates: number;
  standing: Map<string, number>;
  /** Provenance slots compared, those that two records share, entries that owe a revision, and slots asked again through an α-variant of the item. */
  slots: number;
  sharedSlots: number;
  owing: number;
  alphaQueries: number;
  /** States compared, and admissions, while a record's refined boundary has more handles than when the record was admitted. */
  grownStates: number;
  grownAdmissions: number;
  /** States, and cases, that `requestIdentityGap` keeps out of the standing and provenance comparisons, by gap. */
  identityStates: Map<IdentityGap, number>;
  identityCases: Map<IdentityGap, number>;
  /** Later transitions by `laterKind`, the random cases that draw them, and those skipped past `REFINE_LATER_MAX_RULES`. */
  later: Map<string, LaterTally>;
  laterCases: number;
  laterSkipped: number;
};

function laterTally(tally: RefineTally, kind: string): LaterTally {
  let t = tally.later.get(kind);
  if (t === undefined) {
    t = { admitted: 0, refused: 0, noop: 0, compared: 0, followed: 0 };
    tally.later.set(kind, t);
  }
  return t;
}

const requestJson = (r: M1RefinementRequest, variable: string) => ({
  from: r.fromBoundary,
  to: r.toBoundary,
  universal: r.originalUniversal,
  target: r.targetRelation,
  criterion: r.criterionItem,
  variable,
});

/** What M1(i) queries for `r`: the universal and δ(h) for every handle of Dom(B) (`Refinement.bindQuery`). */
function bindQuery(world: RefineWorld, r: M1RefinementRequest): Item[] {
  return [r.originalUniversal, ...world.boundaries.handlesOf(r.fromBoundary).map((h) => criterionInstance(r, h.id))];
}

/** Whether an evaluation can read `r`: every boundary it names is in 𝔅(Σ). The check refuses any other request before M1(i). */
function readable(world: RefineWorld, r: M1RefinementRequest): boolean {
  const bounds = new Set(world.boundaries.nonEmptyBoundaries());
  return [r.fromBoundary, r.toBoundary, ...collectBoundaryRefs(r.originalUniversal), ...collectBoundaryRefs(r.criterionItem)].every((b) => bounds.has(b));
}

/** What a reading of the kernel gives, or the message with which it refuses. */
type Reading<T> = { readonly value: T } | { readonly refused: string };

function reading<T>(read: () => T): Reading<T> {
  try {
    return { value: read() };
  } catch (error) {
    if (error instanceof assert.AssertionError) {
      throw error;
    }
    return { refused: String(error) };
  }
}

/** The items that the proof of `t` introduces, an identity over a variable once for each handle of its domain. */
function introducedItems(bs: BoundarySystem, t: RecordedTheoremStep): Item[] {
  return t.introduced.flatMap(({ item, over }) => (over === undefined ? [item] : bs.handlesOf(over.domain).map((h) => substituteHandle(item, over.variable, h.id))));
}

type StagedReflection = Extract<Item, { kind: "refl" }> & { readonly targetStage: number };

/** The reflections with a stage among the parts of `item`, a quantifier's parts taken at every handle of its domain. */
function stagedReflections(bs: BoundarySystem, item: Item): StagedReflection[] {
  const parts = (...items: readonly (Item | undefined)[]): StagedReflection[] => items.flatMap((x) => (x === undefined ? [] : stagedReflections(bs, x)));
  switch (item.kind) {
    case "refl":
      return item.targetStage === undefined ? [] : [{ ...item, targetStage: item.targetStage }];
    case "flip":
      return parts(item.inner);
    case "and":
    case "or":
      return parts(item.left, item.right);
    case "implies":
      return parts(item.antecedent, item.consequent);
    case "forall":
    case "exists":
      return bs.handlesOf(item.domain).flatMap((h) => parts(...[item.body, item.domainConstraint].map((x) => x && substituteHandle(x, item.variable, h.id))));
    case "atom":
    case "bottom":
    case "equiv":
    case "ref":
      return [];
  }
}

/** Every item that the state tracks, with those that the proofs of its theorems introduce. */
function trackedItems(world: RefineWorld): Item[] {
  return [...world.tracked, ...world.theorems.flatMap((t) => introducedItems(world.boundaries, t))];
}

/**
 * The reflections on a past stage, among the tracked items and what the check of `r` queries, that have no
 * value because their stage has no evaluation, since that needs a meet that was ambiguous then.
 */
function failedReflections(world: RefineWorld, r?: M1RefinementRequest): StagedReflection[] {
  const bs = world.boundaries;
  const queried = r !== undefined && readable(world, r) ? bindQuery(world, r) : [];
  return [...trackedItems(world), ...queried]
    .flatMap((item) => stagedReflections(bs, item))
    .filter((it) => {
      if (it.targetStage >= world.engine.stage) {
        return false;
      }
      const then = reading(() => world.engine.evaluateAtStage(it.targetStage, [it.targetItem]));
      return "refused" in then && /ambiguous/i.test(then.refused);
    });
}

/**
 * Why the kernel cannot read a record or a state, as the reason that Lean gives, from the message of the
 * refusal: a target with more than one parent; a reflection on a stage without an evaluation, when `failed`
 * has one, since the message is then that of the stage; a Scoped Cut that needs an ambiguous meet; or
 * opposite records on two boundaries whose meet is ambiguous.
 */
function unreadReason(message: string, failed: readonly Item[]): string {
  if (/has more than one parent, so nothing can be read beside it/.test(message)) {
    return "targetParents";
  }
  assert.match(message, /ambiguous/i, "the kernel refuses a reading only for a target's parents or an ambiguous meet");
  assert.doesNotMatch(message, /judging the cover/, "a cover whose judgment needs an ambiguous meet is outside the model");
  if (failed.length > 0) {
    return "failedStage";
  }
  return /Scoped Cut needs the meet/.test(message) ? "evalError" : "crossedMeet";
}

/** A signed literal as `pieval` reads it, from the string that `signedLiterals` writes. */
function literalJson(literal: string): { readonly polarity: string; readonly kind: string; readonly name?: string } {
  const polarity = literal.slice(0, 1);
  const rest = literal.slice(1);
  const named = (kind: string, written: string) => ({ polarity, kind, name: written.startsWith('"') ? (JSON.parse(written) as string) : written });
  if (rest === "(⊥)" || rest === "⊩(⊥)") {
    return { polarity, kind: rest === "(⊥)" ? "bottom" : "quotedBottom" };
  }
  for (const [mark, kind] of [["≈_", "congruence"], ["⊩", "quotedRelation"], ["ref ", "reference"]] as const) {
    if (rest.startsWith(mark)) {
      return named(kind, rest.slice(mark.length));
    }
  }
  return named("relation", rest);
}

/**
 * `State.reflectionLinks` for the request `r`: the reflection items of a closed stage that its
 * evaluation reads, each with the literals of δ that touched there what the item judges. Lean reads a
 * reflection that is in no pair as one whose stage lies ahead, so one that no literal of δ is linked to
 * stands with a literal of the item it judges, which touches itself at every stage.
 */
function linksJson(world: RefineWorld, r: M1RefinementRequest): { readonly literal: ReturnType<typeof literalJson>; readonly item: Item }[] {
  const read = askKernel(world, r, () => world.engine.closedReflectionLinks(r));
  return (read ?? []).flatMap(({ reflection, literals }) => {
    assert.ok(reflection.kind === "refl", "only a reflection item has links of a closed stage");
    const pairs = literals.length > 0 ? literals : [...signedLiterals(reflection.targetItem, "+")].slice(0, 1);
    assert.ok(pairs.length > 0, "every item has a literal");
    return pairs.map((l) => ({ literal: literalJson(l), item: reflection }));
  });
}

/**
 * What `ask` reads of the kernel for `r`; undefined when no evaluation can read `r`, and when the kernel
 * refuses the reading. It may refuse only while a reflection that `r` reads has no evaluation of its stage,
 * which `failed` of the gate tells Lean, or while a meet is ambiguous that the state itself needs, and
 * then Lean finds the refusal without the values.
 */
function askKernel<T>(world: RefineWorld, r: M1RefinementRequest, ask: () => T): T | undefined {
  if (!readable(world, r)) {
    return undefined;
  }
  const read = reading(ask);
  if ("value" in read) {
    return read.value;
  }
  assert.match(read.refused, /ambiguous/i, "the kernel gives what CORE-23 reads unless a meet is ambiguous");
  return undefined;
}

type SignedItem = { readonly polarity: Polarity; readonly item: Item };

/** The value of every reflection item that the check of one of `requests` or a theorem's proof reads, and of those in U(Σ, ∅). */
function reflectionValues(world: RefineWorld, requests: readonly M1RefinementRequest[]): readonly SignedItem[] {
  const values = new Map<string, SignedItem>();
  const introduced = world.theorems.flatMap((t) => introducedItems(world.boundaries, t));
  for (const queries of [[], introduced, ...requests.filter((r) => readable(world, r)).map((r) => bindQuery(world, r))]) {
    const snap = reading(() => world.engine.evaluate(queries));
    if ("refused" in snap) {
      assert.match(snap.refused, /ambiguous/i, "the kernel evaluates a state unless a meet is ambiguous");
      continue;
    }
    for (const v of kernelReflections(snap.value, world.boundaries.nonEmptyBoundaries(), "a refinement state:")) {
      values.set(`${v.polarity}${alphaKey(v.item)}`, v);
    }
  }
  return [...values.values()];
}

/** The covers as `pieval` reads them, with those that the theorems name, each with the registry's judgment that it is witnessed. */
function coversJson(bs: BoundarySystem, covers: Covers, theoremCovers: readonly NamedCover[]): { readonly covers: { boundary: string; cells: readonly (readonly string[])[] }[]; readonly witnessed: NamedCover[] } {
  const declared = new Set(covers.keys());
  const witnessed = new Map<string, NamedCover>();
  for (const c of [...judgedCovers(bs, covers), ...theoremCovers.filter((c) => [c.boundary, ...c.cells].every((b) => declared.has(b)) && bs.isWitnessedCover(c.boundary, c.cells))]) {
    witnessed.set(JSON.stringify([c.boundary, ...c.cells]), c);
  }
  return { covers: [...covers].map(([boundary, cells]) => ({ boundary, cells })), witnessed: [...witnessed.values()] };
}

type NamedCover = { readonly boundary: string; readonly cells: readonly string[] };

/** A registry as the interface `BoundaryAlgebra` asks it, over `relations`, with every witnessed cover. */
function algebraJson(bs: BoundarySystem, relations: ReadonlySet<string>, covers: Covers, theoremCovers: readonly NamedCover[]) {
  const bounds = [...bs.nonEmptyBoundaries()];
  const declared = [...bounds, BOT_BOUNDARY];
  return {
    bounds,
    bot: BOT_BOUNDARY,
    declared,
    refines: bounds.flatMap((sub) => declared.filter((sup) => bs.refines(sub, sup)).map((sup) => [sub, sup])),
    meets: bounds.flatMap((b1) => bounds.map((b2) => meetOf(bs, b1, b2))),
    handles: declared.map((d) => ({ boundary: d, handles: bs.handlesOf(d).map((h) => h.id) })),
    native: declared.map((d) => ({ boundary: d, relations: [...relations].filter((r) => bs.hasNativeRelation(d, r)) })),
    ...coversJson(bs, covers, theoremCovers),
  };
}

/** The covers of a registry without some boundaries: where a cover cannot be judged, a boundary's cover by itself alone. */
function coversWithout(bs: BoundarySystem): Covers {
  return kernelCovers(bs) ?? new Map(bs.nonEmptyBoundaries().map((b) => [b, [[b]]] as const));
}

/**
 * What `pieval` reads beside Σ for the check of `r` (`ULFormal.Pi.Gate`, CORE-23).
 *
 * `without` and `loose` are readings of the registry: the boundary system without the targets that the
 * check leaves out, and the covers that stand while no boundary but a target refutes them. `unclosed` is
 * worked out here, from the acts of the case: the reflections on a past stage that no act of the evidence
 * followed. The three lists of values are results of the kernel, the programs that `evidenceReading` gives
 * each reflection's rule, and so is `failed`, the reflections whose stage the kernel cannot evaluate.
 */
function gateJson(world: RefineWorld, relations: ReadonlySet<string>, theoremCovers: readonly NamedCover[], r: M1RefinementRequest, staged: boolean, tally: GateTally) {
  const bs = world.boundaries;
  const { targets, leftOut } = scopeOf(bs, r.fromBoundary, r.toBoundary);
  const gone = new Set(bs.nonEmptyBoundaries().filter((b) => leftOut.has(b)));
  const without = gone.size === 0 ? bs : bs.withoutBoundaries(gone);
  const standing = bs.withCoversStanding(targets);
  const looseCovers = kernelCovers(standing);
  assert.ok(looseCovers !== undefined, "a refinement world judges the covers that stand with no ambiguous meet");
  const values = new Map<string, SignedItem & { readonly programs: number }>();
  let unclosed: Item[] = [];
  const failed = staged ? failedReflections(world, r) : [];
  if (staged) {
    for (const { rule, conclusion, programs } of askKernel(world, r, () => world.engine.evidenceReading(r).rules) ?? []) {
      const key = `${conclusion.polarity}${alphaKey(conclusion.item)}`;
      if (rule === "refl-eval" && programs > (values.get(key)?.programs ?? 0)) {
        values.set(key, { polarity: conclusion.polarity, item: conclusion.item, programs });
      }
    }
    unclosed = (askKernel(world, r, () => world.engine.closedReflectionLinks(r)) ?? [])
      .map((x) => x.reflection)
      .filter((it) => it.kind === "refl" && !world.acts.some((a) => a.stage > (it.targetStage ?? Infinity) && isEvidenceAct(a.act, targets)));
  }
  const upTo = (least: number): SignedItem[] => [...values.values()].filter((v) => v.programs >= least).map(({ polarity, item }) => ({ polarity, item }));
  const [settling, speaking, contesting] = [upTo(3), upTo(2), upTo(1)];
  const open = new Set(unclosed.map(alphaKey));
  assert.ok(!speaking.some((v) => open.has(alphaKey(v.item))), "a reflection that no evidence closed speaks for no request");
  const loose = coversJson(standing, looseCovers, theoremCovers);
  tally.gates += 1;
  tally.leavingOut += [...gone].some((b) => b !== r.toBoundary) ? 1 : 0;
  tally.unclosed += unclosed.length > 0 ? 1 : 0;
  tally.withStatus += contesting.some((v) => v.item.kind === "refl" && v.item.targetStatus !== undefined) ? 1 : 0;
  tally.failed += failed.length > 0 ? 1 : 0;
  tally.looseCovers += loose.covers.some(({ boundary, cells }) => cells.some((c) => !bs.isWitnessedCover(boundary, c))) ? 1 : 0;
  tally.settling += settling.length;
  tally.speakingOnly += speaking.length - settling.length;
  tally.contestingOnly += contesting.length - speaking.length;
  return { without: algebraJson(without, relations, coversWithout(without), theoremCovers), loose, settling, speaking, contesting, unclosed, failed };
}

/**
 * Σ of a refinement world for `pieval`, in refinement mode, with the request when given: the
 * boundary system as the Declares left it (its boundaries, disjointness, meets and every witnessed
 * cover, since M1(i) moves along each of them), the observations, incompatibilities, collapses and closures in force, the recorded
 * theorems with what the proof of each introduces, the reflection values with the links of each record and of the request, and the admitted refinements, which track nothing.
 * `history` holds the items that an observation or a constraint named, past ones included, and `historyOn` the
 * boundaries they were named on; a theorem and a refinement put none there, as in Lean. With each record and
 * with the request goes its gate (`gateJson`), and with Σ the marked targets and the parents of every boundary.
 */
function refineSigmaJson(world: RefineWorld, request: M1RefinementRequest | undefined, tally: GateTally): string {
  const bs = world.boundaries;
  const bounds = [...bs.nonEmptyBoundaries()];
  const declared = [...bounds, BOT_BOUNDARY];
  const relations = new Set<string>();
  const requests = [...world.refinements.map((r) => r.request), ...(request !== undefined ? [request] : [])];
  const items = [...trackedItems(world), ...requests.flatMap((r) => [r.originalUniversal, r.criterionItem])];
  for (const item of items) {
    relationsOf(item, relations);
  }
  const covers = kernelCovers(bs);
  assert.ok(covers !== undefined, "a refinement world judges its covers with no ambiguous meet");
  // A theorem's covers are named as its derivation used them; each the kernel judges witnessed is listed.
  const theoremCovers = world.theorems.flatMap((t) => t.covers.map((c) => ({ boundary: c.boundary, cells: [...c.cells] })));
  // Only a state with a stage-indexed reflection asks the kernel for values and links.
  const staged = items.some((item) => JSON.stringify(item).includes('"targetStage"'));
  const gate = (r: M1RefinementRequest) => gateJson(world, relations, theoremCovers, r, staged, tally);
  const introduced = world.theorems.flatMap((t) => t.introduced);
  tally.introducedReflections += introduced.filter((g) => g.item.kind === "refl").length;
  tally.introducedIdentities += introduced.filter((g) => g.item.kind === "equiv").length;
  const observation = (o: ObservedRecord) => ({ boundary: o.boundary, polarity: o.polarity, item: o.item, id: o.id });
  // A theorem names its bases by identifier: the observation in force under one, or else the last made under it.
  const base = (id: string): ObservedRecord => {
    const o = world.inForce().find((x) => x.baseId === id) ?? world.observed.filter((x) => x.baseId === id).at(-1);
    assert.ok(o !== undefined, `the base observation ${id} a theorem names was made`);
    return o;
  };
  return JSON.stringify({
    algebra: {
      ...algebraJson(bs, relations, covers, theoremCovers),
      contingent: declared.map((d) => ({ boundary: d, handles: bs.handlesOf(d).filter((h) => h.kind === "contingent").map((h) => h.id) })),
      parents: declared.map((d) => ({ boundary: d, parents: d === BOT_BOUNDARY ? [] : [...bs.declaredParents(d)] })),
    },
    observations: world.inForce().map(observation),
    incompatibilities: world.incompatibilities.map((c) => ({ boundary: c.boundary, left: c.left, right: c.right })),
    collapses: world.collapses.map((c) => ({ boundary: c.boundary, item: c.item })),
    closedDomains: bounds.filter((d) => world.engine.isDomainClosed(d)),
    closedSlots: slotsJson(world.closedSlots()),
    history: world.historyOn.map((x) => x.item),
    historyOn: world.historyOn,
    targets: [...bs.refinementTargets()],
    queries: [],
    theorems: world.theorems.map((t) => ({
      boundary: t.boundary,
      polarity: t.polarity,
      item: t.item,
      bases: t.bases.map((id) => observation(base(id))),
      grounds: t.grounds.map((g) => ({ boundary: g.boundary, polarity: g.polarity, item: g.item })),
      covers: t.covers.map((c) => ({ boundary: c.boundary, cells: [...c.cells] })),
      own: t.introduced,
    })),
    reflections: staged ? reflectionValues(world, requests) : [],
    refinements: world.refinements.map((r) => requestJson(r.request, r.variable)),
    refine: {
      recordLinks: staged ? world.refinements.map((r) => linksJson(world, r.request)) : [],
      gates: world.refinements.map((r) => gate(r.request)),
      ...(request !== undefined ? { request: requestJson(request, bindVariable(request)), requestLinks: staged ? linksJson(world, request) : [], requestGate: gate(request) } : {}),
    },
  });
}

function runRefine(exe: string, world: RefineWorld, request: M1RefinementRequest | undefined, ctx: string, tally: GateTally): LeanRefine["refine"] {
  const out = runLean(exe, refineSigmaJson(world, request, tally), ctx) as unknown as LeanRefine;
  assert.ok(out.refine !== undefined, `${ctx} pieval answers in refinement mode`);
  return out.refine;
}

/** The kinds of link of CORE-22, a theorem's by what it starts from and a reflection's by its stage. */
const LINK_KINDS = [
  "conditional",
  "constrained universal",
  "incompatibility",
  "congruence",
  "theorem from an observation",
  "theorem from a ground",
  "reflection of a closed stage",
  "reflection of a stage that lies ahead",
] as const;
type LinkKind = (typeof LINK_KINDS)[number];

/**
 * The links that Σ gives the request `r`, each with its kind and the boundary it leads to, read from the
 * kernel's evaluation for `r`; one into a reflection item has no boundary. The counts read it, and no
 * comparison does.
 */
function givenLinks(world: RefineWorld, r: M1RefinementRequest): { readonly kind: LinkKind; readonly boundary?: string }[] {
  const bs = world.boundaries;
  const snap = world.engine.evaluate(bindQuery(world, r));
  const universe = snap.universe();
  const congruences = new Set(universe.flatMap((it) => (it.kind === "equiv" ? [it.boundary] : [])));
  const out: { readonly kind: LinkKind; readonly boundary?: string }[] = [];
  for (const boundary of bs.nonEmptyBoundaries()) {
    for (const it of universe) {
      if (it.kind === "implies" && snap.isLive(boundary, "+", it)) {
        out.push({ kind: "conditional", boundary });
      } else if (it.kind === "forall" && it.domainConstraint !== undefined && snap.isLive(boundary, "+", it)) {
        out.push({ kind: "constrained universal", boundary });
      } else if (
        it.kind === "atom" &&
        (snap.isLive(boundary, "+", it) || snap.isLive(boundary, "-", it)) &&
        [...congruences].some((e) => bs.refines(boundary, e) && bs.hasNativeRelation(e, it.relation))
      ) {
        out.push({ kind: "congruence", boundary });
      }
    }
    if (world.incompatibilities.some((c) => bs.refines(boundary, c.boundary))) {
      out.push({ kind: "incompatibility", boundary });
    }
  }
  for (const t of world.theorems) {
    if (t.bases.every((id) => world.current.has(id)) && t.covers.every((c) => bs.isWitnessedCover(c.boundary, c.cells))) {
      out.push(...(t.bases.length > 0 ? [{ kind: "theorem from an observation", boundary: t.boundary } as const] : []));
      out.push(...(t.grounds.length > 0 || t.introduced.some((g) => g.item.kind === "refl") ? [{ kind: "theorem from a ground", boundary: t.boundary } as const] : []));
    }
  }
  const closed = new Set(world.engine.closedReflectionLinks(r).map((x) => itemKey(x.reflection)));
  for (const it of universe) {
    if (it.kind === "refl" && it.targetStage !== undefined) {
      out.push({ kind: closed.has(itemKey(it)) ? "reflection of a closed stage" : "reflection of a stage that lies ahead" });
    }
  }
  return out;
}

/** Counts a refusal by a path of M1(i) by the links that Σ gives the request. */
function countLinks(world: RefineWorld, r: M1RefinementRequest, tally: RefineTally): void {
  const bs = world.boundaries;
  const given = givenLinks(world, r);
  const [kind, ...others] = new Set(given.map((l) => l.kind));
  if (kind !== undefined && others.length === 0) {
    tally.linkAlone.set(kind, (tally.linkAlone.get(kind) ?? 0) + 1);
  }
  const placed = given.flatMap((l) => (l.boundary !== undefined ? [l.boundary] : []));
  const covered = bs.nonEmptyBoundaries().some((b) => bs.witnessedCoversOf(b).some((cells) => cells.some((c) => c !== b)));
  if (!covered && placed.includes(r.toBoundary) && placed.every((b) => bs.refines(b, r.toBoundary))) {
    tally.linkOnTarget += 1;
  }
  if (placed.length > 0 && placed.every((b) => b !== r.toBoundary && bs.refines(b, r.toBoundary))) {
    tally.linkOnCell += 1;
  }
}

/**
 * The kernel's and Lean's revision obligations against refinements agree, record by record, as multisets
 * keyed by α-class. The kernel reads all records at once in `refinementObligations()` and refuses that while
 * one of them cannot be read, so each is asked for alone, by its provenance slot; two records with one slot
 * are read together. Where the kernel refuses a slot, Lean must list its records in `unread`, with the
 * reason that the message gives, and a record it lists nowhere else.
 */
function compareObligations(world: RefineWorld, snap: Reading<RefineSnapshot>, lean: Pick<LeanRefine["refine"], "obligations" | "unread">, ctx: string, tally: RefineTally): void {
  const kernel: string[] = [];
  const unread: string[] = [];
  const asked = new Map<string, Reading<RefineObligations>>();
  for (const { request: r } of world.refinements) {
    const slot = withDomain(r.originalUniversal, r.toBoundary);
    const key = JSON.stringify([r.toBoundary, alphaKey(slot)]);
    if (asked.has(key)) {
      continue;
    }
    const read = "refused" in snap ? snap : reading(() => snap.value.narrowingProvenanceOf(r.toBoundary, slot).flatMap((e) => e.kept));
    asked.set(key, read);
    const sharing = world.refinements.map((x) => x.request).filter((x) => JSON.stringify([x.toBoundary, alphaKey(withDomain(x.originalUniversal, x.toBoundary))]) === key);
    if ("refused" in read) {
      unread.push(...sharing.map((x) => JSON.stringify([x.fromBoundary, x.toBoundary, unreadReason(read.refused, failedReflections(world, x))])));
      continue;
    }
    const instances = new Map(sharing.flatMap((x) => world.boundaries.handlesOf(x.toBoundary).map((h) => criterionInstance(x, h.id))).map((it) => [itemKey(it), alphaKey(it)] as const));
    kernel.push(...read.value.map((o) => JSON.stringify([o.fromBoundary, o.toBoundary, o.handle, instances.get(o.criterionKey) ?? o.criterionKey])));
  }
  assert.deepEqual(lean.unread.map((e) => JSON.stringify([e.from, e.to, e.reason])).sort(), unread.sort(), `${ctx} the records whose obligations cannot be read, with the reason: Lean and the kernel`);
  const ours = lean.obligations.map((o) => JSON.stringify([o.from, o.to, o.handle, lnKey(o.instance)]));
  assert.deepEqual(ours.sort(), kernel.sort(), `${ctx} revision obligations against refinements: Lean and the kernel`);
  if (unread.length === 0) {
    assert.ok("value" in snap && snap.value.refinementObligations().length === kernel.length, `${ctx} the kernel's obligations of every record, read at once and one by one`);
  }
  tally.obligationStates += 1;
  tally.obligations += kernel.length;
  for (const e of lean.unread) {
    tally.unread.set(e.reason, (tally.unread.get(e.reason) ?? 0) + 1);
  }
}

type RefineObligations = ReturnType<RefineSnapshot["refinementObligations"]>;

/** The gap of `IdentityGap` that two records of the world fall in, if any two do. */
function requestIdentityGap(world: RefineWorld): IdentityGap | undefined {
  const keys = world.refinements.map(({ request: r, variable }) => ({
    lean: JSON.stringify([r.fromBoundary, r.toBoundary, toLn(r.originalUniversal), r.targetRelation, toLn(r.criterionItem, [variable])]),
    kernel: JSON.stringify([r.fromBoundary, r.toBoundary, alphaKey(r.originalUniversal), r.targetRelation, alphaKey(forall(variable, r.fromBoundary, r.criterionItem))]),
  }));
  for (const [i, a] of keys.entries()) {
    for (const b of keys.slice(i + 1)) {
      // The kernel's key reads an atom's roles in any order, so one request to Lean is one to the kernel.
      assert.ok(a.lean !== b.lean || a.kernel === b.kernel, "lean-pi: two records Lean counts as one request are two to the kernel");
      if (a.kernel === b.kernel && a.lean !== b.lean) {
        return "roles";
      }
    }
  }
  return undefined;
}

/** `u[B']`: a ∀ with its domain replaced by `domain`, any other item as it is (the kernel's `withDomain`, Lean's `Item.withDomain`). */
function withDomain(item: Item, domain: string): Item {
  return item.kind === "forall" ? { ...item, domain } : item;
}

/** The ∀ `item` with its bound variable renamed to a name the item does not use; undefined for any other item. */
function renameBound(item: Item): Item | undefined {
  if (item.kind !== "forall") {
    return undefined;
  }
  const text = JSON.stringify(item);
  let name = `${item.variable}0`;
  while (text.includes(JSON.stringify(name))) {
    name += "0";
  }
  const rename = (x: Item): Item => substituteHandle(x, item.variable, name);
  return forall(name, item.domain, rename(item.body), item.domainConstraint !== undefined ? rename(item.domainConstraint) : undefined);
}

/** The kernel's provenance of a slot as Lean writes its entries: each record's boundaries, its standing verdict and the handles it owes, sorted. */
function kernelEntries(snap: RefineSnapshot, boundary: string, item: Item, ctx: string): string[] {
  return snap.narrowingProvenanceOf(boundary, item).map((e) => {
    assert.ok(e.standing.length <= 1, `${ctx}: a record has at most one standing refusal`);
    const refusal = e.standing[0];
    return JSON.stringify([e.request.fromBoundary, e.request.toBoundary, refusal === undefined ? "admitted" : standingVerdict(refusal.code), e.kept.map((k) => k.handle).sort()]);
  });
}

/**
 * The standing obligations and the narrowing provenance of the state. Lean's `standingObligations` is
 * the kernel's `standingObligations()`, verdict by verdict in record order. Lean writes, for each
 * record in record order, the provenance of its slot `(B', u[B'])`, so a slot that two records share
 * appears once for each; the kernel is asked the same way, once for each record, with the slot's item
 * and again with an α-variant of it, and must give Lean's entries in record order. Where the kernel
 * refuses the slot, since a record of it cannot be read, Lean's entries owe nothing on the records in
 * `unread`; and where it evaluates no state at all, every record that Lean refuses after the checks before
 * M2 is refused with `evalError`. A state that `requestIdentityGap` finds is kept out and counted, and its
 * gap returned.
 */
function compareStanding(world: RefineWorld, read: Reading<RefineSnapshot>, lean: LeanRefine["refine"], ctx: string, tally: RefineTally, sources: readonly number[]): IdentityGap | undefined {
  const gap = requestIdentityGap(world);
  if (gap !== undefined) {
    tally.identityStates.set(gap, (tally.identityStates.get(gap) ?? 0) + 1);
    return gap;
  }
  const unread = new Set(lean.unread.map((e) => JSON.stringify([e.from, e.to])));
  const owesNothingUnread = (entries: LeanSlot["entries"], at: string): void => {
    assert.ok(entries.every((e) => e.owed.length === 0 || !unread.has(JSON.stringify([e.from, e.to]))), `${at}: no revision owed on a record that cannot be read`);
  };
  if ("refused" in read) {
    assert.equal(lean.standing.length, world.refinements.length, `${ctx} no record stands in a state without an evaluation`);
    assert.ok(lean.standing.every((e) => e.verdict === "evalError" || BEFORE_M2.has(e.verdict)), `${ctx} the standing refusals in a state without an evaluation`);
    lean.provenance.forEach((slot, i) => owesNothingUnread(slot.entries, `${ctx} the provenance slot of record ${i}`));
    return undefined;
  }
  const snap = read.value;
  const kernel = snap.standingObligations().map((o) => JSON.stringify([o.fromBoundary, o.toBoundary, standingVerdict(o.code)]));
  assert.deepEqual(lean.standing.map((e) => JSON.stringify([e.from, e.to, e.verdict])), kernel, `${ctx} standing obligations in record order: Lean and the kernel`);
  for (const e of lean.standing) {
    tally.standing.set(e.reason, (tally.standing.get(e.reason) ?? 0) + 1);
  }
  tally.standingStates += 1;
  assert.equal(lean.provenance.length, world.refinements.length, `${ctx} Lean writes the provenance of every record's slot`);
  world.refinements.forEach(({ request: r }, i) => {
    const at = `${ctx} the provenance slot of record ${i}`;
    const slot = lean.provenance[i];
    assert.ok(slot !== undefined, `${at}: Lean writes it`);
    const item = withDomain(r.originalUniversal, r.toBoundary);
    assert.equal(slot.boundary, r.toBoundary, `${at}: its boundary`);
    assert.equal(lnKey(slot.item), alphaKey(item), `${at}: its item as an α-class`);
    owesNothingUnread(slot.entries, at);
    const entries = slot.entries.map((e) => JSON.stringify([e.from, e.to, e.verdict, [...e.owed].sort()]));
    const kernel = reading(() => kernelEntries(snap, r.toBoundary, item, at));
    if ("refused" in kernel) {
      assert.ok(unread.has(JSON.stringify([r.fromBoundary, r.toBoundary])), `${at}: a slot that the kernel cannot read (${kernel.refused})`);
      return;
    }
    assert.deepEqual(entries, kernel.value, `${at}: its entries in record order, Lean and the kernel`);
    const variant = renameBound(item);
    if (variant !== undefined) {
      assert.ok(alphaKey(variant) === alphaKey(item) && itemKey(variant) !== itemKey(item), `${at}: the renamed item is an α-variant spelled apart`);
      assert.deepEqual(entries, kernelEntries(snap, r.toBoundary, variant, at), `${at}: the kernel asked with an α-variant of the item`);
      tally.alphaQueries += 1;
    }
    tally.slots += 1;
    if (entries.length > 1) {
      tally.sharedSlots += 1;
    }
    tally.owing += slot.entries.filter((e) => e.owed.length > 0).length;
  });
  if (grownSource(world, sources)) {
    tally.grownStates += 1;
  }
  return undefined;
}

/** Whether some record's refined boundary has more handles than `sources` says it had when the record was admitted. */
function grownSource(world: RefineWorld, sources: readonly number[]): boolean {
  return world.refinements.some(({ request: r }, i) => world.boundaries.handlesOf(r.fromBoundary).length > (sources[i] ?? Infinity));
}

/**
 * Whether the kernel holds a recorded theorem that is not chained on its boundaries, as `isChained`
 * reads one: a premise that the boundary moves from the theorem's boundary do not reach.
 */
function unchainedTheorem(world: RefineWorld): boolean {
  return world.theorems.some(
    (t) =>
      !isChained(world.boundaries, world.observed, {
        theoremId: t.id,
        boundary: t.boundary,
        polarity: t.polarity,
        item: t.item,
        requiredBaseIds: t.bases,
        requiredGrounds: t.grounds,
        requiredCovers: t.covers,
        kinds: new Set(),
      }),
  );
}

/**
 * Run a refinement case step by step, comparing every request with Lean; the revision obligations,
 * standing obligations and provenance before each request, after each admitted later transition,
 * after every other step (`everyStep`), and in the last state if no comparison saw it; and the
 * revision obligations after each admission. The state an admitted later transition leaves waits
 * for its comparison until the next step: a request's run compares it before the request, and any
 * other step has it compared by a run of its own first.
 */
function checkRefineCase(exe: string, c: RefineCase, tally: RefineTally, everyStep: boolean): void {
  const world = new RefineWorld(c.boundaries(), c.options);
  /** |Dom(B)| of each record's refined boundary when the record was admitted. */
  const sources: number[] = [];
  /** The kinds of the later transitions admitted so far. */
  const followed = new Set<string>();
  const gaps = new Set<IdentityGap>();
  /** Whether the state as it stands has been compared. */
  let fresh = false;
  /** The admitted later transition whose state waits for its comparison, and the step it was. */
  let pending: { readonly tally: LaterTally; readonly ctx: string } | undefined;
  tally.cases += 1;
  const lean = (request: M1RefinementRequest | undefined, ctx: string): LeanRefine["refine"] => {
    for (const kind of followed) {
      laterTally(tally, kind).followed += 1;
    }
    return runRefine(exe, world, request, ctx, tally.gate);
  };
  const compare = (out: LeanRefine["refine"], ctx: string): void => {
    const snap = reading(() => world.engine.evaluate([]));
    compareObligations(world, snap, out, ctx, tally);
    const gap = compareStanding(world, snap, out, ctx, tally, sources);
    if (gap !== undefined) {
      gaps.add(gap);
    }
    fresh = true;
  };
  /** Compare the state an admitted later transition left, if it still waits. */
  const settle = (): void => {
    if (pending !== undefined) {
      compare(lean(undefined, pending.ctx), pending.ctx);
      pending.tally.compared += 1;
      pending = undefined;
    }
  };
  c.steps.forEach((step, i) => {
    const ctx = `[${c.label}] step ${i}`;
    if (step.kind !== "request") {
      settle();
    }
    if (laterTransition(step)) {
      const { verdict } = world.attempt(step);
      const kind = laterKind(step);
      const t = laterTally(tally, kind);
      t[verdict.kind] += 1;
      if (verdict.kind !== "admitted") {
        return;
      }
      followed.add(kind);
      fresh = false;
      assert.equal(unchainedTheorem(world), false, `${ctx} (${kind}) leaves every recorded theorem chained`);
      if (world.refinements.length > 0) {
        pending = { tally: t, ctx };
      }
      return;
    }
    if (step.kind !== "request") {
      world.apply(step);
      fresh = false;
      if (world.refinements.length > 0 && everyStep) {
        compare(lean(undefined, ctx), ctx);
      }
      return;
    }
    const r = step.request;
    const out = lean(r, ctx);
    if (world.refinements.length > 0) {
      compare(out, `${ctx} before the request${pending !== undefined ? `, the state ${pending.ctx} left` : ""}`);
      if (pending !== undefined) {
        pending.tally.compared += 1;
      }
    }
    pending = undefined;
    const leanRequest = out.request;
    assert.ok(leanRequest !== undefined, `${ctx} Lean checks the request`);
    const before = BEFORE_M2.has(leanRequest.verdict) ? undefined : reading(() => world.engine.evaluate([r.originalUniversal]).localStatus(r.fromBoundary, r.originalUniversal));
    if (before !== undefined && "refused" in before) {
      assert.equal(leanRequest.verdict, "evalError", `${ctx} the kernel does not evaluate the state (${before.refused})`);
      assert.equal(leanRequest.reason, unreadReason(before.refused, failedReflections(world, r)), `${ctx} the reason why the state is not evaluated (${before.refused})`);
    }
    const kernelBefore = before !== undefined && "value" in before ? before.value : undefined;
    const alone = BEFORE_M2.has(leanRequest.verdict) ? undefined : wellFoundedVerdict(world, r);
    const answer = world.apply(step);
    assert.ok(answer !== undefined, `${ctx} the kernel answers the request`);
    if (alone !== undefined && alone !== answer.verdict && (alone === "notRefuted" || READ_VERDICTS.has(answer.verdict))) {
      const turn = `${alone} to ${answer.verdict}`;
      tally.turned.set(turn, (tally.turned.get(turn) ?? 0) + 1);
    }
    if (step.expect !== undefined) {
      assert.equal(answer.verdict, step.expect, `${ctx} the kernel's verdict as the case expects (${answer.message})`);
    }
    if (leanRequest.foreign && leanRequest.contingent) {
      // The kernel reports the first offending handle of δ, in the order it collects them.
      assert.ok(answer.verdict === "foreignHandle" || answer.verdict === "contingentExcision", `${ctx} a criterion naming both kinds of handle: the kernel says ${answer.verdict} (${answer.message})`);
      tally.bothKinds += 1;
    } else {
      assert.equal(leanRequest.verdict, answer.verdict, `${ctx} the verdict: Lean (${leanRequest.reason}) and the kernel (${answer.message})`);
    }
    tally.requests += 1;
    tally.reasons.set(leanRequest.reason, (tally.reasons.get(leanRequest.reason) ?? 0) + 1);
    if (kernelBefore !== undefined) {
      assert.equal(leanRequest.statusBefore, kernelBefore, `${ctx} the status of the universal on ${r.fromBoundary} that M2 reads: Lean and the kernel`);
    }
    if (leanRequest.reason === "circularLink") {
      countLinks(world, r, tally);
    }
    for (const { literals } of askKernel(world, r, () => world.engine.closedReflectionLinks(r)) ?? []) {
      tally.closedReflections[literals.length > 0 ? "linked" : "unlinked"] += 1;
    }
    if (answer.verdict !== "admitted") {
      assert.equal(leanRequest.after, undefined, `${ctx} Lean gives no state after a refused request`);
      return;
    }
    fresh = false;
    if (grownSource(world, sources)) {
      tally.grownAdmissions += 1;
    }
    sources.push(world.boundaries.handlesOf(r.fromBoundary).length);
    assert.equal(leanRequest.statusBefore, answer.statusBefore ?? null, `${ctx} the status M2 read: Lean and the kernel's M1Result`);
    const after = leanRequest.after;
    assert.ok(after !== undefined, `${ctx} Lean gives the state after the admitted request`);
    const snap = world.engine.evaluate([]);
    assert.deepEqual([...new Set(after.universe.map(lnKey))].sort(), [...new Set(snap.universe().map(alphaKey))].sort(), `${ctx} U(Σ', ∅) as α-classes: Lean's State.refine and the kernel`);
    const statusAfter = world.engine.evaluate([r.originalUniversal]).localStatus(r.fromBoundary, r.originalUniversal);
    assert.equal(after.status, statusAfter, `${ctx} the status of the universal after RefineBoundary: Lean and the kernel`);
    assert.equal(statusAfter, answer.statusBefore, `${ctx} the status of the universal: after RefineBoundary and before it`);
    compareObligations(world, { value: snap }, after, `${ctx} after RefineBoundary`, tally);
    tally.admitted += 1;
    if (answer.statusBefore === "Collision") {
      tally.admittedCollision += 1;
    }
    const kept = new Set(world.boundaries.handlesOf(r.toBoundary).map((h) => h.id));
    if (world.boundaries.handlesOf(r.fromBoundary).some((h) => h.kind === "contingent" && !kept.has(h.id))) {
      tally.admittedContingent += 1;
    }
  });
  settle();
  if (world.refinements.length > 0 && !fresh) {
    const ctx = `[${c.label}] the last state`;
    compare(lean(undefined, ctx), ctx);
  }
  for (const gap of gaps) {
    tally.identityCases.set(gap, (tally.identityCases.get(gap) ?? 0) + 1);
  }
}

const unary = (rel: string, h: string): Item => atom(rel, [{ role: "subject", handle: h }]);

/**
 * The cases this script adds to those of test/random-refinements.ts.
 *
 * - A Declare grows Dom(⊤_B) under an admitted refinement. `⊤_B → B1` is admitted on `B`'s handles;
 *   then `F`, a boundary of its own with the handle `f1`, is declared, so Dom(⊤_B) gains `f1` and the
 *   check's query gains δ(f1) with no transition naming it. The record's standing refusal becomes
 *   M1's binding violation, since `f1` is excised with no Live exclusion of δ(f1); `B → B1`, admitted
 *   next, has U(Σ', ∅) compared with no δ(f1) in it, and the first request made again is refused for
 *   the same reason. An observation restores the binding, and the first request, made a
 *   third time, adds a second record of one request, so two records share one provenance slot.
 * - One request admitted twice, its bound variable spelled `x` and then `y`, and the exclusion it rests
 *   on retracted: two records of one request to the kernel and to Lean, so `Σ ∖ r` erases both, and
 *   the standing obligations and provenance of these states are compared.
 */
function ownRefineCases(): RefineCase[] {
  const twoHandles = (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B", {
      nativeRelations: ["P", "Q", "R"],
      handles: [
        { id: "h1", criterion: "I_B", kind: "structural" },
        { id: "h2", criterion: "I_B", kind: "structural" },
      ],
    });
    bs.defineBoundary("B1", { parents: ["B"], handleFilter: (h) => h.id === "h2" });
    return bs;
  };
  const fromTop: M1RefinementRequest = {
    fromBoundary: TOP_BOUNDARY,
    toBoundary: "B1",
    originalUniversal: forall("x", TOP_BOUNDARY, unary("P", "x")),
    targetRelation: "P",
    criterionItem: flip(unary("Q", "x")),
  };
  const fromB: M1RefinementRequest = {
    fromBoundary: "B",
    toBoundary: "B1",
    originalUniversal: forall("x", "B", unary("R", "x")),
    targetRelation: "R",
    criterionItem: flip(unary("Q", "x")),
  };
  const spelled = (v: string): M1RefinementRequest => ({
    fromBoundary: "B",
    toBoundary: "B1",
    originalUniversal: forall(v, "B", unary("P", v)),
    targetRelation: "P",
    criterionItem: flip(unary("Q", v)),
  });
  return [
    {
      label: "a Declare grows Dom(⊤_B) under an admitted refinement",
      boundaries: twoHandles,
      steps: [
        { kind: "observe", boundary: TOP_BOUNDARY, polarity: "-", item: unary("P", "h1") },
        { kind: "observe", boundary: TOP_BOUNDARY, polarity: "+", item: unary("Q", "h1") },
        { kind: "observe", boundary: TOP_BOUNDARY, polarity: "-", item: unary("Q", "h2") },
        { kind: "request", request: fromTop, expect: "admitted" },
        { kind: "declare", edit: { op: "boundary", id: "F", nativeRelations: ["P", "Q", "R"], handles: [{ id: "f1", criterion: "I_F", kind: "structural" }] } },
        { kind: "observe", boundary: "B", polarity: "-", item: unary("R", "h1") },
        { kind: "request", request: fromB, expect: "admitted" },
        { kind: "request", request: fromTop, expect: "unboundCriterion" },
        { kind: "observe", boundary: TOP_BOUNDARY, polarity: "+", item: unary("Q", "f1") },
        { kind: "request", request: fromTop, expect: "admitted" },
      ],
    },
    {
      label: "one request admitted in two spellings of its bound variable",
      boundaries: twoHandles,
      steps: [
        { kind: "observe", boundary: "B", polarity: "-", item: unary("P", "h1") },
        { kind: "observe", boundary: "B", polarity: "+", item: unary("Q", "h1") },
        { kind: "observe", boundary: "B", polarity: "-", item: unary("Q", "h2") },
        { kind: "request", request: spelled("x"), expect: "admitted" },
        { kind: "request", request: spelled("y"), expect: "admitted" },
        { kind: "retract", observation: 1 },
      ],
    },
  ];
}

/** The two orders of a request and the laws that link its criterion to its claim: the request first, and again after them; and the laws first. */
function bothOrders(label: string, boundaries: () => BoundarySystem, before: readonly RefineStep[], request: M1RefinementRequest, laws: readonly RefineStep[], after: Verdict): RefineCase[] {
  const ask = (expect: Verdict): RefineStep => ({ kind: "request", request, expect });
  return [
    { label: `${label}, the request first`, boundaries, steps: [...before, ask("admitted"), ...laws, ask(after)] },
    { label: `${label}, the laws first`, boundaries, steps: [...before, ...laws, ask(after)] },
  ];
}

/**
 * A request for each kind of link that M1(i) follows (CORE-22), in both orders of the request and the
 * laws, with the laws on the target and on the source: `T ⊑ B` loses the handle `c`, which refutes
 * `∀(x : B) A(x)`, by `δ = Q(x)`, and every law but one takes `Q(h)` to `A(h)`. The congruence is
 * the criterion itself. A reflection is linked by a law and, with no other link, as a part of the claim.
 * Beside them, a law on `T` that leads to an incompatibility registered on `B`; laws on the two cells
 * of a cover of `T`, and with no cover, and one on a cell of a cover that is not ⊆-minimal; laws through
 * `⊥`, a named reference and the domain constraint of a quantifier; a reflection without a stage;
 * reflections of a closed stage that a theorem linked to the criterion then and not now, and now and
 * not then; and reflections of a stage that lies ahead whose judged item the criterion touches only
 * through a tracked item, the queried claim or another reflection, or does not touch.
 */
function linkCases(): RefineCase[] {
  const boundaries = (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B", {
      nativeRelations: ["A", "Q", "R", "S"],
      handles: ["c", "h", "k"].map((id) => ({ id, criterion: "I_B", kind: "structural" as const })),
    });
    bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    return bs;
  };
  const cells = (): BoundarySystem => {
    const bs = boundaries();
    bs.defineBoundary("T1", { parents: ["T"] });
    bs.defineBoundary("T2", { parents: ["T"] });
    return bs;
  };
  const cellBelow = (): BoundarySystem => {
    const bs = cells();
    bs.defineBoundary("T3", { parents: ["T1"] });
    return bs;
  };
  const [A, Q, R, S] = ["A", "Q", "R", "S"].map((rel) => (h: string) => unary(rel, h)) as [(h: string) => Item, (h: string) => Item, (h: string) => Item, (h: string) => Item];
  const observe = (boundary: string, item: Item, polarity: Polarity = "+", id?: string): RefineStep => ({ kind: "observe", boundary, polarity, item, ...(id !== undefined ? { id } : {}) });
  const theorem = (id: string, boundary: string, item: Item, bases: readonly string[], ground?: Item): RefineStep => ({
    kind: "theorem",
    boundary,
    polarity: "+",
    item,
    id,
    bases,
    grounds: ground !== undefined ? [{ boundary: "B", polarity: "+", item: ground }] : [],
  });
  const request = (criterion: Item = Q("x"), body: Item = A("x")): M1RefinementRequest => ({
    fromBoundary: "B",
    toBoundary: "T",
    originalUniversal: forall("x", "B", body),
    targetRelation: "A",
    criterionItem: criterion,
  });
  const known: RefineStep[] = [observe("B", Q("c"), "-"), observe("B", Q("h"), "+", "known")];
  const before: RefineStep[] = [observe("B", A("c"), "-"), ...known];
  const same = equiv("B", "x", "k");
  const sameBefore: RefineStep[] = [observe("B", A("c"), "-"), observe("B", equiv("B", "c", "k"), "-")];
  const laws: readonly (readonly [string, (at: string) => RefineStep[]])[] = [
    ["a conditional", (at) => [observe(at, implies(Q("h"), A("h")))]],
    ["a constrained universal", (at) => [observe(at, forall("y", "B", A("y"), Q("y")))]],
    ["an incompatibility", (at) => [{ kind: "incompatibility", boundary: at, left: Q("h"), right: flip(A("h")) }]],
    ["an incompatibility, the other way round", (at) => [{ kind: "incompatibility", boundary: at, left: flip(A("h")), right: Q("h") }]],
    ["a theorem from an observation", (at) => [theorem("t", at, A("h"), ["known"])]],
    ["a theorem from a ground", (at) => [{ kind: "theorem", boundary: at, polarity: "+", item: A("h"), id: "t", bases: [], grounds: [{ boundary: at, polarity: "+", item: Q("h") }] }]],
    ["a reflection of a closed stage", (at) => [observe(at, implies(refl(1, "B", "+", Q("h"), 1), A("h")))]],
    ["a reflection of a stage that lies ahead", (at) => [observe(at, implies(refl(1, "B", "+", Q("h"), 40), A("h")))]],
  ];
  // Laws on T1 and T2 that differ, so that a cover of T by them supports none on T.
  const below = [observe("T1", implies(Q("h"), A("h"))), observe("T2", implies(Q("h"), R("h"))), observe("T2", implies(R("h"), A("h")))];
  // The claim A(x) ∨ R, for a reflection R of what the criterion says, or of what it does not.
  const inClaim = (label: string, judged: (h: string) => Item, stage: number, expect: Verdict): RefineCase => {
    const body = (h: string): Item => or(A(h), refl(1, "B", "+", judged(h), stage));
    return { label, boundaries, steps: [...known, observe("B", body("c"), "-"), { kind: "request", request: request(Q("x"), body("x")), expect }] };
  };
  // A law that starts from a reflection of S(h), at the stage that `first` leaves, and then `then`.
  const reads = (label: string, first: readonly RefineStep[], then: readonly RefineStep[], after: Verdict): RefineCase[] =>
    bothOrders(label, boundaries, [...before, ...first], request(), [observe("T", implies(refl(1, "B", "+", S("h"), before.length + first.length), A("h"))), ...then], after);
  // A law from a reflection, of a stage that lies ahead, of `judged` to the claim.
  const ahead = (judged: Item): RefineStep => observe("T", implies(refl(1, "B", "+", judged, 40), A("h")));
  // A chain of two conditionals from the criterion through `middle` to the claim.
  const through = (middle: Item): RefineStep[] => [observe("T", implies(Q("k"), middle)), observe("T", implies(middle, A("k")))];
  const inner = refl(1, "B", "+", Q("h"));
  // The claim A(x) ∨ ¬S(x) and the criterion S(x) ∧ Q(x), where no record holds A and S in one item.
  const twoFacts: RefineStep[] = [...before, observe("B", S("c")), observe("B", S("h"))];
  const onlyT1T2: RefineStep = { kind: "witness", target: "T", cells: ["T1", "T2"], id: "cover" };
  return [
    ...["T", "B"].flatMap((at) => [
      ...laws.flatMap(([kind, law]) => bothOrders(`${kind} on ${at}`, boundaries, before, request(), law(at), "circular")),
      ...bothOrders(`a congruence on ${at}`, boundaries, sameBefore, request(same), [observe(at, A("k"))], "circular"),
    ]),
    ...bothOrders("a conditional on T and an incompatibility above it", boundaries, before, request(), [observe("T", implies(Q("h"), R("h"))), { kind: "incompatibility", boundary: "B", left: R("h"), right: flip(A("h")) }], "circular"),
    ...bothOrders("conditionals through ⊥", boundaries, before, request(), through(bottom()), "circular"),
    ...bothOrders("conditionals through a named reference", boundaries, before, request(), through(ref("N")), "circular"),
    ...bothOrders("a conditional from a universal constrained by the criterion", boundaries, before, request(), [observe("T", implies(forall("y", "B", R("y"), Q("y")), A("h")))], "circular"),
    ...bothOrders("a conditional from an existential constrained by the criterion", boundaries, before, request(), [observe("T", implies(exists("y", "B", R("y"), Q("y")), A("h")))], "circular"),
    ...bothOrders("a law on a cell of a cover that is not minimal", cellBelow, before, request(), [observe("T3", implies(Q("h"), A("h"))), onlyT1T2, { kind: "witness", target: "T", cells: ["T1", "T2", "T3"], id: "more" }], "circular"),
    ...bothOrders("a law below a cell of the target's one cover", cellBelow, before, request(), [observe("T3", implies(Q("h"), A("h"))), onlyT1T2], "admitted"),
    ...bothOrders("a reflection of what a tracked item holds beside the criterion", boundaries, [...before, observe("B", or(Q("h"), S("h")))], request(), [ahead(S("h"))], "circular"),
    ...bothOrders("a reflection of what no item holds beside the criterion", boundaries, [...before, observe("B", or(R("h"), S("h")))], request(), [ahead(S("h"))], "admitted"),
    ...bothOrders("a reflection of what the claim holds beside a part of the criterion", boundaries, twoFacts, request(and(S("x"), Q("x")), or(A("x"), flip(S("x")))), [ahead(A("h"))], "circular"),
    ...bothOrders("a reflection of the claim where it holds no part of the criterion", boundaries, twoFacts, request(and(S("x"), Q("x"))), [ahead(A("h"))], "admitted"),
    ...bothOrders("a reflection of a tracked reflection of the criterion", boundaries, [...before, observe("B", implies(inner, S("h")))], request(), [ahead(inner)], "circular"),
    ...bothOrders("a reflection of a reflection of the criterion that is not tracked", boundaries, before, request(), [ahead(inner)], "admitted"),
    ...bothOrders("a reflection of the congruence that is the criterion", boundaries, sameBefore, request(same), [ahead(equiv("B", "h", "k"))], "circular"),
    ...bothOrders("a reflection without a stage", boundaries, before, request(), [observe("T", implies(refl(1, "B", "+", Q("h")), A("h")))], "admitted"),
    ...bothOrders("laws on the cells of a cover", cells, before, request(), [...below, { kind: "witness", target: "T", cells: ["T1", "T2"], id: "cover" }], "circular"),
    ...bothOrders("laws below the target without a cover", cells, before, request(), below, "admitted"),
    inClaim("a claim that holds a reflection of the criterion, of a closed stage", Q, 1, "circular"),
    inClaim("a claim that holds a reflection of the criterion, of a stage that lies ahead", Q, 40, "circular"),
    inClaim("a claim that holds a reflection of something else, of a closed stage", R, 1, "admitted"),
    inClaim("a claim that holds a reflection of something else, of a stage that lies ahead", R, 40, "admitted"),
    ...reads(
      "a reflection of a closed stage where a theorem linked what it judges, retracted since",
      [observe("B", R("h"), "+", "r"), theorem("t", "B", S("h"), ["r"], Q("h"))],
      [{ kind: "retract", observation: "r" }],
      "circular",
    ),
    ...reads("a reflection of a closed stage and a theorem that came after it", [observe("B", S("h"))], [theorem("t", "B", S("h"), [], Q("h"))], "admitted"),
  ];
}

/**
 * States that differ in what may settle, speak or contest (CORE-23), each small and each asked by a
 * request from `B` to `T`, which loses the handle `c`. The claim is `∀(x : B) A(x)`, refuted at `c`, and
 * the criterion is `Q(x)`, or `x ≈_B k` where an identity is in question. A record against `Q` at a kept
 * handle refuses the request while it is possible, one for `Q` at a kept handle is the witness that the
 * excision of a contingent handle needs when it is certain, and only a settled conflict takes one away. To put
 * a conflict on a law's premise and not on its conclusion keeps the law itself out of the conflict. A reflection `[n: J]` counts its stages from the
 * declared registry, at 0, one for each step.
 */
function evidenceCases(): RefineCase[] {
  const [A, Q, R, S] = ["A", "Q", "R", "S"].map((rel) => (h: string) => unary(rel, h)) as [(h: string) => Item, (h: string) => Item, (h: string) => Item, (h: string) => Item];
  /** `B` with `c`, `h` and `k`, and `T` without `c`; `more` declares on top of them. */
  const registry = (more: (bs: BoundarySystem) => void = () => {}, kind: "structural" | "contingent" = "structural", ids: readonly string[] = ["c", "h", "k"]) => (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B", {
      nativeRelations: ["A", "Q", "R", "S"],
      handles: ids.map((id) => ({ id, criterion: "I_B", kind })),
    });
    bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
    more(bs);
    return bs;
  };
  /** The same with contingent handles, whose excision needs a witness of the criterion among those kept. */
  const contingent = registry(() => {}, "contingent");
  const below = (bs: BoundarySystem, ...ids: readonly string[]): void => ids.forEach((id) => bs.defineBoundary(id, { parents: ["B"] }));
  /** `X` and `Y` below `B`, with the two boundaries `M` and `N` below both, so that their meet is ambiguous. */
  const ambiguous = registry((bs) => {
    below(bs, "X", "Y");
    bs.defineBoundary("M", { parents: ["X", "Y"] });
    bs.defineBoundary("N", { parents: ["X", "Y"] });
  });
  const observe = (boundary: string, item: Item, polarity: Polarity = "+", id?: string): RefineStep => ({ kind: "observe", boundary, polarity, item, ...(id !== undefined ? { id } : {}) });
  /** A theorem on `B` from the base observations named, or from one ground. */
  const theorem = (id: string, polarity: Polarity, item: Item, bases: readonly string[], ground?: Item): RefineStep => ({
    kind: "theorem",
    boundary: "B",
    polarity,
    item,
    id,
    bases,
    grounds: ground !== undefined ? [{ boundary: "B", polarity: "+", item: ground }] : [],
  });
  const derive = (id: string, proof: ProofNode): RefineStep => ({ kind: "derive", id, proof });
  const given = (item: Item): ProofNode => ({ kind: "live-ground", boundary: "B", polarity: "+", item });
  const ask = (expect: Verdict, criterionItem: Item = Q("x")): RefineStep => ({
    kind: "request",
    request: { fromBoundary: "B", toBoundary: "T", originalUniversal: forall("x", "B", A("x")), targetRelation: "A", criterionItem },
    expect,
  });
  const then = (judged: Item, stage: number): Item => refl(1, "B", "+", judged, stage);
  const open = (judged: Item, stage: number): Item => ({ kind: "refl", reflectedLevel: 1, targetBoundary: "B", targetPolarity: "+", targetItem: judged, targetStage: stage, targetStatus: "Open" });
  /** Three stages: the claim refuted at `c`, `c` excluded, and `h` a witness; `bare` are the first two. */
  const bare = [observe("B", A("c"), "-"), observe("B", Q("c"), "-")];
  const before = [...bare, observe("B", Q("h"))];
  const same = equiv("B", "x", "k");
  const sameBefore = [observe("B", A("c"), "-"), observe("B", equiv("B", "c", "k"), "-")];
  const seen = observe("B", R("h"), "+", "seen");
  const at = (label: string, boundaries: () => BoundarySystem, ...steps: readonly RefineStep[]): RefineCase => ({ label, boundaries, steps });
  /** The derivation of `item ∨ A(h)` from a proof of `item`. */
  const orClaim = (witness: ProofNode, h = "h"): ProofNode => ({ kind: "or-intro", witness, side: "left", other: A(h) });
  const all = (domain: string, body: (h: string) => Item): Item => forall("y", domain, body("y"));

  return [
    // -------------------------------------------------------------- the value of a reflection
    // S(h) is settled at stage 4, so [4: S(h)] may settle. The record against it makes the conflict settled, and the law from it to ¬Q(k) gives nothing.
    at("a reflection of a settled record settles a conflict", registry(), ...before, observe("B", S("h")), observe("B", implies(then(S("h"), 4), flip(Q("k")))), observe("B", then(S("h"), 4), "-"), ask("admitted")),
    // Only a theorem says S(h) at stage 5, so [5: S(h)] speaks and settles nothing: the law may still give -Q(k).
    at("a reflection of a record that a theorem gives settles no conflict", registry(), ...before, seen, theorem("t", "+", S("h"), ["seen"]), observe("B", implies(then(S("h"), 5), flip(Q("k")))), observe("B", then(S("h"), 5), "-"), ask("unboundCriterion")),
    // The same value as the one witness: [4: S(h)] speaks, and its denial, not excluded by what is settled, contests it.
    at("a reflection of a record that a theorem gives is no certain witness", contingent, ...bare, seen, theorem("t", "+", S("h"), ["seen"]), observe("B", implies(then(S("h"), 4), Q("k"))), ask("unwitnessedProxy")),
    // A theorem denies what is observed at stage 6: neither is certain, and [6: S(h)] may only contest, here against k.
    at("a reflection of a record in a possible conflict contests the request", registry(), ...before, observe("B", S("h")), seen, theorem("t", "-", S("h"), ["seen"]), observe("B", implies(then(S("h"), 6), flip(Q("k")))), ask("unboundCriterion")),
    // The same value as the one witness: a value that may only contest speaks for nothing.
    at("a reflection of a record in a possible conflict speaks for no request", contingent, ...bare, observe("B", S("h")), seen, theorem("t", "-", S("h"), ["seen"]), observe("B", implies(then(S("h"), 5), Q("k"))), ask("unwitnessedProxy")),

    // [0: T says S(h)] judges the target, which is left out, and nothing was recorded at stage 0: its denial holds and nothing contests it, and still it settles nothing. The one ground against the claim is a law from that denial.
    at("a reflection of what the request's own target says speaks and settles nothing", registry(), observe("B", implies(flip(refl(1, "T", "+", S("h"), 0)), flip(all("B", A)))), observe("B", Q("c"), "-"), observe("B", Q("h")), ask("admitted")),
    // -------------------------------------------------------------- a stage that no evidence closed (g)
    // Only a theorem follows stage 4. At stage 4 nothing links Q to S(h), in the present state the theorem does, and both states are read.
    at("a reflection on a stage that no evidence closed reads the links of the present state", registry(), ...before, observe("B", implies(then(S("h"), 4), A("h"))), theorem("t", "+", S("h"), [], Q("h")), ask("circular")),
    // One observation more closes stage 4: its own links alone count, and there are none.
    at("a reflection on a stage that the evidence closed reads the links of that stage", registry(), ...before, observe("B", implies(then(S("h"), 4), A("h"))), theorem("t", "+", S("h"), [], Q("h")), observe("B", R("k")), ask("admitted")),
    // [4: S(h) is Open] is the one ground of the witness: with stage 4 not closed it may only contest.
    at("a reflection of a status on a stage that no evidence closed speaks for no request", contingent, ...bare, seen, observe("B", implies(open(S("h"), 4), Q("k"))), theorem("t", "+", R("k"), ["seen"]), ask("unwitnessedProxy")),
    // The same after one observation more: the status is sure at stage 4, and the witness is certain.
    at("a reflection of a status on a stage that the evidence closed speaks for the request", contingent, ...bare, seen, observe("B", implies(open(S("h"), 4), Q("k"))), observe("B", R("k")), ask("admitted")),

    // -------------------------------------------------------------- certain beside possible (a, b)
    // The law from S(c) to ¬A(c) is certain, and S(c) is not: a theorem denies it. The one ground against the claim is only possible.
    at("a counterexample from a certain law and a premise that is only possible", registry(), observe("B", Q("c"), "-"), observe("B", Q("h")), observe("B", S("c")), observe("B", implies(S("c"), flip(A("c")))), observe("B", R("c"), "+", "seen"), theorem("t", "-", S("c"), ["seen"]), ask("notRefuted")),
    // ∀(y : T) R(y) stands by the closure of the target, which speaks for the request it is a target of.
    at("a counterexample that rests on a closure of the request's own target", registry(), observe("B", Q("c"), "-"), observe("B", Q("h")), observe("B", R("h")), observe("B", R("k")), observe("B", implies(all("T", R), flip(A("c")))), { kind: "close", domain: "T", id: "closed" }, ask("admitted")),
    // The same closure settles no conflict on ∀(y : T) R(y), from which a law gives -Q(k).
    at("a conflict that rests on a closure of the request's own target", registry(), ...before, observe("B", R("h")), observe("B", R("k")), observe("B", all("T", R), "-"), observe("B", implies(all("T", R), flip(Q("k")))), { kind: "close", domain: "T", id: "closed" }, ask("unboundCriterion")),
    // S(h) glues on B over a cover with the target as a cell.
    at("a counterexample that rests on a cover by the request's own target", registry((bs) => below(bs, "D")), observe("B", Q("c"), "-"), observe("B", Q("h")), observe("T", S("h")), observe("D", S("h")), observe("B", implies(S("h"), flip(A("c")))), { kind: "witness", target: "B", cells: ["T", "D"], id: "cover" }, ask("admitted")),

    // A theorem denies the exclusion of a handle, which is then possible and not certain: the handle can be neither kept nor excised.
    ...(["k", "c"] as const).map((v) =>
      at(`a possible conflict over the criterion at the ${v === "k" ? "kept" : "excised"} handle`, registry(), ...before, ...(v === "k" ? [observe("B", Q("k"), "-")] : []), seen, theorem("t", "+", Q(v), ["seen"]), ask("unboundCriterion")),
    ),

    // -------------------------------------------------------------- targets left out, and the registry without them (e)
    // The conflict over k lies on U, below B. While U is a refinement target it settles nothing; as any other boundary it does.
    ...[true, false].map((marked) =>
      at(`a conflict on ${marked ? "a refinement target other than the request's" : "a boundary that is no refinement target"}`, registry((bs) => bs.defineBoundary("U", { parents: ["B"], refinementTarget: marked })), ...before, observe("U", Q("k")), observe("B", Q("k"), "-"), ask(marked ? "unboundCriterion" : "admitted")),
    ),
    // ∃(y : ⊤_B) R(y) is denied, and holds at z alone, a handle that U brings to Dom(⊤_B); a law from its denial gives -Q(k).
    ...[true, false].map((marked) =>
      at(`a conflict that rests on a handle which only ${marked ? "a refinement target" : "a boundary that is no refinement target"} declares`, registry((bs) => bs.defineBoundary("U", { nativeRelations: ["R"], handles: [{ id: "z", criterion: "I_U", kind: "structural" }], refinementTarget: marked })), ...before, observe(TOP_BOUNDARY, R("z")), observe(TOP_BOUNDARY, exists("y", TOP_BOUNDARY, R("y")), "-"), observe("B", implies(flip(exists("y", TOP_BOUNDARY, R("y"))), flip(Q("k")))), ask(marked ? "unboundCriterion" : "admitted")),
    ),
    // The meet of T1 with Y is M, which puts N below M; without T1 that order goes. R(k) ∧ S(k) holds on N by that order alone, and B denies it.
    ...[true, false].map((marked) =>
      at(`a conflict through an order that only a meet of ${marked ? "a refinement target" : "a boundary that is no refinement target"} gives`, registry((bs) => {
        below(bs, "Y");
        bs.defineBoundary("T1", { parents: ["B"], refinementTarget: marked });
        bs.defineBoundary("M", { parents: ["T1", "Y"] });
        bs.defineBoundary("N", { parents: ["T1", "Y"] });
        bs.defineMeet("T1", "Y", "M");
      }, "structural", ["c", "k"]), ...bare, observe("M", R("k")), observe("N", S("k")), observe("B", and(R("k"), S("k")), "-"), observe("B", implies(flip(and(R("k"), S("k"))), flip(Q("k")))), ask(marked ? "unboundCriterion" : "admitted")),
    ),
    // T lies below no cell, so it refutes that X and Y cover B; the cover stands for what contests, and -Q(k) glues.
    at("a cover that only the request's own target refutes", registry((bs) => { below(bs, "X", "Y"); bs.registerCover("B", ["X", "Y"], "cover"); }), ...before, observe("X", Q("k"), "-"), observe("Y", Q("k"), "-"), ask("unboundCriterion")),

    // -------------------------------------------------------------- what a proof introduces (f)
    // The proof of [3: Q(h)] ∨ A(h) introduces the reflection, which the criterion touched at stage 3.
    at("a theorem links from a reflection that its proof introduces", registry(), ...before, seen, derive("t", orClaim({ kind: "refl-intro", boundary: "B", reflItem: then(Q("h"), 3) })), ask("circular")),
    // The theorem alone refutes the claim, and a record against its reflection takes away what it says for the request.
    at("a record against a reflection that the proof of the counterexample introduces", registry(), observe("B", Q("c"), "-"), observe("B", Q("h")), observe("B", S("h")), observe("B", implies(then(S("h"), 3), flip(A("c")))), derive("t", { kind: "implies-elim", premise: { kind: "refl-intro", boundary: "B", reflItem: then(S("h"), 3) }, conditional: given(implies(then(S("h"), 3), flip(A("c")))) }), observe("B", then(S("h"), 3), "-"), ask("notRefuted")),
    // The proof introduces h ≈_B h, which every state grounds: no link, though the criterion is an identity.
    at("a theorem does not link from an identity that its proof introduces", registry(), ...sameBefore, derive("t", orClaim({ kind: "equiv-refl", boundary: "B", term: "h" })), ask("admitted", same)),
    at("a theorem does not link from an identity over a variable that its proof introduces", registry(), ...sameBefore, derive("t", { kind: "forall-intro", boundary: "B", variable: "y", domain: "B", eigenvar: "e", templateBody: or(equiv("B", "y", "y"), A("y")), body: orClaim({ kind: "equiv-refl", boundary: "B", term: "e" }, "e") }), ask("admitted", same)),
    at("a theorem links from an identity that it cites", registry(), ...sameBefore, theorem("t", "+", or(equiv("B", "h", "h"), A("h")), [], equiv("B", "h", "h")), ask("circular", same)),
    at("a record against an identity that the proof of the counterexample introduces", registry(), observe("B", Q("c"), "-"), observe("B", Q("h")), observe("B", implies(equiv("B", "c", "c"), flip(A("c")))), derive("t", { kind: "implies-elim", premise: { kind: "equiv-refl", boundary: "B", term: "c" }, conditional: given(implies(equiv("B", "c", "c"), flip(A("c")))) }), observe("B", equiv("B", "c", "c"), "-"), ask("notRefuted")),

    // -------------------------------------------------------------- revision obligations, and records that cannot be read (c, d, h)
    // A theorem's record against Q(k) is possible, and stays so beside a record for it; a record of the evidence against it settles the conflict.
    at("an obligation that a possible record makes", registry(), ...before, ask("admitted"), seen, theorem("t", "-", Q("k"), ["seen"]), observe("B", Q("k")), observe("B", Q("k"), "-")),
    // After an admission a target is declared below X and Y both: what the record owes cannot be read, and no request is.
    at("a refinement target with two parents", registry((bs) => below(bs, "X", "Y")), ...before, ask("admitted"), { kind: "declare", edit: { op: "boundary", id: "U", parents: ["X", "Y"], refinementTarget: true } }, observe("B", Q("k"), "-"), ask("targetParents")),
    // X ⊓ Y is ambiguous between M and N: opposite records on X and Y cross there, so stage 6 has no evaluation. One of them is retracted, and a law reads that stage.
    at("a reflection on a stage that has no evaluation", ambiguous, ...before, ask("admitted"), observe("X", S("h")), observe("Y", S("h"), "-", "on Y"), ask("evalError"), { kind: "retract", observation: "on Y" }, observe("B", implies(then(S("h"), 6), R("k"))), ask("evalError")),
    // A premise on X and a law on Y need the same ambiguous meet.
    at("a Scoped Cut that needs an ambiguous meet", ambiguous, ...before, ask("admitted"), observe("X", S("h")), observe("Y", implies(S("h"), R("h"))), ask("evalError")),
  ];
}

/**
 * A random state of CORE-23. `B` has the handles `c` and `h`, sometimes `k`, all of one kind; `T` loses
 * `c`; beside it there may be `D`, an ordinary boundary below `B`, and `U`, one that is declared as a
 * refinement target and may lose `c` too. The records that a request from `B` to `T` asks for come first,
 * in a random order: the claim refuted at `c`, the criterion denied at `c` and granted at a kept handle.
 * Each is an observation in most cases, or else what a theorem or a law says, and some are missing. Then
 * come up to three acts that bear on the same few items, the request, up to two acts more and often the
 * request again. The acts are laws, observations for and against, theorems, derivations that introduce
 * a reflection or an identity, incompatibilities, collapses, covers, closures of a domain and of one
 * slot, retractions, withdrawals, and declarations of a target with one parent or with two. The premise of
 * a law or a part of the claim's body may be a reflection, on a stage before the last act of the evidence or
 * after it, and before the request there may be a law on the stage that it makes itself.
 *
 * The case is played while it is drawn, so that a reflection can judge what a stage holds, and an act
 * that the kernel refuses is no step of it. A theorem that is recorded and not derived introduces nothing.
 */
function randomEvidenceCase(rng: Rng, label: string): RefineCase {
  const [A, Q, R, S] = ["A", "Q", "R", "S"].map((rel) => (h: string) => unary(rel, h)) as [(h: string) => Item, (h: string) => Item, (h: string) => Item, (h: string) => Item];
  const kind = rng.bool(0.6) ? "contingent" : "structural";
  const ids = rng.bool(0.35) ? ["c", "h", "k"] : ["c", "h"];
  const last = ids.at(-1) ?? "h";
  const beside = rng.pick<readonly string[]>([[], [], ["D"], ["U"], ["U"], ["D", "U"]]);
  const targetLoses = rng.bool() ? "c" : undefined;
  const marked = rng.bool(0.3);
  const boundaries = (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B", { nativeRelations: ["A", "Q", "R", "S"], handles: ids.map((id) => ({ id, criterion: "I_B", kind })) });
    bs.defineBoundary("T", { parents: ["B"], handleFilter: (h) => h.id !== "c", refinementTarget: marked });
    for (const id of beside) {
      bs.defineBoundary(id, { parents: ["B"], handleFilter: (h) => id !== "U" || h.id !== targetLoses, refinementTarget: id === "U" });
    }
    return bs;
  };
  const world = new RefineWorld(boundaries());
  const steps: RefineStep[] = [];
  /** Plays the steps in order until the kernel refuses one; the admitted ones, and every request, are steps of the case. */
  const play = (...more: readonly RefineStep[]): boolean =>
    more.every((step) => {
      const admitted = world.attempt(step).verdict.kind === "admitted";
      if (admitted || step.kind === "request") {
        steps.push(step);
      }
      return admitted;
    });
  const observe = (boundary: string, item: Item, polarity: Polarity = "+"): RefineStep => ({ kind: "observe", boundary, polarity, item });
  const place = (): string => rng.pick(["B", "B", "B", "B", "T", ...beside]);
  let made = 0;
  const name = (): string => `n${made++}`;
  /** What a Withdraw may name. */
  const withdrawable: string[] = [];

  const criterion = rng.pick<(h: string) => Item>([Q, Q, Q, (h) => flip(Q(h)), (h) => and(Q(h), S(h)), ...(ids.length > 2 ? [(h: string) => equiv("B", h, "k")] : [])]);
  const fact = (): Item => rng.pick([S("h"), S("h"), R(last), S("c")]);
  /** An item whose record speaks for the request or against it. */
  const bearing = (): Item => rng.pick([flip(A("c")), flip(A("c")), A("c"), flip(criterion("c")), criterion("c"), criterion("h"), flip(criterion(last)), flip(criterion(last)), A("h"), flip(A("h"))]);
  /** A reflection of what is recorded, of what a theorem alone may say, or of a fact, on a stage near the present one. */
  const reflection = (): Item => {
    const now = world.engine.stage;
    const stage = rng.pick([now, now, now, now + 1, now + 1, Math.max(0, now - 1), rng.int(0, now), now + 30]);
    const atoms = (items: readonly Item[]): Item[] => items.filter((it) => it.kind === "atom" || it.kind === "equiv");
    const [said, recorded] = [atoms(world.theorems.map((t) => t.item)), atoms(world.tracked)];
    const judged = said.length > 0 && rng.bool() ? rng.pick(said) : recorded.length > 0 && rng.bool(0.6) ? rng.pick(recorded) : fact();
    const at = rng.pick(["B", "B", "B", "T"]);
    return rng.bool(0.25) ? reflStatus(1, stage, at, judged, rng.pick(["Open", "Grounded", "Excluded", "Collision"])) : refl(1, at, rng.bool(0.8) ? "+" : "-", judged, stage);
  };
  const premise = (): Item => (rng.bool(0.6) ? (rng.bool(0.7) ? reflection() : flip(reflection())) : rng.bool(0.8) ? fact() : flip(fact()));
  /** A theorem on `item`, from a base observation of its own, unless nothing is to be observed for it, or of the case, or from a ground on `B`. */
  const theorem = (item: Item, polarity: Polarity, unobserved = false): boolean => {
    if (rng.bool(0.3)) {
      return play({ kind: "theorem", boundary: rng.pick(["B", "B", "T"]), polarity, item, id: name(), bases: [], grounds: [{ boundary: "B", polarity: "+", item: rng.pick([criterion("h"), fact()]) }] });
    }
    const known = world.inForce().filter((o) => o.boundary === "B");
    if (!unobserved && (known.length === 0 || rng.bool(0.4))) {
      play(observe("B", R("h")));
    }
    const bases = world.inForce().filter((o) => o.boundary === "B");
    return bases.length > 0 && play({ kind: "theorem", boundary: rng.pick(["B", "B", "B", "T"]), polarity, item, id: name(), bases: [rng.pick(bases).baseId], grounds: [] });
  };
  /** A law from `from` to `to`, and often what it starts from. */
  const law = (from: Item, to: Item): boolean => (from.kind !== "atom" || rng.bool(0.3) || play(observe(place(), from))) && play(observe(rng.pick(["B", "B", "B", "T"]), implies(from, to)));
  /** A derivation of `to` from a law on a reflection, or of a disjunction with `to`, whose proof introduces a reflection or an identity. */
  const derive = (to: Item): boolean => {
    const joined = rng.bool(0.4);
    const known = world.inForce().filter((o) => o.boundary === "B" && (o.item.kind === "atom" || o.item.kind === "equiv"));
    // A stage that is past when the proof is checked, since the law below is observed first; the proof is refused where the record was not certain then.
    const said = known.length > 0 ? (({ polarity, item }) => refl(1, "B", polarity, item, world.engine.stage - (joined ? 1 : 0)))(rng.pick(known)) : reflection();
    const introduced = rng.bool(0.7) ? ({ kind: "refl-intro", boundary: "B", reflItem: said } as const) : ({ kind: "equiv-refl", boundary: "B", term: rng.pick(ids) } as const);
    if (joined) {
      return play({ kind: "derive", id: name(), proof: { kind: "or-intro", witness: introduced, side: rng.pick(["left", "right"]), other: to } });
    }
    const from = introduced.kind === "refl-intro" ? introduced.reflItem : equiv("B", introduced.term, introduced.term);
    return play(observe("B", implies(from, to))) && play({ kind: "derive", id: name(), proof: { kind: "implies-elim", premise: introduced, conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(from, to) } } });
  };
  /** `item` on `B` by an observation in most cases, or by a theorem, a law or a derivation, or not at all. */
  const granted = (item: Item, polarity: Polarity): void => {
    const r = rng.next();
    const signed = polarity === "+" ? item : flip(item);
    if (r < 0.66) {
      play(observe("B", item, polarity));
    } else if (r < 0.76) {
      theorem(item, polarity);
    } else if (r < 0.88) {
      law(premise(), signed);
    } else if (r < 0.97) {
      derive(signed);
    }
  };

  const opening: (() => void)[] = [() => granted(A("c"), "-"), () => granted(criterion("c"), "-"), () => granted(criterion("h"), "+")];
  while (opening.length > 0) {
    opening.splice(rng.int(0, opening.length - 1), 1)[0]?.();
  }
  const mark = reflection();
  const body = rng.pick<(h: string) => Item>([A, A, A, A, (h) => and(A(h), mark), (h) => and(A(h), flip(mark)), (h) => and(A(h), R(h)), (h) => or(A(h), mark)]);
  const claim = forall("x", "B", body("x"));
  const over = (domain: string, of: (h: string) => Item): Item => forall("y", domain, of("y"));

  const act = (): boolean => {
    switch (rng.pick(["contest", "contest", "contest", "contest", "law", "law", "law", "observe", "theorem", "theorem", "theorem", "derive", "derive", "claim", "incompatibility", "collapse", "cover", "cover", "close", "slot", "retract", "withdraw", "declare", "declare"] as const)) {
      case "contest": {
        const records: readonly { polarity: Polarity; item: Item }[] = [...world.inForce(), ...world.theorems];
        const { polarity, item } = records.length > 0 ? rng.pick(records) : { polarity: "+" as const, item: A("c") };
        const against = polarity === "+" ? "-" : "+";
        return rng.bool(0.65) ? theorem(item, against) : play(observe(place(), item, against));
      }
      case "law":
        return law(premise(), bearing());
      case "observe":
        return play(observe(place(), rng.bool(0.7) ? bearing() : premise(), rng.bool() ? "+" : "-"));
      case "theorem":
        return theorem(rng.bool(0.6) ? bearing() : fact(), rng.bool() ? "+" : "-");
      case "derive":
        return derive(bearing());
      case "claim":
        return rng.bool(0.4) ? law(rng.pick([claim, flip(claim)]), bearing()) : rng.bool() ? play(observe("B", claim, rng.pick(["+", "+", "-"]))) : rng.bool() ? law(premise(), flip(claim)) : theorem(claim, rng.pick(["+", "-"]));
      case "incompatibility": {
        const id = name();
        withdrawable.push(id);
        return play({ kind: "incompatibility", boundary: rng.pick(["B", "T"]), left: fact(), right: bearing(), id });
      }
      case "collapse": {
        const id = name();
        withdrawable.push(id);
        return play({ kind: "collapse", boundary: "B", item: rng.pick([fact(), criterion(last), A("c")]), id });
      }
      case "cover": {
        const cells = rng.pick([["T", ...beside], beside]);
        const [item, polarity] = [rng.bool(0.6) ? S("h") : bearing(), rng.pick(["+", "+", "-"] as const)];
        const id = name();
        withdrawable.push(id);
        // A cover that is declared stands where a target refutes it, and none is witnessed there.
        const cover: RefineStep = cells.includes("T") ? { kind: "witness", target: "B", cells, id } : { kind: "declare", edit: { op: "cover", target: "B", cells, id } };
        return cells.length > 0 && play(...cells.map((cell) => observe(cell, item, polarity)), cover) && (item.kind !== "atom" || play(observe("B", implies(item, bearing()))));
      }
      case "close": {
        const domain = rng.pick(["T", "T", ...beside, "B"]);
        const instances = world.boundaries.handlesOf(domain).map((h) => observe("B", R(h.id)));
        const id = name();
        withdrawable.push(id);
        return play(...instances, observe("B", implies(over(domain, R), bearing())), { kind: "close", domain, id }) && (rng.bool(0.6) || play(observe("B", over(domain, R), "-")));
      }
      case "slot": {
        const domain = rng.pick(["T", "T", ...beside]);
        const of = rng.pick([A, R]);
        const instances = world.boundaries.handlesOf(domain).map((h) => observe(rng.pick(["B", domain]), of(h.id)));
        const id = name();
        withdrawable.push(id);
        return play(...(rng.bool(0.7) ? [observe("B", implies(over(domain, of), bearing()))] : []), ...instances, { kind: "close-slot", domain, item: over(domain, of), id });
      }
      case "retract": {
        const inForce = world.inForce();
        return inForce.length > 0 && play({ kind: "retract", observation: rng.pick(inForce).id });
      }
      case "withdraw":
        return withdrawable.length > 0 && play({ kind: "withdraw", id: rng.pick(withdrawable) });
      case "declare": {
        const parents = beside.length > 0 && rng.bool(0.3) ? ["T", ...beside.slice(0, 1)] : ["B"];
        return play({ kind: "declare", edit: { op: "boundary", id: `V${made++}`, parents, refinementTarget: true } });
      }
    }
  };
  /** That many acts, each drawn again a few times while the kernel refuses it. */
  const acts = (count: number): void => {
    for (let i = 0; i < count; i++) {
      for (let tries = 0; tries < 5 && !act(); tries++);
    }
  };
  const ask = (): boolean =>
    play({
      kind: "request",
      request: { fromBoundary: "B", toBoundary: beside.includes("U") && rng.bool(0.2) ? "U" : "T", originalUniversal: claim, targetRelation: "A", criterionItem: criterion("x") },
    });
  /** A law that reads the stage it makes, and after it an act that is none of the evidence, so that the stage stays open. */
  const late = (): void => {
    const judged = rng.pick([fact(), criterion(last), ...world.theorems.map((t) => t.item)]);
    const now = world.engine.stage + 1;
    const said = rng.bool(0.3) ? reflStatus(1, now, "B", judged, rng.pick(["Open", "Grounded"])) : refl(1, "B", "+", judged, now);
    if (computeItemLevel(judged) === 0 && play(observe("B", implies(rng.bool(0.8) ? said : flip(said), bearing())))) {
      theorem(rng.bool() ? fact() : bearing(), "+", true);
    }
  };
  acts(rng.int(1, 3));
  if (rng.bool(0.3)) {
    late();
  }
  const admitted = ask();
  if (admitted || rng.bool(0.4)) {
    acts(rng.int(1, 2));
    if (rng.bool(0.7)) {
      ask();
    }
  }
  return { label, boundaries, steps };
}

/**
 * A random case of test/random-links.ts: its facts, the request, its laws, and the request again. A
 * theorem that the generator puts where it is not chained, which no derivation gives and `checkState`
 * refuses, moves to the boundary of its ground, and names no base where that one is not chained either.
 */
function randomLinkRefineCase(rng: Rng, label: string, notKnown: boolean): RefineCase {
  const c = notKnown ? randomNotKnownCase(rng, label) : randomLinkCase(rng, label);
  const bs = c.boundaries();
  const chained = (step: RefineStep): RefineStep => {
    if (step.kind !== "theorem") {
      return step;
    }
    const [ground] = step.grounds;
    assert.ok(ground !== undefined && step.grounds.length === 1, `[${label}] a random theorem has one ground`);
    const boundary = bs.refines(step.boundary, ground.boundary) ? step.boundary : ground.boundary;
    // The generator's base observation, KNOWN, stands on B.
    return { ...step, boundary, bases: bs.refines(boundary, "B") ? step.bases : [] };
  };
  const ask: RefineStep = { kind: "request", request: c.request };
  const known: RefineStep = { kind: "observe", boundary: "B", polarity: "+", item: c.criterion("h1"), id: KNOWN };
  return { label, boundaries: c.boundaries, steps: [known, ...c.base, ask, ...c.links, ask].map(chained) };
}

/** The items of U(Σ, Q) for the case's last request, in its last state, times the boundaries of 𝔅(Σ). */
function lastSlots(c: RefineCase): number {
  const world = new RefineWorld(c.boundaries(), c.options);
  c.steps.forEach((step) => world.attempt(step));
  const queries = c.steps.flatMap((s) => (s.kind === "request" ? [bindQuery(world, s.request)] : [])).at(-1) ?? [];
  return world.engine.evaluate(queries).universe().length * world.boundaries.nonEmptyBoundaries().length;
}

/**
 * The most ground rules, by the oracle's count, of a state that the case passes through as the
 * kernel runs it, or the first count past `limit`, where it stops.
 */
function caseRules(c: RefineCase, limit: number): number {
  const world = new RefineWorld(c.boundaries(), c.options);
  let most = 0;
  for (const step of c.steps) {
    if (laterTransition(step)) {
      world.attempt(step);
    } else {
      world.apply(step);
    }
    const bounds = [...world.boundaries.nonEmptyBoundaries()];
    const model = evaluatePi({
      boundaries: world.boundaries,
      observations: world.inForce().map((o) => ({ boundary: o.boundary, polarity: o.polarity, item: o.item })),
      incompatibilities: world.incompatibilities.map((x) => ({ boundary: x.boundary, left: x.left, right: x.right })),
      collapses: world.collapses.map((x) => ({ boundary: x.boundary, item: x.item })),
      closedDomains: bounds.filter((d) => world.engine.isDomainClosed(d)),
      closedSlots: world.closedSlots(),
      queries: [],
      historyItems: world.tracked,
    });
    most = Math.max(most, model.groundProgram().rules.length);
    if (most > limit) {
      break;
    }
  }
  return most;
}

/** The verdicts that M2, M1(iii) and M1(iv) give from what they read of the state, and the refusal of a state without a reading. */
const READ_VERDICTS: ReadonlySet<Verdict> = new Set(["admitted", "notRefuted", "unwitnessedProxy", "unboundCriterion", "evalError"]);

/**
 * What M2, M1(iii) and M1(iv) would answer to `r` if they read the well-founded model of the state alone,
 * where a recorded theorem or a claimant's own closure settles a conflict as an observation does. M1(i) and
 * M1(ii) are not asked, so nothing is said of a request that one of them refuses unless M2 refuses it here.
 */
function wellFoundedVerdict(world: RefineWorld, r: M1RefinementRequest): Verdict {
  const { fromBoundary: from, originalUniversal: claim } = r;
  const read = reading(() => world.engine.evaluate(bindQuery(world, r)));
  if ("refused" in read) {
    return "evalError";
  }
  const model = read.value;
  if (claim.kind !== "forall" || !model.hasRecord(from, "-", claim)) {
    return "notRefuted";
  }
  const keptIds = new Set(world.boundaries.handlesOf(r.toBoundary).map((h) => h.id));
  const handles = world.boundaries.handlesOf(from);
  const kept = handles.filter((h) => keptIds.has(h.id));
  const holds = (polarity: Polarity, h: string): boolean => model.isLive(from, polarity, criterionInstance(r, h));
  if (handles.some((h) => h.kind === "contingent" && !keptIds.has(h.id))) {
    const witness = kept.some((h) => holds("+", h.id) && !model.hasRecord(from, "-", substituteHandle(claim.body, claim.variable, h.id)));
    if (!witness || kept.some((h) => holds("-", h.id))) {
      return "unwitnessedProxy";
    }
  }
  return handles.every((h) => holds("-", h.id) !== keptIds.has(h.id)) ? "admitted" : "unboundCriterion";
}

/**
 * How often the random states of CORE-23 must reach each part of the rule: a third of how often they do at
 * the default seeds, and half where that is twice. A generator that no longer reaches one turns the script red. The parts
 * are figures of `GateTally`, reasons of `m1m2Refusal`, and the requests that the well-founded model alone
 * would answer otherwise (`turned`), those that it would admit and the kernel refuses among them. No random
 * state needs an ambiguous meet, so what only such a state reaches is left to `evidenceCases`.
 */
const EVIDENCE_FLOORS: Readonly<Record<string, number>> = {
  gates: 27,
  leavingOut: 15,
  unclosed: 5,
  withStatus: 3,
  looseCovers: 1,
  settling: 13,
  speakingOnly: 5,
  contestingOnly: 5,
  introducedReflections: 5,
  introducedIdentities: 4,
  admitted: 5,
  notRefuted: 5,
  circularLink: 3,
  noWitness: 1,
  survivorExcluded: 1,
  unbound: 1,
  targetParents: 1,
  turned: 1,
  turnedFromAdmitted: 1,
};

/** The figures of a tally under the names of `EVIDENCE_FLOORS`. */
function evidenceFigures(t: RefineTally): Readonly<Record<string, number>> {
  const turned = [...t.turned];
  const sum = (pairs: readonly (readonly [string, number])[]): number => pairs.reduce((n, [, k]) => n + k, 0);
  return {
    ...t.gate,
    ...Object.fromEntries(t.reasons),
    unread: sum([...t.unread]),
    turned: sum(turned),
    turnedFromAdmitted: sum(turned.filter(([turn]) => turn.startsWith("admitted to "))),
  };
}

function newRefineTally(): RefineTally {
  return {
    gate: {
      gates: 0,
      leavingOut: 0,
      unclosed: 0,
      withStatus: 0,
      failed: 0,
      looseCovers: 0,
      settling: 0,
      speakingOnly: 0,
      contestingOnly: 0,
      introducedReflections: 0,
      introducedIdentities: 0,
    },
    unread: new Map(),
    turned: new Map(),
    cases: 0,
    requests: 0,
    reasons: new Map(),
    bothKinds: 0,
    admittedContingent: 0,
    admittedCollision: 0,
    linkAlone: new Map(),
    linkOnTarget: 0,
    linkOnCell: 0,
    linkCases: 0,
    linkSkipped: 0,
    closedReflections: { linked: 0, unlinked: 0 },
    obligationStates: 0,
    obligations: 0,
    admitted: 0,
    standingStates: 0,
    standing: new Map(),
    slots: 0,
    sharedSlots: 0,
    owing: 0,
    alphaQueries: 0,
    grownStates: 0,
    grownAdmissions: 0,
    identityStates: new Map(),
    identityCases: new Map(),
    later: new Map(),
    laterCases: 0,
    laterSkipped: 0,
  };
}

/** The refinement cases, counted together but for the random states of CORE-23, which have a tally of their own. */
function refineSuite(exe: string): { readonly tally: RefineTally; readonly evidence: RefineTally; readonly replay: boolean } {
  const tally = newRefineTally();
  let since = mark();
  for (const c of [...namedRefineCases(), ...ownRefineCases()]) {
    checkRefineCase(exe, c, tally, true);
  }
  progress("named refinement cases", since);
  since = mark();
  for (const c of linkCases()) {
    checkRefineCase(exe, c, tally, false);
  }
  progress("a case for each link of M1(i)", since);
  since = mark();
  for (const c of evidenceCases()) {
    checkRefineCase(exe, c, tally, true);
  }
  progress("named states of the evidence that settles", since);
  since = mark();
  const evidence = newRefineTally();
  const states = suiteSeeds(59, EVIDENCE_CASES);
  let large = 0;
  for (const seed of states.seeds) {
    const c = randomEvidenceCase(new Rng(seed), `evidence seed=${seed}; replay with UL_FUZZ_SEED=${seed}`);
    if (!states.replay && caseRules(c, EVIDENCE_MAX_RULES) > EVIDENCE_MAX_RULES) {
      large += 1;
      continue;
    }
    checkRefineCase(exe, c, evidence, false);
  }
  progress("random states of the evidence that settles", since, `; ${evidence.cases} cases run, ${large} skipped past ${EVIDENCE_MAX_RULES} rules`);
  since = mark();
  const links = suiteSeeds(57, LINK_CASES);
  for (const seed of links.seeds) {
    for (const notKnown of [false, true]) {
      const label = `links${notKnown ? " through a reflection" : ""} seed=${seed}; replay with UL_FUZZ_SEED=${seed}`;
      const c = randomLinkRefineCase(new Rng(seed), label, notKnown);
      if (!links.replay && lastSlots(c) > LINK_MAX_SLOTS) {
        tally.linkSkipped += 1;
        continue;
      }
      checkRefineCase(exe, c, tally, false);
      tally.linkCases += 1;
    }
  }
  progress("random links of M1(i)", since, `; ${tally.linkCases} cases run, ${tally.linkSkipped} skipped past ${LINK_MAX_SLOTS} slots`);
  since = mark();
  const { seeds, replay } = suiteSeeds(46, REFINE_CASES);
  for (const seed of seeds) {
    checkRefineCase(exe, randomRefineCase(new Rng(seed), `refinements seed=${seed}; replay with UL_FUZZ_SEED=${seed}`), tally, false);
  }
  progress("random refinement cases", since);
  since = mark();
  const later = suiteSeeds(51, REFINE_LATER_CASES);
  const times: { readonly seed: number; readonly ms: number; readonly runs: number }[] = [];
  for (const seed of later.seeds) {
    const c = randomRefineCase(new Rng(seed), `refinements with later transitions seed=${seed}; replay with UL_FUZZ_SEED=${seed}`, { later: true });
    if (!later.replay && caseRules(c, REFINE_LATER_MAX_RULES) > REFINE_LATER_MAX_RULES) {
      tally.laterSkipped += 1;
      continue;
    }
    const start = mark();
    checkRefineCase(exe, c, tally, false);
    times.push({ seed, ms: performance.now() - start.ms, runs: pievalRuns - start.runs });
    tally.laterCases += 1;
  }
  const slowest = times
    .sort((a, b) => b.ms - a.ms)
    .slice(0, 5)
    .map((t) => `seed=${t.seed} ${seconds(t.ms)} s ${t.runs} runs`);
  progress(
    "refinement cases with later transitions",
    since,
    `; ${tally.laterCases} cases run, ${tally.laterSkipped} skipped past ${REFINE_LATER_MAX_RULES} rules; slowest: ${slowest.join(", ") || "none"}`,
  );
  return { tally, evidence, replay: replay || later.replay || links.replay || states.replay };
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
  const run = spawnPieval(exe, input);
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

// ---------------------------------------------------------------- derivations (MT-8a)

const MODES: readonly DeductionMode[] = ["UL-Core", "UL-Minimal", "UL-Intuitionistic"];
const DERIVATION_STATES = 12;

type LeanJudgment = {
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: unknown;
  readonly ids: readonly string[];
  readonly grounds: readonly { readonly boundary: string; readonly polarity: Polarity; readonly item: unknown }[];
  readonly covers: readonly { readonly boundary: string; readonly cells: readonly string[] }[];
};
type LeanVerdict = { readonly ok: LeanJudgment } | { readonly error: string };
type LeanModes = readonly { readonly verify: LeanVerdict; readonly admit: LeanVerdict }[];

/** A derivation to compare: its `Env`, the kernel's verdict in each mode and, when the kernel was asked to admit it, the admission. */
type DerivationCase = {
  readonly ctx: string;
  readonly proof: ProofNode;
  readonly env: Record<string, unknown>;
  readonly verify: readonly unknown[];
  admit?: { readonly mode: number; readonly verdict: unknown };
};

type DerivationTally = {
  states: number;
  candidates: number;
  mutations: number;
  fixed: number;
  verdicts: number;
  admissions: number;
  byKind: Map<string, { accepted: number; refused: number }>;
  violations: Map<string, number>;
  skipped: Map<string, number>;
};

function skipDerivation(tally: DerivationTally, reason: string): void {
  tally.skipped.set(reason, (tally.skipped.get(reason) ?? 0) + 1);
}

const sortedSet = (xs: readonly string[]): string[] => [...new Set(xs)].sort();
const coverKey = (b: string, cells: readonly string[]): string => JSON.stringify([b, ...sortedSet(cells)]);

/** The kernel's result in the terms Lean reports it: items as α-classes, base identifiers, grounds and covers as sets. */
function kernelView(res: DerivationResult): unknown {
  if (!res.ok) {
    return { error: res.violation };
  }
  return {
    ok: {
      boundary: res.boundary,
      polarity: res.polarity,
      item: alphaKey(res.item),
      ids: sortedSet(res.requiredBaseIds),
      grounds: sortedSet(res.requiredGrounds.map((g) => JSON.stringify([g.boundary, g.polarity, alphaKey(g.item)]))),
      covers: sortedSet((res.requiredCovers ?? []).map((c) => coverKey(c.boundary, c.cells))),
    },
  };
}

function leanView(v: LeanVerdict): unknown {
  if ("error" in v) {
    return { error: v.error };
  }
  const j = v.ok;
  return {
    ok: {
      boundary: j.boundary,
      polarity: j.polarity,
      item: lnKey(j.item),
      ids: sortedSet(j.ids),
      grounds: sortedSet(j.grounds.map((g) => JSON.stringify([g.boundary, g.polarity, lnKey(g.item)]))),
      covers: sortedSet(j.covers.map((c) => coverKey(c.boundary, c.cells))),
    },
  };
}

/** The kernel's verdict, or the message of the exception it throws. */
function kernelRun(run: () => DerivationResult): unknown {
  try {
    return kernelView(run());
  } catch (e) {
    return { throws: (e as Error).message };
  }
}

/** Every node of a derivation, depth first. */
function nodesOf(proof: ProofNode): ProofNode[] {
  const out: ProofNode[] = [];
  const kinds = new Set<string>(RULE_KINDS);
  const visit = (n: ProofNode): void => {
    out.push(n);
    for (const v of Object.values(n)) {
      if (Array.isArray(v)) {
        for (const el of v) {
          visit((el as { readonly proof: ProofNode }).proof);
        }
      } else if (v !== null && typeof v === "object" && kinds.has((v as { readonly kind?: string }).kind ?? "")) {
        visit(v as ProofNode);
      }
    }
  };
  visit(proof);
  return out;
}

/** The items a node names. */
function nodeItems(n: ProofNode): Item[] {
  switch (n.kind) {
    case "live-ground":
    case "cover-glue":
      return [n.item];
    case "implies-intro":
      return [n.antecedent];
    case "or-intro":
      return [n.other];
    case "or-cover-intro":
      return [n.left, n.right];
    case "forall-intro":
    case "exists-intro":
      return [n.templateBody, ...(n.domainConstraint === undefined ? [] : [n.domainConstraint])];
    case "refl-intro":
      return [n.reflItem];
    case "ex-falso-bottom":
      return [n.target];
    default:
      return [];
  }
}

/**
 * The `Env` of `ULFormal.ND.Check` for `proof` on the engine's current state, from the kernel's own
 * answers, on the names the proof uses: its boundaries closed under known meets, its handles, terms
 * and variables, and its relations. The live grounds come from the snapshot `verifyDerivation` takes,
 * and the value of each reflection from the kernel's `refl-intro` on it.
 */
function derivationEnv(engine: InquiryEngine, proof: ProofNode): Record<string, unknown> {
  const bs = engine.boundaries;
  const nodes = nodesOf(proof);
  const names = new Set<string>();
  const relations = new Set<string>();
  const bounds = new Set<string>();
  for (const item of nodes.flatMap(nodeItems)) {
    collectHandles(item).forEach((h) => names.add(h));
    collectBoundaryRefs(item).forEach((b) => bounds.add(b));
    relationsOf(item, relations);
  }
  for (const n of nodes) {
    const fields = n as unknown as Record<string, unknown>;
    for (const k of ["boundary", "toBoundary", "domain"]) {
      const v = fields[k];
      if (typeof v === "string") bounds.add(v);
    }
    for (const k of ["term", "witnessTerm", "eigenvar", "witnessVar"]) {
      const v = fields[k];
      if (typeof v === "string") names.add(v);
    }
    if (n.kind === "or-cover-intro" || n.kind === "cover-glue") {
      n.cellProofs.forEach((cp) => bounds.add(cp.cell));
    }
  }
  const declared = (b: string): boolean => {
    if (b === BOT_BOUNDARY) return false;
    try {
      return bs.refines(b, b);
    } catch {
      return false;
    }
  };
  for (let grew = true; grew; ) {
    grew = false;
    const ds = [...bounds].filter(declared);
    for (const a of ds) {
      for (const b of ds) {
        const meet = meetOf(bs, a, b).meet;
        if (meet !== undefined && !bounds.has(meet)) {
          bounds.add(meet);
          grew = true;
        }
      }
    }
  }
  const ds = [...bounds].filter(declared).sort();
  const holds = (f: () => boolean): boolean => {
    try {
      return f();
    } catch {
      return false;
    }
  };
  const pairs = (xs: readonly string[], ys: readonly string[], f: (x: string, y: string) => boolean): string[][] =>
    xs.flatMap((x) => ys.filter((y) => holds(() => f(x, y))).map((y) => [x, y]));
  const meets = ds.flatMap((a) =>
    ds.map((b) => {
      const m = meetOf(bs, a, b);
      if (m.kind === "overlap") return m.meet === BOT_BOUNDARY ? { left: a, right: b, kind: "disjoint" } : m;
      // An ambiguous meet makes the kernel throw when a rule reads it; one no rule reads is never asked.
      return m.kind === "ambiguous" ? { left: a, right: b, kind: "unknown" } : m;
    }),
  );
  const covers = nodes.flatMap((n) => (n.kind === "or-cover-intro" || n.kind === "cover-glue" ? [{ boundary: n.boundary, cells: n.cellProofs.map((cp) => cp.cell) }] : []));
  const liveNodes = nodes.flatMap((n) => (n.kind === "live-ground" ? [n] : []));
  const snapshot = engine.evaluate(liveNodes.map((n) => n.item));
  const live = liveNodes.flatMap((n) => {
    if (!declared(n.boundary)) return [];
    const entries = snapshot.liveGrounds(n.boundary, n.polarity, n.item);
    if (entries.length === 0) return [];
    const bases = entries.flatMap((e) => (e.provenance.kind === "base" ? [e.provenance.baseId] : []));
    return [{ boundary: n.boundary, polarity: n.polarity, item: n.item, bases }];
  });
  const probe = bs.nonEmptyBoundaries().find((b) => b !== TOP_BOUNDARY && declared(b)) ?? TOP_BOUNDARY;
  const reflections = nodes.flatMap((n) => {
    if (n.kind !== "refl-intro") return [];
    const res = verifyDerivation(engine, { kind: "refl-intro", boundary: probe, reflItem: n.reflItem });
    const value = res.ok ? res.polarity : res.violation === "ground-not-live" ? "undetermined" : { refused: res.violation };
    return [{ item: n.reflItem, value }];
  });
  const dom = new Set(bs.handlesOf(TOP_BOUNDARY).map((h) => h.id));
  const mentioned = engine.mentionedHandles();
  const hs = [...names].sort();
  return {
    declared: ds,
    refines: pairs(ds, ds, (a, b) => bs.refines(a, b)),
    meets,
    witnessed: covers.filter((c) => holds(() => bs.isWitnessedCover(c.boundary, c.cells))),
    admissible: pairs(ds, hs, (d, h) => bs.isAdmissibleHandle(d, h)),
    native: pairs(ds, [...relations].sort(), (b, r) => bs.hasNativeRelation(b, r)),
    handles: hs.filter((h) => dom.has(h)),
    stateHandles: hs.filter((h) => mentioned.has(h)),
    live,
    reflections,
    monotone: engine.monotoneOnly,
    collisionFree: snapshot.isCollisionFree(),
  };
}

/** The case of `proof` on the engine's state: its `Env` and the kernel's verdict in every mode. */
function derivationCase(engine: InquiryEngine, proof: ProofNode, ctx: string): DerivationCase | string {
  try {
    const env = derivationEnv(engine, proof);
    return { ctx, proof, env, verify: MODES.map((mode) => kernelRun(() => verifyDerivation(engine, proof, mode))) };
  } catch (e) {
    return (e as Error).message;
  }
}

/** The mutation that changes a derivation's last rule itself, for the kinds that have one. */
const ROOT_MUTATION: Partial<Record<ProofNode["kind"], number>> = {
  "or-cover-intro": 4,
  "cover-glue": 4,
  "refl-intro": 6,
  "forall-intro": 7,
  "exists-elim": 7,
};

/**
 * One mutation of an accepted derivation: the one that changes its last rule, if its kind has one,
 * else the `k`th kind that applies to it, if any. `handle` is a handle of Σ.
 */
function mutate(proof: ProofNode, res: Extract<DerivationResult, { ok: true }>, k: number, bounds: readonly string[], handle: string, stage: number): ProofNode | undefined {
  const first = ROOT_MUTATION[proof.kind];
  for (let j = 0; j < 8; j++) {
    const copy = structuredClone(proof) as ProofNode;
    const nodes = nodesOf(copy);
    switch (first !== undefined && j === 0 ? first : (k + j) % 8) {
      case 0: {
        // The polarity of a cited ground.
        const g = nodes.find((n): n is Extract<ProofNode, { kind: "live-ground" }> => n.kind === "live-ground");
        if (g === undefined) break;
        (g as { polarity: Polarity }).polarity = g.polarity === "+" ? "-" : "+";
        return copy;
      }
      case 1: {
        // Another boundary for the conclusion's rule, or a weakening to a boundary that may not refine it.
        const other = bounds.find((b) => b !== res.boundary) ?? res.boundary;
        if ("boundary" in copy) {
          (copy as { boundary: string }).boundary = other;
          return copy;
        }
        return { kind: "weaken-boundary", proof: copy, toBoundary: other };
      }
      case 2: {
        // An assumption identifier reused under an outer →I that already binds it.
        const intro = nodes.find(
          (n): n is Extract<ProofNode, { kind: "implies-intro" | "or-elim" | "exists-elim" }> =>
            n.kind === "implies-intro" || n.kind === "or-elim" || n.kind === "exists-elim",
        );
        if (intro === undefined) break;
        const id = intro.kind === "or-elim" ? intro.leftAssumpId : intro.assumptionId;
        return { kind: "implies-intro", boundary: res.boundary, assumptionId: id, antecedent: atom("P"), body: copy };
      }
      case 3: {
        // A dropped constraint proof.
        const n = nodes.find((x) => (x.kind === "forall-elim" || x.kind === "exists-intro") && x.constraintProof !== undefined);
        if (n === undefined) break;
        delete (n as { constraintProof?: ProofNode }).constraintProof;
        return copy;
      }
      case 4: {
        // A cell replaced by a boundary outside the cover.
        const n = nodes.find((x) => x.kind === "or-cover-intro" || x.kind === "cover-glue");
        if (n === undefined || n.kind !== "or-cover-intro" && n.kind !== "cover-glue") break;
        const cell = bounds.find((b) => !n.cellProofs.some((cp) => cp.cell === b));
        if (cell === undefined) break;
        (n.cellProofs[0] as { cell: string }).cell = cell;
        return copy;
      }
      case 5:
        // Ex falso on it.
        return { kind: "ex-falso-bottom", bottomProof: copy, target: atom("Z") };
      case 6: {
        // A reflection on a stage not yet reached.
        const n = nodes.find((x): x is Extract<ProofNode, { kind: "refl-intro" }> => x.kind === "refl-intro");
        if (n === undefined || n.reflItem.kind !== "refl") break;
        (n.reflItem as { targetStage?: number }).targetStage = stage;
        return copy;
      }
      default: {
        // An eigenvariable or a witness variable that is a handle of Σ.
        const n = nodes.find((x) => x.kind === "forall-intro" || x.kind === "exists-elim");
        if (n === undefined) break;
        if (n.kind === "forall-intro") (n as { eigenvar: string }).eigenvar = handle;
        else (n as { witnessVar: string }).witnessVar = handle;
        return copy;
      }
    }
  }
  return undefined;
}

/** The variables of the quantifiers of `item`, at any depth. */
function boundNames(item: Item, out: Set<string>): void {
  switch (item.kind) {
    case "forall":
    case "exists":
      out.add(item.variable);
      boundNames(item.body, out);
      if (item.domainConstraint !== undefined) boundNames(item.domainConstraint, out);
      break;
    case "flip":
      boundNames(item.inner, out);
      break;
    case "and":
    case "or":
      boundNames(item.left, out);
      boundNames(item.right, out);
      break;
    case "implies":
      boundNames(item.antecedent, out);
      boundNames(item.consequent, out);
      break;
    case "refl":
      boundNames(item.targetItem, out);
      break;
    default:
      break;
  }
}

/**
 * Whether a disagreement is the known one on freshness: the kernel's test of ∀I and ∃E counts the
 * names a quantified item binds (`collectAllIdentifiers`), the model's only its free handles.
 */
function boundNameFreshness(c: DerivationCase): boolean {
  const vars = nodesOf(c.proof).flatMap((n) => (n.kind === "forall-intro" ? [n.eigenvar] : n.kind === "exists-elim" ? [n.witnessVar] : []));
  const bound = new Set<string>();
  nodesOf(c.proof).flatMap(nodeItems).forEach((item) => boundNames(item, bound));
  return vars.some((v) => bound.has(v));
}

/** Runs `pieval` on the cases and compares each verdict and admission with the kernel's. */
function compareDerivations(exe: string, cases: readonly DerivationCase[], tally: DerivationTally): void {
  if (cases.length === 0) return;
  const input = JSON.stringify({ derivations: cases.map((c) => ({ env: c.env, proof: c.proof, modes: MODES })) });
  const run = spawnPieval(exe, input);
  if (run.error !== undefined) throw run.error;
  assert.equal(run.status, 0, `${cases[0]?.ctx} pieval exits with 0 on the derivations (stderr: ${run.stderr.trim()})`);
  const out = (JSON.parse(run.stdout) as { derivations: LeanModes[] }).derivations;
  assert.equal(out.length, cases.length, "pieval gives one result per derivation");
  cases.forEach((c, i) => {
    const lean = out[i] as LeanModes;
    const countsOf = (kind: string): { accepted: number; refused: number } => {
      const counts = tally.byKind.get(kind) ?? { accepted: 0, refused: 0 };
      tally.byKind.set(kind, counts);
      return counts;
    };
    MODES.forEach((mode, m) => {
      const kernel = c.verify[m] as { throws?: string; error?: string; ok?: unknown };
      if (kernel.throws !== undefined) {
        skipDerivation(tally, "kernel exception");
        return;
      }
      const leanV = leanView((lean[m] as { verify: LeanVerdict }).verify);
      if (JSON.stringify(leanV) !== JSON.stringify(kernel) && (kernel.error === "eigenvariable-not-fresh" || (leanV as { error?: string }).error === "eigenvariable-not-fresh") && boundNameFreshness(c)) {
        skipDerivation(tally, "bound-name freshness");
        return;
      }
      assert.deepEqual(leanV, kernel, `${c.ctx} [${mode}] the checker model gives the kernel's verdict on ${JSON.stringify(c.proof)}`);
      tally.verdicts += 1;
      if (kernel.ok !== undefined) {
        // An assumption concludes no closed derivation; it is accepted inside one.
        for (const kind of proofKinds(c.proof)) countsOf(kind).accepted += 1;
      } else {
        countsOf(c.proof.kind).refused += 1;
        tally.violations.set(kernel.error as string, (tally.violations.get(kernel.error as string) ?? 0) + 1);
      }
    });
    if (c.admit !== undefined) {
      const kernel = c.admit.verdict as { throws?: string };
      assert.equal(kernel.throws, undefined, `${c.ctx} [${MODES[c.admit.mode]}] admission refuses rather than throws`);
      const leanA = leanView((lean[c.admit.mode] as { admit: LeanVerdict }).admit);
      assert.deepEqual(leanA, kernel, `${c.ctx} [${MODES[c.admit.mode]}] the checker model admits as the kernel does ${JSON.stringify(c.proof)}`);
      tally.admissions += 1;
    }
  });
}

/**
 * The reproductions repro-retract-state-all-live, repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-strong-negation-is-flip, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal of the review of MT-8a: each derivation on a state of its own, and the admissions it reports.
 * Then an open assumption, the one way an assumption concludes a derivation.
 */
function mt8aCases(): { readonly label: string; readonly build: () => InquiryEngine; readonly proof: ProofNode; readonly admit?: DeductionMode }[] {
  const s = atom("S");
  const p = atom("P");
  const q = atom("Q");
  const z = atom("MoonIsCheese");
  const bot = bottom();
  const world = (...names: string[]): BoundarySystem => {
    const bs = new BoundarySystem();
    names.forEach((n) => bs.defineBoundary(n));
    return bs;
  };
  const r1 = (): InquiryEngine => {
    const e = new InquiryEngine(world("B"));
    e.observePositive("B", p, "w_p");
    e.observePositive("B", implies(p, q), "w_pq");
    e.observeNegative("B", s, "w_s");
    e.retract("w_p");
    e.observePositive("B", p, "w_p2");
    return e;
  };
  const r2 = (): InquiryEngine => {
    const bs = world("L", "M", "N");
    bs.declareDisjoint("L", "M");
    const e = new InquiryEngine(bs, { monotoneOnly: true });
    e.observePositive("L", p, "w_p");
    e.observePositive("M", implies(p, q), "w_pq");
    e.observePositive("N", implies(p, q), "w_pq_n");
    return e;
  };
  const cut = (b2: string): ProofNode => ({
    kind: "implies-elim",
    premise: { kind: "live-ground", boundary: "L", polarity: "+", item: p },
    conditional: { kind: "live-ground", boundary: b2, polarity: "+", item: implies(p, q) },
  });
  const r3 = (withP: boolean) => (): InquiryEngine => {
    const e = new InquiryEngine(world("B"), { monotoneOnly: true });
    e.observePositive("B", s, "w_s");
    e.observePositive("B", atom("Tick"), "w_t");
    if (withP) e.observePositive("B", p, "w_p");
    return e;
  };
  const rNo = refl(0, "B", "+", s, 0);
  const rYes = refl(0, "B", "+", s, 1);
  const r4 = (withNeg: boolean) => (): InquiryEngine => {
    const e = new InquiryEngine(world("B"), { monotoneOnly: true });
    e.observePositive("B", s, "w_s");
    if (withNeg) e.observeNegative("B", p, "w_np");
    return e;
  };
  const assumeH: ProofNode = { kind: "assume", assumptionId: "h", boundary: "B" };
  const r5 = (): InquiryEngine => {
    const e = new InquiryEngine(world("B"), { monotoneOnly: true });
    e.observePositive("B", implies(implies(s, s), bot), "w_k");
    return e;
  };
  const taut: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: s, body: { kind: "assume", assumptionId: "a", boundary: "B" } };
  const closedBot: ProofNode = { kind: "implies-elim", premise: taut, conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(implies(s, s), bot) } };
  const boom: ProofNode = { kind: "ex-falso-bottom", bottomProof: closedBot, target: z };
  const r5b = (admitted: boolean) => (): InquiryEngine => {
    const e = new InquiryEngine(world("B"), { monotoneOnly: true });
    e.observeNegative("B", implies(s, s), "w_n");
    if (admitted) admitVerifiedDerivation(e, taut, "t_taut", "UL-Minimal");
    return e;
  };
  const r6 = (): InquiryEngine => new InquiryEngine(world("B"), { monotoneOnly: true });
  const efq: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: bot, body: { kind: "ex-falso-bottom", bottomProof: { kind: "assume", assumptionId: "a", boundary: "B" }, target: z } };
  return [
    { label: "repro-retract-state-all-live a Live ground of a state that is not monotone", build: r1, proof: { kind: "live-ground", boundary: "B", polarity: "+", item: q } },
    { label: "repro-cut-needs-known-overlap Cut across disjoint L, M", build: r2, proof: cut("M") },
    { label: "repro-cut-needs-known-overlap Cut across L, N of unknown overlap", build: r2, proof: cut("N") },
    { label: "repro-refl-intro-excluded-middle R ∨ ~R, R decided -", build: r3(false), proof: { kind: "or-intro", side: "right", other: rNo, witness: { kind: "flip-intro", inner: { kind: "refl-intro", boundary: "B", reflItem: rNo } } } },
    { label: "repro-refl-intro-excluded-middle R ∨ ~R, R decided +", build: r3(false), proof: { kind: "or-intro", side: "left", other: flip(rYes), witness: { kind: "refl-intro", boundary: "B", reflItem: rYes } } },
    { label: "repro-refl-intro-excluded-middle ((R → ⊥) → ⊥) → R", build: r3(false), proof: { kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: implies(implies(rYes, bot), bot), body: { kind: "refl-intro", boundary: "B", reflItem: rYes } } },
    { label: "repro-refl-intro-excluded-middle P ∨ ~P from a Live +P", build: r3(true), proof: { kind: "or-intro", side: "left", other: flip(p), witness: { kind: "live-ground", boundary: "B", polarity: "+", item: p } } },
    { label: "repro-strong-negation-is-flip ~P → ~P", build: r4(false), proof: { kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: flip(p), body: { kind: "flip-intro", inner: { kind: "flip-elim", inner: assumeH } } } },
    { label: "repro-strong-negation-is-flip ~P → ~(P ∧ Q) attempt", build: r4(false), proof: { kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: flip(p), body: { kind: "flip-intro", inner: { kind: "and-elim", side: "left", pair: { kind: "flip-elim", inner: assumeH } } } } },
    { label: "repro-strong-negation-is-flip ~(P ∧ Q) from -(P ∧ Q)", build: r4(true), proof: { kind: "flip-intro", inner: { kind: "live-ground", boundary: "B", polarity: "-", item: and(p, q) } } },
    { label: "repro-closed-bottom-under-no-gluts closed +⊥", build: r5, proof: closedBot, admit: "UL-Minimal" },
    { label: "repro-closed-bottom-under-no-gluts ⊥E on the closed +⊥", build: r5, proof: boom, admit: "UL-Intuitionistic" },
    { label: "repro-closed-bottom-under-no-gluts +(S → S) beside -(S → S)", build: r5b(false), proof: taut, admit: "UL-Minimal" },
    { label: "repro-closed-bottom-under-no-gluts after admitting +(S → S)", build: r5b(true), proof: taut },
    { label: "repro-ex-falso-separates-minimal ⊥ → Z by ⊥E", build: r6, proof: efq, admit: "UL-Intuitionistic" },
    { label: "repro-ex-falso-separates-minimal ⊥ → Z in UL-Minimal", build: r6, proof: efq, admit: "UL-Minimal" },
    { label: "an open assumption", build: r6, proof: assumeH },
  ];
}

function derivationSuite(exe: string): { readonly tally: DerivationTally; readonly replay: boolean } {
  const tally: DerivationTally = {
    states: 0,
    candidates: 0,
    mutations: 0,
    fixed: 0,
    verdicts: 0,
    admissions: 0,
    byKind: new Map(),
    violations: new Map(),
    skipped: new Map(),
  };
  const fixed: DerivationCase[] = [];
  for (const { label, build, proof, admit } of mt8aCases()) {
    const c = derivationCase(build(), proof, `[${label}]`);
    assert.ok(typeof c !== "string", `[${label}] the kernel answers every question of the Env (${c as string})`);
    if (admit !== undefined) {
      const engine = build();
      c.admit = { mode: MODES.indexOf(admit), verdict: kernelRun(() => admitVerifiedDerivation(engine, proof, "t_case", admit)) };
    }
    fixed.push(c);
  }
  tally.fixed = fixed.length;
  compareDerivations(exe, fixed, tally);
  const { seeds, replay } = suiteSeeds(48, DERIVATION_STATES);
  for (const seed of seeds) {
    const ctx = `[derivations seed=${seed}; replay with UL_FUZZ_SEED=${seed}]`;
    const cases: DerivationCase[] = [];
    let serial = 0;
    const onAttempt: OnAttempt = (engine, proof) => {
      const c = derivationCase(engine, proof, `${ctx} candidate ${serial++}`);
      if (typeof c === "string") {
        skipDerivation(tally, "kernel exception");
        return undefined;
      }
      cases.push(c);
      tally.candidates += 1;
      // A bare live-ground has one mutation, its polarity, which the candidates of liveGrounds already try.
      const core = c.verify[0] as { ok?: unknown };
      if (core.ok !== undefined && proof.kind !== "live-ground") {
        const res = verifyDerivation(engine, proof);
        const bounds = engine.boundaries.nonEmptyBoundaries().filter((b) => b !== TOP_BOUNDARY);
        const handle = [...engine.mentionedHandles()].sort()[0] ?? "h1";
        const mutant = res.ok ? mutate(proof, res, serial, bounds, handle, engine.stage) : undefined;
        if (mutant !== undefined) {
          const m = derivationCase(engine, mutant, `${ctx} mutation of candidate ${serial - 1}`);
          if (typeof m !== "string") {
            cases.push(m);
            tally.mutations += 1;
          }
        }
      }
      return (admitted) => {
        c.admit = { mode: 0, verdict: kernelView(admitted) };
      };
    };
    randomTheoremState(new Rng(seed), { reflections: true, monotone: true, onAttempt });
    tally.states += 1;
    compareDerivations(exe, cases, tally);
  }
  return { tally, replay };
}

/**
 * The fixed slot-closure state (spec/core.md §2 item 7; reading-bottom-closure-ignored): the kernel
 * closes the slot of ∀(x:E0).P(x) over the empty, non-bottom domain `E0` by CloseSlot, and refuses
 * one for ⊥_B (G67); the oracle and `pieval` are handed both. The kernel, the oracle and Lean must
 * agree on every row, and the oracle's rows must show the slot grounding its universal vacuously,
 * up to the names of bound variables, and nothing else, and the slot listed for ⊥_B grounding
 * nothing.
 */
function checkSlotClosures(exe: string, tally: Tally): void {
  const bs = new BoundarySystem();
  bs.defineBoundary("E0", { handles: [] });
  const engine = new InquiryEngine(bs);
  const emptyUniversal = forall("x", "E0", unary("P", "x"));
  const emptyVariant = forall("y", "E0", unary("P", "y"));
  const otherUniversal = forall("x", "E0", unary("Q", "x"));
  const emptyExistential = exists("x", "E0", unary("P", "x"));
  const bottomUniversal = forall("x", BOT_BOUNDARY, unary("P", "x"));
  engine.closeSlot("E0", emptyUniversal);
  assert.throws(() => engine.closeSlot(BOT_BOUNDARY, bottomUniversal), /CloseSlot requires a declared boundary/, "the kernel refuses a slot closure over ⊥_B");
  const state: RandomState = {
    boundaries: bs,
    engine,
    observations: [],
    incompatibilities: [],
    collapses: [],
    closedDomains: [],
    closedSlots: [emptyUniversal, bottomUniversal],
    queries: [emptyUniversal, emptyVariant, otherUniversal, emptyExistential, bottomUniversal],
    historyItems: [],
    withdrawn: undefined,
    ambiguous: false,
    queryCycle: false,
  };
  checkState(exe, state, "[fixed slot closures]", tally);
  const model = evaluatePi({ boundaries: bs, observations: [], closedSlots: state.closedSlots, queries: state.queries });
  for (const b of [TOP_BOUNDARY, "E0"]) {
    for (const [item, grounded] of [
      [emptyUniversal, "true"],
      [emptyVariant, "true"],
      [otherUniversal, "false"],
      [emptyExistential, "false"],
      [bottomUniversal, "false"],
    ] as const) {
      assert.equal(model.at(b, item).rec["+"], grounded, `[fixed slot closures] rec(${b}, +, ${itemKey(item)})`);
    }
  }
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
    conflicts: { settled: 0, possible: 0 },
    ambiguousCut: 0,
    overlapUnknown: 0,
    skipped: new Map(),
    threeValued: 0,
    alphaVariants: 0,
    queryCycles: 0,
    slotClosures: 0,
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
  const started = mark();
  let since = mark();
  for (const suite of [...Object.values(SUITES), UNDETERMINED_SUITE, ALPHA_SUITE]) {
    const part = suite === UNDETERMINED_SUITE ? cycles : suite === ALPHA_SUITE ? alpha : tally;
    const seeds = suiteSeeds(suite.id, suite.count);
    replay ||= seeds.replay;
    for (const seed of seeds.seeds) {
      counts.set(part, (counts.get(part) ?? 0) + 1);
      checkState(exe, randomState(new Rng(seed), suite.profile), `[suite=${suite.name} seed=${seed}]`, part);
    }
    progress(`states of ${suite.name}`, since);
    since = mark();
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
  progress("query-conservativity seeds", since);
  since = mark();
  // The fixed slot-closure state: an empty domain's slot, and a slot listed for ⊥_B.
  const slotted = fresh();
  checkSlotClosures(exe, slotted);
  assert.equal(slotted.compared, 1, "the fixed slot-closure state is compared");
  // Queries that name an undeclared boundary, planted on the first ten states of each suite.
  let undeclared = 0;
  for (const suite of [...Object.values(SUITES), UNDETERMINED_SUITE, ALPHA_SUITE]) {
    for (const seed of suiteSeeds(suite.id, 10).seeds) {
      const state = randomState(new Rng(seed), suite.profile);
      undeclared += checkUndeclared(exe, state, new Rng(seed ^ 0x5bd1e995), `[undeclared suite=${suite.name} seed=${seed}]`);
    }
  }
  assert.ok(undeclared > 0, "some query that names an undeclared boundary is checked");
  progress("queries that name an undeclared boundary", since);
  since = mark();
  // Recorded theorems, against the kernel alone.
  const theorems = theoremSuite(exe);
  progress("recorded theorems", since);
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
  assert.deepEqual(LINK_KINDS.filter((kind) => !rf.linkAlone.has(kind)), [], "some request is refused by a path of M1(i) through each link kind alone");
  assert.ok(rf.linkOnTarget > 0, "some request is refused only through a link on the target");
  assert.ok(rf.linkOnCell > 0, "some request is refused by a path of M1(i) from a cell to the boundary it covers");
  assert.ok(rf.closedReflections.linked > 0 && rf.closedReflections.unlinked > 0, `some reflection of a closed stage is linked to the criterion and some is not (${rf.closedReflections.linked} and ${rf.closedReflections.unlinked})`);
  assert.ok(rf.standingStates > 0 && rf.standing.size > 0, `some standing obligation is compared (${rf.standingStates} states)`);
  assert.ok(rf.slots > 0 && rf.alphaQueries > 0 && rf.sharedSlots > 0, `some provenance slot is compared, through an α-variant too, and some two records share (${rf.slots}, ${rf.alphaQueries}, ${rf.sharedSlots})`);
  assert.ok(rf.grownStates > 0 && rf.grownAdmissions > 0, `some state and some admission are compared after a Declare grew a record's refined boundary (${rf.grownStates}, ${rf.grownAdmissions})`);
  const ungated = (Object.keys(rf.gate) as (keyof GateTally)[]).filter((k) => rf.gate[k] === 0);
  assert.deepEqual(ungated, [], "some gate of CORE-23 holds each kind of value, target, cover and introduced ground");
  assert.deepEqual(UNREAD_REASONS.filter((reason) => !rf.unread.has(reason)), [], "some record's obligations cannot be read, for each reason");
  const reached = evidenceFigures(refinements.evidence);
  // Definition systems, against the kernel alone.
  since = mark();
  const definitions = definitionSuite(exe);
  progress("definition systems", since);
  replay ||= definitions.replay;
  const df = definitions.tally;
  // Derivations of the proof checker, against the kernel alone (MT-8a).
  since = mark();
  const derivations = derivationSuite(exe);
  progress("derivations", since);
  progress("all suites", started);
  replay ||= derivations.replay;
  const dv = derivations.tally;
  // The comparison is not vacuous: states are compared, their models are three-valued, most of
  // the undetermined suite's are, an ambiguous Scoped Cut is matched, a planted query cycle is
  // compared, and so is a conflict of each kind.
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
    assert.ok(tally.slotClosures > 0, "some compared state of SUITES closes a slot");
    for (const kind of ["settled", "possible"] as const) {
      assert.ok(tally.conflicts[kind] + cycles.conflicts[kind] > 0, `some slot of SUITES or the undetermined suite holds a ${kind} conflict that Lean and the kernel agree on`);
    }
    const missing = REASONS.filter((reason) => !rf.reasons.has(reason));
    assert.deepEqual(missing, [], "some request gives each reason of the M1 + M2 check");
    const few = Object.entries(EVIDENCE_FLOORS).filter(([part, least]) => (reached[part] ?? 0) < least);
    assert.deepEqual(few.map(([part, least]) => `${part}: ${reached[part] ?? 0} of ${least}`), [], "the random states of CORE-23 reach each part of the rule often enough");
    assert.ok(rf.admittedContingent > 0, "some admitted request excises a contingent handle");
    assert.ok(rf.bothKinds > 0, "some criterion names a handle outside Dom(B) and a contingent one");
    assert.ok(rf.obligations > 0, `some revision obligation against a refinement is compared (${rf.obligations} in ${rf.obligationStates} states)`);
    const unfollowed = LATER_KINDS.filter((kind) => (rf.later.get(kind)?.followed ?? 0) === 0);
    assert.deepEqual(unfollowed, [], "some run of pieval follows each kind of later transition admitted in its case");
    const least = Math.min(50, Math.floor(df.random / 30));
    for (const key of ["accepted", "left-of-implies", "polarity-flip", "boundary-promotion", "stratification-violation"]) {
      assert.ok((df.results.get(key) ?? 0) >= least, `at least ${least} random definition systems give ${key} (${df.results.get(key) ?? 0})`);
    }
    assert.ok(5 * (df.results.get("accepted") ?? 0) >= df.systems, `at least a fifth of the random definition systems are accepted`);
    const unreached = RULE_KINDS.filter((k) => (dv.byKind.get(k)?.accepted ?? 0) === 0 || (dv.byKind.get(k)?.refused ?? 0) === 0);
    assert.deepEqual(unreached, [], "every rule kind of the proof checker occurs in some derivation the kernel accepts and concludes some it refuses");
    assert.ok(th.reobserved > 1 && th.withdrawn > 1, `some random state retracts a named base and observes its fact again (${th.reobserved - 1}), and some withdraws a named cover (${th.withdrawn - 1})`);
    assert.ok(th.conflicts.settled > 0 && th.conflicts.possible > 0, `some slot of the theorem suite holds a settled conflict (${th.conflicts.settled}) and some a possible one (${th.conflicts.possible}) that Lean and the kernel agree on`);
  }
  const line = (t: Tally, n: number): string => {
    const skipped = [...t.skipped].map(([reason, k]) => `${k} ${reason}`);
    return (
      `${t.compared} of ${n} states agree and meet the ${LAW_NAMES.length} laws (${t.rules} rules, ${t.slots} slots; atom values ` +
      `${t.values.t} true, ${t.values.f} false, ${t.values.u} undefined; ${t.threeValued} states with an undefined atom); ` +
      `${t.conflicts.settled} slots hold a settled conflict and ${t.conflicts.possible} a possible one; ` +
      `${t.ambiguousCut} report the same ambiguous Scoped Cut; ` +
      `${t.overlapUnknown} need an ambiguous meet only to report OverlapUnknown, with no Scoped Cut needing one in Lean; ` +
      `${t.alphaVariants} compared states spell one item two ways; ` +
      `${t.queryCycles} plant a query cycle through Σ; ${t.slotClosures} close a slot; ` +
      `skipped: ${skipped.length === 0 ? "none" : skipped.join(", ")}`
    );
  };
  console.log(`lean-pi: SUITES: ${line(tally, counts.get(tally) ?? 0)}`);
  console.log(`lean-pi: ${UNDETERMINED_SUITE.name}: ${line(cycles, counts.get(cycles) ?? 0)}`);
  console.log(`lean-pi: ${ALPHA_SUITE.name}: ${line(alpha, counts.get(alpha) ?? 0)}`);
  console.log(`lean-pi: query-conservativity seeds: ${line(conservativity, replayed)}`);
  console.log(`lean-pi: the fixed slot-closure state: ${line(slotted, 1)}`);
  console.log(`lean-pi: ${undeclared} queries that name an undeclared boundary are refused by all three`);
  const thSkipped = [...th.skipped].map(([reason, k]) => `${k} ${reason}`);
  console.log(
    `lean-pi: recorded theorems: ${th.compared} of ${th.states} states agree with the kernel on ${th.slots} slots, in the reverse order too; ` +
      `${th.theorems} theorems chained, ${th.live} Live, ${th.notLive} not (${th.outOfForce} out of force, ${th.inForceNotLive} in force), ${th.crossing} with a premise on a disjoint boundary; ${th.reflections} reflection values; ` +
      `${th.conflicts.settled} slots hold a settled conflict and ${th.conflicts.possible} a possible one; ` +
      `${th.reobserved} states retract a named base and observe its fact again, ${th.withdrawn} withdraw a named cover; ` +
      `skipped: ${thSkipped.length === 0 ? "none" : thSkipped.join(", ")}`,
  );
  const reasons = [...rf.reasons].sort(([a], [b]) => (a < b ? -1 : 1)).map(([reason, k]) => `${k} ${reason}`);
  const alone = LINK_KINDS.map((kind) => `${rf.linkAlone.get(kind) ?? 0} ${kind}`);
  console.log(
    `lean-pi: refinements: ${rf.requests} requests of ${rf.cases} cases get the kernel's verdict from the M1 + M2 check (${reasons.join(", ")}), ` +
      `${rf.bothKinds} naming both kinds of handle; ${rf.admittedContingent} admitted past M1(iii), ${rf.admittedCollision} in Collision; ` +
      `M1(i) paths through links of one kind alone: ${alone.join(", ")}; ${rf.linkOnTarget} through links on the target alone, ${rf.linkOnCell} from cells of a cover; ` +
      `${rf.closedReflections.linked} reflections of a closed stage linked to the criterion, ${rf.closedReflections.unlinked} not; ` +
      `${rf.linkCases} random cases with links and ${rf.linkSkipped} skipped past ${LINK_MAX_SLOTS} slots; ` +
      `after each of ${rf.admitted} admissions the universal has the status it had before; ` +
      `${rf.obligations} revision obligations in ${rf.obligationStates} states agree`,
  );
  const standing = [...rf.standing].sort(([a], [b]) => (a < b ? -1 : 1)).map(([reason, k]) => `${k} ${reason}`);
  const later = [...rf.later].sort(([a], [b]) => (a < b ? -1 : 1)).map(([kind, t]) => `${kind} ${t.admitted}/${t.refused}/${t.noop}/${t.compared}/${t.followed}`);
  const gaps = IDENTITY_GAPS.map((gap) => `${rf.identityStates.get(gap) ?? 0} states of ${rf.identityCases.get(gap) ?? 0} cases by ${gap}`);
  const unread = [...rf.unread].map(([reason, n]) => `${n} ${reason}`);
  console.log(
    `lean-pi: gates of CORE-23: ${rf.gate.gates} given (${rf.gate.leavingOut} leave out a target beside their own, ${rf.gate.unclosed} with a reflection that no evidence closed, ` +
      `${rf.gate.withStatus} with a reflection on a status, ${rf.gate.failed} with one whose stage has no evaluation, ${rf.gate.looseCovers} with a cover that stands unwitnessed), ` +
      `values: ${rf.gate.settling} may settle, ${rf.gate.speakingOnly} only speak and contest, ${rf.gate.contestingOnly} only contest; ` +
      `${rf.gate.introducedReflections} reflections and ${rf.gate.introducedIdentities} identities introduced by proofs; ` +
      `records whose obligations cannot be read: ${unread.length === 0 ? "none" : unread.join(", ")}`,
  );
  const turns = [...refinements.evidence.turned].map(([turn, n]) => `${n} from ${turn}`);
  console.log(
    `lean-pi: random states of CORE-23: ${refinements.evidence.requests} requests of ${refinements.evidence.cases} states get the kernel's verdict; ` +
      `parts of the rule reached: ${Object.entries(reached).map(([part, n]) => `${n} ${part}`).join(", ")}; ` +
      `answers that the well-founded model alone would change: ${turns.length === 0 ? "none" : turns.join(", ")}`,
  );
  console.log(
    `lean-pi: standing refinements: ${rf.standingStates} states agree on the standing obligations (${standing.length === 0 ? "none" : standing.join(", ")}) ` +
      `and on ${rf.slots} provenance slots, ${rf.sharedSlots} that two records or more share, ${rf.owing} entries owing a revision, ${rf.alphaQueries} asked again through an α-variant; ` +
      `${rf.grownStates} states and ${rf.grownAdmissions} admissions after a Declare grew a record's refined boundary; ` +
      `${rf.laterCases} random cases with later transitions (admitted/refused/no-op/compared after/runs following: ${later.join(", ")}) and ${rf.laterSkipped} skipped past ${REFINE_LATER_MAX_RULES} rules, ` +
      `kept out where the kernel and Lean find the same request differently: ${gaps.join(", ")}`,
  );
  const results = [...df.results].sort(([a], [b]) => (a < b ? -1 : 1)).map(([key, k]) => `${k} ${key}`);
  const perCount = [...df.byCount].sort(([a], [b]) => a - b).map(([n, k]) => `${k} with ${n}`);
  console.log(
    `lean-pi: definitions: the named systems and ${df.systems} random ones get the kernel's result from the formation check (${results.join(", ")}); ` +
      `definitions per system: ${perCount.join(", ")}; ${df.withReflection} hold a reflection, ${df.withConstraint} a domain constraint, ${df.withCycle} a cycle`,
  );
  const refusals = [...dv.violations].sort(([a], [b]) => (a < b ? -1 : 1)).map(([v, k]) => `${k} ${v}`);
  const dvSkipped = [...dv.skipped].map(([reason, k]) => `${k} ${reason}`);
  console.log(
    `lean-pi: derivations: the checker model gives the kernel's verdict in the three modes on ${dv.candidates} candidates of ${dv.states} states, ` +
      `${dv.mutations} mutations and ${dv.fixed} fixed cases (repro-retract-state-all-live, repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-strong-negation-is-flip, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal, an open assumption): ${dv.verdicts} verdicts (refusals: ${refusals.join(", ")}), and admits as it does ${dv.admissions} times; ` +
      `skipped: ${dvSkipped.length === 0 ? "none" : dvSkipped.join(", ")}`,
  );
}

main();
