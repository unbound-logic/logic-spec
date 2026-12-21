/**
 * The harness of the order-agreement property tests: it plays a refinement case's steps on a fresh
 * kernel inquiry, swaps two steps on top of a prefix, and classifies the pair by its four admission
 * verdicts against the outcome record of the guard inventory (`test/guards/outcomes.ts`). It also
 * checks the replay invariant, by rebuilding a state without a refinement's request and asking for
 * it last, and the closure of the slot report: the narrowing provenance of every slot a recorded
 * refinement answers, taken together, holds exactly the snapshot's refinement and standing
 * obligations.
 *
 * What a pair's two orders must agree on (core.md §2 item 7, the time-of-check reading):
 * - no verdict differs: the two snapshots are equal;
 * - a step admitted when it comes first and refused when it comes second: the refusing guard's
 *   outcome decides. A replayed guard needs the admitting order's standing obligation to carry the
 *   refusing order's code, and the two orders to hold the same records once the refinement is
 *   erased; a credited guard needs its mark in the admitting order; a by-intent guard is allowed and
 *   counted; an unaffected guard is a violation unless the open ledger row on meet replacement lists
 *   it and the pair holds a meet replacement;
 * - a step refused first and admitted second: a refused request is a verdict on that request, kept
 *   nowhere in Σ, so this is allowed and counted; for a refinement, the records agree once it is
 *   erased;
 * - both steps admitted first and refused second (mutual exclusion): allowed only if neither guard
 *   is unaffected, with the records agreeing once each order's refinement is erased;
 * - any other combination is a violation.
 *
 * The snapshot holds Σ's records (the registry, the constraints in force, the observations in
 * force, the theorems and the refinement record as a multiset) and what evaluation reads off them
 * (every obligation, keyed by request where it names one, the tracked items and their statuses).
 * It leaves out stage numbers, the transition log and the stage archive, and no step here
 * introduces a reflection or a stage-indexed item, so no snapshot reads a stage.
 */
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import type { BoundarySystem } from "../src/boundary.ts";
import type { EvaluationSnapshot, M1RefinementRequest, RefinementObligation, StandingRefinementObligation } from "../src/engine.ts";
import { guardOf, type GuardId } from "../src/guards.ts";
import { alphaKey, itemKey, type Item } from "../src/syntax.ts";
import type { TransitionKind } from "../src/transitions.ts";
import { GUARD_OUTCOMES, OPEN_ROWS, type Outcome } from "./guards/outcomes.ts";
import { bindVariable, RefineWorld, type RefineCase, type RefineStep, type StepVerdict } from "./random-refinements.ts";

// ---------------------------------------------------------------- playing steps

/** A step's admission verdict in one order, with the guard and code of a refusal and the kinds the kernel logged for it. */
export type Played = {
  readonly verdict: "admitted" | "refused" | "noop";
  readonly guard: GuardId | undefined;
  readonly code: string | undefined;
  readonly message: string;
  readonly kinds: readonly TransitionKind[];
  /** The step threw something other than a guard error: a kernel fault, never a refusal. */
  readonly fault: boolean;
};

/** The request key of the kernel's `recordedRequestKey`: two records are of the same request exactly when their keys are equal. */
export function requestKey(req: M1RefinementRequest): string {
  return JSON.stringify([req.fromBoundary, req.toBoundary, itemKey(req.originalUniversal), req.targetRelation, itemKey(req.criterionItem), bindVariable(req)]);
}

function lastOf<T>(list: readonly T[], what: string): T {
  const found = list.at(-1);
  if (found === undefined) {
    throw new Error(`no ${what} after an admitted step that records one`);
  }
  return found;
}

/**
 * A kernel inquiry built step by step from a case's boundary system. A Declare is an edit of the
 * boundary system that the engine judges only when it next reads it, so a Declare it refuses (G30
 * under monotoneOnly, G03 for a reused cover identifier) leaves the edit in place and every later
 * call refuses again, until the caller restores it (`#syncBoundaries`). The run restores it by
 * rebuilding the inquiry from the steps admitted so far, so that a refused step changes nothing.
 */
export class Run {
  #world: RefineWorld;
  readonly #case: RefineCase;
  readonly #admitted: RefineStep[] = [];

  constructor(c: RefineCase) {
    this.#case = c;
    this.#world = new RefineWorld(c.boundaries(), c.options ?? {});
  }

  get world(): RefineWorld {
    return this.#world;
  }

  /** The steps admitted so far, in order. */
  get admitted(): readonly RefineStep[] {
    return this.#admitted;
  }

  step(s: RefineStep): Played {
    const before = this.#world.engine.transitionEntries.length;
    const version = this.#world.boundaries.version;
    let verdict: StepVerdict;
    try {
      verdict = this.#world.attempt(s).verdict;
    } catch (error) {
      return { verdict: "refused", guard: guardOf(error), code: undefined, message: String(error), kinds: [], fault: true };
    }
    if (verdict.kind === "refused") {
      if (this.#world.boundaries.version !== version) {
        this.#rebuild();
      }
      return { verdict: "refused", guard: verdict.guard, code: verdict.code, message: verdict.message, kinds: [], fault: false };
    }
    if (verdict.kind === "noop") {
      return { verdict: "noop", guard: undefined, code: undefined, message: "names nothing in force", kinds: [], fault: false };
    }
    this.#admitted.push(s);
    const kinds = this.#world.engine.transitionEntries.slice(before).flatMap((e) => e.kinds);
    return { verdict: "admitted", guard: undefined, code: undefined, message: "admitted", kinds, fault: false };
  }

  #rebuild(): void {
    this.#world = new RefineWorld(this.#case.boundaries(), this.#case.options ?? {});
    for (const s of this.#admitted) {
      const again = this.#world.attempt(s).verdict;
      if (again.kind !== "admitted") {
        throw new Error(`rebuilding after a refused Declare: a step admitted before is now ${again.kind}`);
      }
    }
  }
}

/** The step with the identifier the kernel gave it written out, so that it names the same thing wherever it moves. */
function explicit(s: RefineStep, world: RefineWorld): RefineStep {
  switch (s.kind) {
    case "observe":
      return s.id !== undefined ? s : { ...s, id: lastOf(world.observed, "observation").baseId };
    case "retract":
      return typeof s.observation === "number" ? { kind: "retract", observation: `o${s.observation}` } : s;
    case "incompatibility":
      return s.id !== undefined ? s : { ...s, id: lastOf(world.incompatibilities, "incompatibility").id };
    case "request":
    case "declare":
    case "witness":
    case "collapse":
    case "close":
    case "close-slot":
    case "withdraw":
    case "theorem":
    case "derive":
      return s;
    default: {
      // A step kind with no case above fails to compile here.
      const never: never = s;
      throw new Error(`explicit has no case for the step ${JSON.stringify(never)}`);
    }
  }
}

/** A request the case's own order refused, with the number of admitted steps before it. */
export type RefusedRequest = { readonly step: Extract<RefineStep, { kind: "request" }>; readonly after: number };

/**
 * The case with only its admitted steps, each naming its identifier: every step of the result is
 * admitted in order, so any two of them can be swapped on top of the steps before the first. A
 * refused or no-op step changes nothing, so leaving it out changes no later verdict; a second pass
 * confirms that. With it, the requests the case refused, which name nothing and so can be moved
 * anywhere. Undefined when the second pass refuses a step.
 */
export function normalize(c: RefineCase): { readonly normal: RefineCase; readonly refused: readonly RefusedRequest[] } | undefined {
  const run = new Run(c);
  const kept: RefineStep[] = [];
  const refused: RefusedRequest[] = [];
  for (const s of c.steps) {
    const played = run.step(s);
    if (played.fault) {
      throw new Error(`${c.label}: a step threw no guard error: ${played.message}`);
    }
    if (played.verdict === "admitted") {
      kept.push(explicit(s, run.world));
    } else if (s.kind === "request") {
      refused.push({ step: s, after: kept.length });
    }
  }
  const confirm = new Run(c);
  if (!kept.every((s) => confirm.step(s).verdict === "admitted")) {
    return undefined;
  }
  return { normal: { ...c, steps: kept }, refused };
}

// ---------------------------------------------------------------- the snapshot

export type Snapshot = {
  /** Σ's records, sorted. */
  readonly records: readonly string[];
  /** What evaluation reads off the records, sorted; one line naming the guard when evaluation throws. */
  readonly evaluated: readonly string[];
  /** The guard of an evaluation that threw, or "none" when it threw no guard error. */
  readonly evaluationError: string | undefined;
  /** The codes of the standing obligations of each request key. */
  readonly standing: ReadonlyMap<string, readonly string[]>;
  /** The recorded theorems not in force: no derived ground of the theorem's own record. */
  readonly theoremsOut: ReadonlySet<string>;
  /** The registered covers that are not valid, or not witnessed, and the cover identifiers no longer registered. */
  readonly coversLost: ReadonlySet<string>;
  /** Where the slot report and the obligations disagree. */
  readonly closureProblems: readonly string[];
  readonly closure: { readonly slots: number; readonly sharedSlots: number; readonly kept: number; readonly standing: number };
};

function meetText(bs: BoundarySystem, a: string, b: string): string {
  try {
    const m = bs.meetStatus(a, b);
    return m.kind === "overlap" ? `overlap ${m.meet}` : m.kind;
  } catch (error) {
    return `refused ${guardOf(error) ?? "none"}`;
  }
}

function coverText(bs: BoundarySystem, id: string): { readonly text: string; readonly lost: boolean } {
  try {
    const v = bs.coverValidity(id);
    return { text: v.kind === "valid" ? "valid" : `${v.kind} [${[...v.witnesses].sort().join(" ")}]`, lost: v.kind !== "valid" };
  } catch (error) {
    return { text: `refused ${guardOf(error) ?? "none"}`, lost: true };
  }
}

const keptText = (o: RefinementObligation): string => `kept ${o.fromBoundary} ${o.toBoundary} ${o.handle} ${o.criterionKey}`;
const standingText = (o: StandingRefinementObligation): string => `standing ${requestKey(o.request)} ${o.code}`;

/** `u[B']`: the universal with its domain replaced by the refined boundary, as the slot report reads it. */
function slotItem(req: M1RefinementRequest): Item {
  const u = req.originalUniversal;
  return u.kind === "forall" ? { ...u, domain: req.toBoundary } : u;
}

function sameMultiset(a: readonly string[], b: readonly string[]): boolean {
  if (a.length !== b.length) {
    return false;
  }
  const x = [...a].sort();
  const y = [...b].sort();
  return x.every((v, i) => v === y[i]);
}

/**
 * The closure of the slot report: over the slots `(B', u[B'])` of the recorded refinements, each
 * taken once up to the names of bound variables, the entries of `narrowingProvenanceOf` hold every
 * record once, their kept handles are the refinement obligations and their standing obligations
 * the standing obligations, as multisets.
 */
function closureOf(world: RefineWorld, snap: EvaluationSnapshot): { readonly problems: string[]; readonly slots: number; readonly sharedSlots: number } {
  const slots = new Map<string, { readonly boundary: string; readonly item: Item }>();
  for (const r of world.refinements) {
    const item = slotItem(r.request);
    slots.set(JSON.stringify([r.request.toBoundary, alphaKey(item)]), { boundary: r.request.toBoundary, item });
  }
  const problems: string[] = [];
  let shared = 0;
  const entries = [...slots.values()].flatMap((slot) => {
    const found = snap.narrowingProvenanceOf(slot.boundary, slot.item);
    if (found.length > 1) {
      shared += 1;
    }
    return found;
  });
  if (entries.length !== world.refinements.length) {
    problems.push(`the slots report ${entries.length} records of ${world.refinements.length}`);
  }
  if (!sameMultiset(entries.flatMap((e) => e.kept).map(keptText), snap.refinementObligations().map(keptText))) {
    problems.push("the kept handles of the slot report are not the refinement obligations");
  }
  if (!sameMultiset(entries.flatMap((e) => e.standing).map(standingText), snap.standingObligations().map(standingText))) {
    problems.push("the standing obligations of the slot report are not the snapshot's");
  }
  return { problems, slots: slots.size, sharedSlots: shared };
}

/** Whether the recorded theorem `id` fires: a derived ground of its record carries the theorem's own leaf. */
function theoremFires(snap: EvaluationSnapshot, t: RefineWorld["theorems"][number]): boolean {
  return snap.allGrounds(t.boundary, t.polarity, t.item).some((g) => g.provenance.kind === "derived" && g.provenance.rule === "theorem" && g.provenance.baseLeaves.includes(`@thm:${t.id}`));
}

export function snapshot(world: RefineWorld): Snapshot {
  const bs = world.boundaries;
  const engine = world.engine;
  const records: string[] = [];
  const bounds = [...bs.nonEmptyBoundaries()].sort();
  for (const b of bounds) {
    const handles = bs.handlesOf(b).map((h) => `${h.id}:${h.kind}:${h.criterion}`);
    records.push(`boundary ${b} [${handles.sort().join(" ")}]${engine.isDomainClosed(b) ? " closed" : ""}`);
  }
  for (const a of bounds) {
    for (const b of bounds) {
      if (a !== b && bs.refines(a, b)) {
        records.push(`refines ${a} ${b}`);
      }
      if (a < b) {
        records.push(`meet ${a} ${b} ${meetText(bs, a, b)}`);
      }
    }
  }
  const coversLost = new Set<string>();
  for (const c of bs.registeredCovers()) {
    const v = coverText(bs, c.id);
    let witnessed = false;
    try {
      witnessed = bs.isWitnessedCover(c.target, c.cells);
    } catch {
      witnessed = false;
    }
    if (v.lost || !witnessed) {
      coversLost.add(c.id);
    }
    records.push(`cover ${c.id} ${c.target} [${[...c.cells].sort().join(" ")}] ${v.text}${witnessed ? " witnessed" : ""}`);
  }
  for (const c of engine.incompatibilitiesInForce()) {
    records.push(`incompatibility ${c.id} ${c.boundary} ${itemKey(c.left)} ${itemKey(c.right)}`);
  }
  for (const c of engine.collapsesInForce()) {
    records.push(`collapse ${c.id} ${c.boundary} ${itemKey(c.item)}`);
  }
  for (const o of world.inForce()) {
    records.push(`observation ${o.baseId} ${o.boundary} ${o.polarity} ${itemKey(o.item)}`);
  }
  for (const t of world.theorems) {
    const grounds = t.grounds.map((g) => `${g.boundary}${g.polarity}${itemKey(g.item)}`);
    const covers = t.covers.map((c) => `${c.boundary}:${[...c.cells].sort().join(",")}`);
    records.push(`theorem ${t.id} ${t.boundary} ${t.polarity} ${itemKey(t.item)} bases [${[...t.bases].sort().join(" ")}] grounds [${grounds.sort().join(" ")}] covers [${covers.sort().join(" ")}]`);
  }
  for (const r of world.refinements) {
    records.push(`refinement ${requestKey(r.request)}`);
  }
  records.sort();

  let snap: EvaluationSnapshot;
  try {
    snap = engine.evaluate();
  } catch (error) {
    const guard = guardOf(error) ?? "none";
    const theoremsOut = new Set(world.theorems.filter((t) => !(t.bases.every((id) => world.current.has(id)) && t.covers.every((c) => bs.isWitnessedCover(c.boundary, c.cells)))).map((t) => t.id));
    return {
      records,
      evaluated: [`evaluation refused ${guard}`],
      evaluationError: guard,
      standing: new Map(),
      theoremsOut,
      coversLost,
      closureProblems: [],
      closure: { slots: 0, sharedSlots: 0, kept: 0, standing: 0 },
    };
  }
  const evaluated: string[] = [];
  for (const o of snap.revisionObligations()) {
    evaluated.push(`revision ${o.boundary} ${o.itemKey}`);
  }
  const kept = snap.refinementObligations();
  evaluated.push(...kept.map(keptText));
  const standingList = snap.standingObligations();
  const standing = new Map<string, string[]>();
  for (const o of standingList) {
    evaluated.push(standingText(o));
    const key = requestKey(o.request);
    standing.set(key, [...(standing.get(key) ?? []), o.code]);
  }
  for (const o of snap.overlapObligations()) {
    evaluated.push(`overlap ${[o.left, o.right].sort().join(" ")} ${o.itemKey}`);
  }
  for (const o of snap.coverObligations()) {
    evaluated.push(`cover-obligation ${o.coverId} ${o.target} [${[...o.cells].sort().join(" ")}] ${o.validity} [${[...o.witnesses].sort().join(" ")}]`);
  }
  for (const item of snap.universe()) {
    const key = itemKey(item);
    evaluated.push(`item ${key}`);
    for (const b of bounds) {
      const status = snap.localStatus(b, item);
      if (status !== "Open") {
        evaluated.push(`status ${b} ${key} ${status}`);
      }
    }
  }
  const theoremsOut = new Set<string>();
  for (const t of world.theorems) {
    if (theoremFires(snap, t)) {
      evaluated.push(`theorem in force ${t.id}`);
    } else {
      theoremsOut.add(t.id);
    }
  }
  evaluated.sort();
  const closure = closureOf(world, snap);
  return {
    records,
    evaluated,
    evaluationError: undefined,
    standing,
    theoremsOut,
    coversLost,
    closureProblems: closure.problems,
    closure: { slots: closure.slots, sharedSlots: closure.sharedSlots, kept: kept.length, standing: standingList.length },
  };
}

/** The lines of `a` not in `b` and of `b` not in `a`, as multisets, for a violation's message. */
function difference(a: readonly string[], b: readonly string[]): string {
  const count = new Map<string, number>();
  for (const v of a) count.set(v, (count.get(v) ?? 0) + 1);
  for (const v of b) count.set(v, (count.get(v) ?? 0) - 1);
  const only = (sign: number): string[] => [...count].filter(([, n]) => n * sign > 0).map(([v]) => v);
  return `first only: ${only(1).slice(0, 4).join(" | ") || "-"}; second only: ${only(-1).slice(0, 4).join(" | ") || "-"}`;
}

/** The records with one record of the request `key` erased. */
function erased(records: readonly string[], key: string): string[] {
  const out = [...records];
  const i = out.indexOf(`refinement ${key}`);
  if (i >= 0) {
    out.splice(i, 1);
  }
  return out;
}

// ---------------------------------------------------------------- the tally

/** What a property run found: counts by class and guard, guard reach, the first sequence of each class, and every violation. */
export class Tally {
  readonly counts = new Map<string, number>();
  readonly first = new Map<string, string>();
  /** For each guard, the pairs in which it refused a step in either order. */
  readonly reach = new Map<GuardId, number>();
  readonly kinds = new Set<TransitionKind>();
  readonly violations: string[] = [];
  /** The snapshots whose slot report was checked, and those in which it had something to close over. */
  readonly closure = { snapshots: 0, withSlots: 0, withSharedSlot: 0, withKept: 0, withStanding: 0 };

  /** Record a snapshot's closure check, and a violation for each place it fails. */
  noteSnapshot(s: Snapshot, where: string): void {
    for (const p of s.closureProblems) this.violate(where, `closure of the slot report: ${p}`);
    if (s.evaluationError === "none") {
      this.violate(where, "evaluation threw no guard error");
    }
    this.closure.snapshots += 1;
    this.closure.withSlots += s.closure.slots > 0 ? 1 : 0;
    this.closure.withSharedSlot += s.closure.sharedSlots > 0 ? 1 : 0;
    this.closure.withKept += s.closure.kept > 0 ? 1 : 0;
    this.closure.withStanding += s.closure.standing > 0 ? 1 : 0;
  }

  add(key: string, where: string): void {
    this.counts.set(key, (this.counts.get(key) ?? 0) + 1);
    if (!this.first.has(key)) {
      this.first.set(key, where);
    }
  }

  count(key: string): number {
    return this.counts.get(key) ?? 0;
  }

  /** The total of every count whose key starts with `prefix`. */
  total(prefix: string): number {
    let n = 0;
    for (const [k, v] of this.counts) {
      if (k.startsWith(prefix)) {
        n += v;
      }
    }
    return n;
  }

  violate(where: string, what: string): void {
    this.violations.push(`${where}: ${what}`);
  }

  /** One line per class prefix, for the test's summary. */
  summary(): string {
    return [...this.counts].sort(([a], [b]) => a.localeCompare(b)).map(([k, v]) => `${k}=${v}`).join(", ");
  }
}

// ---------------------------------------------------------------- the open ledger row

const ROOT = join(fileURLToPath(new URL(".", import.meta.url)), "..");
let ledgerRowsOpen: ReadonlyMap<string, boolean> | undefined;

/** Whether each row of OPEN_ROWS is still `open` in the design review ledger; the overlay applies only while it is. */
export function openRowStatus(): ReadonlyMap<string, boolean> {
  if (ledgerRowsOpen === undefined) {
    const ledger = readFileSync(join(ROOT, "docs", "design-review.md"), "utf8").split("\n");
    const rows = new Map<string, boolean>();
    for (const key of Object.keys(OPEN_ROWS)) {
      const line = ledger.find((l) => l.startsWith("|") && (l.split("|")[1] ?? "").includes(`\`${key}\``));
      rows.set(key, line !== undefined && line.split("|")[4]?.trim() === "open");
    }
    ledgerRowsOpen = rows;
  }
  return ledgerRowsOpen;
}

/** The open row whose overlay excuses a flip of `guard` in a pair whose steps logged `kinds`, if any. */
function overlayFor(guard: GuardId, kinds: ReadonlySet<TransitionKind>): string | undefined {
  const status = openRowStatus();
  for (const [key, row] of Object.entries(OPEN_ROWS)) {
    if (kinds.has("declare-meet-replacement") && row.guards.includes(guard) && status.get(key) === true) {
      return key;
    }
  }
  return undefined;
}

// ---------------------------------------------------------------- names

/** The names a step introduces: base observations, constraints and theorems by identifier, boundaries and handles by name. */
function introduces(s: RefineStep): Set<string> {
  switch (s.kind) {
    case "observe":
      return new Set(s.id !== undefined ? [`id ${s.id}`] : []);
    case "incompatibility":
      return new Set(s.id !== undefined ? [`id ${s.id}`] : []);
    case "witness":
    case "collapse":
    case "close":
    case "close-slot":
    case "theorem":
    case "derive":
      return new Set([`id ${s.id}`]);
    case "declare":
      if (s.edit.op === "cover") {
        return new Set([`id ${s.edit.id}`]);
      }
      if (s.edit.op === "boundary") {
        return new Set([`boundary ${s.edit.id}`, ...(s.edit.handles ?? []).map((h) => `handle ${h.id}`)]);
      }
      return new Set();
    case "retract":
    case "request":
    case "withdraw":
      return new Set();
    default: {
      // A step kind with no case above fails to compile here.
      const never: never = s;
      throw new Error(`introduces has no case for the step ${JSON.stringify(never)}`);
    }
  }
}

/** The identifier a Retract or Withdraw names. */
function removes(s: RefineStep): string | undefined {
  if (s.kind === "retract") {
    return `id ${typeof s.observation === "number" ? `o${s.observation}` : s.observation}`;
  }
  return s.kind === "withdraw" ? `id ${s.id}` : undefined;
}

/**
 * The steps that remove something the first `k` steps put in force: a Retract of each observation
 * and a Withdraw of each constraint, cover and closure they introduced and did not remove. Each of
 * them is admitted after those steps and changes the evidence a later step is judged on.
 */
export function removalsAfter(steps: readonly RefineStep[], k: number): RefineStep[] {
  const live = new Map<string, RefineStep>();
  for (const s of steps.slice(0, k)) {
    if (s.kind === "observe" && s.id !== undefined) {
      live.set(s.id, { kind: "retract", observation: s.id });
    } else if (s.kind === "retract") {
      live.delete(typeof s.observation === "number" ? `o${s.observation}` : s.observation);
    } else if (s.kind === "withdraw") {
      live.delete(s.id);
    } else {
      const id =
        s.kind === "incompatibility" || s.kind === "witness" || s.kind === "collapse" || s.kind === "close" || s.kind === "close-slot" ? s.id : s.kind === "declare" && s.edit.op === "cover" ? s.edit.id : undefined;
      if (id !== undefined) {
        live.set(id, { kind: "withdraw", id });
      }
    }
  }
  return [...live.values()];
}

/**
 * Why a pair is left out of the classification, if it is:
 * - a Retract or Withdraw of what the other step introduces names nothing when it comes first, a
 *   no-op rather than a guarded refusal, so the pair has no time-of-check verdict to compare;
 * - two steps that introduce the same name spend one identifier or declare one boundary twice;
 * - two meets of one pair of boundaries: the later replaces the earlier (`T7c′`, the open ledger
 *   row on meet replacement), so the order decides which meet is registered, with both admitted.
 */
export function pairFilter(t1: RefineStep, t2: RefineStep): string | undefined {
  const i1 = introduces(t1);
  const i2 = introduces(t2);
  const r1 = removes(t1);
  const r2 = removes(t2);
  if ((r1 !== undefined && i2.has(r1)) || (r2 !== undefined && i1.has(r2))) {
    return "filtered:removes-what-the-other-introduces";
  }
  if ([...i1].some((n) => i2.has(n))) {
    return "filtered:same-name";
  }
  if (t1.kind === "declare" && t2.kind === "declare" && t1.edit.op === "meet" && t2.edit.op === "meet") {
    const p1 = [t1.edit.a, t1.edit.b].sort().join(" ");
    const p2 = [t2.edit.a, t2.edit.b].sort().join(" ");
    if (p1 === p2) {
      return "filtered:two-meets-of-one-pair";
    }
  }
  return undefined;
}

// ---------------------------------------------------------------- the pair check

type Flip = "same" | "admittedFirst" | "refusedFirst" | "noop";

/** How a step's verdict moves from the order where it comes first to the order where it comes second. */
function flipOf(first: Played, second: Played): Flip {
  if (first.verdict === second.verdict) {
    return "same";
  }
  if (first.verdict === "admitted" && second.verdict === "refused") {
    return "admittedFirst";
  }
  if (first.verdict === "refused" && second.verdict === "admitted") {
    return "refusedFirst";
  }
  return "noop";
}

/** The identifier of a step that records a theorem or a cover. */
function stepId(s: RefineStep): string | undefined {
  switch (s.kind) {
    case "theorem":
    case "derive":
    case "witness":
      return s.id;
    case "declare":
      return s.edit.op === "cover" ? s.edit.id : undefined;
    case "observe":
    case "retract":
    case "incompatibility":
    case "request":
    case "collapse":
    case "close":
    case "close-slot":
    case "withdraw":
      return undefined;
    default: {
      // A step kind with no case above fails to compile here.
      const never: never = s;
      throw new Error(`stepId has no case for the step ${JSON.stringify(never)}`);
    }
  }
}

/** Whether the admitting order holds the mark of a credited guard for the step it admitted. */
function hasMark(outcome: Extract<Outcome, { kind: "credited" }>, s: RefineStep, admitting: Snapshot): boolean | "unchecked" {
  const id = stepId(s);
  switch (outcome.mechanism) {
    case "theoremDependency":
      return id !== undefined && (s.kind === "theorem" || s.kind === "derive") && admitting.theoremsOut.has(id);
    case "coverWitness":
      return id !== undefined && admitting.coversLost.has(id);
    case "standing":
      return s.kind === "request" && (admitting.standing.get(requestKey(s.request)) ?? []).length > 0;
    default:
      // No mechanism of this kind has a mark the harness can read yet: a guard credited to it fails
      // here until its mark is added, rather than passing unchecked.
      return "unchecked";
  }
}

/**
 * The class a pair falls in, as the tally counts it: `agree`, `inert` (every step refused in both
 * orders), `refusedFirst:<step>:<guard>`, `admittedFirst:<outcome>:<guard>` (with the open row of an
 * overlay), `mutual:<guard>+<guard>`, `filtered:<reason>`, or `violation`.
 */
export type PairClass = string;

/** The two orders of a pair once played, for a caller that checks more on the states they reach. */
export type PlayedPair = { readonly x: Run; readonly y: Run; readonly sx: Snapshot; readonly sy: Snapshot };

/**
 * Play the prefix and then `t1, t2` (order X) and `t2, t1` (order Y) on two fresh inquiries, and
 * classify the pair. Every prefix step must be admitted. `onPlayed` sees both orders' states when
 * some step of the pair is admitted.
 */
export function checkPair(
  c: RefineCase,
  prefix: readonly RefineStep[],
  t1: RefineStep,
  t2: RefineStep,
  tally: Tally,
  where: string,
  onPlayed?: (played: PlayedPair) => void,
): PairClass {
  const filtered = pairFilter(t1, t2);
  if (filtered !== undefined) {
    tally.add(filtered, where);
    return filtered;
  }
  const x = new Run(c);
  const y = new Run(c);
  for (const s of prefix) {
    if (x.step(s).verdict !== "admitted" || y.step(s).verdict !== "admitted") {
      tally.violate(where, "a prefix step is not admitted on replay");
      return "violation";
    }
  }
  const x1 = x.step(t1);
  const x2 = x.step(t2);
  const y2 = y.step(t2);
  const y1 = y.step(t1);
  const played = [x1, x2, y1, y2];
  const kinds = new Set(played.flatMap((p) => p.kinds));
  for (const k of kinds) tally.kinds.add(k);
  const refusing = new Set<GuardId>();
  for (const p of played) {
    if (p.fault) {
      tally.violate(where, `a step threw no guard error: ${p.message}`);
      return "violation";
    }
    if (p.verdict === "refused") {
      if (p.guard === undefined) {
        tally.violate(where, `a refusal names no guard: ${p.message}`);
        return "violation";
      }
      refusing.add(p.guard);
    }
  }
  for (const g of refusing) {
    tally.reach.set(g, (tally.reach.get(g) ?? 0) + 1);
    if (GUARD_OUTCOMES[g].kind === "unaffected" && GUARD_OUTCOMES[g].argument === "internalInvariant") {
      tally.violate(where, `the internal-invariant guard ${g} refused`);
    }
  }
  if (!played.some((p) => p.verdict === "admitted")) {
    tally.add("inert", where);
    return "inert";
  }
  const sx = snapshot(x.world);
  const sy = snapshot(y.world);
  tally.noteSnapshot(sx, `${where} X`);
  tally.noteSnapshot(sy, `${where} Y`);
  onPlayed?.({ x, y, sx, sy });
  const f1 = flipOf(x1, y1);
  const f2 = flipOf(y2, x2);
  const label = (s: RefineStep): string => (s.kind === "declare" ? `declare-${s.edit.op}` : s.kind);

  if (f1 === "same" && f2 === "same") {
    if (!sameMultiset(sx.records, sy.records) || !sameMultiset(sx.evaluated, sy.evaluated)) {
      tally.violate(where, `no verdict differs and the snapshots differ (${label(t1)}, ${label(t2)}): records ${difference(sx.records, sy.records)}; evaluated ${difference(sx.evaluated, sy.evaluated)}`);
      return "violation";
    }
    tally.add("agree", where);
    return "agree";
  }

  if (f1 === "admittedFirst" && f2 === "admittedFirst") {
    // Mutual exclusion: each admitted first shuts the other out.
    const g1 = y1.guard as GuardId;
    const g2 = x2.guard as GuardId;
    for (const g of [g1, g2]) {
      const kind = GUARD_OUTCOMES[g].kind;
      if (kind === "unaffected" || kind === "offTransitionPath") {
        tally.violate(where, `mutual exclusion refused by ${g}, whose outcome is ${kind}`);
        return "violation";
      }
    }
    if (t1.kind === "request" && t2.kind === "request" && !sameMultiset(erased(sx.records, requestKey(t1.request)), erased(sy.records, requestKey(t2.request)))) {
      tally.violate(where, `mutual exclusion: the records differ once each order's refinement is erased: ${difference(erased(sx.records, requestKey(t1.request)), erased(sy.records, requestKey(t2.request)))}`);
      return "violation";
    }
    tally.add(`mutual:${[g1, g2].sort().join("+")}`, where);
    return `mutual:${[g1, g2].sort().join("+")}`;
  }

  if (!((f1 === "same") !== (f2 === "same"))) {
    tally.violate(where, `the verdicts move as ${f1} and ${f2}, which no class allows (${label(t1)} ${x1.verdict}/${y1.verdict}, ${label(t2)} ${y2.verdict}/${x2.verdict})`);
    return "violation";
  }
  // Exactly one step's verdict moves: s, with the order that admits it and the order that refuses it.
  const moving = f1 !== "same" ? { s: t1, flip: f1, inX: x1, inY: y1 } : { s: t2, flip: f2, inX: x2, inY: y2 };
  if (moving.flip === "noop") {
    tally.violate(where, `${label(moving.s)} is a no-op in one order only (${moving.inX.verdict} in X, ${moving.inY.verdict} in Y)`);
    return "violation";
  }
  const admitX = moving.inX.verdict === "admitted";
  const admitting = admitX ? sx : sy;
  const refusingSnap = admitX ? sy : sx;
  const refusal = admitX ? moving.inY : moving.inX;
  const guard = refusal.guard as GuardId;
  const outcome = GUARD_OUTCOMES[guard];
  const s = moving.s;

  if (moving.flip === "refusedFirst") {
    // A refused request is a verdict on that request, which Σ keeps nowhere.
    if (s.kind === "request" && !sameMultiset(erased(admitting.records, requestKey(s.request)), refusingSnap.records)) {
      tally.violate(where, `refused first, admitted after: the records differ once the refinement is erased: ${difference(erased(admitting.records, requestKey(s.request)), refusingSnap.records)}`);
      return "violation";
    }
    tally.add(`refusedFirst:${label(s)}:${guard}`, where);
    return `refusedFirst:${label(s)}:${guard}`;
  }

  // Admitted first, refused after: the refusing guard's outcome decides.
  switch (outcome.kind) {
    case "replayed": {
      if (s.kind !== "request") {
        tally.violate(where, `${guard} is replayed but refused a ${label(s)}`);
        return "violation";
      }
      const key = requestKey(s.request);
      const codes = admitting.standing.get(key) ?? [];
      if (codes.length === 0 || codes.some((code) => code !== refusal.code)) {
        tally.violate(where, `refinement admitted first, refused after with ${refusal.code} (${guard}): the admitting order's standing codes are [${codes.join(", ")}]`);
        return "violation";
      }
      if (!sameMultiset(erased(admitting.records, key), refusingSnap.records)) {
        tally.violate(where, `refinement admitted first, refused after: the records differ once it is erased: ${difference(erased(admitting.records, key), refusingSnap.records)}`);
        return "violation";
      }
      tally.add(`admittedFirst:replayed:${guard}`, where);
      return `admittedFirst:replayed:${guard}`;
    }
    case "credited": {
      const mark = hasMark(outcome, s, admitting);
      if (mark !== true) {
        tally.violate(where, `${label(s)} admitted first, refused after by ${guard} (credited ${outcome.mechanism}): ${mark === "unchecked" ? "no mark check exists for the mechanism" : "the admitting order holds no mark"}`);
        return "violation";
      }
      tally.add(`admittedFirst:credited:${guard}`, where);
      return `admittedFirst:credited:${guard}`;
    }
    case "byIntent":
      tally.add(`admittedFirst:byIntent:${guard}`, where);
      return `admittedFirst:byIntent:${guard}`;
    case "unaffected": {
      const row = overlayFor(guard, kinds);
      if (row === undefined) {
        tally.violate(where, `${label(s)} admitted first, refused after by ${guard}, whose outcome is unaffected (${outcome.argument}): ${refusal.message}`);
        return "violation";
      }
      tally.add(`admittedFirst:overlay:${row}:${guard}`, where);
      return `admittedFirst:overlay:${row}:${guard}`;
    }
    case "offTransitionPath":
      tally.violate(where, `${guard} is off every transition path but refused a ${label(s)}`);
      return "violation";
  }
}

// ---------------------------------------------------------------- the replay invariant

/**
 * The replay invariant at the state the steps reach (every step admitted): for each request key
 * recorded, a fresh inquiry fed the steps without that key's requests and then the request last
 * gives the verdict the kernel's standing obligations hold for every record of the key. Compared
 * only when every rebuilt step is admitted; a step admitted only because the refinement came first
 * can be refused in the rebuild, and such keys are counted.
 */
export function checkReplay(c: RefineCase, steps: readonly RefineStep[], world: RefineWorld, snap: Snapshot, tally: Tally, where: string): void {
  if (snap.evaluationError !== undefined) {
    tally.add("replay:evaluation-refused", where);
    return;
  }
  const records = new Map<string, { readonly step: RefineStep; n: number }>();
  for (const r of world.refinements) {
    const key = requestKey(r.request);
    const found = records.get(key);
    if (found !== undefined) {
      found.n += 1;
    } else {
      const step = steps.find((s) => s.kind === "request" && requestKey(s.request) === key);
      if (step === undefined) {
        tally.violate(where, `no request step records ${key}`);
        return;
      }
      records.set(key, { step, n: 1 });
    }
  }
  for (const [key, { step, n }] of records) {
    const run = new Run(c);
    const rebuilt = steps.filter((s) => !(s.kind === "request" && requestKey(s.request) === key)).every((s) => run.step(s).verdict === "admitted");
    if (!rebuilt) {
      tally.add("replay:skipped", where);
      continue;
    }
    const last = run.step(step);
    if (last.fault) {
      tally.violate(where, `the rebuilt request threw no guard error: ${last.message}`);
      continue;
    }
    const want = last.verdict === "admitted" ? [] : Array.from({ length: n }, () => last.code ?? "none");
    const got = snap.standing.get(key) ?? [];
    if (!sameMultiset(want, got)) {
      tally.violate(where, `replay invariant: rebuilt last, the request is ${last.verdict}${last.code !== undefined ? ` (${last.code})` : ""}, and the standing codes are [${got.join(", ")}] for ${n} record(s)`);
      continue;
    }
    tally.add(last.verdict === "admitted" ? "replay:admitted" : "replay:standing", where);
  }
}
