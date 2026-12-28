/**
 * What the two files of the random states of CORE-23 item 9 share, test/claimant-acts.test.ts and
 * test/claimant-acts-rest.test.ts: the states, the comparison of each with a copy in which the acts of
 * the claimant say nothing, and what the comparison looks for.
 */
import assert from "node:assert/strict";
import { TOP_BOUNDARY, BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine, type EvaluationSnapshot, type GradedRule, type GroundDependency, type M1RefinementRequest } from "../src/engine.ts";
import { GuardError, guardOf } from "../src/guards.ts";
import { alphaKey, atom, bottom, computeItemLevel, exists, flip, forall, implies, itemKey, or, refl, substituteHandle, type Item, type Polarity } from "../src/syntax.ts";
import { defaultSeeds, Rng, type SeedVariables, suiteSeeds } from "./differential-states.ts";
import { KNOWN, randomLinkCase } from "./random-links.ts";
import { randomRefineCase, RefineWorld, type RefineStep } from "./random-refinements.ts";

export const contingent = (...ids: string[]): HandleSpec[] => ids.map((id) => ({ id, criterion: "I", kind: "contingent" }));

/** A transition of a random state: one of test/random-refinements.ts, or one of these. */
export type Transition =
  | RefineStep
  /** Declares a refinement target: below its parent with the parent's handles but `without`, or without a parent and with `handles`. */
  | { readonly kind: "target"; readonly id: string; readonly parents: readonly string[]; readonly without: readonly string[]; readonly handles: readonly HandleSpec[] }
  /** Observes `[n : p item] -> then` on `boundary`, or with the reflection denied, where stage `n` lies `back` stages before, and is the law's own stage for -1. */
  | { readonly kind: "law"; readonly boundary: string; readonly back: number; readonly polarity: Polarity; readonly item: Item; readonly denied: boolean; readonly then: Item; readonly id: string };
/** Boundaries, transitions and a request: drawn at random, or written out in test/claimant-acts.test.ts. */
export type RandomState = { readonly boundaries: () => BoundarySystem; readonly transitions: readonly Transition[]; readonly request: (stage: number) => M1RefinementRequest };

/** A boundary without handles, and a universal over it: closing its slot says nothing of anything else. */
export const APART = "Apart";
const NOTHING = forall("x", APART, atom("Nothing", [{ role: "arg", handle: "x" }]));

/** The links and laws of test/random-links.ts or the later transitions of test/random-refinements.ts, with acts of the claimant put among them. */
function randomState(rng: Rng, label: string): RandomState {
  const linked = rng.bool(0.8);
  // Most of them have no link and no evidence after the last law, so that its own stage stays open.
  const quiet = linked && rng.bool(0.6);
  const link = randomLinkCase(rng, label);
  const later = randomRefineCase(rng, label, { later: true });
  const asked = later.steps.flatMap((s) => (s.kind === "request" ? [s.request] : []));
  const base = linked ? link.request : (asked.at(-1) as M1RefinementRequest);
  // The counterexample and -δ(w) are observed, or a theorem says one of them; and that theorem may rest
  // on what a law says that reads its own stage, which is certain once the evidence has closed the stage.
  const said = rng.pick([[], [link.criterion("w")], [link.instance("w"), atom("P", [{ role: "arg", handle: "w" }])], [link.criterion("w")]]).map(itemKey);
  const doubtful = rng.bool(0.6);
  const DOUBTFUL = { boundary: "B", polarity: "+", item: atom("Doubtful") } as const;
  const needed = link.base.map((s, i): RefineStep =>
    s.kind === "observe" && s.polarity === "-" && said.includes(itemKey(s.item))
      ? { kind: "theorem", boundary: s.boundary, polarity: "-", item: s.item, id: `said ${i}`, bases: [], grounds: doubtful ? [DOUBTFUL] : [] }
      : s,
  );
  const known: RefineStep = { kind: "observe", boundary: rng.pick(["W", "B", "M", "T"]), polarity: "+", item: link.criterion("h1"), id: KNOWN };
  const laid: readonly Transition[] = linked
    ? [
        known,
        ...needed,
        ...(!quiet && rng.bool(0.4) ? link.links : []),
        { kind: "law", boundary: "B", back: -1, polarity: "+", item: atom("Unsaid"), denied: true, then: DOUBTFUL.item, id: "doubtful" },
      ]
    : later.steps;
  const covered = rng.bool(0.4);
  const boundaries = (): BoundarySystem => {
    const bs = (linked ? link : later).boundaries();
    bs.defineBoundary(APART, { nativeRelations: ["Nothing"] });
    if (covered) {
      bs.defineBoundary("K1", { parents: ["B"] });
      bs.defineBoundary("K2", { parents: ["B"] });
    }
    return bs;
  };
  const drawn = boundaries();
  const places = drawn.nonEmptyBoundaries().filter((b) => b !== APART && b !== TOP_BOUNDARY && !["E", "D"].includes(b));
  const named = drawn.handlesOf("B").map((h) => h.id);

  const instances = named.flatMap((h) => [
    substituteHandle(base.criterionItem, base.criterionVariable ?? "x", h),
    ...(base.originalUniversal.kind === "forall" ? [substituteHandle(base.originalUniversal.body, base.originalUniversal.variable, h)] : []),
  ]);
  const others = laid.flatMap((s): readonly Item[] => (s.kind === "observe" ? [s.item] : []));
  const item = (): Item => {
    const it = rng.bool(0.6) ? rng.pick(instances) : rng.bool(0.8) ? rng.pick(others) : base.originalUniversal;
    return rng.bool(0.15) ? flip(it) : it;
  };
  const sign = (): Polarity => (rng.bool(0.7) ? "+" : "-");
  // A later transition may declare the boundary the request narrows to; until then every handle counts as kept.
  const kept = new Set(drawn.nonEmptyBoundaries().includes(base.toBoundary) ? drawn.handlesOf(base.toBoundary).map((h) => h.id) : named);
  /** A record, or one that M1 or M2 asks for: `-δ` or `-P` on a handle that is left out, or `+δ` on one that is kept. */
  const record = (): GroundDependency => {
    if (rng.bool()) {
      return { boundary: rng.pick(places), polarity: sign(), item: item() };
    }
    const h = rng.pick(named);
    const claim = base.originalUniversal.kind === "forall" && !kept.has(h) && rng.bool() ? base.originalUniversal : undefined;
    const it = claim === undefined ? substituteHandle(base.criterionItem, base.criterionVariable ?? "x", h) : substituteHandle(claim.body, claim.variable, h);
    return { boundary: base.fromBoundary, polarity: kept.has(h) ? "+" : "-", item: it };
  };
  /** What the laws say that read their own stage. */
  const doubts: GroundDependency[] = linked ? [DOUBTFUL] : [];

  let n = 0;
  const slots: string[] = [];
  const targets: string[] = [];
  const ofTheClaimant = (): Transition => {
    const id = `act ${n++}`;
    switch (rng.pick(["theorem", "theorem", "theorem", "target", "target", "slot", "slot", "request", "withdraw"])) {
      case "target": {
        const parents = rng.bool(0.2) ? [] : [rng.pick(rng.bool(0.2) && targets.length > 0 ? targets : places)];
        const listed = parents.length > 0 ? [] : rng.pick([[], ["new"], [named[0] as string]]);
        targets.push(id);
        return { kind: "target", id, parents, without: rng.subset(named, 0.3), handles: contingent(...listed) };
      }
      case "slot": {
        const domain = rng.pick(places);
        const over = base.originalUniversal.kind === "forall" ? base.originalUniversal.body : base.criterionItem;
        slots.push(id);
        return { kind: "close-slot", domain, item: rng.bool() ? base.originalUniversal : forall("x", domain, over), id };
      }
      case "withdraw":
        return { kind: "withdraw", id: slots.length > 0 ? rng.pick(slots) : "none" };
      case "request":
        return { kind: "request", request: rng.bool() ? base : { ...base, criterionItem: flip(base.criterionItem) } };
      default: {
        const grounds: GroundDependency[] = rng.bool(0.3) ? [] : [doubts.length > 0 && rng.bool(0.7) ? rng.pick(doubts) : record()];
        const { boundary, polarity, item: judged } = record();
        // No theorem supplies a positive record of ⊥.
        return { kind: "theorem", boundary, polarity: judged.kind === "bottom" ? "-" : polarity, item: judged, id, bases: [], grounds };
      }
    }
  };
  const ofTheEvidence = (): Transition => {
    const id = `evidence ${n++}`;
    const { boundary, polarity, item: it } = record();
    if (rng.bool(0.4)) {
      return { kind: "observe", boundary, polarity, item: it, id };
    }
    const back = rng.int(-1, 2);
    const then = polarity === "-" ? flip(it) : it;
    if (back === -1) {
      doubts.push({ boundary, polarity: "+", item: then });
    }
    return { kind: "law", boundary, back, polarity: sign(), item: item(), denied: rng.bool(0.6), then, id };
  };

  const transitions: Transition[] = [...laid];
  if (covered) {
    transitions.splice(rng.int(0, transitions.length), 0, { kind: "witness", target: "B", cells: ["K1", "K2"], id: "K" });
  }
  for (let i = rng.int(1, 4); i > 0; i--) {
    transitions.splice(rng.int(Math.floor(transitions.length / 2), transitions.length), 0, ofTheClaimant(), ...(!quiet && rng.bool(0.6) ? [ofTheEvidence()] : []));
  }
  if (rng.bool(0.3)) {
    transitions.splice(rng.int(0, transitions.length), 0, { kind: "close", domain: TOP_BOUNDARY, id: "all" });
  }
  const back = rng.int(0, 4);
  const reads = rng.next();
  const request = (stage: number): M1RefinementRequest => {
    const { criterionItem: criterion } = base;
    const somebody = or(criterion, exists("anybody", TOP_BOUNDARY, atom("P", [{ role: "arg", handle: "anybody" }])));
    const inner = reads < 0.3 ? somebody : criterion;
    return reads < 0.15 || reads > 0.45 ? { ...base, criterionItem: inner } : { ...base, criterionItem: flip(refl(computeItemLevel(inner), "B", "-", inner, Math.max(0, stage - back))) };
  };
  return { boundaries, transitions, request };
}

type Played = {
  readonly engine: InquiryEngine;
  readonly made: readonly { readonly transition: Transition; readonly ofTheClaimant: boolean }[];
  /** The universals whose slot is closed at the end. */
  readonly closedSlots: ReadonlySet<string>;
};
const closedSlotsOf = (world: RefineWorld): ReadonlySet<string> => new Set(world.closedSlots().map(alphaKey));

/** Applies one transition; false when the kernel refuses it or it names nothing in force. */
function perform(world: RefineWorld, transition: Transition): boolean {
  if (transition.kind === "target") {
    const { without } = transition;
    if (transition.parents.some((p) => !world.boundaries.nonEmptyBoundaries().includes(p))) {
      return false;
    }
    world.boundaries.defineBoundary(transition.id, {
      parents: transition.parents,
      // A list, an empty one too, would stand in place of the handles of the parent.
      ...(transition.parents.length > 0 ? {} : { handles: transition.handles }),
      handleFilter: (h) => !without.includes(h.id),
      refinementTarget: true,
    });
    // Reading the stage records this Declare now, not with the next edit.
    void world.engine.stage;
    return true;
  }
  if (transition.kind === "law") {
    const read = refl(computeItemLevel(transition.item), transition.boundary, transition.polarity, transition.item, Math.max(0, world.engine.stage - transition.back));
    return world.attempt({ kind: "observe", boundary: transition.boundary, polarity: "+", item: implies(transition.denied ? flip(read) : read, transition.then), id: transition.id }).verdict.kind === "admitted";
  }
  return world.attempt(transition).verdict.kind === "admitted";
}

const naming = (what: Transition | M1RefinementRequest, id: string): boolean => JSON.stringify(what).includes(JSON.stringify(id));

/**
 * Plays the transitions of `state`. An act of the claimant is a theorem, a refinement, a slot closure, its
 * withdrawal, or a target that adds no handle to Dom(⊤_B) at its declaration and that neither the request
 * nor another transition names, so that no record lies on it or below it. A target that adds a handle
 * widens Dom(⊤_B), and a closure of it is then no longer in force, so item 9 leaves it out.
 */
export function play(state: RandomState): Played {
  const world = new RefineWorld(state.boundaries());
  const slots = new Set<string>();
  const made: { transition: Transition; ofTheClaimant: boolean }[] = [];
  world.engine.closeSlot(APART, NOTHING, "nothing");
  for (const transition of state.transitions) {
    const before = new Set(world.boundaries.handlesOf(TOP_BOUNDARY).map((h) => h.id));
    if (!perform(world, transition)) {
      continue;
    }
    if (transition.kind === "close-slot") {
      slots.add(transition.id);
    }
    const ofTheClaimant =
      ["theorem", "derive", "request", "close-slot"].includes(transition.kind) ||
      (transition.kind === "withdraw" && slots.has(transition.id)) ||
      (transition.kind === "target" && transition.handles.every((h) => before.has(h.id)));
    made.push({ transition, ofTheClaimant });
  }
  const request = state.request(world.engine.stage);
  for (const [i, act] of made.entries()) {
    const { transition: t } = act;
    if (t.kind === "target" && (naming(request, t.id) || made.some(({ transition }, k) => k !== i && naming(transition, t.id)))) {
      act.ofTheClaimant = false;
    }
  }
  return { engine: world.engine, made, closedSlots: closedSlotsOf(world) };
}

/** The inquiry with every act of `silenced` replaced by an act that says nothing, as it stood at stage `until` when that is given. */
function withoutTheActs(state: RandomState, { made }: Played, silenced: ReadonlySet<number>, label: string, until = Infinity): RefineWorld {
  const world = new RefineWorld(state.boundaries());
  world.engine.closeSlot(APART, NOTHING, "nothing");
  made.forEach(({ transition }, i) => {
    const stage = world.engine.stage;
    if (stage >= until) {
      return;
    }
    if (silenced.has(i)) {
      world.engine.closeSlot(APART, NOTHING, `nothing ${i}`);
    } else {
      assert.ok(perform(world, transition), `${label}: transition ${i} stands without the acts`);
    }
    assert.equal(world.engine.stage, stage + 1, `${label}: transition ${i} is one stage`);
  });
  return world;
}

/** The error of a state with more provenance entries than the kernel lists, the only one that an act of the claimant may end (item 8). */
const PAST_THE_LIMIT = "the error of the limit on provenance entries";

const answers = new WeakMap<InquiryEngine, { readonly request: M1RefinementRequest; readonly answer: string }>();
/** The answer of `engine` to `request`: admitted, the violation, or the error. An admission is a stage of its own, so an engine is asked once, and says after that what it said. */
export function verdictOf(engine: InquiryEngine, request: M1RefinementRequest): string {
  const said = answers.get(engine);
  if (said !== undefined) {
    assert.equal(said.request, request, "an engine is asked for one request");
    return said.answer;
  }
  const r = orError(() => engine.refineBoundary(request));
  const answer = "error" in r ? r.error : r.value.ok ? "admitted" : r.value.violation;
  answers.set(engine, { request, answer });
  return answer;
}

type Reading = ReturnType<InquiryEngine["evidenceReading"]>;
const readings = new WeakMap<InquiryEngine, { readonly stage: number; readonly request: M1RefinementRequest; readonly reading: Reading }>();
/** `engine.evidenceReading(request)`, kept while the stage and the request are the same. */
function readingOf(engine: InquiryEngine, request: M1RefinementRequest): Reading {
  const { stage } = engine;
  const last = readings.get(engine);
  if (last !== undefined && last.stage === stage && last.request === request) {
    return last.reading;
  }
  const reading = engine.evidenceReading(request);
  readings.set(engine, { stage, request, reading });
  return reading;
}

/** What `read` gives, or the error that refuses it, named by its guard. */
function orError<R>(read: () => R): { readonly value: R } | { readonly error: string } {
  try {
    return { value: read() };
  } catch (error) {
    if (!(error instanceof GuardError)) {
      throw error;
    }
    // The limits on the cells of a cover and on the rounds of the evaluation have the same guard, G53.
    return { error: /witnessing entries/.test(error.message) ? PAST_THE_LIMIT : `the error ${guardOf(error) ?? "without a guard"}` };
  }
}

const at = ({ boundary, polarity, item }: GroundDependency): string => `${polarity} ${itemKey(item)} on ${boundary}`;
const ruleKey = ({ rule, conclusion, premises, choices }: GradedRule): string =>
  JSON.stringify([rule, at(conclusion), premises.map(at), choices.map((c) => c.map((some) => some.map(at)))]);

/** What `snap` holds: its records, its Live atoms, its conflicts and its obstructed slots. */
function held(engine: InquiryEngine, snap: EvaluationSnapshot): ReadonlySet<string> {
  const found = new Set<string>();
  for (const b of engine.boundaries.nonEmptyBoundaries()) {
    for (const it of snap.universe()) {
      const slot = `${itemKey(it)} on ${b}`;
      for (const p of ["+", "-"] as const) {
        if (snap.hasRecord(b, p, it)) found.add(`record ${p} ${slot}`);
        if (snap.isLive(b, p, it)) found.add(`live ${p} ${slot}`);
      }
      if (snap.isCollided(b, it)) found.add(`conflict ${slot}`);
      if (snap.isObstructed(b, it)) found.add(`obstructed ${slot}`);
    }
  }
  return found;
}

/** Every pair of literals that a link of `links` joins. */
const joined = (links: ReturnType<InquiryEngine["firedInstancesAndLinks"]>["links"]): ReadonlySet<string> =>
  new Set(links.flatMap(({ from, to }) => [...from.literals].flatMap((a) => [...to.literals].map((b) => `link ${a} on ${from.boundary} to ${b} on ${to.boundary}`))));

/** What M1 and M2 ask to be certain: a refutation of the claim, `-δ` on a handle that is left out, and `+δ` on one that is kept. */
function certainNeeds(engine: InquiryEngine, { sets, unclaimed }: Pick<Reading, "sets" | "unclaimed">, request: M1RefinementRequest): ReadonlySet<string> {
  const { fromBoundary, toBoundary, originalUniversal, criterionItem, criterionVariable = "x" } = request;
  const found = new Set<string>();
  if (unclaimed.certain.hasRecord(fromBoundary, "-", originalUniversal)) found.add("the refutation");
  const kept = new Set(engine.boundaries.handlesOf(toBoundary).map((h) => h.id));
  for (const { id } of engine.boundaries.handlesOf(fromBoundary)) {
    const polarity = kept.has(id) ? "+" : "-";
    if (sets.certain.isLive(fromBoundary, polarity, substituteHandle(criterionItem, criterionVariable, id))) found.add(`${polarity} the criterion of ${id}`);
  }
  return found;
}

/** Two inquiries with the same stages: one with the acts of the claimant, and one with those of `silenced` replaced. */
type Compared = {
  readonly state: RandomState;
  readonly played: Played;
  readonly silenced: ReadonlySet<number>;
  readonly without: InquiryEngine;
  readonly request: M1RefinementRequest;
  readonly label: string;
};
export const compared = (state: RandomState, played: Played, silenced: ReadonlySet<number>, request: M1RefinementRequest, label: string): Compared =>
  ({ state, played, silenced, without: withoutTheActs(state, played, silenced, label).engine, request, label });

/** Whether `made[i]` is an act of the evidence for `request` (item 1), read from its kind and what it names. */
function isOfTheEvidence(played: Played, i: number, request: M1RefinementRequest): boolean {
  const { engine, made } = played;
  const { transition } = made[i]!;
  switch (transition.kind) {
    case "observe":
    case "law":
    case "retract":
    case "incompatibility":
    case "collapse":
      return true;
    case "witness":
    case "close":
    case "declare":
      return ![...engine.boundaries.refinementTargets(), request.toBoundary].some((b) => naming(transition, b));
    case "withdraw":
      return made.some(({ transition: t }, k) => k < i && t.kind !== "withdraw" && naming(t, transition.id) && isOfTheEvidence(played, k, request));
    default:
      return false;
  }
}

type Reflection = Extract<Item, { kind: "refl" }>;

type EvidenceSets = Reading["sets"];

/** Whether a slot of the status `status` has a record of each polarity. */
const recordsOf = (status: Reflection["targetStatus"]): Readonly<Record<Polarity, boolean>> =>
  ({ "+": status === "Grounded" || status === "Collision", "-": status === "Excluded" || status === "Collision" });

/** Whether the judgment of `r` is sure in what is certain in `sets` (item 5): on a record, that it is Live there; on a status, that every choice of records up to what is possible gives it. */
function sureIn({ certain, possible }: EvidenceSets, { targetStatus: status, targetBoundary: b, targetPolarity, targetItem }: Reflection): boolean {
  if (status === undefined) {
    return certain.isLive(b, targetPolarity, targetItem);
  }
  const wanted = recordsOf(status);
  return (["+", "-"] as const).every((p) => certain.hasRecord(b, p, targetItem) === wanted[p] && possible.hasRecord(b, p, targetItem) === wanted[p]);
}

/** Whether the judgment of `r` is not possible in `sets` (item 5): on a record, that it is not Live in what is possible; on a status, that no choice of records between what is settled and what is possible gives it. */
function notPossibleIn({ settled, possible }: EvidenceSets, { targetStatus: status, targetBoundary: b, targetPolarity, targetItem }: Reflection): boolean {
  if (status === undefined) {
    return !possible.isLive(b, targetPolarity, targetItem);
  }
  const wanted = recordsOf(status);
  return (["+", "-"] as const).some((p) => (wanted[p] ? !possible.hasRecord(b, p, targetItem) : settled.hasRecord(b, p, targetItem)));
}

/**
 * The first rule that speaks for `request` in `engine` and not in `without`, two inquiries at one stage,
 * and is none of those item 9 names:
 * - the instance of a recorded theorem, and a rule with a premise or a conclusion over an item that only
 *   theorems track; a value of `[n: J]` is such a rule only where the evidence has closed stage `n`, and
 *   for `+` when `J` is sure there in what is certain, for `-` when `J` is not possible there (item 4);
 * - the enumeration that a slot closure in force at that stage licenses;
 * - a rule on a target whose declaration is replaced;
 * - a value `+[n: J]` that such rules made certain at stage `n`, once the evidence has closed that stage.
 */
function unexplained(c: Compared, { engine, closedSlots }: Pick<Played, "engine" | "closedSlots">, without: InquiryEngine, request: M1RefinementRequest): GradedRule | undefined {
  const { played, silenced } = c;
  // With ⊥ for the query, which every state tracks, the universe holds what the state tracks and no more.
  const trackedIn = (e: InquiryEngine): ReadonlySet<string> =>
    new Set(e.evidenceReading({ ...request, originalUniversal: bottom(), criterionItem: bottom() }).sets.possible.universe().map(alphaKey));
  // Of the acts replaced only a theorem tracks an item, so what the copy does not track only theorems do.
  let tracked: readonly [here: ReadonlySet<string>, there: ReadonlySet<string>] | undefined;
  const byTheoremsAlone = ({ item }: GroundDependency): boolean => {
    tracked ??= [trackedIn(engine), trackedIn(without)];
    return tracked[0].has(alphaKey(item)) && !tracked[1].has(alphaKey(item));
  };
  const targets = new Set([...silenced].flatMap((i) => { const t = played.made[i]!.transition; return t.kind === "target" ? [t.id] : []; }));

  const spoken = new Set(readingOf(without, request).rules.filter((r) => r.programs >= 2).map(ruleKey));
  return readingOf(engine, request).rules.find((r) => {
    if (r.programs < 2 || spoken.has(ruleKey(r))) {
      return false;
    }
    const { rule, conclusion, premises, choices } = r;
    const atoms = [conclusion, ...premises, ...choices.flat(2)];
    const reflected = rule === "refl-eval" && conclusion.item.kind === "refl" ? conclusion.item : undefined;
    const holds = conclusion.polarity === "+";
    return !(
      rule === "theorem" ||
      (atoms.some(byTheoremsAlone) && (reflected === undefined || atItsClosedStage(c, engine.stage, reflected, holds ? sureIn : notPossibleIn))) ||
      atoms.some(({ boundary }) => targets.has(boundary)) ||
      (rule === "forall-generic" && closedSlots.has(alphaKey(conclusion.item))) ||
      (reflected !== undefined && holds && madeCertainByTheActs(c, engine.stage, reflected))
    );
  });
}

/** The stage at which `made[i]` came: every transition is one stage, so it lies as many before the last one. */
const cameAt = ({ engine, made }: Played, i: number): number => engine.stage - made.length + i;

/** Whether an act of the evidence closed stage `n` before stage `now` (item 1). */
const closedByTheEvidence = (played: Played, n: number, now: number, request: M1RefinementRequest): boolean =>
  played.made.some((_, i) => cameAt(played, i) >= n && cameAt(played, i) < now && isOfTheEvidence(played, i, request));

/** The inquiry as it stood at stage `n`, the slots closed there, and the request that reads the judgment of `r` there. */
function askedAt({ state, played, request, label }: Omit<Compared, "silenced" | "without">, n: number, r: Reflection): Pick<Played, "engine" | "closedSlots"> & { readonly judged: M1RefinementRequest } {
  const world = withoutTheActs(state, played, new Set(), label, n);
  const { engine } = world;
  const declared = (b: string): boolean => engine.boundaries.nonEmptyBoundaries().includes(b);
  // A target that the stage does not declare yet is left out of nothing there, and any other target asks the
  // same. Where the stage declares none, a boundary that nothing else names asks the same. That boundary also
  // stands for the one the request narrows where the stage does not declare it, since no target lies above either.
  const toBoundary = declared(request.toBoundary) ? request.toBoundary : ([...engine.boundaries.refinementTargets()][0] ?? APART);
  const fromBoundary = declared(request.fromBoundary) ? request.fromBoundary : APART;
  return { engine, closedSlots: closedSlotsOf(world), judged: { ...request, fromBoundary, toBoundary, originalUniversal: r.targetItem, criterionItem: r.targetItem } };
}

/** Whether `reads` says so of the judgment of `r` at its stage, and the evidence closed that stage before stage `now`. */
function atItsClosedStage(c: Compared, now: number, r: Reflection, reads: (sets: EvidenceSets, r: Reflection) => boolean): boolean {
  if (r.targetStage === undefined || !closedByTheEvidence(c.played, r.targetStage, now, c.request)) {
    return false;
  }
  const { engine, judged } = askedAt(c, r.targetStage, r);
  return reads(engine.evidenceReading(judged).sets, r);
}

/** Whether the rules that item 9 names made the judgment of `r` certain at its stage, and the evidence closed that stage before stage `now`. */
function madeCertainByTheActs(c: Compared, now: number, r: Reflection): boolean {
  if (r.targetStage === undefined || !atItsClosedStage(c, now, r, sureIn)) {
    return false;
  }
  const { judged, ...then } = askedAt(c, r.targetStage, r);
  const without = withoutTheActs(c.state, c.played, c.silenced, c.label, r.targetStage).engine;
  return !sureIn(readingOf(without, judged).sets, r) && unexplained(c, then, without, judged) === undefined;
}

/** A judgment that is certain and `Live` in `sets` while a conflict that is possible there touches it. Item 9 says that there is none. */
function touchedByAConflict({ certain, possible }: EvidenceSets, boundaries: readonly string[]): string | undefined {
  for (const item of possible.universe()) {
    for (const boundary of boundaries) {
      const polarity = (["+", "-"] as const).find((p) => certain.isLive(boundary, p, item));
      if (polarity !== undefined && possible.isObstructed(boundary, item)) {
        return at({ boundary, polarity, item });
      }
    }
  }
  return undefined;
}

/**
 * What the acts change against items 8 and 9: an error that refuses the request in `without` while `engine`
 * answers it, admitted or not, but for the limit on provenance entries; something possible in `without`
 * that is not possible in `engine`; a rule that speaks in `engine` alone and is none that item 9 names;
 * something certain and `Live` in `engine` that a possible conflict touches; or an admission of what
 * `without` refuses though nothing that M1 or M2 asks for has become certain. The first one found, or
 * undefined. `turned` is told when an act turns the refusal into an admission in a way item 9 states.
 */
export function against(c: Compared, turned: () => void): string | undefined {
  const { played: { engine }, without, request } = c;
  const [here, there] = [engine, without].map((e) => orError(() => ({ ...readingOf(e, request), links: joined(e.firedInstancesAndLinks(request).links) })));
  if (here === undefined || there === undefined || "error" in here) {
    return undefined;
  }
  if ("error" in there) {
    // Neither reading lists the provenance entries, so this is no error of their limit.
    return `${there.error} ends`;
  }
  const [now, before] = [here.value, there.value];
  for (const reading of ["sets", "unclaimed"] as const) {
    const possible = held(engine, now[reading].possible);
    const lost = [...held(without, before[reading].possible)].find((x) => !possible.has(x));
    if (lost !== undefined) {
      return `${lost} is no longer possible (${reading})`;
    }
  }
  const lost = [...before.links].find((x) => !now.links.has(x));
  if (lost !== undefined) {
    return `${lost} is lost`;
  }

  const own = unexplained(c, c.played, without, request);
  if (own !== undefined) {
    return `${at(own.conclusion)} by ${own.rule}, which item 9 does not name`;
  }
  for (const reading of ["sets", "unclaimed"] as const) {
    const touched = touchedByAConflict(now[reading], engine.boundaries.nonEmptyBoundaries());
    if (touched !== undefined) {
      return `${touched} is certain and Live, and a possible conflict touches it (${reading})`;
    }
  }

  const refusal = verdictOf(without, request);
  // Item 8: an act, an addition by a claimant too, may bring the state below the limit of provenance entries,
  // and the request is then judged like any other. No other error ends by an act of the claimant.
  if (refusal === "admitted" || refusal === PAST_THE_LIMIT) {
    return undefined;
  }
  const answer = verdictOf(engine, request);
  if (refusal.startsWith("the error ") && !answer.startsWith("the error ")) {
    return `${refusal} ends`;
  }
  if (answer !== "admitted") {
    return undefined;
  }
  const needs = certainNeeds(without, before, request);
  if (refusal === "M1-circular" || [...certainNeeds(engine, now, request)].every((x) => needs.has(x))) {
    return `the refusal ${refusal}, though nothing it asks for has become certain`;
  }
  turned();
  return undefined;
}

/** What to say of one act beside what all of them change: that it shows something alone, or that it cannot be taken out alone, as a slot closure whose withdrawal stays. */
function showsAlone(state: RandomState, act: number, request: M1RefinementRequest, label: string): string {
  try {
    return against(compared(state, play(state), new Set([act]), request, label), () => {}) === undefined ? "" : " (alone too)";
  } catch {
    return " (not alone)";
  }
}

/** A state that reads a stage which a theorem follows and no act of the evidence does: few random states are like it, so it runs every time. */
export const AN_OPEN_STAGE_WITH_A_THEOREM = 5000298;

/** Whether `played` has that case: a judgment that is sure at its stage speaks for nothing, since no act of the evidence came at that stage or later, and a theorem did. */
function hasAnOpenStageWithATheorem(state: RandomState, played: Played, request: M1RefinementRequest, label: string): boolean {
  const { engine, made } = played;
  return engine.evidenceReading(request).sets.possible.universe().some((r) => {
    const n = r.kind === "refl" ? r.targetStage : undefined;
    if (r.kind !== "refl" || n === undefined || n >= engine.stage || closedByTheEvidence(played, n, engine.stage, request)) {
      return false;
    }
    if (!made.some(({ transition }, i) => (transition.kind === "theorem" || transition.kind === "derive") && cameAt(played, i) >= n)) {
      return false;
    }
    const then = askedAt({ state, played, request, label }, n, r);
    return sureIn(then.engine.evidenceReading(then.judged).sets, r);
  });
}

/** The suite of these states; `UL_FUZZ_SEED` and `UL_FUZZ_MULTIPLIER` apply to the first part. */
const SUITE = 59;
/** The part of the random states a test file plays. */
export type StatesPart = "the first" | "the other";

/**
 * The states of a plain run, over both parts, half of them in each, since a test file has a time bound in the
 * mutation runs; not to be lowered for speed (`mutation-test-bounds`).
 */
const STATES = 40;
/**
 * How many states of a plain run have at least one act of each kind to take out, in each part and, by their
 * sum, over both; set at or below what they draw. A withdrawal, and in the other part a derivation, is too
 * rare for it; one of the states written out in test/claimant-acts.test.ts has a withdrawal.
 */
const STATES_WITH: Readonly<Record<string, Readonly<Record<StatesPart, number>>>> = {
  theorem: { "the first": 10, "the other": 10 },
  target: { "the first": 3, "the other": 5 },
  "close-slot": { "the first": 3, "the other": 2 },
  derive: { "the first": 1, "the other": 0 },
  request: { "the first": 1, "the other": 1 },
};

/** What a part plays: its `half` of a plain run, or everything that a run with one of the two variables asks for. */
export type States = { readonly seeds: readonly number[]; readonly half: boolean; readonly replay: boolean };

/**
 * The seeds of one part. When UL_FUZZ_MULTIPLIER or UL_FUZZ_SEED is set, even to nothing, the first plays
 * all that they ask for, so that a run that names its file and not the other, as the fuzz workflow does,
 * leaves no state out. The other plays its half of a plain run whatever they say.
 */
export function statesOf(part: StatesPart, env: SeedVariables = process.env): States {
  if (part === "the other") {
    return { seeds: defaultSeeds(SUITE, STATES).filter((_, i) => i % 2 === 1), half: true, replay: false };
  }
  const { seeds, replay } = suiteSeeds(SUITE, STATES, env);
  if (replay) {
    return { seeds, half: false, replay };
  }
  const half = env.UL_FUZZ_SEED === undefined && env.UL_FUZZ_MULTIPLIER === undefined;
  return { seeds: [AN_OPEN_STAGE_WITH_A_THEOREM, ...(half ? seeds.filter((_, i) => i % 2 === 0) : seeds)], half, replay };
}

/** Holds item 9 against the random states of `part`, and returns the seeds of those it compared. */
export function checkRandomStates(part: StatesPart): readonly number[] {
  const { seeds, half, replay } = statesOf(part);
  const seen: number[] = [];
  let turned = 0;
  let refused = 0;
  const statesWith = new Map<string, number>();
  for (const seed of seeds) {
    const label = `claimant-acts seed=${seed}; replay with UL_FUZZ_SEED=${seed} in test/claimant-acts.test.ts`;
    const state = randomState(new Rng(seed), label);
    const played = play(state);
    const request = state.request(played.engine.stage);
    const acts = played.made.flatMap(({ ofTheClaimant }, i) => (ofTheClaimant ? [i] : []));
    if (seed === AN_OPEN_STAGE_WITH_A_THEOREM) {
      assert.ok(hasAnOpenStageWithATheorem(state, played, request, label), "the generator still draws the case that this seed is here for");
    }
    for (const kind of new Set(acts.map((i) => played.made[i]!.transition.kind))) {
      statesWith.set(kind, (statesWith.get(kind) ?? 0) + 1);
    }
    const found = against(compared(state, played, new Set(acts), request, label), () => (turned += 1));
    refused += verdictOf(played.engine, request) === "admitted" ? 0 : 1;
    if (found !== undefined) {
      const named = acts.map((i) => `${i}${showsAlone(state, i, request, label)}: ${JSON.stringify(played.made[i]?.transition)}`);
      assert.fail(`[${label}] ${found}. The acts taken out:\n${named.join("\n")}`);
    }
    seen.push(seed);
  }
  if (replay) {
    return seen;
  }
  assert.ok(turned > 0 && refused > 0 && refused < seeds.length, "the states reach both answers, and a theorem or a slot closure that supplies what is certain");
  // A small UL_FUZZ_MULTIPLIER need not draw every kind of act.
  for (const [kind, floors] of half || seeds.length > STATES ? Object.entries(STATES_WITH) : []) {
    const floor = half ? floors[part] : floors["the first"] + floors["the other"];
    assert.ok((statesWith.get(kind) ?? 0) >= floor, `at least ${floor} states have an act of the kind ${kind}: ${JSON.stringify(Object.fromEntries(statesWith))}`);
  }
  return seen;
}
