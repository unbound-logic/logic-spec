/**
 * Seeded random states for comparing the reference kernel (src/engine.ts) with the clean-room
 * oracle of the evaluation program Π(Σ) (test/differential.test.ts), and for comparing the
 * oracle's ground programs with the Lean evaluator (test/formal/lean-wfs.ts). Both read the same
 * suites, so a seed names the same state in each.
 *
 * Each seeded state uses the boundaries B, B1 ⊑ B and B2 ⊑ B (plus ⊤_B) in a random topology
 * (a diamond with B12 ⊑ B1, B2, an ambiguous diamond with a second maximal common sub-boundary
 * B12b, siblings of unknown overlap, or declared disjoint siblings),
 * sometimes with an unrelated C, a sub-boundary X ⊑ B whose overlap with B1 and B2 is declared
 * disjoint, settled by a registered common sub-boundary, or left unknown, and a nested D1 ⊑ B1.
 * States carry monotone random handle sets, positive and negative observations (some later
 * retracted), conditionals, incompatibilities, congruences, structural collapses, covers that
 * the topology may leave valid, unverified or invalid (core.md §2 item 5), domain closures, slot
 * closures, and a Withdraw of some constraint (item 7), with queries built from atoms, `∧`, `∨`, `~`, `→` and
 * quantifiers over closed and unclosed domains. The states of UNDETERMINED_SUITE also plant
 * negation cycles, so that most of their well-founded models are three-valued.
 *
 * UL_FUZZ_MULTIPLIER scales the number of states; UL_FUZZ_SEED replays a single state.
 */

import assert from "node:assert/strict";
import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  and,
  atom,
  bottom,
  collectHandles,
  equiv,
  exists,
  flip,
  forall,
  implies,
  or,
  refl,
  substituteHandle,
  type Item,
  type Polarity,
} from "../src/syntax.ts";
import type { PiCollapse, PiIncompatibility, PiObservation } from "./oracle/pi-sigma.ts";

export class Rng {
  #state: number;

  constructor(seed: number) {
    this.#state = seed >>> 0;
  }

  next(): number {
    this.#state = (this.#state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(this.#state ^ (this.#state >>> 15), 1 | this.#state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }

  int(min: number, max: number): number {
    return min + Math.floor(this.next() * (max - min + 1));
  }

  bool(p = 0.5): boolean {
    return this.next() < p;
  }

  pick<T>(items: readonly T[]): T {
    const picked = items[this.int(0, items.length - 1)];
    if (picked === undefined) {
      throw new Error("Rng.pick called on an empty array.");
    }
    return picked;
  }

  subset<T>(items: readonly T[], p: number): T[] {
    return items.filter(() => this.bool(p));
  }
}

/** Seeds for one suite; a single UL_FUZZ_SEED replaces them, UL_FUZZ_MULTIPLIER scales them. */
export function suiteSeeds(suiteId: number, defaultCount: number): { readonly seeds: number[]; readonly replay: boolean } {
  const seedEnv = process.env.UL_FUZZ_SEED;
  if (seedEnv !== undefined && seedEnv.trim() !== "") {
    const parsed = Number.parseInt(seedEnv.trim(), 10);
    if (!Number.isNaN(parsed)) {
      return { seeds: [parsed >>> 0], replay: true };
    }
  }
  let mult = 1;
  const multEnv = process.env.UL_FUZZ_MULTIPLIER;
  if (multEnv !== undefined && multEnv.trim() !== "") {
    const parsed = Number.parseFloat(multEnv.trim());
    if (Number.isFinite(parsed) && parsed > 0) {
      mult = parsed;
    }
  }
  return { seeds: defaultSeeds(suiteId, Math.max(1, Math.round(defaultCount * mult))), replay: false };
}

/** The first `count` seeds of a suite, whatever UL_FUZZ_SEED and UL_FUZZ_MULTIPLIER say. */
export function defaultSeeds(suiteId: number, count: number): number[] {
  const seeds: number[] = [];
  for (let i = 0; i < count; i++) {
    seeds.push((Math.imul(suiteId + 101, 0x9e3779b1) ^ Math.imul(i + 1, 0x85ebca6b)) >>> 0);
  }
  return seeds;
}

const HANDLES = ["a", "b", "c"] as const;
const NULLARY = ["X0", "X1", "X2", "X3"] as const;

export type Profile = {
  /** Probability that an observation is a conditional. */
  readonly conditional: number;
  /** Number of incompatibilities. */
  readonly incompatibilities: readonly [number, number];
  /** Probability that a domain is closed. */
  readonly closure: number;
  /** Probability that a query is a quantifier. */
  readonly quantifier: number;
  /** Probability of a domain sweep: one polarity observed for every handle of a domain. */
  readonly sweep: number;
  /** Probability that a state retracts one or two of its observations. */
  readonly retraction: number;
  /** Probability that a state withdraws one of its constraints. */
  readonly withdrawal: number;
  /**
   * The names a quantifier's variable is drawn from, so that items of one state spell bound
   * variables differently (audit-alpha-equivalent-items). With it a state also observes one
   * quantified item in two spellings and queries an observed item in another. Without it every
   * variable is `x` and no draw is made, so the states of the profiles below stay as they were.
   */
  readonly variables?: readonly string[];
  /**
   * The range of the number of negation cycles a state plants: structures in which the Live
   * record of a slot depends, through `not obs`, on a collision its own consequences can produce,
   * so that the well-founded model of Π(Σ) leaves atoms undefined and records Undetermined
   * (core.md §5 item 14). Without it no cycle is planted and no draw is made, so the states of the
   * profiles below stay as they were.
   */
  readonly cycles?: readonly [number, number];
  /**
   * The probability that a state also plants a query that would close a negative cycle through the
   * slots of Σ unless queries are evaluated above Σ (audit-query-conservativity-cycles): repro-query-changes-sigma-slot's
   * shape without its theorem. It is drawn after everything else, so a state that does not plant it
   * is the state drawn without it.
   */
  readonly queryCycle?: number;
  /**
   * The probability that a state edits its boundary system after the inquiry started, each edit a
   * Declare the engine logs (core.md §2): a boundary `Y` below `B`, sometimes declared disjoint
   * from `B2`, the meet `B1 ⊓ B2` registered and sometimes replaced in a diamond, and a cover of
   * `B`. It is drawn after everything else, so a state that draws none is the state drawn without it.
   */
  readonly declares?: number;
  /**
   * The probability that a state closes one slot (core.md §2 item 7): a universal of its queries or
   * observations, respelled when the profile draws variables, or `∀(x : D) P(x)` over a random
   * boundary when it has none. It is drawn after everything else, so a state that draws none is the
   * state drawn without it.
   */
  readonly slotClosure?: number;
};

export const GENERAL: Profile = { conditional: 0.3, incompatibilities: [0, 2], closure: 0.4, quantifier: 0.3, sweep: 0.2, retraction: 0.4, withdrawal: 0.35 };
export const CONFLICTS: Profile = { conditional: 0.5, incompatibilities: [1, 3], closure: 0.3, quantifier: 0.15, sweep: 0.1, retraction: 0.4, withdrawal: 0.25 };
export const QUANTIFIERS: Profile = { conditional: 0.2, incompatibilities: [0, 1], closure: 0.6, quantifier: 0.7, sweep: 0.6, retraction: 0.3, withdrawal: 0.35, slotClosure: 0.5 };
/** QUANTIFIERS with variables drawn from x and y, so states hold spellings of one item. */
export const ALPHA_VARIANTS: Profile = { ...QUANTIFIERS, variables: ["x", "y"] };
/**
 * States that plant one to three negation cycles each, so most models are three-valued, and some of
 * them a query that would close one through Σ.
 */
export const UNDETERMINED: Profile = { ...CONFLICTS, incompatibilities: [0, 2], cycles: [1, 3], queryCycle: 0.3 };
/** GENERAL with Declares after the inquiry started. */
export const DECLARING: Profile = { ...GENERAL, declares: 0.8 };

export type RandomState = {
  readonly boundaries: BoundarySystem;
  readonly engine: InquiryEngine;
  readonly observations: PiObservation[];
  readonly incompatibilities: PiIncompatibility[];
  readonly collapses: PiCollapse[];
  readonly closedDomains: string[];
  /** The universals of the slot closures in force, each over its own domain. */
  readonly closedSlots: Item[];
  readonly queries: Item[];
  /** Items of past transitions no longer in force: retracted observations, withdrawn constraints. */
  readonly historyItems: Item[];
  /** The kind of the constraint withdrawn, if any. */
  readonly withdrawn: string | undefined;
  readonly ambiguous: boolean;
  /** Whether the state planted a query that would close a negative cycle through Σ. */
  readonly queryCycle: boolean;
};

function handleSpec(id: string): HandleSpec {
  return { id, criterion: `I(${id})`, kind: "structural" };
}

/** The handles an item names outside the quantifiers that bind them. */
export function freeHandles(item: Item, bound: ReadonlySet<string>, out: Set<string>): void {
  switch (item.kind) {
    case "atom":
      for (const r of item.roles) {
        if (!bound.has(r.handle)) {
          out.add(r.handle);
        }
      }
      return;
    case "equiv":
      for (const h of [item.left, item.right]) {
        if (!bound.has(h)) {
          out.add(h);
        }
      }
      return;
    case "flip":
      freeHandles(item.inner, bound, out);
      return;
    case "and":
    case "or":
      freeHandles(item.left, bound, out);
      freeHandles(item.right, bound, out);
      return;
    case "implies":
      freeHandles(item.antecedent, bound, out);
      freeHandles(item.consequent, bound, out);
      return;
    case "forall":
    case "exists": {
      const inner = new Set(bound).add(item.variable);
      freeHandles(item.body, inner, out);
      if (item.domainConstraint !== undefined) {
        freeHandles(item.domainConstraint, inner, out);
      }
      return;
    }
    default:
      return;
  }
}

/**
 * The item with each quantifier's variable renamed to another of `names` that is not free in its
 * scope, where there is one: another spelling of the same item (audit-alpha-equivalent-items).
 */
function respelled(item: Item, names: readonly string[], rng: Rng): Item {
  switch (item.kind) {
    case "flip":
      return flip(respelled(item.inner, names, rng));
    case "and":
      return and(respelled(item.left, names, rng), respelled(item.right, names, rng));
    case "or":
      return or(respelled(item.left, names, rng), respelled(item.right, names, rng));
    case "implies":
      return implies(respelled(item.antecedent, names, rng), respelled(item.consequent, names, rng));
    case "forall":
    case "exists": {
      const free = new Set<string>();
      freeHandles(item.body, new Set(), free);
      if (item.domainConstraint !== undefined) {
        freeHandles(item.domainConstraint, new Set(), free);
      }
      const others = names.filter((n) => n !== item.variable && !free.has(n));
      const name = others.length > 0 ? rng.pick(others) : item.variable;
      const rename = (part: Item): Item => respelled(substituteHandle(part, item.variable, name), names, rng);
      const body = rename(item.body);
      const constraint = item.domainConstraint === undefined ? undefined : rename(item.domainConstraint);
      return item.kind === "forall" ? forall(name, item.domain, body, constraint) : exists(name, item.domain, body, constraint);
    }
    default:
      return item;
  }
}

/** Build a random state through the kernel's inquiry transitions, recording it for the oracle. */
export function randomState(rng: Rng, profile: Profile): RandomState {
  const bs = new BoundarySystem();
  const domB = rng.subset(HANDLES, 0.75);
  const domB1 = rng.subset(domB, 0.7);
  const domB2 = rng.subset(domB, 0.7);
  const domB12 = rng.subset(
    domB1.filter((h) => domB2.includes(h)),
    0.7,
  );
  bs.defineBoundary("B", { nativeRelations: ["P", "Q", "R"], handles: domB.map(handleSpec) });
  bs.defineBoundary("B1", { parents: ["B"], handles: domB1.map(handleSpec) });
  bs.defineBoundary("B2", { parents: ["B"], handles: domB2.map(handleSpec) });
  // Random topology (core.md §2 item 4): the diamond with a registered common sub-boundary B12,
  // siblings B1 and B2 whose overlap is unknown, or siblings declared disjoint; and sometimes an
  // unrelated top-level boundary C, whose overlap with the B family is unknown.
  const topology = rng.pick(["diamond", "ambiguous-diamond", "unknown-siblings", "disjoint-siblings"] as const);
  const names: string[] = ["B", "B1", "B2"];
  if (topology === "diamond" || topology === "ambiguous-diamond") {
    bs.defineBoundary("B12", { parents: ["B1", "B2"], handles: domB12.map(handleSpec) });
    names.push("B12");
  }
  if (topology === "ambiguous-diamond") {
    // A second maximal common sub-boundary makes B1 ⊓ B2 ambiguous (core.md §2 item 4).
    bs.defineBoundary("B12b", { parents: ["B1", "B2"], handles: domB12.map(handleSpec) });
    names.push("B12b");
  } else if (topology === "disjoint-siblings") {
    bs.declareDisjoint("B1", "B2");
  }
  if (rng.bool(0.5)) {
    bs.defineBoundary("C", { nativeRelations: ["P", "Q", "R"], handles: rng.subset(HANDLES, 0.7).map(handleSpec) });
    names.push("C");
  }
  // Cover stress (item 5): a nested cell D1 ⊑ B1, and a sub-boundary X ⊑ B whose overlap with each
  // of B1, B2 (and D1) is declared disjoint, settled by a registered common sub-boundary, or left
  // unknown, so that covers of B and B1 come out valid, unverified or invalid.
  if (rng.bool(0.35)) {
    bs.defineBoundary("D1", { parents: ["B1"], handles: rng.subset(domB1, 0.7).map(handleSpec) });
    names.push("D1");
  }
  if (rng.bool(0.5)) {
    const domX = rng.subset(domB, 0.7);
    bs.defineBoundary("X", { parents: ["B"], handles: domX.map(handleSpec) });
    names.push("X");
    for (const cell of ["B1", "B2"] as const) {
      const r = rng.next();
      if (r < 0.4) {
        bs.declareDisjoint("X", cell);
      } else if (r < 0.65) {
        bs.defineBoundary(`X${cell}`, { parents: ["X", cell] });
        names.push(`X${cell}`);
        if (rng.bool(0.5)) {
          bs.defineMeet("X", cell, `X${cell}`);
        }
      }
    }
    if (names.includes("D1") && rng.bool(0.4) && bs.meetStatus("X", "D1").kind === "unknown") {
      bs.declareDisjoint("X", "D1");
    }
  }

  // Half of the ambiguous states track no implication, so no rule needs the ambiguous meet.
  const implicationFree = topology === "ambiguous-diamond" && rng.bool(0.5);

  const engine = new InquiryEngine(bs);
  const coverIds: string[] = [];
  if (rng.bool(0.45)) {
    coverIds.push(engine.witnessCover("B", ["B1", "B2"]));
  }
  if (names.includes("B12") && rng.bool(0.2)) {
    coverIds.push(engine.witnessCover("B1", ["B12"]));
  }
  if (names.includes("D1") && rng.bool(0.5)) {
    coverIds.push(engine.witnessCover("B1", ["D1"]));
  }

  const handle = (): string => rng.pick(HANDLES);
  const boundary = (): string => rng.pick(names);
  const unary = (relation: "P" | "Q", h: string): Item => atom(relation, [{ role: "arg", handle: h }]);
  const baseAtom = (): Item => {
    const k = rng.int(0, 9);
    if (k < 4) {
      return atom(rng.pick(NULLARY));
    }
    if (k < 8) {
      return unary(rng.pick(["P", "Q"] as const), handle());
    }
    if (k < 9) {
      return atom("R", [
        { role: "from", handle: handle() },
        { role: "to", handle: handle() },
      ]);
    }
    return equiv(rng.pick(["B", "B1"] as const), handle(), handle());
  };
  const quantifier = (depth: number): Item => {
    const v = profile.variables === undefined ? "x" : rng.pick(profile.variables);
    // ⊤_B ranges over every declared handle (audit-top-domain-quantifiers).
    const domain = rng.bool(0.15) ? TOP_BOUNDARY : boundary();
    const body =
      !implicationFree && depth > 0 && rng.bool(0.3)
        ? implies(unary("P", v), unary("Q", v))
        : rng.bool(0.25)
          ? flip(unary(rng.pick(["P", "Q"] as const), v))
          : unary(rng.pick(["P", "Q"] as const), v);
    const constraint = rng.bool(0.35) ? (rng.bool(0.5) ? unary("Q", v) : flip(unary("Q", v))) : undefined;
    return rng.bool(0.5) ? forall(v, domain, body, constraint) : exists(v, domain, body, constraint);
  };
  const compound = (depth: number): Item => {
    if (depth <= 0) {
      return baseAtom();
    }
    if (rng.bool(profile.quantifier * 0.5)) {
      return quantifier(depth);
    }
    switch (rng.int(0, 5)) {
      case 0:
        return flip(compound(depth - 1));
      case 1:
        return and(compound(depth - 1), compound(depth - 1));
      case 2:
        return or(compound(depth - 1), compound(depth - 1));
      case 3:
        return implicationFree
          ? baseAtom()
          : implies(compound(depth - 1), rng.bool(0.15) ? bottom() : compound(depth - 1));
      default:
        return baseAtom();
    }
  };

  const observed: { readonly id: string; readonly observation: PiObservation }[] = [];
  let next = 0;
  // Observations are many-sorted (core.md §2 item 6): a handle outside Dom(b) is replaced by a
  // handle of Dom(b), or, when Dom(b) is empty, the item by a nullary atom. Dom(⊤_B) is the union
  // of the declared domains.
  const sorted = (b: string, item: Item): Item => {
    const domain = bs.handlesOf(b).map((h) => h.id);
    let out = item;
    for (const h of collectHandles(item)) {
      if (!domain.includes(h)) {
        if (domain.length === 0) {
          return atom(rng.pick(NULLARY));
        }
        out = substituteHandle(out, h, rng.pick(domain));
      }
    }
    return out;
  };
  const observe = (b: string, polarity: Polarity, raw: Item): void => {
    next += 1;
    const id = `w${next}`;
    const item = sorted(b, raw);
    if (polarity === "+") {
      engine.observePositive(b, item, id);
    } else {
      engine.observeNegative(b, item, id);
    }
    observed.push({ id, observation: { boundary: b, polarity, item } });
  };

  const observationCount = rng.int(2, 7);
  for (let i = 0; i < observationCount; i++) {
    const item = !implicationFree && rng.bool(profile.conditional)
      ? implies(baseAtom(), rng.bool(0.1) ? bottom() : baseAtom())
      : rng.bool(0.2)
        ? compound(1)
        : baseAtom();
    const polarity: Polarity = item.kind === "bottom" ? "-" : rng.bool(0.6) ? "+" : "-";
    observe(rng.bool(0.1) ? TOP_BOUNDARY : boundary(), polarity, item);
  }
  // Two spellings of one item (audit-alpha-equivalent-items): a quantified item observed, then
  // observed again with its variables renamed, on the same boundary or another, with either
  // polarity. Drawn only when the profile names variables, so other suites keep their states.
  if (profile.variables !== undefined) {
    const at = boundary();
    const item = quantifier(1);
    observe(at, rng.bool(0.6) ? "+" : "-", item);
    observe(rng.bool(0.6) ? at : boundary(), rng.bool(0.5) ? "+" : "-", respelled(item, profile.variables, rng));
  }
  // Negation cycles (item 14): a Live record whose consequences can put its own slot, or a slot
  // below it, in Collision, which obstructs it. Each cycle sits at a boundary S: its records are
  // observed at S or above it, so downward heredity brings them to S, and its items name only
  // nullary atoms and handles of Dom(S), which every boundary above S also has, so `sorted`
  // leaves them as drawn. Drawn only when the profile asks for cycles, so other suites keep their
  // states. The incompatibilities they need are registered with the random ones below.
  const plantedIncompatibilities: PiIncompatibility[] = [];
  if (profile.cycles !== undefined) {
    const count = rng.int(profile.cycles[0], profile.cycles[1]);
    for (let i = 0; i < count; i++) {
      const s = boundary();
      const above = [...names, TOP_BOUNDARY].filter((u) => bs.refines(s, u));
      const pool: Item[] = [
        ...NULLARY.map((n) => atom(n)),
        ...bs.handlesOf(s).flatMap((h) => [unary("P", h.id), unary("Q", h.id)]),
      ];
      const a = rng.pick(pool);
      // A positive record of A, observed as +A or as -(~A), which polarity flip turns into +A.
      const positive = (item: Item): void => {
        if (rng.bool(0.25)) {
          observe(rng.pick(above), "-", flip(item));
        } else {
          observe(rng.pick(above), "+", item);
        }
      };
      const kinds = implicationFree
        ? (["mutual", "self", "conjunction"] as const)
        : (["mutual", "self", "conjunction", "impossible", "self-refuting"] as const);
      switch (rng.pick(kinds)) {
        case "mutual": {
          // +A, +C and A ⊥_K C with S ⊑ K: each Live record excludes the other's item, an even loop.
          const c = rng.pick(pool.filter((x) => x !== a));
          positive(a);
          positive(c);
          const [left, right] = rng.bool(0.5) ? [a, c] : [c, a];
          plantedIncompatibilities.push({ boundary: rng.pick(above), left, right });
          break;
        }
        case "self":
          // +A and A ⊥_K A with S ⊑ K: the Live record excludes its own item, an odd loop.
          positive(a);
          plantedIncompatibilities.push({ boundary: rng.pick(above), left: a, right: a });
          break;
        case "conjunction":
          // +(A ∧ ~A): ∧E grounds +A and +~A, polarity flip turns +~A into -A, and ∧ exclusion
          // turns -A into -(A ∧ ~A), so the Live record collides with its own exclusion.
          observe(rng.pick(above), "+", rng.bool(0.5) ? and(a, flip(a)) : and(flip(a), a));
          break;
        case "impossible":
          // +A and +(A → ⊥): imposs-excl excludes A from Live (A → ⊥), and Counterexample excludes
          // A → ⊥ from Live A and the structural (S, -, ⊥), an even loop.
          positive(a);
          observe(rng.pick(above), "+", implies(a, bottom()));
          break;
        case "self-refuting": {
          // +A and +(A → ~A) on one boundary: Scoped Cut grounds +~A, polarity flip -A, an odd loop.
          const at = rng.pick(above);
          observe(at, "+", a);
          observe(at, "+", implies(a, flip(a)));
          break;
        }
      }
    }
  }
  if (rng.bool(0.25)) {
    observe(rng.pick(["B", "B1"] as const), "+", equiv("B", handle(), handle()));
  }
  // Domain sweep: enumerative quantifier rules see every handle covered, and an opposite record
  // planted on some boundary can leave a swept record present but not Live.
  if (rng.bool(profile.sweep)) {
    const domain = boundary();
    const relation = rng.pick(["P", "Q"] as const);
    const polarity: Polarity = rng.bool(0.5) ? "+" : "-";
    const at = rng.bool(0.5) ? domain : "B";
    const swept = bs.handlesOf(domain).map((h) => h.id);
    for (const h of swept) {
      observe(at, polarity, unary(relation, h));
    }
    if (swept.length > 0 && rng.bool(0.5)) {
      observe(boundary(), polarity === "+" ? "-" : "+", unary(relation, rng.pick(swept)));
    }
  }

  // Retract: the record goes, the item stays tracked (item 14).
  const historyItems: Item[] = [];
  const retractCount = rng.bool(profile.retraction) ? rng.int(1, 2) : 0;
  for (let i = 0; i < retractCount && observed.length > 0; i++) {
    const [gone] = observed.splice(rng.int(0, observed.length - 1), 1);
    if (gone !== undefined) {
      assert.equal(engine.retract(gone.id), true);
      historyItems.push(gone.observation.item);
    }
  }
  const observations = observed.map((o) => o.observation);

  const incompatibilities: (PiIncompatibility & { readonly id: string })[] = [];
  const incompatibilityCount = rng.int(profile.incompatibilities[0], profile.incompatibilities[1]);
  for (let i = 0; i < incompatibilityCount; i++) {
    // Constraints name only handles of Dom(⊤_B) (audit-constraint-foreign-handles).
    const c = { boundary: boundary(), left: sorted(TOP_BOUNDARY, baseAtom()), right: sorted(TOP_BOUNDARY, baseAtom()) };
    incompatibilities.push({ ...c, id: engine.addIncompatibility(c.boundary, c.left, c.right) });
  }
  for (const c of plantedIncompatibilities) {
    incompatibilities.push({ ...c, id: engine.addIncompatibility(c.boundary, c.left, c.right) });
  }

  const collapses: (PiCollapse & { readonly id: string })[] = [];
  if (!implicationFree && rng.bool(0.2)) {
    const c = { boundary: boundary(), item: sorted(TOP_BOUNDARY, baseAtom()) };
    collapses.push({ ...c, id: engine.addStructuralCollapse(c.boundary, c.item) });
  }

  const closures: { readonly domain: string; readonly id: string }[] = [];
  for (const d of [...names, TOP_BOUNDARY]) {
    if (rng.bool(profile.closure)) {
      closures.push({ domain: d, id: engine.closeDomain(d) });
    }
  }

  // Withdraw (item 7): the constraint leaves C_B, and the items it named stay tracked (item 14).
  // A withdrawn cover leaves the shared boundary system, which the oracle reads as well.
  let withdrawn: string | undefined;
  const candidates = [
    ...incompatibilities.map((c) => ({ kind: "incompatibility", id: c.id })),
    ...collapses.map((c) => ({ kind: "collapse", id: c.id })),
    ...closures.map((c) => ({ kind: "closure", id: c.id })),
    ...coverIds.map((id) => ({ kind: "cover", id })),
  ];
  if (candidates.length > 0 && rng.bool(profile.withdrawal)) {
    const gone = rng.pick(candidates);
    assert.equal(engine.withdraw(gone.id), true);
    withdrawn = gone.kind;
    const inc = incompatibilities.findIndex((c) => c.id === gone.id);
    if (inc >= 0) {
      const [c] = incompatibilities.splice(inc, 1);
      if (c !== undefined) {
        historyItems.push(c.left, c.right);
      }
    }
    const col = collapses.findIndex((c) => c.id === gone.id);
    if (col >= 0) {
      const [c] = collapses.splice(col, 1);
      if (c !== undefined) {
        historyItems.push(c.item, implies(c.item, bottom()));
      }
    }
    const clo = closures.findIndex((c) => c.id === gone.id);
    if (clo >= 0) {
      closures.splice(clo, 1);
    }
  }
  const closedDomains = closures.map((c) => c.domain);

  const queries: Item[] = [];
  const queryCount = rng.int(2, 6);
  for (let i = 0; i < queryCount; i++) {
    queries.push(rng.bool(profile.quantifier) ? quantifier(1) : compound(rng.int(1, 2)));
  }
  // A query that spells an observed item with other variables.
  if (profile.variables !== undefined && observations.length > 0) {
    queries.push(respelled(rng.pick(observations).item, profile.variables, rng));
  }

  // repro-query-changes-sigma-slot without its theorem (audit-query-conservativity-cycles): on a boundary S with a handle w,
  // +P(w), +(P(w) → Q(w)) and -Q(w), +Q(v) at every other handle v of Dom(S), the closure of S, and
  // the query ∀(x : S ⊓ [~Q(x)]) ~P(x). Live +P(w) grounds +Q(w), so ~Q(w) is excluded and the
  // universal holds vacuously at w and through +Q(v) at each v; ∀E at w then needs ~Q(w) grounded,
  // and flip-elim takes its ~P(w) to -P(w). Evaluated with the query, as one stratum, the cycle
  // stays undefined and (S, P(w)) reads Collision; above Σ, the query supplies nothing to it.
  let queryCycle = false;
  const planted = names.filter((n) => bs.handlesOf(n).length > 0);
  if (profile.queryCycle !== undefined && planted.length > 0 && rng.bool(profile.queryCycle)) {
    queryCycle = true;
    const s = rng.pick(planted);
    const domain = bs.handlesOf(s).map((h) => h.id);
    const w = rng.pick(domain);
    const plant = (polarity: Polarity, item: Item): void => {
      next += 1;
      const id = `w${next}`;
      if (polarity === "+") {
        engine.observePositive(s, item, id);
      } else {
        engine.observeNegative(s, item, id);
      }
      observations.push({ boundary: s, polarity, item });
    };
    plant("+", unary("P", w));
    plant("+", implies(unary("P", w), unary("Q", w)));
    plant("-", unary("Q", w));
    for (const v of domain.filter((v) => v !== w)) {
      plant("+", unary("Q", v));
    }
    if (!closedDomains.includes(s)) {
      engine.closeDomain(s);
      closedDomains.push(s);
    }
    queries.push(forall("x", s, flip(unary("P", "x")), flip(unary("Q", "x"))));
  }
  if (profile.declares !== undefined && rng.bool(profile.declares)) {
    declareLater(rng, bs, engine, topology, domB12);
  }
  const closedSlots: Item[] = [];
  if (profile.slotClosure !== undefined && rng.bool(profile.slotClosure)) {
    const universals = [...queries, ...observations.map((o) => o.item)].filter((u) => u.kind === "forall");
    const base = universals.length > 0 && rng.bool(0.85) ? rng.pick(universals) : forall("x", boundary(), unary("P", "x"));
    const slot = profile.variables !== undefined && rng.bool(0.5) ? respelled(base, profile.variables, rng) : base;
    if (slot.kind === "forall") {
      engine.closeSlot(slot.domain, slot);
      closedSlots.push(slot);
    }
  }

  return {
    boundaries: bs,
    engine,
    observations,
    incompatibilities,
    collapses,
    closedDomains,
    closedSlots,
    queries,
    historyItems,
    withdrawn,
    ambiguous: topology === "ambiguous-diamond",
    queryCycle,
  };
}

/**
 * The Declares of `Profile.declares`: `Y ⊑ B` on a random part of `Dom(B)`, sometimes disjoint from
 * `B2`; in a diamond, `B1 ⊓ B2 = B12` registered, and sometimes replaced by `B12c`, a second common
 * sub-boundary with the same handles, declared under the registered meet so that no meet is
 * ambiguous; and, outside the ambiguous diamond, a cover of `B`. Reading the stage logs them.
 */
function declareLater(rng: Rng, bs: BoundarySystem, engine: InquiryEngine, topology: string, domB12: readonly string[]): void {
  bs.defineBoundary("Y", { parents: ["B"], handles: rng.subset(bs.handlesOf("B").map((h) => h.id), 0.7).map(handleSpec) });
  if (topology !== "disjoint-siblings" && rng.bool(0.5)) {
    bs.declareDisjoint("Y", "B2");
  }
  if (topology === "diamond" && rng.bool(0.7)) {
    bs.defineMeet("B1", "B2", "B12");
    if (rng.bool(0.6)) {
      bs.defineBoundary("B12c", { parents: ["B1", "B2"], handles: domB12.map(handleSpec) });
      bs.defineMeet("B1", "B2", "B12c");
    }
  }
  if (topology !== "ambiguous-diamond" && rng.bool(0.6)) {
    bs.registerCover("B", ["B1", "Y"]);
  }
  void engine.stage;
}

/**
 * Queries that name `name`, a boundary outside 𝔅(Σ), one for each kind of reference that item 14
 * refuses (audit-undeclared-boundary-queries): the subscript of `≈`, the domain of a
 * universal and of an existential, a domain constraint, the boundary of a reflection, and a
 * boundary inside a reflection's judgment. Each is set inside zero to two compounds drawn from the
 * items the state observes, `~` and quantifiers over declared boundaries, so the name sits at a
 * random depth.
 */
export function undeclaredBoundaryQueries(rng: Rng, state: RandomState, name = "Undeclared"): Item[] {
  const declared = [...state.boundaries.nonEmptyBoundaries()];
  assert.ok(!declared.includes(name), `the boundary ${name} is not declared`);
  const handles = state.boundaries.handlesOf(TOP_BOUNDARY).map((h) => h.id);
  const p = (term: string): Item => atom("P", [{ role: "arg", handle: term }]);
  const items = state.observations.map((o) => o.item);
  const other = (): Item => (items.length > 0 ? rng.pick(items) : atom(rng.pick(NULLARY)));
  const wrap = (item: Item, depth: number): Item => {
    if (depth === 0) {
      return item;
    }
    const inner = wrap(item, depth - 1);
    switch (rng.int(0, 5)) {
      case 0:
        return flip(inner);
      case 1:
        return and(other(), inner);
      case 2:
        return or(inner, other());
      case 3:
        return implies(other(), inner);
      case 4:
        return implies(inner, other());
      default:
        return rng.bool() ? exists("z", rng.pick(declared), inner) : forall("z", rng.pick(declared), inner);
    }
  };
  const planted: Item[] = [
    handles.length > 0 ? equiv(name, rng.pick(handles), rng.pick(handles)) : exists("x", TOP_BOUNDARY, equiv(name, "x", "x")),
    forall("x", name, p("x")),
    exists("x", name, p("x")),
    forall("x", rng.pick(declared), p("x"), equiv(name, "x", "x")),
    refl(1, name, rng.pick(["+", "-"] as const), other(), 0),
    refl(1, rng.pick(declared), "+", exists("x", name, p("x")), 0),
  ];
  return planted.map((item) => wrap(item, rng.int(0, 2)));
}

/** A suite of seeded states: its seeds derive from `id`, `count` of them unless scaled. */
export type Suite = {
  readonly id: number;
  readonly name: string;
  readonly count: number;
  readonly profile: Profile;
};

export const SUITES: { readonly general: Suite; readonly conflicts: Suite; readonly quantifiers: Suite } = {
  general: { id: 1, name: "general", count: 120, profile: GENERAL },
  conflicts: { id: 2, name: "conflicts", count: 100, profile: CONFLICTS },
  quantifiers: { id: 3, name: "quantifiers", count: 100, profile: QUANTIFIERS },
};

/**
 * States whose items spell bound variables differently (audit-alpha-equivalent-items). Kept out
 * of SUITES so that their figures stay comparable; the Lean comparison (test/formal/) runs this
 * suite after SUITES and reports and checks it on its own.
 */
export const ALPHA_SUITE: Suite = { id: 4, name: "alpha-variants", count: 100, profile: ALPHA_VARIANTS };

/**
 * States that plant negation cycles, so that most well-founded models are three-valued and many
 * records Undetermined; in SUITES only a few states are. The Lean comparison (test/formal/) runs
 * it after SUITES and reports and checks it on its own, so its figures for SUITES stay comparable
 * with earlier runs.
 */
export const UNDETERMINED_SUITE: Suite = { id: 5, name: "undetermined", count: 100, profile: UNDETERMINED };

/**
 * States that Declare a boundary, a disjointness, a meet (sometimes replacing it) and a cover after
 * the inquiry started. Kept out of SUITES so that their seeds keep their states;
 * test/generator-coverage.test.ts reads their transition kinds.
 */
export const DECLARING_SUITE: Suite = { id: 49, name: "declaring", count: 10, profile: DECLARING };

/**
 * The ten states of v0.6.0's generator that broke query conservativity at UL_FUZZ_MULTIPLIER=100
 * (audit-query-conservativity-cycles), by suite: each holds a query that closes a negative cycle
 * through the slots of Σ unless queries are evaluated above Σ. Replay them with the suite's profile
 * and `queryCycle: 0`, as v0.6.0 drew them, without the shape the undetermined suite now plants.
 */
export const QUERY_CONSERVATIVITY_SEEDS: readonly { readonly suite: Suite; readonly seeds: readonly number[] }[] = [
  { suite: ALPHA_SUITE, seeds: [1028444471, 1856376480, 2726716579, 2821141722, 3452144363, 4100213937] },
  { suite: SUITES.quantifiers, seeds: [678022676] },
  { suite: UNDETERMINED_SUITE, seeds: [1706804182, 3550124379, 3956344830] },
];
