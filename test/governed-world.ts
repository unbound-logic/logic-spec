// The world, the calls and the readers that the tests of the governed facade share
// (test/governed.test.ts and test/governed-entry.test.ts): Σ₀ under four actors of one role each,
// one valid call of every handle method, the facade's members with their arities, and what a run
// shows through the facade's readers.

import assert from "node:assert/strict";
import { type ProofNode } from "../src/deduction.ts";
import { type EngineOptions, type M1RefinementRequest } from "../src/engine.ts";
import { GovernedInquiry } from "../src/governed.ts";
import { guardOf, type GuardId } from "../src/guards.ts";
import { type DataBoundaryConfig, type HandleMethod } from "../src/rights.ts";
import { atom, flip, forall, or, type Item } from "../src/syntax.ts";
import type { TransitionKind } from "../src/transitions.ts";

// ---------------------------------------------------------------------------------------------
// The world of most tests.

export const inv = (handle: string): Item => atom("Invertible", [{ role: "el", handle }]);
export const addId = (handle: string): Item => atom("AddId", [{ role: "el", handle }]);
export const p = (): Item => atom("P");
export const q = (): Item => atom("Q");
export const genR = (): Item => forall("x", "R", inv("x"));
export const genRStar = (): Item => forall("x", "R_star", inv("x"));

/** The four roles, one actor each. */
export const POLICY = { cl: ["claimant"], ob: ["observer"], reg: ["registrar"], ar: ["arbiter"] } as const;
export type Actor = keyof typeof POLICY;

/** Σ₀: ℝ with the handles 0 and 2, K with two cells, and A and B with two candidate meets. */
export function sigma0(): readonly { readonly id: string; readonly config?: DataBoundaryConfig }[] {
  return [
    {
      id: "R",
      config: {
        nativeRelations: ["Invertible", "AddId"],
        handles: [
          { id: "0", criterion: "I_R(add_id)", kind: "structural" },
          { id: "2", criterion: "I_R(2)", kind: "structural" },
        ],
      },
    },
    { id: "K" },
    { id: "K1", config: { parents: ["K"] } },
    { id: "K2", config: { parents: ["K"] } },
    { id: "A" },
    { id: "B" },
    { id: "M1", config: { parents: ["A", "B"] } },
    { id: "M2", config: { parents: ["A", "B"] } },
  ];
}

export function inquiry(options?: EngineOptions): GovernedInquiry<typeof POLICY> {
  return new GovernedInquiry({ policy: POLICY, boundaries: sigma0(), ...(options === undefined ? {} : { options }) });
}

export function world(options?: EngineOptions) {
  const g = inquiry(options);
  return { g, cl: g.handleFor("cl"), ob: g.handleFor("ob"), reg: g.handleFor("reg"), ar: g.handleFor("ar") };
}
export type World = ReturnType<typeof world>;

/** A handle seen without its type: each property a method or undefined. */
export type Untyped = { readonly [method: string]: ((...args: unknown[]) => unknown) | undefined };

export function untyped(handle: object): Untyped {
  return handle as Untyped;
}

/** Call a method of a handle that must carry it. */
export function call(handle: object, method: string, ...args: unknown[]): unknown {
  const run = untyped(handle)[method];
  assert.equal(typeof run, "function", `the handle carries ${method}`);
  return run!(...args);
}

/** The refinement ℝ → ℝ* of the worked example: 0 is excised as the additive identity. */
export function request(): M1RefinementRequest {
  return { fromBoundary: "R", toBoundary: "R_star", originalUniversal: genR(), targetRelation: "Invertible", criterionItem: flip(addId("x")) };
}

/** The honest path up to the refinement: the target, the counterexample, and the separating evidence. */
export function honest(w: World): void {
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
}

/** A checked theorem from the live ground +AddId(0): AddId(0) ∨ Invertible(2). */
export function orIntro(): ProofNode {
  return { kind: "or-intro", witness: { kind: "live-ground", boundary: "R", polarity: "+", item: addId("0") }, side: "left", other: inv("2") };
}

/** The slots whose statuses every comparison reads: every universal of the runs, and the items. */
export function probes(): readonly (readonly [string, Item])[] {
  return [
    ["R", genR()],
    ["R", genRStar()],
    ["R_star", genRStar()],
    ["R", addId("0")],
    ["R", inv("0")],
    ["R", inv("2")],
    ["R", or(addId("0"), inv("2"))],
    ["R", p()],
    ["R", q()],
    ["K", p()],
  ];
}

/** What a run shows through the facade's readers. */
export function observation(g: GovernedInquiry<typeof POLICY>) {
  return {
    log: g.log(),
    statuses: probes().map(([boundary, item]) => outcomeOf(() => g.status(boundary, item))),
    standing: g.standingObligations(),
    provenance: outcomeOf(() => g.narrowingProvenance("R_star", genRStar())),
  };
}

/** The guard and message of the refusal a call throws. */
export function refusal(run: () => unknown): { readonly guard: GuardId | undefined; readonly message: string } {
  try {
    run();
  } catch (error) {
    return { guard: guardOf(error), message: (error as Error).message };
  }
  assert.fail("the call was expected to throw");
}

/** A Proxy whose handler is itself a Proxy, so every trap looked up on it is counted. */
export function recording(): { readonly proxy: object; readonly traps: () => number } {
  let traps = 0;
  const handler = new Proxy({}, {
    get: () => {
      traps += 1;
      return undefined;
    },
  });
  return { proxy: new Proxy({}, handler), traps: () => traps };
}

/** An object whose own accessor counts its calls, then calls run. */
export function getter(run: () => unknown): { readonly value: object; readonly calls: () => number } {
  let calls = 0;
  const value = {
    get x() {
      calls += 1;
      return run();
    },
  };
  return { value, calls: () => calls };
}

/** The argument replaced by a value, or with the value added inside it. */
export function withValue(plain: unknown, value: unknown, nested: boolean): unknown {
  return !nested
    ? value
    : Array.isArray(plain)
      ? [...(plain as unknown[]), value]
      : typeof plain === "object" && plain !== null
        ? { ...plain, extra: value }
        : [plain, value];
}

export const ENTRY_REFUSAL =
  "Only plain data crosses the governed facade: an argument holds something other than undefined, null, a boolean, a number, a string, or a plain object or dense array of these, or nests them more than 1024 deep, or the arguments together hold more than 1048576 objects, keys and characters, counting a shared object again at each place it occurs.";
// ---------------------------------------------------------------------------------------------
// One valid call of every method, from the world above.

export type MethodCase = {
  readonly method: HandleMethod;
  readonly actor: Actor;
  /** The state the call needs, made through the handles. */
  readonly setup: (w: World) => void;
  /** Fresh arguments, all of the method's parameters. */
  readonly args: () => unknown[];
  /** The kind the call logs. */
  readonly logs: TransitionKind;
};

export const CASES: readonly MethodCase[] = [
  { method: "observePositive", actor: "ob", setup: () => {}, args: () => ["R", addId("0"), "zero_is_add_id", undefined], logs: "observe-positive" },
  { method: "observeNegative", actor: "ob", setup: () => {}, args: () => ["R", inv("0"), "zero_no_inv", undefined], logs: "observe-negative" },
  { method: "retract", actor: "ar", setup: (w) => w.ob.observePositive("R", addId("0"), "w"), args: () => ["w"], logs: "retract" },
  { method: "refineBoundary", actor: "cl", setup: honest, args: () => [request()], logs: "refine-boundary" },
  {
    method: "recordTheorem",
    actor: "cl",
    setup: (w) => w.ob.observePositive("R", addId("0"), "zero_is_add_id"),
    args: () => [orIntro(), "t1", undefined],
    logs: "record-theorem",
  },
  { method: "addIncompatibility", actor: "reg", setup: () => {}, args: () => ["R", p(), q(), "c1"], logs: "constrain-incompatibility" },
  { method: "addStructuralCollapse", actor: "reg", setup: () => {}, args: () => ["R", p(), "c2"], logs: "constrain-collapse" },
  { method: "witnessCover", actor: "reg", setup: () => {}, args: () => ["K", ["K1", "K2"], "cv"], logs: "witness-cover" },
  { method: "closeDomain", actor: "reg", setup: () => {}, args: () => ["K", "cd"], logs: "close-domain" },
  {
    method: "closeSlot",
    actor: "reg",
    setup: (w) => {
      honest(w);
      w.cl.refineBoundary(request());
    },
    args: () => ["R_star", genRStar(), "cs"],
    logs: "close-slot",
  },
  { method: "withdraw", actor: "reg", setup: (w) => w.reg.addIncompatibility("R", p(), q(), "c1"), args: () => ["c1"], logs: "withdraw-incompatibility" },
  { method: "declareBoundary", actor: "reg", setup: () => {}, args: () => ["Z", { parents: ["R"], excluded: ["2"] }], logs: "declare-boundary" },
  { method: "declareRefinementTarget", actor: "reg", setup: () => {}, args: () => ["R_star", "R", ["0"]], logs: "declare-boundary" },
  { method: "declareDisjoint", actor: "reg", setup: () => {}, args: () => ["K1", "K2"], logs: "declare-disjointness" },
  { method: "defineMeet", actor: "reg", setup: () => {}, args: () => ["A", "B", "M1"], logs: "declare-meet" },
  { method: "registerCover", actor: "reg", setup: () => {}, args: () => ["K", ["K1", "K2"], "rc"], logs: "declare-cover" },
];

/**
 * Every member of GovernedInquiry with its number of parameters: `satisfies` fails typecheck for a
 * public member that is missing or extra. A facade member takes no default and no rest parameter,
 * since `.length` stops counting at the first of either; a member that needs one changes this table
 * and this comment in the same commit.
 */
export const FACADE_ENTRIES = {
  constructor: 1, handleFor: 1, log: 0, status: 2, standingObligations: 0, narrowingProvenance: 2,
} as const satisfies { readonly [K in keyof GovernedInquiry | "constructor"]: number };
export type FacadeEntry = keyof typeof FACADE_ENTRIES;

/** Fresh valid arguments of each facade member. */
export const FACADE_ARGS: { readonly [K in FacadeEntry]: () => unknown[] } = {
  constructor: () => [{ policy: POLICY, boundaries: sigma0() }],
  handleFor: () => ["cl"],
  log: () => [],
  status: () => ["R", addId("0")],
  standingObligations: () => [],
  narrowingProvenance: () => ["R", genR()],
};

/** Call a member of the facade, or its constructor, with these arguments. */
export function member(g: GovernedInquiry<typeof POLICY>, name: FacadeEntry, args: readonly unknown[]): unknown {
  return name === "constructor" ? Reflect.construct(GovernedInquiry, args) : Reflect.apply(g[name], g, args);
}

/** A world with the case's setup done. */
export function prepared(c: MethodCase): World {
  const w = world();
  c.setup(w);
  return w;
}

export type Outcome = { readonly returned: unknown; readonly guard: GuardId | undefined } | { readonly thrown: string; readonly guard: GuardId | undefined };

export function outcomeOf(run: () => unknown): Outcome {
  try {
    const returned = run();
    return { returned, guard: guardOf(returned) };
  } catch (error) {
    return { thrown: (error as Error).message, guard: guardOf(error) };
  }
}
