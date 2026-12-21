// The transition rights and the governed facade (docs/records/2026-12-19-transition-rights.md).
// The tables of src/rights.ts are checked against the record, and every refusal they imply is
// generated from them: a method of a kind the actor's roles do not hold is absent from its handle,
// and a call that would make such a kind is refused at the gate. The handle binds its actor in a
// closure, so no `this`, wrapper or `actor` property changes who acts. Only plain data crosses the
// facade: anything but plain data is refused before the gate, and no getter runs, and no trap of a
// Proxy that is an argument or is nested in one, and no argument or returned object stays shared
// with the kernel, which the per-method tests below show against a control run and the walk over
// every returned value. A random differential runs the same calls through the handles and through
// the bare engine and compares every answer, refusal and stage.

import assert from "node:assert/strict";
import { test } from "node:test";
import { types } from "node:util";
import vm from "node:vm";
import { BoundarySystem, TOP_BOUNDARY, type BoundaryConfig } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { EvaluationSnapshot, InquiryEngine, type EngineOptions, type M1RefinementRequest, type NarrowingProvenanceEntry } from "../src/engine.ts";
import { GovernedInquiry, type ActorLogEntry } from "../src/governed.ts";
import { GUARD_IDS, GuardError, guardOf, type GuardId } from "../src/guards.ts";
import { MAX_SIZE, plainArguments } from "../src/plain-data.ts";
import {
  DATA_GUARD,
  GATING,
  HANDLE_METHODS,
  METHOD_KINDS,
  RIGHTS,
  RIGHTS_GUARD,
  ROLES,
  SLOT_GUARD,
  TARGET_GUARD,
  gatingKindOf,
  holdsAll,
  isRole,
  kindRecordOf,
  methodsOf,
  policyProblem,
  withdrawKindsOf,
  type DataBoundaryConfig,
  type HandleMethod,
  type MethodsOf,
  type Role,
} from "../src/rights.ts";
import { and, atom, equiv, exists, flip, forall, implies, or, type Item } from "../src/syntax.ts";
import type { TransitionKind } from "../src/transitions.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";

/** The seed suite of the random differential below. */
const GOVERNED_SUITE = 64;

// ---------------------------------------------------------------------------------------------
// The world of most tests.

const inv = (handle: string): Item => atom("Invertible", [{ role: "el", handle }]);
const addId = (handle: string): Item => atom("AddId", [{ role: "el", handle }]);
const p = (): Item => atom("P");
const q = (): Item => atom("Q");
const genR = (): Item => forall("x", "R", inv("x"));
const genRStar = (): Item => forall("x", "R_star", inv("x"));

/** The four roles, one actor each. */
const POLICY = { cl: ["claimant"], ob: ["observer"], reg: ["registrar"], ar: ["arbiter"] } as const;
type Actor = keyof typeof POLICY;

/** Σ₀: ℝ with the handles 0 and 2, K with two cells, and A and B with two candidate meets. */
function sigma0(): readonly { readonly id: string; readonly config?: DataBoundaryConfig }[] {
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

function inquiry(options?: EngineOptions): GovernedInquiry<typeof POLICY> {
  return new GovernedInquiry({ policy: POLICY, boundaries: sigma0(), ...(options === undefined ? {} : { options }) });
}

function world(options?: EngineOptions) {
  const g = inquiry(options);
  return { g, cl: g.handleFor("cl"), ob: g.handleFor("ob"), reg: g.handleFor("reg"), ar: g.handleFor("ar") };
}
type World = ReturnType<typeof world>;

/** A handle seen without its type: each property a method or undefined. */
type Untyped = { readonly [method: string]: ((...args: unknown[]) => unknown) | undefined };

function untyped(handle: object): Untyped {
  return handle as Untyped;
}

/** Call a method of a handle that must carry it. */
function call(handle: object, method: string, ...args: unknown[]): unknown {
  const run = untyped(handle)[method];
  assert.equal(typeof run, "function", `the handle carries ${method}`);
  return run!(...args);
}

/** The refinement ℝ → ℝ* of the worked example: 0 is excised as the additive identity. */
function request(): M1RefinementRequest {
  return { fromBoundary: "R", toBoundary: "R_star", originalUniversal: genR(), targetRelation: "Invertible", criterionItem: flip(addId("x")) };
}

/** The honest path up to the refinement: the target, the counterexample, and the separating evidence. */
function honest(w: World): void {
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
}

/** A checked theorem from the live ground +AddId(0): AddId(0) ∨ Invertible(2). */
function orIntro(): ProofNode {
  return { kind: "or-intro", witness: { kind: "live-ground", boundary: "R", polarity: "+", item: addId("0") }, side: "left", other: inv("2") };
}

/** The slots whose statuses every comparison reads: every universal of the runs, and the items. */
function probes(): readonly (readonly [string, Item])[] {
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
function observation(g: GovernedInquiry<typeof POLICY>) {
  return {
    log: g.log(),
    statuses: probes().map(([boundary, item]) => outcomeOf(() => g.status(boundary, item))),
    standing: g.standingObligations(),
    provenance: outcomeOf(() => g.narrowingProvenance("R_star", genRStar())),
  };
}

/** Change every string of a value to another, and add an element or a field to every node. */
function scramble(value: unknown): void {
  if (typeof value !== "object" || value === null) {
    return;
  }
  if (Array.isArray(value)) {
    for (let i = 0; i < value.length; i += 1) {
      if (typeof value[i] === "string") {
        value[i] = "MUTATED";
      } else {
        scramble(value[i]);
      }
    }
    value.push("MUTATED");
    return;
  }
  const record = value as Record<string, unknown>;
  for (const key of Object.keys(record)) {
    if (typeof record[key] === "string") {
      record[key] = "MUTATED";
    } else {
      scramble(record[key]);
    }
  }
  record["mutated"] = true;
}

/** The guard and message of the refusal a call throws. */
function refusal(run: () => unknown): { readonly guard: GuardId | undefined; readonly message: string } {
  try {
    run();
  } catch (error) {
    return { guard: guardOf(error), message: (error as Error).message };
  }
  assert.fail("the call was expected to throw");
}

/** A Proxy whose handler is itself a Proxy, so every trap looked up on it is counted. */
function recording(): { readonly proxy: object; readonly traps: () => number } {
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
function getter(run: () => unknown): { readonly value: object; readonly calls: () => number } {
  let calls = 0;
  const value = {
    get x() {
      calls += 1;
      return run();
    },
  };
  return { value, calls: () => calls };
}

/** `s_0 = 0` and `s_k = { a: s_(k-1), b: s_(k-1) }`: k objects whose expanded tree counts 5(2^k - 1) units. */
function dag(k: number): unknown {
  let s: unknown = 0;
  for (let i = 0; i < k; i += 1) {
    s = { a: s, b: s };
  }
  return s;
}

/** Plain objects nested `depth` deep. */
function chain(depth: number): unknown {
  let v: unknown = { x: 0 };
  for (let i = 1; i < depth; i += 1) {
    v = { x: v };
  }
  return v;
}

/** The argument replaced by a value, or with the value added inside it. */
function withValue(plain: unknown, value: unknown, nested: boolean): unknown {
  return !nested
    ? value
    : Array.isArray(plain)
      ? [...(plain as unknown[]), value]
      : typeof plain === "object" && plain !== null
        ? { ...plain, extra: value }
        : [plain, value];
}

const ENTRY_REFUSAL =
  "Only plain data crosses the governed facade: an argument holds something other than undefined, null, a boolean, a number, a string, or a plain object or dense array of these, or nests them more than 1024 deep, or the arguments together hold more than 1048576 objects, keys and characters, counting a shared object again at each place it occurs.";
const TWO_LISTS = "A boundary config names at most one of excluded, kept and handles.";
const targetRefused = (target: string): string => `CloseDomain of the refinement target "${target}" is refused; close it slot by slot with closeSlot.`;
const notATarget = (domain: string): string => `CloseSlot of "${domain}" is refused: it is not a refinement target; close it whole with closeDomain.`;
const notASlot = (domain: string): string =>
  `CloseSlot(${domain}, u) is refused: u must be ∀(x : ${domain}) R(t̄), with no domain constraint and one atom as its body.`;
const notAnswered = (domain: string, parent: string, relation: string): string =>
  `CloseSlot(${domain}, u) is refused: no refinement admitted into "${domain}" from its parent "${parent}" has the provenance slot u with the target relation "${relation}".`;
const notHeld = (actor: string, kinds: string): string => `The roles of the actor ${JSON.stringify(actor)} do not hold every kind of ${kinds}.`;
const policyRefused = (problem: string): string => `The rights policy is refused: ${problem}.`;

// ---------------------------------------------------------------------------------------------
// One valid call of every method, from the world above.

type MethodCase = {
  readonly method: HandleMethod;
  readonly actor: Actor;
  /** The state the call needs, made through the handles. */
  readonly setup: (w: World) => void;
  /** Fresh arguments, all of the method's parameters. */
  readonly args: () => unknown[];
  /** The kind the call logs. */
  readonly logs: TransitionKind;
};

const CASES: readonly MethodCase[] = [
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
const FACADE_ENTRIES = {
  constructor: 1, handleFor: 1, log: 0, status: 2, standingObligations: 0, narrowingProvenance: 2,
} as const satisfies { readonly [K in keyof GovernedInquiry | "constructor"]: number };
type FacadeEntry = keyof typeof FACADE_ENTRIES;

/** Fresh valid arguments of each facade member. */
const FACADE_ARGS: { readonly [K in FacadeEntry]: () => unknown[] } = {
  constructor: () => [{ policy: POLICY, boundaries: sigma0() }],
  handleFor: () => ["cl"],
  log: () => [],
  status: () => ["R", addId("0")],
  standingObligations: () => [],
  narrowingProvenance: () => ["R", genR()],
};

/** Call a member of the facade, or its constructor, with these arguments. */
function member(g: GovernedInquiry<typeof POLICY>, name: FacadeEntry, args: readonly unknown[]): unknown {
  return name === "constructor" ? Reflect.construct(GovernedInquiry, args) : Reflect.apply(g[name], g, args);
}

/** A world with the case's setup done. */
function prepared(c: MethodCase): World {
  const w = world();
  c.setup(w);
  return w;
}

/** Every value the facade hands out: no function, accessor, class instance or handle, at any depth. */
function walk(value: unknown, handles: readonly object[], seen: Set<object> = new Set()): void {
  assert.notEqual(typeof value, "function", "a function crossed out of the facade");
  if (typeof value !== "object" || value === null || seen.has(value)) {
    return;
  }
  seen.add(value);
  for (const kind of [BoundarySystem, InquiryEngine, EvaluationSnapshot, GovernedInquiry]) {
    assert.equal(value instanceof kind, false, `an instance of ${kind.name} crossed out of the facade`);
  }
  assert.equal(handles.includes(value), false, "a handle crossed out of the facade");
  // The prototype chain: plain data has only Object.prototype or Array.prototype above it.
  const proto: unknown = Object.getPrototypeOf(value);
  assert.ok(proto === Object.prototype || proto === Array.prototype || proto === null, "a value with a class of its own crossed out");
  // Own keys, symbols included, each a data property.
  for (const key of Reflect.ownKeys(value)) {
    const descriptor: PropertyDescriptor = Object.getOwnPropertyDescriptor(value, key)!;
    assert.equal(descriptor.get, undefined, `an accessor ${String(key)} crossed out`);
    assert.equal(descriptor.set, undefined, `an accessor ${String(key)} crossed out`);
    walk(descriptor.value, handles, seen);
  }
}

function handlesOf(w: World): readonly object[] {
  return [w.cl, w.ob, w.reg, w.ar];
}

// ---------------------------------------------------------------------------------------------
// The tables against the record.

function test_the_tables_are_the_recorded_ones(): void {
  // Decision item 1 of the record: the claimant holds the refinement and checked theorems; the
  // observer Observe in both polarities; the arbiter Retract; the registrar every Declare,
  // CloseDomain, CloseSlot, WitnessCover, Constrain and Withdraw; the meet replacement has no
  // holder.
  assert.deepEqual(ROLES, ["claimant", "observer", "registrar", "arbiter"]);
  assert.deepEqual(RIGHTS, {
    "observe-positive": ["observer"],
    "observe-negative": ["observer"],
    retract: ["arbiter"],
    "refine-boundary": ["claimant"],
    "constrain-incompatibility": ["registrar"],
    "constrain-collapse": ["registrar"],
    "witness-cover": ["registrar"],
    "close-domain": ["registrar"],
    "close-slot": ["registrar"],
    "withdraw-incompatibility": ["registrar"],
    "withdraw-collapse": ["registrar"],
    "withdraw-cover": ["registrar"],
    "withdraw-closure": ["registrar"],
    "declare-boundary": ["registrar"],
    "declare-disjointness": ["registrar"],
    "declare-meet": ["registrar"],
    "declare-cover": ["registrar"],
    "declare-meet-replacement": [],
    "record-theorem": ["claimant", "observer", "registrar", "arbiter"],
  });
  // Every kind is gating except the claimant's two.
  const notGating = (Object.keys(GATING) as TransitionKind[]).filter((kind) => !GATING[kind]);
  assert.deepEqual(notGating, ["refine-boundary", "record-theorem"]);
  assert.deepEqual(Object.keys(GATING), Object.keys(RIGHTS));
  assert.deepEqual(HANDLE_METHODS, CASES.map((c) => c.method));
  assert.deepEqual(METHOD_KINDS, {
    observePositive: ["observe-positive"],
    observeNegative: ["observe-negative"],
    retract: ["retract"],
    refineBoundary: ["refine-boundary"],
    recordTheorem: ["record-theorem"],
    addIncompatibility: ["constrain-incompatibility"],
    addStructuralCollapse: ["constrain-collapse"],
    witnessCover: ["witness-cover"],
    closeDomain: ["close-domain"],
    closeSlot: ["close-slot"],
    withdraw: ["withdraw-incompatibility", "withdraw-collapse", "withdraw-cover", "withdraw-closure"],
    declareBoundary: ["declare-boundary"],
    declareRefinementTarget: ["declare-boundary"],
    declareDisjoint: ["declare-disjointness"],
    defineMeet: ["declare-meet", "declare-meet-replacement"],
    registerCover: ["declare-cover"],
  });
  // The four guards are distinct registered ids.
  const guards = [RIGHTS_GUARD, TARGET_GUARD, SLOT_GUARD, DATA_GUARD];
  assert.equal(new Set(guards).size, 4);
  for (const guard of guards) {
    assert.ok((GUARD_IDS as readonly string[]).includes(guard), `${guard} is a registered guard`);
  }
}

/** The methods each role's handle carries, in the order of HANDLE_METHODS. */
const ROLE_METHODS: Readonly<Record<Role, readonly HandleMethod[]>> = {
  claimant: ["refineBoundary", "recordTheorem"],
  observer: ["observePositive", "observeNegative", "recordTheorem"],
  registrar: [
    "recordTheorem",
    "addIncompatibility",
    "addStructuralCollapse",
    "witnessCover",
    "closeDomain",
    "closeSlot",
    "withdraw",
    "declareBoundary",
    "declareRefinementTarget",
    "declareDisjoint",
    "defineMeet",
    "registerCover",
  ],
  arbiter: ["retract", "recordTheorem"],
};

function test_the_rights_helpers_read_the_tables(): void {
  for (const role of ROLES) {
    assert.equal(isRole(role), true);
    assert.deepEqual(methodsOf(kindRecordOf([role])), ROLE_METHODS[role]);
  }
  for (const other of ["judge", "", "Claimant", undefined, 0]) {
    assert.equal(isRole(other), false);
  }
  const observer = kindRecordOf(["observer"]);
  assert.equal(Object.isFrozen(observer), true);
  assert.equal(Object.getPrototypeOf(observer), null);
  assert.deepEqual(Object.keys(observer), ["observe-positive", "observe-negative", "record-theorem"]);
  assert.deepEqual(Object.keys(kindRecordOf([])), []);
  assert.deepEqual(Object.keys(kindRecordOf(["claimant", "arbiter"])), ["retract", "refine-boundary", "record-theorem"]);
  assert.equal(holdsAll(observer, []), true);
  assert.equal(holdsAll(observer, ["observe-positive", "record-theorem"]), true);
  assert.equal(holdsAll(observer, ["observe-positive", "retract"]), false);
  assert.equal(holdsAll(observer, ["retract", "observe-positive"]), false);
  assert.equal(gatingKindOf(kindRecordOf(["claimant"])), undefined);
  assert.equal(gatingKindOf(observer), "observe-positive");
  assert.equal(gatingKindOf(kindRecordOf(["arbiter"])), "retract");
  assert.equal(gatingKindOf(kindRecordOf(["registrar"])), "constrain-incompatibility");
  assert.deepEqual(withdrawKindsOf(undefined), ["withdraw-incompatibility", "withdraw-collapse", "withdraw-cover", "withdraw-closure"]);
  assert.deepEqual(withdrawKindsOf("incompatibility"), ["withdraw-incompatibility"]);
  assert.deepEqual(withdrawKindsOf("collapse"), ["withdraw-collapse"]);
  assert.deepEqual(withdrawKindsOf("cover"), ["withdraw-cover"]);
  assert.deepEqual(withdrawKindsOf("closure"), ["withdraw-closure"]);
  assert.deepEqual(withdrawKindsOf("slot-closure"), ["withdraw-closure"]);
}

// ---------------------------------------------------------------------------------------------
// Refusals, generated from RIGHTS.

/**
 * The calls that make a kind with a method whose other kinds the role holds, so the method is on
 * the handle and the gate refuses the call. Each runs its setup and returns the refused call.
 */
const GATED_CALLS: { readonly [K in TransitionKind]?: (handle: object) => () => unknown } = {
  "declare-meet-replacement": (handle) => {
    call(handle, "defineMeet", "A", "B", "M1");
    return () => call(handle, "defineMeet", "A", "B", "M2");
  },
};

function test_every_kind_a_role_does_not_hold_is_refused_to_it(): void {
  let refused = 0;
  let atTheGate = 0;
  for (const kind of Object.keys(RIGHTS) as TransitionKind[]) {
    for (const role of ROLES) {
      if ((RIGHTS[kind] as readonly Role[]).includes(role)) {
        continue;
      }
      refused += 1;
      const methods = HANDLE_METHODS.filter((method) => (METHOD_KINDS[method] as readonly TransitionKind[]).includes(kind));
      assert.ok(methods.length > 0, `some method makes ${kind}`);
      for (const method of methods) {
        const g = new GovernedInquiry({ policy: { a: [role] }, boundaries: sigma0() });
        const handle = g.handleFor("a");
        const holdsAnother = METHOD_KINDS[method].some((other) => (RIGHTS[other] as readonly Role[]).includes(role));
        if (!holdsAnother) {
          assert.equal(untyped(handle)[method], undefined, `${role} has no ${method}`);
          assert.equal(method in handle, false);
          continue;
        }
        const make = GATED_CALLS[kind];
        assert.ok(make !== undefined, `a call that makes ${kind} through ${method} is listed`);
        const refusedCall = make(handle);
        const before = g.log();
        assert.deepEqual(refusal(refusedCall), { guard: RIGHTS_GUARD, message: notHeld("a", kind) });
        assert.deepEqual(g.log(), before);
        atTheGate += 1;
      }
    }
  }
  // 19 kinds by 4 roles, less the 21 pairs RIGHTS grants.
  assert.equal(refused, 55);
  assert.equal(atTheGate, 1);
}

function test_every_kind_a_role_holds_is_on_its_handle(): void {
  let held = 0;
  for (const kind of Object.keys(RIGHTS) as TransitionKind[]) {
    for (const role of RIGHTS[kind] as readonly Role[]) {
      held += 1;
      const handle = new GovernedInquiry({ policy: { a: [role] } }).handleFor("a");
      for (const method of HANDLE_METHODS.filter((m) => (METHOD_KINDS[m] as readonly TransitionKind[]).includes(kind))) {
        assert.equal(typeof untyped(handle)[method], "function", `${role} has ${method}`);
      }
    }
  }
  assert.equal(held, 21);
}

function test_the_meet_replacement_is_refused_and_changes_nothing(): void {
  const w = world();
  w.reg.defineMeet("A", "B", "M1");
  const before = observation(w.g);
  assert.deepEqual(refusal(() => w.reg.defineMeet("A", "B", "M2")), { guard: RIGHTS_GUARD, message: notHeld("reg", "declare-meet-replacement") });
  assert.deepEqual(observation(w.g), before);
  // The meet is still M1: registering it again is no replacement and logs a declare-meet.
  w.reg.defineMeet("A", "B", "M1");
  assert.deepEqual(w.g.log().slice(-1)[0]?.kinds, ["declare-meet"]);
  // A refused data argument is refused before the gate.
  assert.deepEqual(refusal(() => w.reg.defineMeet("A", "B", new Proxy({}, {}) as unknown as string)), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
}

// ---------------------------------------------------------------------------------------------
// Types.

type Equal<X, Y> = (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2 ? true : false;

function test_a_claimant_handle_has_no_gating_method_in_its_type(): void {
  const g = new GovernedInquiry({ policy: { cl: ["claimant"], reg: ["registrar"] }, boundaries: sigma0() });
  const cl = g.handleFor("cl");
  const methods: Equal<keyof typeof cl, "refineBoundary" | "recordTheorem"> = true;
  const claimant: Equal<MethodsOf<"claimant">, "refineBoundary" | "recordTheorem"> = true;
  const arbiter: Equal<MethodsOf<"arbiter">, "retract" | "recordTheorem"> = true;
  assert.equal(methods && claimant && arbiter, true);
  // @ts-expect-error a claimant handle has no closeDomain
  assert.equal(cl.closeDomain, undefined);
  // @ts-expect-error nor closeSlot
  assert.equal(cl.closeSlot, undefined);
  // @ts-expect-error nor any Declare
  assert.equal(cl.declareRefinementTarget, undefined);
  // @ts-expect-error nor Retract
  assert.equal(cl.retract, undefined);
  // @ts-expect-error nor Observe
  assert.equal(cl.observePositive, undefined);
  // @ts-expect-error nor Constrain
  assert.equal(cl.addStructuralCollapse, undefined);
  // @ts-expect-error nor Withdraw
  assert.equal(cl.withdraw, undefined);
  // @ts-expect-error the policy names no actor "zz"
  assert.deepEqual(refusal(() => g.handleFor("zz")), { guard: RIGHTS_GUARD, message: 'The rights policy names no actor "zz".' });
  assert.deepEqual(
    // @ts-expect-error "judge" is no role
    refusal(() => new GovernedInquiry({ policy: { a: ["judge"] } })),
    { guard: RIGHTS_GUARD, message: policyRefused('the actor "a" names a role outside claimant, observer, registrar, arbiter') },
  );
}

// ---------------------------------------------------------------------------------------------
// The policy and the actors.

function test_a_policy_that_breaks_a_rule_is_refused(): void {
  const cases: readonly (readonly [unknown, string])[] = [
    [null, "the policy is no record of actors"],
    [5, "the policy is no record of actors"],
    ["claimant", "the policy is no record of actors"],
    [{ a: [] }, 'the actor "a" holds no list of roles'],
    [{ a: "claimant" }, 'the actor "a" holds no list of roles'],
    [{ ok: ["observer"], a: ["registrar", "judge"] }, 'the actor "a" names a role outside claimant, observer, registrar, arbiter'],
    [{ a: ["claimant", "registrar"] }, `the actor "a" holds the claimant's role and the gating kind constrain-incompatibility`],
    [{ a: ["claimant", "observer"] }, `the actor "a" holds the claimant's role and the gating kind observe-positive`],
    [{ a: ["arbiter", "claimant"] }, `the actor "a" holds the claimant's role and the gating kind retract`],
  ];
  for (const [policy, problem] of cases) {
    assert.equal(policyProblem(policy as never), problem);
    assert.deepEqual(refusal(() => new GovernedInquiry({ policy: policy as never })), { guard: RIGHTS_GUARD, message: policyRefused(problem) });
  }
  // Separation binds one actor's roles together, not the policy: distinct actors may hold both.
  const accepted = [{}, { a: ["claimant"], b: ["registrar"] }, { a: ["claimant", "claimant"] }, { a: ["observer", "arbiter"] }, { a: ["registrar", "observer", "arbiter"] }];
  for (const policy of accepted) {
    assert.equal(policyProblem(policy as never), undefined);
    assert.doesNotThrow(() => new GovernedInquiry({ policy: policy as never }));
  }
}

function test_an_actor_the_policy_does_not_name_has_no_handle(): void {
  const g = new GovernedInquiry({ policy: { "1": ["registrar"], a: ["observer"] } });
  for (const actor of ["z", "__proto__", "constructor", "toString", "hasOwnProperty", 1, undefined]) {
    assert.deepEqual(refusal(() => g.handleFor(actor as never)), {
      guard: RIGHTS_GUARD,
      message: typeof actor === "string" ? `The rights policy names no actor ${JSON.stringify(actor)}.` : "The rights policy names no such actor.",
    });
  }
  // The id is the string "1"; the number 1 is not read as its name.
  assert.deepEqual(Object.keys(g.handleFor("1")), ROLE_METHODS.registrar);
  // One handle per actor, the same at every request.
  assert.equal(g.handleFor("a"), g.handleFor("a"));
  assert.notEqual(g.handleFor("a"), g.handleFor("1"));
}

// ---------------------------------------------------------------------------------------------
// How a handle binds its actor.

function test_a_handle_is_a_frozen_record_of_its_roles_methods(): void {
  const w = world();
  for (const actor of Object.keys(POLICY) as Actor[]) {
    const handle = w.g.handleFor(actor);
    const role = POLICY[actor][0];
    assert.equal(Object.isFrozen(handle), true);
    assert.equal(Object.getPrototypeOf(handle), null);
    assert.deepEqual(Reflect.ownKeys(handle), ROLE_METHODS[role]);
    for (const method of HANDLE_METHODS) {
      if (!ROLE_METHODS[role].includes(method)) {
        assert.equal(untyped(handle)[method], undefined);
      }
    }
    for (const property of ["actor", "constructor", "roles", "engine"]) {
      assert.equal((handle as Record<string, unknown>)[property], undefined);
    }
  }
}

function test_neither_this_nor_a_wrapper_nor_an_actor_property_changes_who_acts(): void {
  const w = world();
  honest(w);
  // An object on top of the claimant's handle, with an actor of its own: only the claimant's methods,
  // and the claimant acts.
  const wrapper = Object.create(w.cl, { actor: { value: "reg" }, closeDomain: { value: undefined } }) as Untyped;
  assert.equal(Object.getPrototypeOf(wrapper), w.cl);
  const result = wrapper["refineBoundary"]!(request()) as { ok: boolean };
  assert.equal(result.ok, true);
  // Another `this`, and a `this` that names another actor.
  Reflect.apply(w.reg.closeDomain, w.cl, ["K", "cd"]);
  Reflect.apply(w.ob.observePositive, { actor: "reg" }, ["R", inv("2"), "two_inv", undefined]);
  Reflect.apply(w.cl.recordTheorem, w.ar, [orIntro(), "t1", undefined]);
  const actors = w.g.log().map((entry) => [entry.actor, entry.kinds[0]]);
  assert.deepEqual(actors.slice(-4), [
    ["cl", "refine-boundary"],
    ["reg", "close-domain"],
    ["ob", "observe-positive"],
    ["cl", "record-theorem"],
  ]);
  // Two actors with the same role each act as themselves.
  const g = new GovernedInquiry({ policy: { o1: ["observer"], o2: ["observer"] }, boundaries: sigma0() });
  g.handleFor("o2").observePositive("R", p(), "x");
  g.handleFor("o1").observePositive("R", q(), "y");
  assert.deepEqual(
    g.log().map((entry) => entry.actor),
    ["o2", "o1"],
  );
}

// ---------------------------------------------------------------------------------------------
// Only plain data crosses, generated per method.

function test_each_method_logs_one_stage_as_its_actor(): void {
  for (const c of CASES) {
    const w = prepared(c);
    const before = w.g.log();
    call(w.g.handleFor(c.actor), c.method, ...c.args());
    const after = w.g.log();
    assert.equal(after.length, before.length + 1, c.method);
    const last = after[after.length - 1]!;
    assert.deepEqual([last.stage, last.actor, last.kinds], [after.length, c.actor, [c.logs]], c.method);
    assert.deepEqual(after.slice(0, -1), before);
  }
}

function test_changing_arguments_and_results_after_a_call_changes_nothing(): void {
  for (const c of CASES) {
    const control = prepared(c);
    const controlResult = call(control.g.handleFor(c.actor), c.method, ...c.args());
    const expected = observation(control.g);

    const w = prepared(c);
    const args = c.args();
    const result = call(w.g.handleFor(c.actor), c.method, ...args);
    assert.deepEqual(result, controlResult, c.method);
    scramble(args);
    scramble(result);
    const seen = observation(w.g);
    assert.deepEqual(seen, expected, c.method);
    // The readers hand out copies too.
    scramble(seen);
    assert.deepEqual(observation(w.g), expected, c.method);
  }
}

function test_a_proxy_or_a_function_argument_is_refused_and_changes_nothing(): void {
  let refused = 0;
  for (const c of CASES) {
    const arity = Math.max(c.args().length, untyped(world().g.handleFor(c.actor))[c.method]!.length);
    for (let position = 0; position < arity; position += 1) {
      for (const kind of ["a Proxy", "a function"] as const) {
        for (const nested of [false, true]) {
          const w = prepared(c);
          const before = observation(w.g);
          const args = c.args();
          const plain = args[position];
          // The Proxy counts every trap it runs; the refusal runs none.
          const recorded = recording();
          const bad = (): unknown => (kind === "a Proxy" ? recorded.proxy : () => "x");
          args[position] = !nested
            ? bad()
            : Array.isArray(plain)
              ? [...(plain as unknown[]), bad()]
              : typeof plain === "object" && plain !== null
                ? { ...plain, extra: bad() }
                : [plain, bad()];
          assert.deepEqual(refusal(() => call(w.g.handleFor(c.actor), c.method, ...args)), { guard: DATA_GUARD, message: ENTRY_REFUSAL }, c.method);
          assert.deepEqual(observation(w.g), before, c.method);
          assert.equal(recorded.traps(), 0, `${c.method} ${kind}`);
          refused += 1;
        }
      }
    }
  }
  // The positions of the sixteen methods, each with a Proxy and a function, top-level and nested.
  assert.equal(refused, 4 * 42);
}

/** One value of each reason the walk refuses, made fresh at each call. */
const NOT_PLAIN: readonly (readonly [string, () => unknown])[] = [
  ["a bigint", () => 10n],
  ["a Proxy", () => recording().proxy],
  ["a Map", () => new Map()],
  ["a symbol key", () => ({ [Symbol("s")]: 1 })],
  ["a getter", () => getter(() => 1).value],
  ["an array with a hole", () => [, 1]],
  [
    "a cycle",
    () => {
      const cycle: Record<string, unknown> = {};
      cycle["self"] = cycle;
      return cycle;
    },
  ],
  ["nesting 1025 deep", () => chain(1025)],
  ["more than MAX_SIZE units", () => new Array<number>(MAX_SIZE).fill(0)],
];

/** One handle method of each role, with an object at the position given. */
const ROLE_ROWS: readonly { readonly actor: Actor; readonly method: HandleMethod; readonly args: () => unknown[]; readonly position: number }[] = [
  { actor: "cl", method: "refineBoundary", args: () => [request()], position: 0 },
  { actor: "ob", method: "observePositive", args: () => ["R", addId("0"), "zero_is_add_id"], position: 1 },
  { actor: "reg", method: "declareBoundary", args: () => ["Z", { parents: ["R"], excluded: ["2"] }], position: 1 },
  { actor: "ar", method: "recordTheorem", args: () => [orIntro(), "t1"], position: 0 },
];

function test_only_plain_data_crosses_in(): void {
  let refused = 0;
  const refuses = (run: (w: World) => unknown, label: string): void => {
    const w = world();
    const before = observation(w.g);
    assert.deepEqual(refusal(() => run(w)), { guard: DATA_GUARD, message: ENTRY_REFUSAL }, label);
    assert.deepEqual(observation(w.g), before, label);
    refused += 1;
  };
  for (const name of Object.keys(FACADE_ENTRIES) as FacadeEntry[]) {
    // The plain call is not refused under DATA_GUARD, so each refusal below is the value's.
    assert.notEqual(outcomeOf(() => member(world().g, name, FACADE_ARGS[name]())).guard, DATA_GUARD, name);
    for (let position = 0; position < FACADE_ENTRIES[name]; position += 1) {
      for (const [label, bad] of NOT_PLAIN) {
        for (const nested of [false, true]) {
          const args = FACADE_ARGS[name]();
          args[position] = withValue(args[position], bad(), nested);
          refuses((w) => member(w.g, name, args), `${name} ${position} ${label} ${nested}`);
        }
      }
    }
  }
  for (const row of ROLE_ROWS) {
    for (const [label, bad] of NOT_PLAIN) {
      for (const nested of [false, true]) {
        const args = row.args();
        args[row.position] = withValue(args[row.position], bad(), nested);
        refuses((w) => call(w.g.handleFor(row.actor), row.method, ...args), `${row.method} ${label} ${nested}`);
      }
    }
  }
  // Six positions of the facade's members and one of a method of each role, each with a value of
  // each reason, top level and nested.
  assert.equal(refused, (6 + 4) * NOT_PLAIN.length * 2);
  // A Date in Σ₀'s config, and a field beside the policy and Σ₀.
  refuses(() => new GovernedInquiry({ policy: POLICY, boundaries: [{ id: "R", config: { kept: new Date(0) } as unknown as DataBoundaryConfig }] }), "a Date in a config");
  refuses(() => new GovernedInquiry({ policy: POLICY, boundaries: sigma0(), extra: 10n } as never), "a bigint beside Σ₀");
  // A name 17 levels of shared objects deep is plain data and names no actor, in a fixed text that
  // holds nothing of it; 26 levels are more than MAX_SIZE units once each sharing is counted.
  const w = world();
  const before = observation(w.g);
  assert.deepEqual(refusal(() => member(w.g, "handleFor", [dag(17)])), { guard: RIGHTS_GUARD, message: "The rights policy names no such actor." });
  assert.deepEqual(refusal(() => member(w.g, "handleFor", [dag(26)])), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  assert.deepEqual(observation(w.g), before);
}

function test_a_getter_that_calls_another_handle_never_runs(): void {
  let checked = 0;
  for (const c of CASES) {
    c.args().forEach((plain, position) => {
      if (typeof plain !== "object" || plain === null) {
        return;
      }
      const w = prepared(c);
      const before = observation(w.g);
      // The getter calls a handle of a role other than the case's own.
      const reentry = getter(() =>
        c.actor === "reg" ? w.ob.observePositive("R", addId("0"), "zero_is_add_id") : w.reg.declareBoundary("Z9", { parents: ["R"] }),
      );
      const args = c.args();
      args[position] = reentry.value;
      assert.deepEqual(refusal(() => call(w.g.handleFor(c.actor), c.method, ...args)), { guard: DATA_GUARD, message: ENTRY_REFUSAL }, c.method);
      assert.equal(reentry.calls(), 0, c.method);
      assert.deepEqual(observation(w.g), before, c.method);
      checked += 1;
    });
  }
  // The object and array arguments of the sixteen calls.
  assert.equal(checked, 12);
}

function test_a_vm_global_that_calls_another_handle_equals_the_two_calls(): void {
  // The global of a vm context made from a Proxy is the one object whose own keys its host computes:
  // its ownKeys trap runs during the walk, so it can call another handle before the gate.
  const w1 = world();
  const w2 = world();
  const declared = { stage: 1, actor: "reg", text: "Σ1:Declare(boundaries)", kinds: ["declare-boundary"], modes: [] };
  let armed = false;
  let traps = 0;
  const sandbox = new Proxy(
    {},
    {
      ownKeys(target) {
        if (armed) {
          traps += 1;
          if (traps === 1) {
            w1.reg.declareBoundary("Z9", { parents: ["R"] });
          }
        }
        return Reflect.ownKeys(target);
      },
    },
  );
  const context = vm.createContext(sandbox);
  const global = vm.runInContext("this", context) as object;
  Object.setPrototypeOf(global, Object.prototype);
  armed = true;
  assert.equal(types.isProxy(global), false);
  assert.equal(Object.getPrototypeOf(global), Object.prototype);
  assert.deepEqual(w1.g.log(), []);
  assert.deepEqual(refusal(() => w1.ob.observePositive("R", global as Item, "g")), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  // The trap ran and its call was made, so this test is not green by default.
  assert.ok(traps > 0);
  assert.deepEqual(w1.g.log(), [declared]);
  // The same two calls, made one after the other.
  w2.reg.declareBoundary("Z9", { parents: ["R"] });
  assert.deepEqual(refusal(() => w2.ob.observePositive("R", 10n as unknown as Item, "g")), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  assert.deepEqual(observation(w1.g), observation(w2.g));
}

/** What a member's call gives, in a form two worlds compare: a new facade by what it observes, a handle by its methods. */
function memberOutcome(w: World, name: FacadeEntry, args: readonly unknown[]): unknown {
  const outcome = outcomeOf(() => member(w.g, name, args));
  if ("thrown" in outcome) {
    return outcome;
  }
  if (outcome.returned instanceof GovernedInquiry) {
    return { built: observation(outcome.returned as GovernedInquiry<typeof POLICY>) };
  }
  return name === "handleFor" ? { methods: Object.keys(outcome.returned as object) } : outcome;
}

function test_every_facade_entry_is_listed(): void {
  const names = Object.keys(FACADE_ENTRIES) as FacadeEntry[];
  // keyof sees no static, no symbol-keyed or inherited member and no accessor; reflection does.
  assert.deepEqual(Object.getOwnPropertyNames(GovernedInquiry.prototype).sort(), [...names].sort());
  assert.deepEqual(Object.getOwnPropertySymbols(GovernedInquiry.prototype), []);
  for (const name of names) {
    const descriptor = Object.getOwnPropertyDescriptor(GovernedInquiry.prototype, name)!;
    assert.equal(typeof descriptor.value, "function", name);
    assert.equal(descriptor.get, undefined, name);
    assert.equal(descriptor.set, undefined, name);
  }
  assert.deepEqual(Reflect.ownKeys(GovernedInquiry).map(String).sort(), ["length", "name", "prototype"]);
  assert.equal(Object.getPrototypeOf(GovernedInquiry.prototype), Object.prototype);
  assert.equal(Object.getPrototypeOf(GovernedInquiry), Function.prototype);
  // Each count is the member's own, and a member reads no argument past its count: one more, a
  // Proxy that counts its traps, runs none and changes nothing the call gives or leaves.
  for (const name of names) {
    const length = name === "constructor" ? GovernedInquiry.length : GovernedInquiry.prototype[name].length;
    assert.equal(FACADE_ENTRIES[name], length, name);
    const control = world();
    const expected = memberOutcome(control, name, FACADE_ARGS[name]());
    const w = world();
    const recorded = recording();
    const args = FACADE_ARGS[name]();
    assert.equal(args.length, FACADE_ENTRIES[name], name);
    assert.deepEqual(memberOutcome(w, name, [...args, recorded.proxy]), expected, name);
    assert.deepEqual(observation(w.g), observation(control.g), name);
    assert.equal(recorded.traps(), 0, name);
  }
}

/** The value a call threw. */
function thrownBy(run: () => unknown): unknown {
  try {
    run();
  } catch (error) {
    return error;
  }
  assert.fail("the call was expected to throw");
}

function test_a_refusal_reads_nothing_a_party_threw(): void {
  let refused = 0;
  // A getter that would throw a recording Proxy, and the recording Proxy itself: the refusal is a
  // fresh error under DATA_GUARD with the fixed text, the getter never runs and the Proxy runs no trap.
  const refuses = (run: (value: unknown) => unknown, label: string): void => {
    for (const behind of [true, false]) {
      const recorded = recording();
      const thrower = getter(() => {
        throw recorded.proxy;
      });
      const error = thrownBy(() => run(behind ? thrower.value : recorded.proxy));
      assert.equal(Object.getPrototypeOf(error), GuardError.prototype, label);
      assert.equal(guardOf(error), DATA_GUARD, label);
      assert.equal((error as Error).message, ENTRY_REFUSAL, label);
      assert.equal(recorded.traps(), 0, label);
      assert.equal(thrower.calls(), 0, label);
      refused += 1;
    }
  };
  for (const c of CASES) {
    const arity = Math.max(c.args().length, untyped(world().g.handleFor(c.actor))[c.method]!.length);
    for (let position = 0; position < arity; position += 1) {
      for (const nested of [false, true]) {
        refuses((value) => {
          const w = prepared(c);
          const args = c.args();
          args[position] = withValue(args[position], value, nested);
          return call(w.g.handleFor(c.actor), c.method, ...args);
        }, `${c.method} ${position} ${nested}`);
      }
    }
  }
  for (const name of Object.keys(FACADE_ENTRIES) as FacadeEntry[]) {
    for (let position = 0; position < FACADE_ENTRIES[name]; position += 1) {
      for (const nested of [false, true]) {
        refuses((value) => {
          const args = FACADE_ARGS[name]();
          args[position] = withValue(args[position], value, nested);
          return member(world().g, name, args);
        }, `${name} ${position} ${nested}`);
      }
    }
  }
  // The positions of the sixteen methods and the six of the facade's members, top level and
  // nested, each with both values.
  assert.equal(refused, (42 + 6) * 2 * 2);
}

function test_nothing_but_data_crosses_out(): void {
  // What crosses out is checked by the walk below and by the grammar of what may cross in.
  const out = (value: unknown, w: World): void => {
    walk(value, handlesOf(w));
    assert.doesNotThrow(() => plainArguments([value]));
  };
  for (const c of CASES) {
    const w = prepared(c);
    out(call(w.g.handleFor(c.actor), c.method, ...c.args()), w);
    out(observation(w.g), w);
  }
  // A refused result is data as well, and keeps its guard.
  const w = world();
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  const refused = w.cl.refineBoundary(request());
  out(refused, w);
  assert.equal(refused.ok, false);
  const theorem = w.cl.recordTheorem(orIntro(), "t1");
  out(theorem, w);
  assert.equal(theorem.ok, false);
  // The walk itself refuses what it is for.
  const b = new BoundarySystem();
  for (const leak of [b, new InquiryEngine(b), new InquiryEngine(b).evaluate(), w.g, w.cl, () => 1, { get x() { return 1; } }, new Map()]) {
    assert.throws(() => walk({ nested: [leak] }, handlesOf(w)));
  }
  assert.throws(() => walk({ [Symbol("s")]: () => 1 }, []));
}

// ---------------------------------------------------------------------------------------------
// The probes of the review, as regressions against the facade.

function test_p1_a_returned_theorem_rewritten_grounds_nothing(): void {
  const w = world();
  honest(w);
  const result = w.cl.recordTheorem(orIntro(), "t1");
  assert.equal(result.ok, true);
  const before = observation(w.g);
  assert.equal(w.g.status("R", genRStar()), "Open");
  if (result.ok) {
    const item = result.item as Record<string, unknown>;
    for (const key of Object.keys(item)) {
      delete item[key];
    }
    Object.assign(item, genRStar());
  }
  assert.equal(w.g.status("R", genRStar()), "Open");
  assert.deepEqual(observation(w.g), before);
  assert.equal(w.g.log().slice(-1)[0]?.text, "Σ4:Theorem+(R, (AddId(el:0) ∨ Invertible(el:2)), t1)");
}

function test_p2_a_request_rewritten_after_its_refinement_changes_nothing(): void {
  const w = world();
  honest(w);
  const req = request();
  assert.equal(w.cl.refineBoundary(req).ok, true);
  const before = observation(w.g);
  assert.deepEqual(before.standing, []);
  assert.equal(w.g.narrowingProvenance("R_star", genRStar()).length, 1);
  Object.assign(req.originalUniversal, forall("x", "R", inv("2")));
  (req as { toBoundary: string }).toBoundary = "K";
  assert.deepEqual(observation(w.g), before);
}

function test_a_standing_obligation_and_a_provenance_cross_out_as_copies(): void {
  const w = world();
  honest(w);
  assert.equal(w.cl.refineBoundary(request()).ok, true);
  // With the separating evidence retracted, the admitted refinement stands as an obligation; its
  // record, the provenance of ℝ*'s universal and the obligation all name the stored request.
  assert.equal(w.ar.retract("zero_is_add_id"), true);
  const expected = observation(w.g);
  assert.deepEqual(
    w.g.standingObligations().map((o) => [o.fromBoundary, o.toBoundary, o.request.toBoundary]),
    [["R", "R_star", "R_star"]],
  );
  assert.equal(w.g.narrowingProvenance("R_star", genRStar()).length, 1);
  const read = observation(w.g);
  walk(read, handlesOf(w));
  scramble(read);
  assert.deepEqual(observation(w.g), expected);
}

/**
 * Run `run` while a probe records each value the engine's `refineBoundary` returns, and put the
 * method back after. The probe stands in for no party: it only shows what the kernel handed back.
 */
function withEngineRefinements<T>(run: () => T): { readonly value: T; readonly returned: readonly unknown[] } {
  const original = InquiryEngine.prototype.refineBoundary;
  const returned: unknown[] = [];
  InquiryEngine.prototype.refineBoundary = function (this: InquiryEngine, req: M1RefinementRequest) {
    const result = original.call(this, req);
    returned.push(result);
    return result;
  };
  try {
    return { value: run(), returned };
  } finally {
    InquiryEngine.prototype.refineBoundary = original;
  }
}

function test_a_refinement_result_crosses_out_as_a_fresh_copy(): void {
  const w = world();
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  // A refusal the engine returns crosses as an equal copy that keeps its guard.
  const refused = withEngineRefinements(() => w.cl.refineBoundary(request()));
  assert.equal(refused.returned.length, 1);
  assert.equal(refused.value.ok, false);
  assert.notEqual(refused.value, refused.returned[0]);
  assert.deepEqual(refused.value, refused.returned[0]);
  assert.notEqual(guardOf(refused.value), undefined);
  assert.equal(guardOf(refused.value), guardOf(refused.returned[0]));
  // An admitted result crosses as an equal copy too.
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  const admitted = withEngineRefinements(() => w.cl.refineBoundary(request()));
  assert.equal(admitted.returned.length, 1);
  assert.equal(admitted.value.ok, true);
  assert.notEqual(admitted.value, admitted.returned[0]);
  assert.deepEqual(admitted.value, admitted.returned[0]);
}

function test_p3_a_target_behind_a_getter_is_refused(): void {
  // P3 was a race between two reads of the target. No getter of an argument runs, so a target
  // behind one is refused before it is read at all.
  const w = world();
  honest(w);
  w.reg.declareRefinementTarget("T2", "R", ["0"]);
  const before = observation(w.g);
  let reads = 0;
  const req = {
    ...request(),
    get toBoundary() {
      reads += 1;
      return reads === 1 ? "R_star" : "T2";
    },
  };
  assert.deepEqual(refusal(() => w.cl.refineBoundary(req)), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  assert.equal(reads, 0);
  assert.deepEqual(observation(w.g), before);
}

function test_p4b_a_party_handle_filter_never_runs(): void {
  const w = world();
  const before = observation(w.g);
  let calls = 0;
  const config = { parents: ["R"], handleFilter: () => (calls += 1) > 0 };
  assert.deepEqual(refusal(() => w.reg.declareBoundary("X", config as DataBoundaryConfig)), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  assert.deepEqual(
    refusal(() => new GovernedInquiry({ policy: POLICY, boundaries: [...sigma0(), { id: "X", config: config as DataBoundaryConfig }] })),
    { guard: DATA_GUARD, message: ENTRY_REFUSAL },
  );
  assert.equal(calls, 0);
  assert.deepEqual(observation(w.g), before);
  // The handles of R are as declared: an observation through X of either handle is admitted.
  w.reg.declareBoundary("X", { parents: ["R"] });
  w.ob.observePositive("X", addId("0"), "x0");
  w.ob.observePositive("X", addId("2"), "x2");
  assert.equal(w.g.log().length, 3);
}

// ---------------------------------------------------------------------------------------------
// Data configs.

function test_a_data_config_keeps_or_leaves_out_inherited_handles_by_id(): void {
  const w = world();
  w.reg.declareBoundary("Out", { parents: ["R"], excluded: ["0"] });
  w.reg.declareBoundary("In", { parents: ["R"], kept: ["0"] });
  w.reg.declareBoundary("All", { parents: ["R"] });
  w.reg.declareBoundary("Own", { handles: [{ id: "n", criterion: "c_n", kind: "contingent" }] });
  w.reg.declareBoundary("Bare");
  const admitted = (boundary: string, handle: string): boolean => {
    try {
      w.ob.observePositive(boundary, addId(handle), `${boundary}${handle}`);
      return true;
    } catch (error) {
      assert.equal(guardOf(error), "G05");
      return false;
    }
  };
  assert.deepEqual(
    [admitted("Out", "0"), admitted("Out", "2"), admitted("In", "0"), admitted("In", "2"), admitted("All", "0"), admitted("All", "2"), admitted("Own", "n")],
    [false, true, true, false, true, true, true],
  );
  // Each id is kept or left out by its own entry alone, whatever it reads: ids that a record with a
  // prototype would find, and the string Stryker seeds into an empty list, which no list names here.
  const odd = ["__proto__", "constructor", "Stryker was here"];
  w.reg.declareBoundary("Odd", { handles: odd.map((id) => ({ id, criterion: `c_${id}`, kind: "structural" as const })) });
  w.reg.declareBoundary("OddAll", { parents: ["Odd"] });
  w.reg.declareBoundary("OddOut", { parents: ["Odd"], excluded: ["constructor"] });
  w.reg.declareBoundary("OddIn", { parents: ["Odd"], kept: ["__proto__"] });
  assert.deepEqual(
    ["OddAll", "OddOut", "OddIn"].map((boundary) => odd.map((handle) => admitted(boundary, handle))),
    [
      [true, true, true],
      [true, false, true],
      [true, false, false],
    ],
  );
  const lists = { excluded: ["0"], kept: ["2"], handles: [{ id: "m", criterion: "c_m", kind: "structural" as const }] };
  for (const named of [["excluded", "kept"], ["excluded", "handles"], ["kept", "handles"], ["excluded", "kept", "handles"]] as const) {
    const config = Object.fromEntries(named.map((key) => [key, lists[key]])) as DataBoundaryConfig;
    const before = w.g.log();
    assert.deepEqual(refusal(() => w.reg.declareBoundary("Two", { parents: ["R"], ...config })), { guard: DATA_GUARD, message: TWO_LISTS });
    assert.deepEqual(refusal(() => new GovernedInquiry({ policy: POLICY, boundaries: [...sigma0(), { id: "Two", config: { parents: ["R"], ...config } }] })), {
      guard: DATA_GUARD,
      message: TWO_LISTS,
    });
    assert.deepEqual(w.g.log(), before);
  }
  // An empty list is still a list.
  assert.deepEqual(refusal(() => w.reg.declareBoundary("Two", { excluded: [], kept: [] })), { guard: DATA_GUARD, message: TWO_LISTS });
}

function test_sigma0_is_a_record_of_data(): void {
  assert.deepEqual(refusal(() => new GovernedInquiry(5 as never)), { guard: DATA_GUARD, message: "The governed facade is built from a record of Σ₀." });
  assert.deepEqual(refusal(() => new GovernedInquiry(null as never)), { guard: DATA_GUARD, message: "The governed facade is built from a record of Σ₀." });
  assert.deepEqual(refusal(() => new GovernedInquiry({ policy: POLICY, boundaries: 5 as never })), { guard: DATA_GUARD, message: "The boundaries of Σ₀ are a list." });
  assert.deepEqual(refusal(() => new GovernedInquiry(new Proxy({ policy: POLICY }, {}))), { guard: DATA_GUARD, message: ENTRY_REFUSAL });
  // A kernel refusal while Σ₀ is built crosses with its guard.
  assert.equal(refusal(() => new GovernedInquiry({ policy: POLICY, boundaries: [{ id: "B" }, { id: "B" }] })).guard, "G03");
  // Σ₀ with no boundaries and no options, and Σ₀ changed after the build, which reaches nothing.
  const spec = { policy: { a: ["observer"] as Role[] }, boundaries: [{ id: "S" }], options: { monotoneOnly: true } };
  const g = new GovernedInquiry(spec);
  spec.policy.a = ["registrar"];
  spec.boundaries[0]!.id = "T";
  assert.deepEqual(Object.keys(g.handleFor("a")), ROLE_METHODS.observer);
  g.handleFor("a").observePositive("S", p(), "s");
  assert.equal(g.log().length, 1);
  assert.deepEqual(new GovernedInquiry({ policy: {} }).log(), []);
  // Σ₀ with no boundaries declares none: a cover of ⊤_B by the one boundary declared after it is
  // valid, and glues an observation on that boundary to ⊤_B.
  const bare = new GovernedInquiry({ policy: { ob: ["observer"], reg: ["registrar"] } });
  bare.handleFor("reg").declareBoundary("S");
  bare.handleFor("ob").observePositive("S", p(), "s");
  assert.equal(bare.status("⊤_B", p()), "Open");
  bare.handleFor("reg").witnessCover("⊤_B", ["S"]);
  assert.equal(bare.status("⊤_B", p()), "Grounded");
}

// ---------------------------------------------------------------------------------------------
// Errors, withdrawal, and theorems.

function test_a_kernel_error_crosses_as_a_fresh_one(): void {
  const w = world({ monotoneOnly: true });
  // An error with no guard crosses as a plain Error with the same message.
  let thrown: unknown;
  try {
    w.reg.declareBoundary("X", { parents: 5 as never });
  } catch (error) {
    thrown = error;
  }
  assert.equal((thrown as Error).constructor, Error);
  assert.equal((thrown as Error).message, "parents is not iterable");
  assert.equal(guardOf(thrown), undefined);
  // A guarded refusal keeps its guard and message.
  assert.deepEqual(refusal(() => w.reg.declareBoundary("X", { parents: ["nope"] })), { guard: "G01", message: 'Unknown boundary "nope".' });
  assert.deepEqual(refusal(() => w.ob.observePositive("nope", p(), "o")), { guard: "G01", message: 'Unknown boundary "nope".' });
  // A query that names an undeclared boundary is refused by each reader that evaluates it, alike.
  const undeclared = forall("x", "nope", inv("x"));
  const queried = refusal(() => w.g.status("R", undeclared));
  assert.equal(queried.guard, "G01");
  assert.deepEqual(refusal(() => w.g.narrowingProvenance("R", undeclared)), queried);
  assert.deepEqual(w.g.log(), []);
  // Withdraw under monotoneOnly is refused by the kernel; an unknown id withdraws nothing.
  w.reg.addIncompatibility("R", p(), q(), "c1");
  assert.deepEqual(refusal(() => w.reg.withdraw("c1")), { guard: "G58", message: "Withdraw is forbidden when monotoneOnly is enabled." });
  assert.equal(w.g.log().length, 1);
  const v = world();
  assert.equal(v.reg.withdraw("none"), false);
  assert.deepEqual(v.g.log(), []);
}

function test_each_kind_of_constraint_is_withdrawn_as_its_kind(): void {
  const w = world();
  w.reg.addIncompatibility("R", p(), q(), "c1");
  w.reg.addStructuralCollapse("R", p(), "c2");
  w.reg.witnessCover("K", ["K1", "K2"], "c3");
  w.reg.closeDomain("K", "c4");
  for (const id of ["c1", "c2", "c3", "c4", "c1"]) {
    w.reg.withdraw(id);
  }
  assert.deepEqual(
    w.g.log().slice(4).map((entry) => [entry.text, entry.kinds]),
    [
      ["Σ5:Withdraw(c1)", ["withdraw-incompatibility"]],
      ["Σ6:Withdraw(c2)", ["withdraw-collapse"]],
      ["Σ7:Withdraw(c3)", ["withdraw-cover"]],
      ["Σ8:Withdraw(c4)", ["withdraw-closure"]],
    ],
  );
}

function test_a_theorem_is_recorded_only_through_a_checked_proof(): void {
  const w = world();
  // No method takes a bare theorem: every handle carries only methods of HANDLE_METHODS, and
  // recordTheorem takes a proof.
  for (const handle of handlesOf(w)) {
    for (const method of Object.keys(handle)) {
      assert.ok((HANDLE_METHODS as readonly string[]).includes(method));
    }
  }
  // A proof whose ground is not live is refused, with the bare engine's guard, and logs nothing.
  const refused = w.cl.recordTheorem(orIntro(), "t1");
  const bare = bareWorld().e;
  const bareRefused = admitVerifiedDerivation(bare, orIntro(), "t1");
  assert.deepEqual(refused, bareRefused);
  assert.equal(guardOf(refused), guardOf(bareRefused));
  assert.notEqual(guardOf(refused), undefined);
  assert.deepEqual(w.g.log(), []);
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  // The mode crosses to the verifier: a proof UL-Core admits is refused under UL-Minimal outside
  // monotoneOnly, as the bare engine refuses it.
  bare.observePositive("R", addId("0"), "zero_is_add_id");
  const minimal = w.cl.recordTheorem(orIntro(), "t1", "UL-Minimal");
  assert.deepEqual(minimal, admitVerifiedDerivation(bare, orIntro(), "t1", "UL-Minimal"));
  assert.equal(guardOf(minimal), "G44d");
  assert.equal(w.g.log().length, 1);
  const recorded = w.cl.recordTheorem(orIntro(), "t1");
  assert.equal(recorded.ok, true);
  assert.equal(guardOf(recorded), undefined);
  assert.equal(w.g.status("R", or(addId("0"), inv("2"))), "Grounded");
}

// ---------------------------------------------------------------------------------------------
// Declare is atomic.

function test_a_declare_the_engine_refuses_is_rolled_back(): void {
  // G30 under monotoneOnly: a handle declared after ⊤_B is closed would widen Dom(⊤_B).
  const w = world({ monotoneOnly: true });
  assert.equal(w.reg.closeDomain("⊤_B"), "c1");
  const before = observation(w.g);
  const widening = refusal(() => w.reg.declareBoundary("Z", { handles: [{ id: "n", criterion: "c_n", kind: "structural" }] }));
  assert.equal(widening.guard, "G30");
  assert.deepEqual(observation(w.g), before);
  // Z is undeclared again, so a lawful Declare of it logs exactly one entry.
  w.reg.declareBoundary("Z");
  assert.deepEqual(w.g.log().slice(1), [{ stage: 2, actor: "reg", text: "Σ2:Declare(boundaries)", kinds: ["declare-boundary"], modes: ["monotone-only"] }]);

  // G03: a cover id that reuses a constraint id.
  const v = world();
  assert.equal(v.reg.addIncompatibility("K", p(), q(), "c1"), "c1");
  const reused = refusal(() => v.reg.registerCover("K", ["K1", "K2"], "c1"));
  assert.deepEqual(reused, { guard: "G03", message: 'The cover "c1" registered on the boundary system reuses a constraint identifier of this inquiry.' });
  assert.equal(v.reg.registerCover("K", ["K1", "K2"]), "cover1");
  assert.deepEqual(
    v.g.log().map((entry) => [entry.actor, entry.kinds]),
    [
      ["reg", ["constrain-incompatibility"]],
      ["reg", ["declare-cover"]],
    ],
  );
}

// ---------------------------------------------------------------------------------------------
// Refinement targets, and X3, X4 and X5 against the claimant.

const el = (relation: string, handle: string): Item => atom(relation, [{ role: "el", handle }]);

/** ∀(variable : ℝ*) relation(variable). */
const overStar = (relation: string, variable = "x"): Item => forall(variable, "R_star", el(relation, variable));

/** A refinement into ℝ* of ∀(x : from) relation(x), split by δ. */
function into(relation: string, criterionItem: Item, fromBoundary = "R"): M1RefinementRequest {
  return { fromBoundary, toBoundary: "R_star", originalUniversal: forall("x", fromBoundary, el(relation, "x")), targetRelation: relation, criterionItem };
}

/** The alias ~AddId(2) → Nonzero(2), which links δ = ~AddId(x) to the target relation Nonzero. */
const alias = (): Item => implies(flip(addId("2")), el("Nonzero", "2"));

/** A world of the four actors over another Σ₀. */
function worldOver(boundaries: ReturnType<typeof sigma0>): World {
  const g = new GovernedInquiry({ policy: POLICY, boundaries });
  return { g, cl: g.handleFor("cl"), ob: g.handleFor("ob"), reg: g.handleFor("reg"), ar: g.handleFor("ar") };
}

/** Σ₀ with a grandparent G of ℝ that declares ℝ's handles, so that ℝ* can be asked for from G. */
function sigmaUnderG(): ReturnType<typeof sigma0> {
  const [r, ...rest] = sigma0();
  const handles = r!.config!.handles!;
  return [{ id: "G", config: { handles } }, { id: "R", config: { ...r!.config, parents: ["G"] } }, ...rest];
}

/** The base of the scenarios of the residual assessment: ℝ* and seven observations on ℝ. */
function scenarioBase(w: World): void {
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  w.ob.observePositive("R", inv("2"), "two_inv");
  w.ob.observeNegative("R", el("Nonzero", "0"), "zero_is_zero");
  w.ob.observePositive("R", el("Nonzero", "2"), "two_nonzero");
  w.ob.observePositive("R", el("Real", "0"), "zero_real");
  w.ob.observePositive("R", el("Real", "2"), "two_real");
}

/** The violation of a refused refinement, or undefined for an admitted one. */
function violationOf(result: ReturnType<World["cl"]["refineBoundary"]>): string | undefined {
  return result.ok ? undefined : result.violation;
}

function test_a_refinement_target_is_closed_only_slot_by_slot(): void {
  const w = world();
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  // X4 through the target: no refinement yet, so neither a closure nor a slot closure.
  const before = observation(w.g);
  assert.deepEqual(refusal(() => w.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetRefused("R_star") });
  assert.deepEqual(refusal(() => w.reg.closeSlot("R_star", genRStar())), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Invertible") });
  assert.deepEqual(observation(w.g), before);
  // A refused refinement unlocks nothing.
  assert.equal(violationOf(w.cl.refineBoundary(request())), "M1-unbound-criterion");
  assert.deepEqual(refusal(() => w.reg.closeSlot("R_star", genRStar())), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Invertible") });
  // A boundary that is no target is closed whole, never slot by slot, and so is a target's parent.
  assert.equal(w.reg.closeDomain("K"), "c1");
  assert.deepEqual(refusal(() => w.reg.closeSlot("K", forall("x", "K", p()))), { guard: SLOT_GUARD, message: notATarget("K") });
  assert.deepEqual(refusal(() => w.reg.closeSlot("R", genR())), { guard: SLOT_GUARD, message: notATarget("R") });
  // An admitted refinement into it unlocks its slot, up to the names of bound variables (the
  // walk-through's step 4), and the target is still never closed whole.
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  assert.equal(w.cl.refineBoundary(request()).ok, true);
  assert.deepEqual(refusal(() => w.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetRefused("R_star") });
  assert.equal(w.reg.closeSlot("R_star", forall("y", "R_star", inv("y"))), "c2");
  assert.deepEqual(w.g.log().slice(-1)[0], {
    stage: 6,
    actor: "reg",
    text: "Σ6:CloseSlot(R_star, ∀(y:R_star).Invertible(el:y))",
    kinds: ["close-slot"],
    modes: [],
  });
  assert.equal(w.reg.closeSlot("R_star", genRStar()), "c3");
  // Only ∀(x : ℝ*) R(t̄) itself: no compound body, no domain constraint, no ≈_T body, no other
  // quantifier, domain or item; and no other relation of the same universal.
  const before2 = observation(w.g);
  for (const u of [
    forall("x", "R_star", and(inv("x"), addId("x"))),
    forall("x", "R_star", implies(addId("x"), inv("x"))),
    forall("x", "R_star", flip(inv("x"))),
    forall("x", "R_star", inv("x"), flip(addId("x"))),
    forall("x", "R_star", equiv("R_star", "x", "x")),
    exists("x", "R_star", inv("x")),
    genR(),
    inv("2"),
  ]) {
    assert.deepEqual(refusal(() => w.reg.closeSlot("R_star", u)), { guard: SLOT_GUARD, message: notASlot("R_star") });
  }
  assert.deepEqual(refusal(() => w.reg.closeSlot("R_star", overStar("AddId"))), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "AddId") });
  assert.deepEqual(observation(w.g), before2);
  // A target is a sub-boundary of its parent without the excluded handles.
  assert.deepEqual(refusal(() => w.ob.observePositive("R_star", addId("0"), "r0")).guard, "G05");
  w.ob.observePositive("R_star", addId("2"), "r2");

  // An entry asked from a grandparent or from ⊤_B is refused, though admitted; the same request
  // from the declared parent opens the slot.
  const v = worldOver(sigmaUnderG());
  v.reg.declareRefinementTarget("R_star", "R", ["0"]);
  for (const [i, from] of ["G", TOP_BOUNDARY].entries()) {
    v.ob.observeNegative(from, inv("0"), `zero_no_inv_${i}`);
    v.ob.observePositive(from, addId("0"), `zero_is_add_id_${i}`);
    assert.equal(v.cl.refineBoundary(into("Invertible", flip(addId("x")), from)).ok, true, from);
  }
  assert.deepEqual(
    v.g.narrowingProvenance("R_star", genRStar()).map((entry) => entry.request.fromBoundary),
    ["G", TOP_BOUNDARY],
  );
  assert.deepEqual(refusal(() => v.reg.closeSlot("R_star", genRStar())), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Invertible") });
  v.ob.observeNegative("R", inv("0"), "zero_no_inv");
  v.ob.observePositive("R", addId("0"), "zero_is_add_id");
  assert.equal(v.cl.refineBoundary(request()).ok, true);
  assert.equal(v.reg.closeSlot("R_star", genRStar()), "c1");

  // The scenarios A–D of the residual assessment: a refused request unlocks no slot, and only the
  // slot of an admitted refinement is closed.
  // A: ∀Nonzero split by Nonzero(x) itself is refused and logs nothing; the honest request opens
  // ∀Invertible alone, so ∀Nonzero and ∀Real over ℝ* stay Open.
  const a = world();
  scenarioBase(a);
  const logged = a.g.log().length;
  assert.equal(violationOf(a.cl.refineBoundary(into("Nonzero", el("Nonzero", "x")))), "M1-circular");
  assert.equal(a.g.log().length, logged);
  assert.equal(a.cl.refineBoundary(request()).ok, true);
  assert.deepEqual(refusal(() => a.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetRefused("R_star") });
  for (const relation of ["Nonzero", "Real"]) {
    assert.deepEqual(refusal(() => a.reg.closeSlot("R_star", overStar(relation))), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", relation) });
  }
  assert.equal(a.reg.closeSlot("R_star", overStar("Invertible")), "c1");
  assert.deepEqual(
    ["Invertible", "Nonzero", "Real"].map((relation) => a.g.status("R_star", overStar(relation))),
    ["Grounded", "Open", "Open"],
  );
  assert.equal(a.g.status("R", forall("x", "R", el("Nonzero", "x"))), "Excluded");
  // B: with the alias observed first, ∀Nonzero split by ~AddId(x) is refused, so its slot stays shut.
  const b = world();
  scenarioBase(b);
  b.ob.observePositive("R", alias(), "alias");
  assert.equal(violationOf(b.cl.refineBoundary(into("Nonzero", flip(addId("x"))))), "M1-circular");
  assert.equal(b.cl.refineBoundary(request()).ok, true);
  assert.deepEqual(refusal(() => b.reg.closeSlot("R_star", overStar("Nonzero"))), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Nonzero") });
  assert.equal(b.g.status("R_star", overStar("Nonzero")), "Open");
  // C: ∀Real was never refuted, so its request is refused and its slot stays shut.
  const c = world();
  scenarioBase(c);
  assert.equal(violationOf(c.cl.refineBoundary(into("Real", flip(addId("x"))))), "M2-not-refuted");
  assert.equal(c.cl.refineBoundary(request()).ok, true);
  assert.deepEqual(refusal(() => c.reg.closeSlot("R_star", overStar("Real"))), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Real") });
  // D: no refinement at all. The bare engine closes ℝ* whole; the facade closes nothing.
  const d = world();
  scenarioBase(d);
  assert.deepEqual(refusal(() => d.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetRefused("R_star") });
  assert.deepEqual(refusal(() => d.reg.closeSlot("R_star", overStar("Invertible"))), { guard: SLOT_GUARD, message: notAnswered("R_star", "R", "Invertible") });
  assert.equal(d.g.status("R_star", overStar("Invertible")), "Open");
  const bare = bareWorld();
  bareCall(bare.b, bare.e, "declareRefinementTarget", ["R_star", "R", ["0"]]);
  bare.e.observePositive("R", inv("2"), "two_inv");
  assert.equal(bare.e.closeDomain("R_star"), "c1");
  assert.equal(bare.e.evaluate([overStar("Invertible")]).localStatus("R_star", overStar("Invertible")), "Grounded");
}

/** Σ₀ for a meet that adds an ancestor: ℝ and M under H1 and H2, M not yet their meet. */
function sigmaMeet(): ReturnType<typeof sigma0> {
  const r = sigma0()[0]!;
  const handles = r.config!.handles!;
  return [
    { id: "H1", config: { handles } },
    { id: "H2", config: { handles } },
    { id: "M", config: { parents: ["H1", "H2"] } },
    { id: "R", config: { ...r.config, parents: ["H1", "H2"] } },
  ];
}

/** The run of rule 3 up to its admission: ∀(x : ℝ) Nonzero(x) into ℝ*, split by ~AddId(x). */
function nonzeroAdmitted(w: World): void {
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", el("Nonzero", "0"), "zero_is_zero");
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  w.ob.observePositive("R", el("Nonzero", "2"), "two_nonzero");
  assert.equal(w.cl.refineBoundary(into("Nonzero", flip(addId("x")))).ok, true);
  assert.deepEqual(w.g.standingObligations(), []);
}

function test_a_slot_closure_is_granted_whatever_the_refinements_standing(): void {
  const nonzero = overStar("Nonzero");
  // CORE-16 marks the refinement, and CORE-20's slot report lists the standing beside the slot.
  const lost = (w: World, code: string, how: string): void => {
    assert.deepEqual(
      w.g.standingObligations().map((s) => s.code),
      [code],
      how,
    );
    assert.deepEqual(
      w.g.narrowingProvenance("R_star", nonzero).map((entry) => entry.standing.map((s) => s.code)),
      [[code]],
      how,
    );
  };
  // Lost standing, then closed (scenario B′ is the alias): the slot is granted, and granted again
  // after a withdraw-closure. The alias on M is in scope only once M is an ancestor of ℝ.
  const turns: readonly (readonly [string, (w: World) => void, string])[] = [
    ["an alias", (w) => w.ob.observePositive("R", alias(), "alias"), "M1-circular"],
    ["a meet that adds an ancestor", (w) => w.reg.defineMeet("H1", "H2", "M"), "M1-circular"],
    ["a retracted counterexample", (w) => void w.ar.retract("zero_is_zero"), "M2-not-refuted"],
  ];
  for (const [how, turn, code] of turns) {
    const w = worldOver(sigmaMeet());
    w.ob.observePositive("M", alias(), "alias_on_m");
    nonzeroAdmitted(w);
    turn(w);
    lost(w, code, how);
    assert.equal(w.g.status("R_star", nonzero), "Open", how);
    assert.equal(w.reg.closeSlot("R_star", nonzero, "s1"), "s1", how);
    // Grounded by enumeration over Dom(ℝ*) = {2}.
    assert.equal(w.g.status("R_star", nonzero), "Grounded", how);
    lost(w, code, how);
    assert.equal(w.reg.withdraw("s1"), true, how);
    assert.equal(w.g.status("R_star", nonzero), "Open", how);
    assert.equal(w.reg.closeSlot("R_star", overStar("Nonzero", "y"), "s2"), "s2", how);
    assert.equal(w.g.status("R_star", nonzero), "Grounded", how);
    lost(w, code, how);
  }
  // Closed, then lost standing: the slot closure stays.
  const w = worldOver(sigmaMeet());
  nonzeroAdmitted(w);
  assert.equal(w.reg.closeSlot("R_star", nonzero), "c1");
  w.ob.observePositive("R", alias(), "alias");
  lost(w, "M1-circular", "closed first");
  assert.equal(w.g.status("R_star", nonzero), "Grounded");
}

function test_x3_x4_and_x5_are_out_of_the_claimants_reach(): void {
  const w = world();
  // X3 needs a Declare and a structural collapse, X4 a Declare and a CloseDomain or a CloseSlot, X5
  // a Retract.
  for (const method of ["declareBoundary", "declareRefinementTarget", "addStructuralCollapse", "closeDomain", "closeSlot", "retract", "withdraw", "observeNegative"]) {
    assert.equal(untyped(w.cl)[method], undefined, method);
  }
  // From any state the claimant reaches alone, its moves make no gating kind.
  honest(w);
  w.cl.refineBoundary(request());
  w.cl.recordTheorem(orIntro(), "t1");
  const claimantKinds = w.g
    .log()
    .filter((entry) => entry.actor === "cl")
    .flatMap((entry) => entry.kinds);
  assert.deepEqual(claimantKinds, ["refine-boundary", "record-theorem"]);
  assert.equal(
    claimantKinds.some((kind) => GATING[kind]),
    false,
  );
  // X4 by the registrar on a target with no refinement into it is refused, whole or slot by slot.
  w.reg.declareRefinementTarget("T2", "R", ["0"]);
  assert.deepEqual(refusal(() => w.reg.closeDomain("T2")), { guard: TARGET_GUARD, message: targetRefused("T2") });
  assert.deepEqual(refusal(() => w.reg.closeSlot("T2", forall("x", "T2", inv("x")))), { guard: SLOT_GUARD, message: notAnswered("T2", "R", "Invertible") });
  assert.equal(w.g.status("T2", forall("x", "T2", inv("x"))), "Open");
}

// ---------------------------------------------------------------------------------------------
// Against the bare engine.

/** A bare registry and engine with the same Σ₀. */
function bareWorld(options?: EngineOptions): { b: BoundarySystem; e: InquiryEngine } {
  const b = new BoundarySystem();
  for (const declared of sigma0()) {
    b.defineBoundary(declared.id, bareConfig(declared.config));
  }
  return { b, e: new InquiryEngine(b, options) };
}

/** The BoundaryConfig a data config stands for. */
function bareConfig(config: DataBoundaryConfig = {}): BoundaryConfig {
  const { excluded, kept, ...declared } = config;
  if (excluded !== undefined) {
    return { ...declared, handleFilter: (h) => !excluded.includes(h.id) };
  }
  if (kept !== undefined) {
    return { ...declared, handleFilter: (h) => kept.includes(h.id) };
  }
  return declared;
}

/** One call made on the bare registry and engine. */
function bareCall(b: BoundarySystem, e: InquiryEngine, method: HandleMethod, args: readonly unknown[]): unknown {
  const a = structuredClone(args) as never[];
  const synced = <T>(value: T): T => {
    void e.stage;
    return value;
  };
  switch (method) {
    case "observePositive":
      return e.observePositive(a[0]!, a[1]!, a[2]!, a[3]);
    case "observeNegative":
      return e.observeNegative(a[0]!, a[1]!, a[2]!, a[3]);
    case "retract":
      return e.retract(a[0]!);
    case "refineBoundary":
      return e.refineBoundary(a[0]!);
    case "recordTheorem":
      return admitVerifiedDerivation(e, a[0]!, a[1]!, a[2]);
    case "addIncompatibility":
      return e.addIncompatibility(a[0]!, a[1]!, a[2]!, a[3]);
    case "addStructuralCollapse":
      return e.addStructuralCollapse(a[0]!, a[1]!, a[2]);
    case "witnessCover":
      return e.witnessCover(a[0]!, a[1]!, a[2]);
    case "closeDomain":
      return e.closeDomain(a[0]!, a[1]);
    case "closeSlot":
      return e.closeSlot(a[0]!, a[1]!, a[2]);
    case "withdraw":
      return e.withdraw(a[0]!);
    case "declareBoundary":
      return synced(b.defineBoundary(a[0]!, bareConfig(a[1])));
    case "declareRefinementTarget":
      return synced(b.defineBoundary(a[0]!, bareConfig({ parents: [a[1]!], excluded: a[2]! })));
    case "declareDisjoint":
      return synced(b.declareDisjoint(a[0]!, a[1]!));
    case "defineMeet":
      return synced(b.defineMeet(a[0]!, a[1]!, a[2]!));
    case "registerCover":
      return synced(b.registerCover(a[0]!, a[1]!, a[2]));
  }
}

type Outcome = { readonly returned: unknown; readonly guard: GuardId | undefined } | { readonly thrown: string; readonly guard: GuardId | undefined };

function outcomeOf(run: () => unknown): Outcome {
  try {
    const returned = run();
    return { returned, guard: guardOf(returned) };
  } catch (error) {
    return { thrown: (error as Error).message, guard: guardOf(error) };
  }
}

function bareLog(e: InquiryEngine): readonly unknown[] {
  return e.transitionEntries.map((entry) => ({ text: entry.text, kinds: [...entry.kinds], modes: [...entry.modes] }));
}

function facadeLog(log: readonly ActorLogEntry[]): readonly unknown[] {
  return log.map((entry) => ({ text: entry.text, kinds: [...entry.kinds], modes: [...entry.modes] }));
}

function test_r_to_r_star_is_admitted_with_the_bare_engines_verdicts(): void {
  const w = world();
  honest(w);
  const result = w.cl.refineBoundary(request());

  const { b, e } = bareWorld();
  bareCall(b, e, "declareRefinementTarget", ["R_star", "R", ["0"]]);
  e.observeNegative("R", inv("0"), "zero_no_inv");
  e.observePositive("R", addId("0"), "zero_is_add_id");
  const bareResult = e.refineBoundary(request());

  assert.deepEqual(result, bareResult);
  assert.equal(result.ok, true);
  assert.equal(w.g.status("R", genR()), "Excluded");
  for (const [boundary, item] of probes()) {
    assert.deepEqual(outcomeOf(() => w.g.status(boundary, item)), outcomeOf(() => e.evaluate([item]).localStatus(boundary, item)));
  }
  assert.deepEqual(w.g.standingObligations(), structuredClone(e.evaluate().standingObligations()));
  assert.deepEqual(w.g.narrowingProvenance("R_star", genRStar()), structuredClone(e.evaluate().narrowingProvenanceOf("R_star", genRStar())));
  assert.deepEqual(facadeLog(w.g.log()), bareLog(e));
  assert.deepEqual(
    w.g.log().map((entry) => entry.actor),
    ["reg", "ob", "ob", "cl"],
  );
}

const ACTOR_OF: Readonly<Record<HandleMethod, Actor>> = {
  observePositive: "ob",
  observeNegative: "ob",
  retract: "ar",
  refineBoundary: "cl",
  recordTheorem: "cl",
  addIncompatibility: "reg",
  addStructuralCollapse: "reg",
  witnessCover: "reg",
  closeDomain: "reg",
  closeSlot: "reg",
  withdraw: "reg",
  declareBoundary: "reg",
  declareRefinementTarget: "reg",
  declareDisjoint: "reg",
  defineMeet: "reg",
  registerCover: "reg",
};

/** A random call with plain-data arguments; undefined when it would replace a meet. */
function randomCall(rng: Rng, n: number, ids: { observed: string[]; constraints: string[]; meets: Map<string, string> }): readonly [HandleMethod, unknown[]] | undefined {
  const bounds = ["R", "K", "K1", "K2", "A", "B", "M1", "M2", "R_star", "T2", "Z1", "Z2", "none"];
  const items = (): Item => rng.pick([p(), q(), addId("0"), addId("2"), inv("0"), inv("2")]);
  const constraintId = (): string => {
    const id = `c${n}`;
    ids.constraints.push(id);
    return id;
  };
  const method = rng.pick(HANDLE_METHODS);
  switch (method) {
    case "observePositive":
    case "observeNegative": {
      const id = `o${n}`;
      ids.observed.push(id);
      const fixed = method === "observePositive" ? addId("0") : inv("0");
      return [method, [rng.bool(0.6) ? "R" : rng.pick(bounds), rng.bool(0.4) ? fixed : items(), id, undefined]];
    }
    case "retract":
      return [method, [rng.pick([...ids.observed, "none"])]];
    case "refineBoundary":
      return [method, [{ ...request(), toBoundary: rng.pick(["R_star", "R_star", "T2", "K"]) }]];
    case "recordTheorem": {
      const proof: ProofNode = rng.bool()
        ? { kind: "or-intro", witness: { kind: "live-ground", boundary: "R", polarity: "+", item: items() }, side: rng.pick(["left", "right"] as const), other: items() }
        : { kind: "live-ground", boundary: rng.pick(["R", "K"]), polarity: rng.pick(["+", "-"] as const), item: items() };
      return [method, [proof, `t${n}`, undefined]];
    }
    case "addIncompatibility":
      return [method, [rng.pick(bounds), items(), items(), constraintId()]];
    case "addStructuralCollapse":
      return [method, [rng.pick(bounds), items(), constraintId()]];
    case "witnessCover":
      return [method, [rng.pick(["K", "K", "R"]), rng.pick([["K1", "K2"], ["K1"], ["K2", "M1"]]), constraintId()]];
    case "closeDomain":
      return [method, [rng.bool(0.4) ? rng.pick(["R_star", "T2"]) : rng.pick(bounds), constraintId()]];
    case "closeSlot": {
      const d = rng.bool(0.7) ? rng.pick(["R_star", "T2"]) : rng.pick(bounds);
      const v = rng.pick(["x", "y"]);
      const u = rng.pick([
        forall(v, d, inv(v)),
        forall(v, d, inv(v)),
        forall(v, d, inv(v)),
        forall(v, d, addId(v)),
        forall(v, d, flip(inv(v))),
        forall(v, rng.pick(bounds), inv(v)),
        forall(v, d, inv(v), flip(addId(v))),
        forall(v, d, or(inv(v), addId(v))),
        forall(v, d, p()),
      ]);
      return [method, [d, u, constraintId()]];
    }
    case "withdraw":
      return [method, [rng.pick([...ids.constraints, "none"])]];
    case "declareBoundary": {
      const configs: DataBoundaryConfig[] = [{}, { parents: [rng.pick(bounds)] }, { parents: ["R"], excluded: ["0"] }, { parents: ["R"], kept: ["2"] }, { nativeRelations: ["P"] }];
      return [method, [rng.pick(["Z1", "Z2"]), rng.pick(configs)]];
    }
    case "declareRefinementTarget":
      return [method, [rng.pick(["R_star", "T2"]), rng.pick(["R", "K"]), rng.pick([["0"], ["2"], []])]];
    case "declareDisjoint":
      return [method, [rng.pick(bounds), rng.pick(bounds)]];
    case "defineMeet": {
      const [a, b, m] = rng.pick([
        ["A", "B", rng.pick(["M1", "M2"])],
        ["K1", "K2", rng.pick(["K", "M1"])],
        [rng.pick(bounds), rng.pick(bounds), rng.pick(bounds)],
      ]);
      const previous = ids.meets.get([a, b].sort().join("|"));
      return previous === undefined || previous === m ? [method, [a, b, m]] : undefined;
    }
    case "registerCover":
      return [method, [rng.pick(["K", "R"]), rng.pick([["K1", "K2"], ["K1"]]), rng.bool() ? `v${n}` : undefined]];
  }
}

/** The calls of honest() and the refinement they admit, as drawn calls. */
const HONEST_CALLS: readonly (readonly [HandleMethod, unknown[]])[] = [
  ["declareRefinementTarget", ["R_star", "R", ["0"]]],
  ["observeNegative", ["R", inv("0"), "zero_no_inv", undefined]],
  ["observePositive", ["R", addId("0"), "zero_is_add_id", undefined]],
  ["refineBoundary", [request()]],
];

/**
 * The facade's own refusal of CloseSlot(d, u), read from the run: the targets declared so far, each
 * with its parent, and the bare engine's narrowing provenance. Undefined when the facade passes the
 * call to the engine.
 */
function slotRefusal(e: InquiryEngine, targets: ReadonlyMap<string, string>, d: string, u: Item): Outcome | undefined {
  const parent = targets.get(d);
  if (parent === undefined) {
    return { thrown: notATarget(d), guard: SLOT_GUARD };
  }
  if (u.kind !== "forall" || u.domain !== d || u.domainConstraint !== undefined || u.body.kind !== "atom") {
    return { thrown: notASlot(d), guard: SLOT_GUARD };
  }
  const relation = u.body.relation;
  const read = outcomeOf(() => e.evaluate([u]).narrowingProvenanceOf(d, u));
  if (!("returned" in read)) {
    return read;
  }
  const asked = read.returned as readonly NarrowingProvenanceEntry[];
  return asked.some((entry) => entry.request.fromBoundary === parent && entry.request.targetRelation === relation)
    ? undefined
    : { thrown: notAnswered(d, parent, relation), guard: SLOT_GUARD };
}

function test_random_runs_agree_with_the_bare_engine(): void {
  let compared = 0;
  let gated = 0;
  let slotsRefused = 0;
  let slotsClosed = 0;
  let admitted = 0;
  const { seeds, replay } = suiteSeeds(GOVERNED_SUITE, 20);
  for (const seed of seeds) {
    const rng = new Rng(seed);
    const w = world();
    const { b, e } = bareWorld();
    const ids = { observed: [] as string[], constraints: [] as string[], meets: new Map<string, string>() };
    const targets = new Map<string, string>();
    for (let n = 1; n <= 40; n += 1) {
      // Odd seeds start on the honest path of ℝ → ℝ*, so that refinements are admitted and open their slots.
      const drawn = seed % 2 === 1 && n <= HONEST_CALLS.length ? HONEST_CALLS[n - 1] : randomCall(rng, n, ids);
      if (drawn === undefined) {
        continue;
      }
      const [method, args] = drawn;
      const actor = ACTOR_OF[method];
      const before = w.g.log().length;
      const facade = outcomeOf(() => call(w.g.handleFor(actor), method, ...structuredClone(args)));
      if (method === "closeDomain" && targets.has(args[0] as string)) {
        // The facade's own refusal: the bare engine has none.
        assert.deepEqual(facade, { thrown: targetRefused(args[0] as string), guard: TARGET_GUARD }, `seed ${seed}, call ${n}`);
        gated += 1;
        continue;
      }
      if (method === "closeSlot") {
        const refusedSlot = slotRefusal(e, targets, args[0] as string, args[1] as Item);
        if (refusedSlot !== undefined) {
          assert.deepEqual(facade, refusedSlot, `seed ${seed}, call ${n}`);
          assert.equal(w.g.log().length, before);
          slotsRefused += 1;
          continue;
        }
      }
      const bare = outcomeOf(() => bareCall(b, e, method, args));
      assert.deepEqual(facade, structuredClone(bare), `seed ${seed}, call ${n}: ${method}; replay with UL_FUZZ_SEED=${seed}`);
      assert.deepEqual(facadeLog(w.g.log()), bareLog(e), `seed ${seed}, call ${n}`);
      for (const entry of w.g.log().slice(before)) {
        assert.equal(entry.actor, actor);
      }
      if ("returned" in facade) {
        if (method === "closeSlot") {
          slotsClosed += 1;
        }
        if (method === "declareRefinementTarget") {
          targets.set(args[0] as string, args[1] as string);
        }
        if (method === "refineBoundary" && (facade.returned as { ok: boolean }).ok) {
          admitted += 1;
        }
        if (method === "defineMeet") {
          ids.meets.set([args[0], args[1]].sort().join("|"), args[2] as string);
        }
      }
      compared += 1;
    }
    for (const [boundary, item] of probes()) {
      assert.deepEqual(outcomeOf(() => w.g.status(boundary, item)), outcomeOf(() => e.evaluate([item]).localStatus(boundary, item)), `seed ${seed}`);
    }
    assert.deepEqual(w.g.standingObligations(), structuredClone(e.evaluate().standingObligations()), `seed ${seed}`);
  }
  // The runs made calls and met the facade's own refusals; one replayed seed need not.
  if (!replay) {
    assert.ok(compared > 500, `${compared} calls compared`);
    assert.ok(gated > 0, `${gated} closures of a target refused`);
    assert.ok(admitted > 0, `${admitted} refinements admitted`);
    assert.ok(slotsRefused > 0, `${slotsRefused} slot closures refused by the facade`);
    assert.ok(slotsClosed > 0, `${slotsClosed} slots closed after a refinement into them`);
  }
}

test("the tables are the recorded ones", test_the_tables_are_the_recorded_ones);
test("the rights helpers read the tables", test_the_rights_helpers_read_the_tables);
test("every kind a role does not hold is refused to it", test_every_kind_a_role_does_not_hold_is_refused_to_it);
test("every kind a role holds is on its handle", test_every_kind_a_role_holds_is_on_its_handle);
test("the meet replacement is refused and changes nothing", test_the_meet_replacement_is_refused_and_changes_nothing);
test("a claimant handle has no gating method in its type", test_a_claimant_handle_has_no_gating_method_in_its_type);
test("a policy that breaks a rule is refused", test_a_policy_that_breaks_a_rule_is_refused);
test("an actor the policy does not name has no handle", test_an_actor_the_policy_does_not_name_has_no_handle);
test("a handle is a frozen record of its roles' methods", test_a_handle_is_a_frozen_record_of_its_roles_methods);
test("neither this nor a wrapper nor an actor property changes who acts", test_neither_this_nor_a_wrapper_nor_an_actor_property_changes_who_acts);
test("each method logs one stage as its actor", test_each_method_logs_one_stage_as_its_actor);
test("changing arguments and results after a call changes nothing", test_changing_arguments_and_results_after_a_call_changes_nothing);
test("a proxy or a function argument is refused and changes nothing", test_a_proxy_or_a_function_argument_is_refused_and_changes_nothing);
test("only plain data crosses in", test_only_plain_data_crosses_in);
test("a getter that calls another handle never runs", test_a_getter_that_calls_another_handle_never_runs);
test("a vm global that calls another handle equals the two calls", test_a_vm_global_that_calls_another_handle_equals_the_two_calls);
test("every facade entry is listed", test_every_facade_entry_is_listed);
test("a refusal reads nothing a party threw", test_a_refusal_reads_nothing_a_party_threw);
test("nothing but data crosses out", test_nothing_but_data_crosses_out);
test("P1: a returned theorem rewritten grounds nothing", test_p1_a_returned_theorem_rewritten_grounds_nothing);
test("P2: a request rewritten after its refinement changes nothing", test_p2_a_request_rewritten_after_its_refinement_changes_nothing);
test("a standing obligation and a provenance cross out as copies", test_a_standing_obligation_and_a_provenance_cross_out_as_copies);
test("a refinement result crosses out as a fresh copy", test_a_refinement_result_crosses_out_as_a_fresh_copy);
test("P3: a target behind a getter is refused", test_p3_a_target_behind_a_getter_is_refused);
test("P4b: a party handle filter never runs", test_p4b_a_party_handle_filter_never_runs);
test("a data config keeps or leaves out inherited handles by id", test_a_data_config_keeps_or_leaves_out_inherited_handles_by_id);
test("Σ₀ is a record of data", test_sigma0_is_a_record_of_data);
test("a kernel error crosses as a fresh one", test_a_kernel_error_crosses_as_a_fresh_one);
test("each kind of constraint is withdrawn as its kind", test_each_kind_of_constraint_is_withdrawn_as_its_kind);
test("a theorem is recorded only through a checked proof", test_a_theorem_is_recorded_only_through_a_checked_proof);
test("a Declare the engine refuses is rolled back", test_a_declare_the_engine_refuses_is_rolled_back);
test("a refinement target is closed only slot by slot", test_a_refinement_target_is_closed_only_slot_by_slot);
test("a slot closure is granted whatever the refinement's standing", test_a_slot_closure_is_granted_whatever_the_refinements_standing);
test("X3, X4 and X5 are out of the claimant's reach", test_x3_x4_and_x5_are_out_of_the_claimants_reach);
test("ℝ → ℝ* is admitted with the bare engine's verdicts", test_r_to_r_star_is_admitted_with_the_bare_engines_verdicts);
test("random runs agree with the bare engine", test_random_runs_agree_with_the_bare_engine);
