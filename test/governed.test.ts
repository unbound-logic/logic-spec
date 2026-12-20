// The transition rights and the governed facade (docs/records/2026-12-19-transition-rights.md).
// The tables of src/rights.ts are checked against the record, and every refusal they imply is
// generated from them: a method of a kind the actor's roles do not hold is absent from its handle,
// and a call that would make such a kind is refused at the gate. The handle binds its actor in a
// closure, so no `this`, wrapper or `actor` property changes who acts. Only plain data crosses the
// facade: a Proxy or a function is refused before the gate, a getter is read once, and no argument
// or returned object stays shared with the kernel, which the per-method tests below show against a
// control run and the walk over every returned value. A random differential runs the same calls
// through the handles and through the bare engine and compares every answer, refusal and stage.

import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type BoundaryConfig } from "../src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "../src/deduction.ts";
import { EvaluationSnapshot, InquiryEngine, type EngineOptions, type M1RefinementRequest } from "../src/engine.ts";
import { GovernedInquiry, type ActorLogEntry } from "../src/governed.ts";
import { GUARD_IDS, guardOf, type GuardId } from "../src/guards.ts";
import {
  DATA_GUARD,
  GATING,
  HANDLE_METHODS,
  METHOD_KINDS,
  RIGHTS,
  RIGHTS_GUARD,
  ROLES,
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
import { atom, flip, forall, or, type Item } from "../src/syntax.ts";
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

const ENTRY_REFUSAL =
  "Only plain data crosses the governed facade: an argument holds a function, a Proxy or another value structuredClone refuses.";
const TWO_LISTS = "A boundary config names at most one of excluded, kept and handles.";
const targetWaits = (target: string): string => `CloseDomain of the refinement target "${target}" waits for an admitted refinement into it.`;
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
  { method: "withdraw", actor: "reg", setup: (w) => w.reg.addIncompatibility("R", p(), q(), "c1"), args: () => ["c1"], logs: "withdraw-incompatibility" },
  { method: "declareBoundary", actor: "reg", setup: () => {}, args: () => ["Z", { parents: ["R"], excluded: ["2"] }], logs: "declare-boundary" },
  { method: "declareRefinementTarget", actor: "reg", setup: () => {}, args: () => ["R_star", "R", ["0"]], logs: "declare-boundary" },
  { method: "declareDisjoint", actor: "reg", setup: () => {}, args: () => ["K1", "K2"], logs: "declare-disjointness" },
  { method: "defineMeet", actor: "reg", setup: () => {}, args: () => ["A", "B", "M1"], logs: "declare-meet" },
  { method: "registerCover", actor: "reg", setup: () => {}, args: () => ["K", ["K1", "K2"], "rc"], logs: "declare-cover" },
];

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
  // CloseDomain, WitnessCover, Constrain and Withdraw; the meet replacement has no holder.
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
    withdraw: ["withdraw-incompatibility", "withdraw-collapse", "withdraw-cover", "withdraw-closure"],
    declareBoundary: ["declare-boundary"],
    declareRefinementTarget: ["declare-boundary"],
    declareDisjoint: ["declare-disjointness"],
    defineMeet: ["declare-meet", "declare-meet-replacement"],
    registerCover: ["declare-cover"],
  });
  // The three guards are distinct registered ids.
  const guards = [RIGHTS_GUARD, TARGET_GUARD, DATA_GUARD];
  assert.equal(new Set(guards).size, 3);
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
  // 18 kinds by 4 roles, less the 20 pairs RIGHTS grants.
  assert.equal(refused, 52);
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
  assert.equal(held, 20);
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
      message: `The rights policy names no actor ${JSON.stringify(actor)}.`,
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
      for (const bad of [() => new Proxy({}, {}), () => () => "x"]) {
        for (const nested of [false, true]) {
          const w = prepared(c);
          const before = observation(w.g);
          const args = c.args();
          const plain = args[position];
          args[position] = !nested
            ? bad()
            : Array.isArray(plain)
              ? [...(plain as unknown[]), bad()]
              : typeof plain === "object" && plain !== null
                ? { ...plain, extra: bad() }
                : [plain, bad()];
          assert.deepEqual(refusal(() => call(w.g.handleFor(c.actor), c.method, ...args)), { guard: DATA_GUARD, message: ENTRY_REFUSAL }, c.method);
          assert.deepEqual(observation(w.g), before, c.method);
          refused += 1;
        }
      }
    }
  }
  // The positions of the fifteen methods, each with a Proxy and a function, top-level and nested.
  assert.equal(refused, 4 * 39);
}

/** A copy of an object or array whose first entry is a getter: its first read, then another value. */
function withGetter(value: object, reads: { count: number }): object {
  const copy = (Array.isArray(value) ? [...value] : { ...value }) as Record<string | number, unknown>;
  const key = Object.keys(copy)[0]!;
  const first = copy[key];
  const later = typeof first === "string" ? "WRONG" : Array.isArray(first) ? [] : {};
  Object.defineProperty(copy, key, {
    enumerable: true,
    get: () => {
      reads.count += 1;
      return reads.count === 1 ? first : later;
    },
  });
  return copy;
}

function test_a_getter_argument_is_read_once(): void {
  let checked = 0;
  for (const c of CASES) {
    c.args().forEach((plain, position) => {
      if (typeof plain !== "object" || plain === null) {
        return;
      }
      const control = prepared(c);
      const controlResult = call(control.g.handleFor(c.actor), c.method, ...c.args());
      const w = prepared(c);
      const reads = { count: 0 };
      const args = c.args();
      args[position] = withGetter(args[position] as object, reads);
      const result = call(w.g.handleFor(c.actor), c.method, ...args);
      assert.equal(reads.count, 1, c.method);
      assert.deepEqual(result, controlResult, c.method);
      assert.deepEqual(observation(w.g), observation(control.g), c.method);
      checked += 1;
    });
  }
  // The object and array arguments of the fifteen calls.
  assert.equal(checked, 11);
}

function test_nothing_but_data_crosses_out(): void {
  for (const c of CASES) {
    const w = prepared(c);
    walk(call(w.g.handleFor(c.actor), c.method, ...c.args()), handlesOf(w));
    walk(observation(w.g), handlesOf(w));
  }
  // A refused result is data as well, and keeps its guard.
  const w = world();
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  const refused = w.cl.refineBoundary(request());
  walk(refused, handlesOf(w));
  assert.equal(refused.ok, false);
  const theorem = w.cl.recordTheorem(orIntro(), "t1");
  walk(theorem, handlesOf(w));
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

function test_p3_a_target_read_twice_is_read_once(): void {
  const control = world();
  honest(control);
  control.reg.declareRefinementTarget("T2", "R", ["0"]);
  assert.equal(control.cl.refineBoundary(request()).ok, true);

  const w = world();
  honest(w);
  w.reg.declareRefinementTarget("T2", "R", ["0"]);
  let reads = 0;
  const req = {
    ...request(),
    get toBoundary() {
      reads += 1;
      return reads === 1 ? "R_star" : "T2";
    },
  };
  const result = w.cl.refineBoundary(req);
  assert.equal(reads, 1);
  assert.deepEqual(result, { ok: true, fromBoundary: "R", toBoundary: "R_star", originalStatusBefore: "Excluded", originalExcludedPreserved: true });
  assert.deepEqual(observation(w.g), observation(control.g));
  assert.equal(w.g.log().slice(-1)[0]?.text, "Σ5:RefineBoundary(R → R_star)");
  // T2 is not unlocked; R_star is.
  assert.deepEqual(refusal(() => w.reg.closeDomain("T2")), { guard: TARGET_GUARD, message: targetWaits("T2") });
  assert.equal(w.reg.closeDomain("R_star"), "c1");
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

function test_a_refinement_target_is_closed_only_after_a_refinement_into_it(): void {
  const w = world();
  w.reg.declareRefinementTarget("R_star", "R", ["0"]);
  w.ob.observeNegative("R", inv("0"), "zero_no_inv");
  // X4 through the target: no refinement yet, so no closure.
  const before = observation(w.g);
  assert.deepEqual(refusal(() => w.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetWaits("R_star") });
  assert.deepEqual(observation(w.g), before);
  // A refused refinement does not unlock it.
  const refused = w.cl.refineBoundary(request());
  assert.equal(refused.ok, false);
  assert.deepEqual(refusal(() => w.reg.closeDomain("R_star")), { guard: TARGET_GUARD, message: targetWaits("R_star") });
  // A boundary that is no target is closed without one, and so is a target's parent.
  assert.equal(w.reg.closeDomain("K"), "c1");
  // An admitted refinement into it does.
  w.ob.observePositive("R", addId("0"), "zero_is_add_id");
  assert.equal(w.cl.refineBoundary(request()).ok, true);
  assert.equal(w.reg.closeDomain("R_star"), "c2");
  assert.deepEqual(w.g.log().slice(-1)[0], { stage: 6, actor: "reg", text: "Σ6:CloseDomain(R_star)", kinds: ["close-domain"], modes: [] });
  // A target is a sub-boundary of its parent without the excluded handles.
  assert.deepEqual(refusal(() => w.ob.observePositive("R_star", addId("0"), "r0")).guard, "G05");
  w.ob.observePositive("R_star", addId("2"), "r2");
}

function test_x3_x4_and_x5_are_out_of_the_claimants_reach(): void {
  const w = world();
  // X3 needs a Declare and a structural collapse, X4 a Declare and a CloseDomain, X5 a Retract.
  for (const method of ["declareBoundary", "declareRefinementTarget", "addStructuralCollapse", "closeDomain", "retract", "withdraw", "observeNegative"]) {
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
  // X4 by the registrar on a target with no refinement into it is refused.
  w.reg.declareRefinementTarget("T2", "R", ["0"]);
  assert.deepEqual(refusal(() => w.reg.closeDomain("T2")), { guard: TARGET_GUARD, message: targetWaits("T2") });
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

function test_random_runs_agree_with_the_bare_engine(): void {
  let compared = 0;
  let gated = 0;
  let unlocked = 0;
  let admitted = 0;
  const { seeds, replay } = suiteSeeds(GOVERNED_SUITE, 20);
  for (const seed of seeds) {
    const rng = new Rng(seed);
    const w = world();
    const { b, e } = bareWorld();
    const ids = { observed: [] as string[], constraints: [] as string[], meets: new Map<string, string>() };
    const targets = new Set<string>();
    const refined = new Set<string>();
    for (let n = 1; n <= 40; n += 1) {
      // Odd seeds start on the honest path of ℝ → ℝ*, so that refinements are admitted and unlock their targets.
      const drawn = seed % 2 === 1 && n <= HONEST_CALLS.length ? HONEST_CALLS[n - 1] : randomCall(rng, n, ids);
      if (drawn === undefined) {
        continue;
      }
      const [method, args] = drawn;
      const actor = ACTOR_OF[method];
      const before = w.g.log().length;
      const facade = outcomeOf(() => call(w.g.handleFor(actor), method, ...structuredClone(args)));
      if (method === "closeDomain" && targets.has(args[0] as string) && !refined.has(args[0] as string)) {
        // The facade's own precondition: the bare engine has none.
        assert.deepEqual(facade, { thrown: targetWaits(args[0] as string), guard: TARGET_GUARD });
        gated += 1;
        continue;
      }
      const bare = outcomeOf(() => bareCall(b, e, method, args));
      assert.deepEqual(facade, structuredClone(bare), `seed ${seed}, call ${n}: ${method}; replay with UL_FUZZ_SEED=${seed}`);
      assert.deepEqual(facadeLog(w.g.log()), bareLog(e), `seed ${seed}, call ${n}`);
      for (const entry of w.g.log().slice(before)) {
        assert.equal(entry.actor, actor);
      }
      if (method === "closeDomain" && refined.has(args[0] as string) && "returned" in facade) {
        unlocked += 1;
      }
      if ("returned" in facade) {
        if (method === "declareRefinementTarget") {
          targets.add(args[0] as string);
        }
        if (method === "refineBoundary" && (facade.returned as { ok: boolean }).ok) {
          refined.add((args[0] as M1RefinementRequest).toBoundary);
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
  // The runs made calls and met the facade's own precondition; one replayed seed need not.
  if (!replay) {
    assert.ok(compared > 500, `${compared} calls compared`);
    assert.ok(gated > 0, `${gated} closures waited for a refinement`);
    assert.ok(admitted > 0, `${admitted} refinements admitted`);
    assert.ok(unlocked > 0, `${unlocked} targets closed after a refinement into them`);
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
test("a getter argument is read once", test_a_getter_argument_is_read_once);
test("nothing but data crosses out", test_nothing_but_data_crosses_out);
test("P1: a returned theorem rewritten grounds nothing", test_p1_a_returned_theorem_rewritten_grounds_nothing);
test("P2: a request rewritten after its refinement changes nothing", test_p2_a_request_rewritten_after_its_refinement_changes_nothing);
test("a standing obligation and a provenance cross out as copies", test_a_standing_obligation_and_a_provenance_cross_out_as_copies);
test("a refinement result crosses out as a fresh copy", test_a_refinement_result_crosses_out_as_a_fresh_copy);
test("P3: a target read twice is read once", test_p3_a_target_read_twice_is_read_once);
test("P4b: a party handle filter never runs", test_p4b_a_party_handle_filter_never_runs);
test("a data config keeps or leaves out inherited handles by id", test_a_data_config_keeps_or_leaves_out_inherited_handles_by_id);
test("Σ₀ is a record of data", test_sigma0_is_a_record_of_data);
test("a kernel error crosses as a fresh one", test_a_kernel_error_crosses_as_a_fresh_one);
test("each kind of constraint is withdrawn as its kind", test_each_kind_of_constraint_is_withdrawn_as_its_kind);
test("a theorem is recorded only through a checked proof", test_a_theorem_is_recorded_only_through_a_checked_proof);
test("a Declare the engine refuses is rolled back", test_a_declare_the_engine_refuses_is_rolled_back);
test("a refinement target is closed only after a refinement into it", test_a_refinement_target_is_closed_only_after_a_refinement_into_it);
test("X3, X4 and X5 are out of the claimant's reach", test_x3_x4_and_x5_are_out_of_the_claimants_reach);
test("ℝ → ℝ* is admitted with the bare engine's verdicts", test_r_to_r_star_is_admitted_with_the_bare_engines_verdicts);
test("random runs agree with the bare engine", test_random_runs_agree_with_the_bare_engine);
