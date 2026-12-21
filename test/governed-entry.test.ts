// The governed facade's entry (docs/records/2026-12-21-facade-plain-data-entry.md, CORE-21 item 2),
// beside test/governed.test.ts, which keeps the tests the specification binds, among them
// test_only_plain_data_crosses_in: a Proxy or a function at any position of any handle method is
// refused before the gate and changes nothing, no getter runs, even one that would call another
// handle, every member of the facade is listed with its arity, and a refusal reads nothing a party
// threw. A vm global made from a Proxy, whose own keys its host computes, is the one object whose
// trap runs during the walk; its call equals the two calls made one after the other.

import assert from "node:assert/strict";
import { test } from "node:test";
import { types } from "node:util";
import vm from "node:vm";
import { GovernedInquiry } from "../src/governed.ts";
import { GuardError, guardOf } from "../src/guards.ts";
import { DATA_GUARD } from "../src/rights.ts";
import type { Item } from "../src/syntax.ts";
import {
  CASES,
  ENTRY_REFUSAL,
  FACADE_ARGS,
  FACADE_ENTRIES,
  POLICY,
  addId,
  call,
  getter,
  member,
  observation,
  outcomeOf,
  prepared,
  recording,
  refusal,
  untyped,
  withValue,
  world,
  type FacadeEntry,
  type World,
} from "./governed-world.ts";

function test_a_proxy_or_a_function_argument_is_refused_and_changes_nothing(): void {
  let refused = 0;
  for (const c of CASES) {
    // One world per method: each refusal logs no stage, and after them all the world shows what it
    // showed before them.
    const w = prepared(c);
    const before = observation(w.g);
    const arity = Math.max(c.args().length, untyped(w.g.handleFor(c.actor))[c.method]!.length);
    for (let position = 0; position < arity; position += 1) {
      for (const kind of ["a Proxy", "a function"] as const) {
        for (const nested of [false, true]) {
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
          assert.deepEqual(w.g.log(), before.log, c.method);
          assert.equal(recorded.traps(), 0, `${c.method} ${kind}`);
          refused += 1;
        }
      }
    }
    assert.deepEqual(observation(w.g), before, c.method);
  }
  // The positions of the sixteen methods, each with a Proxy and a function, top-level and nested.
  assert.equal(refused, 4 * 42);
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

test("a proxy or a function argument is refused and changes nothing", test_a_proxy_or_a_function_argument_is_refused_and_changes_nothing);
test("a getter that calls another handle never runs", test_a_getter_that_calls_another_handle_never_runs);
test("a vm global that calls another handle equals the two calls", test_a_vm_global_that_calls_another_handle_equals_the_two_calls);
test("every facade entry is listed", test_every_facade_entry_is_listed);
test("a refusal reads nothing a party threw", test_a_refusal_reads_nothing_a_party_threw);
