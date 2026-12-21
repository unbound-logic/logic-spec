import assert from "node:assert/strict";
import { test } from "node:test";
import { types } from "node:util";
import vm from "node:vm";
import { GuardError } from "../src/guards.ts";
import * as namespace from "../src/plain-data.ts";
import { MAX_SIZE, plainArguments, type PlainData } from "../src/plain-data.ts";

// The facade's entry walk (docs/records/2026-12-21-facade-plain-data-entry.md, CORE-21 item 2): what
// it accepts is copied into fresh frozen plain objects and arrays, and what it refuses gets G66 with
// the walk's own reason, which only this file sees; the facade replaces it with one fixed message
// (test/governed.test.ts). Each refusal asserts its exact reason, so every branch is observable.

const PROTO = Object.getPrototypeOf;

const R_PRIMITIVE = "Not plain data: a bigint, a symbol or a function.";
const R_PROXY = "Not plain data: a Proxy.";
const R_CYCLE = "Not plain data: a cycle.";
const R_DEEP = "Not plain data: nested more than 1024 deep.";
const R_PROTOTYPE = "Not plain data: an object of a class, another realm or another prototype.";
const R_SYMBOL_KEY = "Not plain data: a symbol key.";
const R_HOLE = "Not plain data: an array with a hole or an extra key.";
const R_ACCESSOR = "Not plain data: an accessor or a non-enumerable property.";
const R_SIZE = "Not plain data: more than 1048576 objects, keys and characters.";

/** A Proxy whose handler is itself a Proxy, so every trap the walk looks up is counted. */
function recording(): { proxy: object; traps: () => number } {
  let traps = 0;
  const handler = new Proxy({}, { get: () => { traps += 1; return undefined; } });
  return { proxy: new Proxy({}, handler), traps: () => traps };
}

/** Refused under G66 with exactly this reason. */
function refused(args: readonly unknown[], reason: string, label: string): void {
  assert.throws(() => plainArguments(args), (e: unknown) => {
    assert.ok(e instanceof GuardError, label);
    assert.equal(e.guard, "G66", label);
    assert.equal(e.message, reason, label);
    return true;
  }, label);
}

/** Every object node of a copy is frozen. */
function frozenEverywhere(v: unknown): boolean {
  if (typeof v !== "object" || v === null) return true;
  if (!Object.isFrozen(v)) return false;
  return Object.values(v).every(frozenEverywhere);
}

/** `s_0 = 0` and `s_k = { a: s_(k-1), b: s_(k-1) }`: k objects that count 5(2^k - 1) units. */
function dag(k: number): unknown {
  let s: unknown = 0;
  for (let i = 0; i < k; i += 1) s = { a: s, b: s };
  return s;
}

/** A plain object of primitives is 1 deep; each wrapper adds 1. */
function chain(depth: number): unknown {
  let v: unknown = { x: 0 };
  for (let i = 1; i < depth; i += 1) v = { x: v };
  return v;
}

/** v under k wrappers. */
function wrap(k: number, v: unknown): unknown {
  let w = v;
  for (let i = 0; i < k; i += 1) w = { w };
  return w;
}

function test_plain_data_is_copied_and_frozen(): void {
  // No argument: a fresh frozen empty array.
  const none = plainArguments([]);
  assert.deepEqual(none, []);
  assert.ok(Object.isFrozen(none));
  const resetMap = new Map([[1, 2]]);
  Object.setPrototypeOf(resetMap, Object.prototype);
  const resetBytes = new Uint8Array([7, 8]);
  Object.setPrototypeOf(resetBytes, Object.prototype);
  const nullProto: { a?: number } = Object.create(null);
  nullProto.a = 1;
  const rows: readonly { label: string; value: unknown; expected?: unknown }[] = [
    { label: "undefined", value: undefined },
    { label: "null", value: null },
    { label: "true", value: true },
    { label: "0", value: 0 },
    { label: "-0", value: -0 },
    { label: "NaN", value: NaN },
    { label: "Infinity", value: Infinity },
    { label: "empty string", value: "" },
    { label: "lone surrogate", value: "\uD800" },
    { label: "{}", value: {} },
    { label: "[]", value: [] },
    { label: "null prototype", value: nullProto, expected: { a: 1 } },
    { label: "dense array", value: [1, "a", null, [2]] },
    { label: "frozen input", value: Object.freeze({ a: Object.freeze([1]) }) },
    { label: "own __proto__ key", value: JSON.parse('{"__proto__": 1}') },
    { label: "undefined field", value: { a: undefined } },
    { label: "reset Map", value: resetMap, expected: {} },
    { label: "reset Uint8Array", value: resetBytes, expected: { "0": 7, "1": 8 } },
  ];
  let checked = 0;
  for (const row of rows) {
    const expected = "expected" in row ? row.expected : row.value;
    for (const [value, e, at] of [[row.value, expected, (c: PlainData) => c], [{ n: [row.value] }, { n: [expected] }, (c: PlainData) => (c as { n: PlainData[] }).n[0]]] as const) {
      const out = plainArguments([value]);
      assert.deepEqual(out, [e], row.label);
      assert.ok(Object.isFrozen(out), row.label);
      assert.ok(frozenEverywhere(out), row.label);
      const copy = out[0] as PlainData;
      if (typeof value === "object" && value !== null) {
        assert.notEqual(copy, value, row.label);
        const p = PROTO(copy);
        assert.ok(p === Object.prototype || p === Array.prototype, row.label);
      }
      const inner = at(copy);
      if (row.label === "own __proto__ key") {
        assert.ok(Object.hasOwn(inner as object, "__proto__"), row.label);
        assert.equal(PROTO(inner), Object.prototype, row.label);
      }
      if (row.label === "reset Map" || row.label === "reset Uint8Array") {
        assert.equal(PROTO(inner), Object.prototype, row.label);
        assert.equal(types.isMap(inner), false, row.label);
        assert.equal(types.isTypedArray(inner), false, row.label);
      }
      checked += 1;
    }
  }
  assert.equal(checked, rows.length * 2);
}

function test_anything_else_is_refused_with_its_reason(): void {
  const rec = recording();
  const revocable = Proxy.revocable({}, {});
  revocable.revoke();
  const args = (function (..._a: unknown[]) {
    return arguments;
  })(1);
  const nonEnumerable = Object.defineProperty({}, "a", { value: 1, enumerable: false });
  const rows: readonly (readonly [string, unknown, string])[] = [
    ["bigint", 10n, R_PRIMITIVE],
    ["symbol", Symbol(), R_PRIMITIVE],
    ["function", () => 1, R_PRIMITIVE],
    ["recording Proxy", rec.proxy, R_PROXY],
    ["revoked Proxy", revocable.proxy, R_PROXY],
    ["class instance", new (class {})(), R_PROTOTYPE],
    ["Map", new Map(), R_PROTOTYPE],
    ["Set", new Set(), R_PROTOTYPE],
    ["Date", new Date(0), R_PROTOTYPE],
    ["String object", new String("x"), R_PROTOTYPE],
    ["Uint8Array", new Uint8Array(1), R_PROTOTYPE],
    ["ArrayBuffer", new ArrayBuffer(1), R_PROTOTYPE],
    ["array subclass", new (class extends Array {})(), R_PROTOTYPE],
    ["another realm", vm.runInNewContext("({})"), R_PROTOTYPE],
    ["inherited prototype", Object.create({ a: 1 }), R_PROTOTYPE],
    ["symbol key", { [Symbol()]: 1 }, R_SYMBOL_KEY],
    ["arguments object", args, R_SYMBOL_KEY],
    ["module namespace", namespace, R_SYMBOL_KEY],
    ["non-enumerable key", nonEnumerable, R_ACCESSOR],
    ["getter", { get a() { return 1; } }, R_ACCESSOR],
    ["setter", { set a(_v: unknown) { /* never runs */ } }, R_ACCESSOR],
    ["hole", [, 1], R_HOLE],
    ["extra key", Object.assign([1, 2], { x: 1 }), R_HOLE],
    ["hole with an extra key", Object.assign([, 1], { x: 1 }), R_HOLE],
  ];
  assert.equal(PROTO(args), Object.prototype);
  assert.equal(PROTO(namespace), null);
  for (const [label, value, reason] of rows) {
    refused([value], reason, label);
    refused([{ n: [value] }], reason, `${label}, nested`);
  }
  assert.equal(rec.traps(), 0);
}

function test_a_cycle_is_refused_and_sharing_is_kept(): void {
  const direct: { self?: unknown } = {};
  direct.self = direct;
  refused([direct], R_CYCLE, "direct cycle");
  const below: { a: { b: { back?: unknown } } } = { a: { b: {} } };
  below.a.b.back = below;
  refused([below], R_CYCLE, "cycle two levels down");
  const s = { x: 1 };
  const shared = plainArguments([{ a: s, b: s }])[0] as { a: unknown; b: unknown };
  assert.equal(shared.a, shared.b);
  refused([dag(64)], R_SIZE, "dag(64)");
  const d3 = plainArguments([dag(3)])[0] as { a: { a: unknown; b: unknown }; b: { a: unknown; b: unknown } };
  assert.equal(d3.a, d3.b);
  assert.equal(d3.a.a, d3.b.b);
}

function test_depth_is_counted_on_every_path(): void {
  assert.equal(plainArguments([chain(1024)]).length, 1);
  refused([chain(1025)], R_DEEP, "1025 deep");
  const v = { deep: chain(23), flat: 0 };                 // 24 deep; its deepest child comes first
  // Shallow first: v is walked at the top, then met again through the memo.
  assert.equal(plainArguments([v, wrap(1000, v)]).length, 2);
  refused([v, wrap(1001, v)], R_DEEP, "shallow first");
  // Deep first: v is walked under the wrappers, so the direct check decides.
  assert.equal(plainArguments([wrap(1000, v), v]).length, 2);
  refused([wrap(1001, v), v], R_DEEP, "deep first");
}

// Each path is filled to MAX_SIZE units exactly, which passes, and to one unit more, which is
// refused. A string counts its length without a walk, so a long one fills the bound in O(1) and the
// walks stay short.
function test_size_is_counted_on_every_path(): void {
  assert.equal(MAX_SIZE, 1048576);
  // An array of n elements counts 1 + n, before any element.
  const zeros = new Array<number>(1000).fill(0);
  assert.equal(plainArguments([zeros, "x".repeat(MAX_SIZE - 1001)]).length, 2);
  refused([zeros, "x".repeat(MAX_SIZE - 1000)], R_SIZE, "an array of 1000 zeros beside a string");
  // A long array is refused before its keys are listed: its holes are never reached.
  refused([new Array<number>(MAX_SIZE)], R_SIZE, "an array of MAX_SIZE holes");
  assert.equal(plainArguments(["x".repeat(MAX_SIZE)]).length, 1);
  refused(["x".repeat(MAX_SIZE + 1)], R_SIZE, "a string of MAX_SIZE + 1 characters");
  assert.equal(plainArguments([{ ["k".repeat(MAX_SIZE - 2)]: 0 }]).length, 1);
  refused([{ ["k".repeat(MAX_SIZE - 1)]: 0 }], R_SIZE, "a key of MAX_SIZE - 1 characters");
  // A shared array of 3 counts its 4 units at each use, its size taken from where its walk began.
  const shared = [0, 0, 0];
  assert.equal(plainArguments(["x".repeat(MAX_SIZE - 8), shared, shared]).length, 3);
  refused(["x".repeat(MAX_SIZE - 7), shared, shared], R_SIZE, "a shared value counts at each use, across arguments");
  const d17 = plainArguments([dag(17)])[0] as { a: unknown; b: unknown };
  assert.equal(d17.a, d17.b);
  refused([dag(18)], R_SIZE, "dag(18)");
}

test("plain data is copied and frozen", test_plain_data_is_copied_and_frozen);
test("anything else is refused with its reason", test_anything_else_is_refused_with_its_reason);
test("a cycle is refused and sharing is kept", test_a_cycle_is_refused_and_sharing_is_kept);
test("depth is counted on every path", test_depth_is_counted_on_every_path);
test("size is counted on every path", test_size_is_counted_on_every_path);
