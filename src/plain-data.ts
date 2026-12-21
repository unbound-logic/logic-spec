/**
 * The governed facade's entry walk (docs/records/2026-12-21-facade-plain-data-entry.md): it reads a
 * call's arguments through their own property descriptors only, so no getter or setter of an
 * argument runs, and no trap of a Proxy that is an argument or is nested in one. It refuses anything
 * but plain data (CORE-21 item 2) under G66, with a fixed reason per refusal, and returns a frozen
 * copy built by the walk. Called by governed.ts only, whose entry replaces every reason with its one
 * fixed message.
 */

import { types } from "node:util";
import { guardError } from "./guards.ts";

/** Plain data: what crosses the facade, in either direction. */
export type PlainData =
  | undefined | null | boolean | number | string
  | readonly PlainData[]
  | { readonly [key: string]: PlainData };

/** The deepest an argument may nest plain objects and dense arrays, on any path (1 for an object of primitives). */
export const MAX_DEPTH = 1024;

/** The most objects, own keys of plain objects, array elements, and characters (UTF-16 code units) of those keys and of strings a call's arguments may hold, a shared object counted at each place it occurs. */
export const MAX_SIZE = 2 ** 20;

// Bound at load (CORE-21 item 4 covers the realm they come from).
const IS_PROXY = types.isProxy;
const PROTO = Object.getPrototypeOf;
const OWN_KEYS = Reflect.ownKeys;
const DESCRIPTOR = Reflect.getOwnPropertyDescriptor;
const HAS_OWN = Object.hasOwn;
const DEFINE = Object.defineProperty;
const FREEZE = Object.freeze;
const CREATE = Object.create;
const IS_ARRAY = Array.isArray;
const OBJECT_PROTO = Object.prototype;
const ARRAY_PROTO = Array.prototype;
const INDEX = String;                                   // the canonical key of index i; no template literal, no toString lookup

/** A copy made, or one whose walk is still open (a cycle reaches it again). */
type Seen = { readonly copy: PlainData; readonly height: number; readonly size: number } | "open";
type Walk = { readonly seen: WeakMap<object, Seen>; used: number };   // one per plainArguments call

/** The size refusal's reason, built once at load from MAX_SIZE, so the two cannot drift apart. */
const TOO_LARGE = "Not plain data: more than " + MAX_SIZE + " objects, keys and characters.";

/** The frozen plain copy of a call's arguments; G66 for anything else. */
export function plainArguments(args: readonly unknown[]): readonly PlainData[] {
  const walk: Walk = { seen: new WeakMap<object, Seen>(), used: 0 };   // WeakMap's get/set are read live; item 4 covers them
  const copy: PlainData[] = [];
  for (let i = 0; i < args.length; i += 1) DEFINE(copy, i, field(plain(args[i], 1, walk).copy));
  return FREEZE(copy);
}

/**
 * A data descriptor with no prototype, so nothing inherited is read by DEFINE. The field is writable
 * and configurable while its copy is built, so that an array copy keeps fast elements (a read-only
 * field turns them into a dictionary, about 15 times slower to read); the FREEZE that ends each copy
 * makes every field read-only before anything reads it.
 */
function field(value: PlainData): PropertyDescriptor {
  const d: PropertyDescriptor = CREATE(null);            // a `{ __proto__: null, ... }` literal fails tsc (TS2353)
  d.value = value;
  d.enumerable = true;
  // mutation-equivalent next-line BooleanLiteral `true` -> `false`: every copy is frozen before it is returned or read, so each field ends non-writable either way; only how fast the copy's elements read differs.
  d.writable = true;
  // mutation-equivalent next-line BooleanLiteral `true` -> `false`: every copy is frozen before it is returned or read, so each field ends non-configurable either way; only how fast the copy's elements read differs.
  d.configurable = true;
  return d;
}

/** Add units to the call's running count; G66 once it passes MAX_SIZE. */
function count(walk: Walk, units: number): void {
  walk.used += units;
  if (walk.used > MAX_SIZE) throw guardError("G66", TOO_LARGE);
}

function plain(value: unknown, depth: number, walk: Walk): { copy: PlainData; height: number } {
  switch (typeof value) {
    // mutation-equivalent next-line ConditionalExpression `case "undefined": return {…};` -> `case "undefined":`: falling through to the number case passes value on, which is undefined itself for every value JavaScript can make; it differs only on an undetectable host object (typeof "undefined"), which Node makes only through V8's %GetUndetectable natives syntax.
    case "undefined":
      // mutation-equivalent next-line ObjectLiteral `{ copy: undefined, height: 0 }` -> `{}`: the copy reads undefined either way, and a missing height adds nothing, since `undefined + 1 > height` is false as `0 + 1 > height` is for every height of at least 1.
      return { copy: undefined, height: 0 };            // a literal: an undetectable object is never passed on
    case "boolean": case "number":
      return { copy: value, height: 0 };
    case "string":
      count(walk, value.length);
      return { copy: value, height: 0 };
    case "object":
      return value === null ? { copy: null, height: 0 } : node(value, depth, walk);
    default:
      throw guardError("G66", "Not plain data: a bigint, a symbol or a function.");
  }
}

function node(value: object, depth: number, walk: Walk): { copy: PlainData; height: number } {
  if (IS_PROXY(value)) throw guardError("G66", "Not plain data: a Proxy.");            // before any reflective step
  const known = walk.seen.get(value);
  if (known === "open") throw guardError("G66", "Not plain data: a cycle.");
  if (known !== undefined) {                                                            // shared: counted at this use
    if (depth + known.height - 1 > MAX_DEPTH) throw guardError("G66", "Not plain data: nested more than 1024 deep.");
    count(walk, known.size);                              // a shared object counts again at each place it occurs
    return known;
  }
  if (depth > MAX_DEPTH) throw guardError("G66", "Not plain data: nested more than 1024 deep.");
  const array = IS_ARRAY(value);
  const proto: unknown = PROTO(value);
  if (array ? proto !== ARRAY_PROTO : proto !== OBJECT_PROTO && proto !== null) {
    throw guardError("G66", "Not plain data: an object of a class, another realm or another prototype.");
  }
  const start = walk.used;
  let n = 0;
  if (array) {
    n = (DESCRIPTOR(value, "length") as { value: number }).value;
    count(walk, 1 + n);                                   // a long array is refused before OWN_KEYS builds n key strings
  }
  const keys = OWN_KEYS(value);
  for (let i = 0; i < keys.length; i += 1) {
    if (typeof keys[i] !== "string") throw guardError("G66", "Not plain data: a symbol key.");
  }
  let fields = keys.length;                             // the keys read are keys[0] .. keys[fields - 1]
  if (array) {
    if (keys.length !== n + 1) throw guardError("G66", "Not plain data: an array with a hole or an extra key.");
    for (let i = 0; i < n; i += 1) {
      if (keys[i] !== INDEX(i)) throw guardError("G66", "Not plain data: an array with a hole or an extra key.");
    }
    fields = n;                                         // "length" is last and is not copied as a field
  } else {
    let units = 1 + keys.length;
    for (let i = 0; i < keys.length; i += 1) units += (keys[i] as string).length;
    count(walk, units);
  }
  walk.seen.set(value, "open");
  const copy: { [key: string]: PlainData } | PlainData[] = array ? [] : {};
  let height = 1;
  for (let i = 0; i < fields; i += 1) {
    const key = keys[i] as string;
    const d = DESCRIPTOR(value, key)!;
    if (!HAS_OWN(d, "value") || d.enumerable !== true) {
      throw guardError("G66", "Not plain data: an accessor or a non-enumerable property.");
    }
    const child = plain(d.value, depth + 1, walk);
    DEFINE(copy, key, field(child.copy));               // define, never assign: an own "__proto__" stays an own key
    // mutation-equivalent next-line EqualityOperator `child.height + 1 > height` -> `child.height + 1 >= height`: the branches differ only on a tie, where both leave height at the same value.
    if (child.height + 1 > height) height = child.height + 1;
  }
  const done = { copy: FREEZE(copy), height, size: walk.used - start };
  walk.seen.set(value, done);
  return done;
}
