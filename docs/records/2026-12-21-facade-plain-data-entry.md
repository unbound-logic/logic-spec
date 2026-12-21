# Let only plain data into the governed facade, read by own descriptors

**Decided:** 2026-12-21 by Norman, in his answers 「設，2^20 (Recommended)」 ("yes, 2^20"), 「全部照建議 (Recommended)」 ("all as recommended"), 「照檔案逐字核准 (Recommended)」 ("ratify word for word as in the file") and 「照檔案逐字核准 (Recommended)」 ("ratify word for word as in the file") on the design of the facade's entry: the facade reads each argument through its own property descriptors only, refuses anything but plain data under `DATA_GUARD` with one fixed message before the gate, and passes on a frozen copy, so that no getter or setter of an argument runs inside it, and no trap of a Proxy that is an argument or is nested in one; CORE-21 item 2 names the class of objects that can still run party code there, objects whose own properties a host callback computes, such as the global of a `node:vm` context made from a Proxy, and item 4 excludes that class. The facade also refuses, the same way, a call whose arguments hold more than 2^20 objects, own keys and characters, a shared object counted at each place it occurs.

## Context

CORE-21 item 2 had the facade copy each argument with `structuredClone` and let a getter in an argument run once, as party code, before the gate. Four todos followed from that copy: the todo `facade-entry-allowlist` (a `Map`, a `Date`, a class instance or an object of another realm passed as whatever the copy made of it), the todo `facade-reentrant-getter` (a getter could call another handle before the first call's gate), the todo `facade-refusal-fixed-message` (a refusal must never read a value a getter threw) and the todo `facade-entry-freeze` (item 2 said the copy is frozen, and it was not).

An independent review of the design found that reading by own descriptors does not keep every object from running party code: the global object of a `node:vm` context made from a Proxy is not a Proxy to `util.types.isProxy`, and reading its own properties calls the Proxy's traps. `structuredClone` refuses that object without a trap, but it runs the getters of every ordinary object.

A second review found that a walk which keeps a shared object shared bounds its own work but not the value it passes on: `s = { a: s, b: s }` nested d deep is d + 1 objects, and every later step that renders or keys it, a refusal's message and the kernel's item keys and snapshots alike, expands it to 2^d leaves. At d = 22, one observer's call aborts the process.

## Options

**E1. A walk before any copy, by own descriptors (chosen).** One grammar of plain data, written once as a type and a `switch` whose `default` refuses; `util.types.isProxy` before any reflective step; each node built by definition and frozen before it is returned. Default-deny: a value is refused unless the grammar lists it.

**E2. An allowlist after `structuredClone`.** Rejected: the copy runs every getter first, so party code still runs before the gate and re-entry stays; symbol keys and non-enumerable properties are dropped silently instead of refused.

**E3. A wrapper that enters every handle method, with a brand type.** Rejected: the wrapper's call of its parameter is an indirect call that guard-inventory's X4 must list, a call through a bound `Reflect.apply` would hide it from X4, and a brand is a cast any line can forge. Exhaustive tables of the methods and of the facade's members hold the coverage instead.

**E4. Keep getters, read once, and test re-entry.** Rejected: party code keeps running inside the facade, and each new method needs a re-entry test of its own.

**E5. Weaken item 2 to "copied on entry" only.** Rejected as the fix: it settles `facade-entry-freeze` alone.

**E7. Count the expanded size in the walk (Q10).** One running count, kept with the memo, adds each object, each own key of a plain object, each array element, and the characters (UTF-16 code units) of those keys and of strings, and adds a shared object's stored size again at each place it recurs; the walk refuses once the count passes 2^20. Chosen. Unsharing on copy is no alternative: the copy would itself be exponential.

**E6. Tell a vm global apart before any read.** Not found: `util.types.isProxy` and `vm.isContext` are false for it, and its prototype reads as `Object.prototype` once reset; `structuredClone` would tell it apart, but it runs an ordinary object's getters, which E1 exists to stop. Item 4 excludes the object instead.

## Decision

1. Plain data is as CORE-21 item 2 now defines it; an argument nests at most 1024 deep, counted on every path. The arguments of one call hold at most 2^20 objects, own keys of plain objects, array elements, and characters (UTF-16 code units) of those keys and of strings, a shared object counted at each place it occurs; the count is one running total kept with the walk's memo, and it is checked before each object's own keys are read where that is possible (an array's `length`), after them otherwise.
2. `src/plain-data.ts`, a library file, holds the walk `plainArguments`; `entry` in `src/governed.ts` calls it on the tuple of a call's arguments, and its `catch`, which binds nothing, turns any throw into `G66` with one fixed message.
3. The handle methods keep their own `entry` calls; `HANDLE_METHODS`, the test's `CASES`, and a new table `FACADE_ENTRIES`, checked by `satisfies`, by reflection and against each member's `.length`, list every way in.
4. Item 2 names the class of objects that can still run party code on entry, objects whose own properties a host callback computes, such as the global of a `node:vm` context made from a Proxy, and says what such an object reports is refused or copied as plain data before any state is read. Item 4's shared-process bullet adds that party code cannot create such an object: no `node:vm` context by any route, and no native addon.
5. `handleFor`'s refusal `G64` names the actor only when the name is a string, and otherwise gives one fixed message.

**Scope.** This record covers the facade's entry, CORE-21 item 2, and the one clause it adds to item 4. It does not cover the shape of a plain argument (`facade-entry-out-of-sort-shapes`), the exit copy, the rest of item 4's realm assumption, or the kernel's rights tables (`rights-tables-frozen`).

## Premises

Each premise was checked on `main` at `a0095fb` on 2026-12-21 with Node v24.22.1, by the command named. A command that builds a Proxy, a getter or a vm context ran only in a `node:24-slim` container with no network and no mounts, its script fed on stdin (`docker run --rm -i --pull never --network none node:24-slim node -`); the `node -e` text below is that script.

- `entry` copies by `structuredClone`: `sed -n 75p src/governed.ts` prints `    return CLONE(value);`.
- `structuredClone` runs a getter: `node -e "let n=0; structuredClone({get x(){n++; return 1}}); console.log(n)"` prints `1`.
- Its copy is not frozen: `node -e "console.log(Object.isFrozen(structuredClone({a:1})))"` prints `false`.
- It drops a symbol key silently: `node -e "const c=structuredClone({[Symbol('s')]:1}); console.log(Reflect.ownKeys(c).length)"` prints `0`.
- It keeps a `Map` and a `Date`: `node -e "console.log(structuredClone(new Map([[1,2]])) instanceof Map, structuredClone(new Date(0)) instanceof Date)"` prints `true true`.
- `util.types.isProxy` runs no trap: `node -e "const {types}=require('node:util'); let t=0; const p=new Proxy({}, new Proxy({}, {get(){t++}})); console.log(types.isProxy(p), t)"` prints `true 0`; on a revoked Proxy, `node -e "const {types}=require('node:util'); const r=Proxy.revocable({}, {}); r.revoke(); console.log(types.isProxy(r.proxy))"` prints `true`.
- Item 2 says the copy is frozen: `sed -n 195p spec/core.md | grep -o "each argument is copied and frozen on entry"` prints that phrase.
- The facade's members: `node --input-type=module -e "const {GovernedInquiry}=await import('./src/governed.ts'); console.log(Object.getOwnPropertyNames(GovernedInquiry.prototype).join(','), Object.getOwnPropertyNames(GovernedInquiry).join(','))"` prints `constructor,handleFor,log,status,standingObligations,narrowingProvenance length,name,prototype`.
- A getter argument runs once today: `sed -n 694p test/governed.test.ts` prints `      assert.equal(reads.count, 1, c.method);`.
- A vm global made from a Proxy, its prototype reset, is not seen as a Proxy and runs its traps when its keys are read: `node -e "const vm=require('vm'),{types}=require('util');let t=0;const g=vm.runInContext('this',vm.createContext(new Proxy({},{ownKeys(o){t++;return Reflect.ownKeys(o)}})));Object.setPrototypeOf(g,Object.prototype);const k=Reflect.ownKeys(g);console.log(types.isProxy(g),vm.isContext(g),Object.getPrototypeOf(g)===Object.prototype,t>0)"` prints `false false true true`; the same with `node --frozen-intrinsics` still runs the trap.
- `structuredClone` refuses that object without a trap: `node -e "const vm=require('vm');let t=0;const g=vm.runInContext('this',vm.createContext(new Proxy({},{ownKeys(o){t++;return Reflect.ownKeys(o)}})));Object.setPrototypeOf(g,Object.prototype);try{structuredClone(g)}catch(e){console.log(e.name,t)}"` prints `DataCloneError 0`.
- A context can be made without the `node:vm` module, and its global runs a Proxy's traps when its keys are read: `node -e "const b=process.binding('contextify'),id=Symbol();let t=0;const s=new Proxy({},{ownKeys(o){t++;return Reflect.ownKeys(o)}});b.makeContext(s,'c',undefined,true,true,false,id);const g=new b.ContextifyScript('this','c.js',0,0,undefined,false,undefined,id).runInContext(s,-1,true,false,false);Reflect.ownKeys(g);console.log(t>0)"` prints `true` (Node v24.22.1; no warning by default, and `DEP0111` on stderr only under `node --pending-deprecation`).

## Consequences

It permits plain data only into the facade, with no getter or setter of an argument run inside it, and no trap of a Proxy that is an argument or is nested in one; it excludes a getter, a Proxy, a class instance, a `Map`, a `Set`, a `Date`, a boxed primitive, a typed array and an object of another realm, each with its own prototype, a bigint, a symbol key, a non-enumerable or accessor property, a hole, an extra array key, a cycle, and nesting deeper than 1024. A caller that passed any of these, or a getter that computed a field, now gets `G66`. An exotic object whose prototype was reset is judged by its own properties alone, so a reset `Map` or `Date` crosses in as `{}`; its internal slots are never read. A party that shares the process may no longer create a `node:vm` context or load a native addon, since an object whose own properties a host callback computes, such as the global of a context made from a Proxy, runs party code when it is read; a deployment that keeps party code out of the process, item 4's first branch, is unaffected. A call made with the stack nearly full is refused under `G66` even for plain data. A call whose arguments hold more than 2^20 objects, keys and characters, a shared object counted at each place it occurs, is refused under `G66`, so nothing after the entry expands an argument past that size; an item of 16,384 atoms counts 840,838 and is admitted. The bound is on size, not on cost: the cost per unit of that size stays open, and an atom of 57,712 distinct roles, within the bound, takes seconds to key (the todo `item-key-atom-quadratic`).

- The todos `facade-entry-allowlist`, `facade-reentrant-getter`, `facade-refusal-fixed-message` and `facade-entry-freeze` are done, and the pull request deletes them.
- `handleFor` of a cyclic value or a bigint is refused under `G66`, where it threw a raw `TypeError`; `handleFor` of any other name that is not a string gets `G64` with a fixed message, where `JSON.stringify` rendered it whole. **Class:** [`out-of-sort-input`](../problem-classes.md#out-of-sort-input).

**What stays open**, each with its class:

- **A plain argument of the wrong shape**: `closeSlot("T", null)`, an object at a string position such as `closeDomain({ toString: 1 }, "c")`, and a facade method called with another `this` throw raw errors; added to `facade-entry-out-of-sort-shapes`. **Class:** [`out-of-sort-input`](../problem-classes.md#out-of-sort-input).
- **Evaluating an admitted item can cost more than its expanded tree size warrants**: an `implies` chain 1000 deep did not finish in minutes; the todo `deep-item-evaluation-cost`. **Class:** `unbounded-input-cost`.
- **Keying an admitted atom costs time quadratic in its distinct roles**: an observation that reaches the many-sorted check keys its item, also when `G05` refuses it, and an atom of 57,712 distinct roles takes about 11.5 s in one `itemKey` call; the todo `item-key-atom-quadratic`. **Class:** `unbounded-input-cost`.

**Reopen if:** a deployment needs a value outside the grammar to cross in, such as a bigint or a `Map`; party code must share the facade's process without frozen built-ins, or must create `node:vm` contexts; a lawful item needs to nest deeper than 1024; `util.types.isProxy` stops being available to the kernel; or Node gains a way to tell a global proxy apart without reading it, in which case the walk refuses it and item 2's sentence on host-computed objects and item 4's clause go.

## Rules changed

None. The decision changes CORE-21 item 2's text, one clause of item 4, the facade's entry and its tests, and no rule of `docs/rules/`.
