// Every public transition and query reads each field of a caller's request, items, proofs, cells
// and declarations once, into a frozen copy of its own, and reads only that copy after: a field
// that answers its first read with one value and a later read with another changes nothing, since
// no later read happens. Each case below hands an entry point a request whose fields count their
// reads and answer later reads differently, after the first read or after the first k reads, and
// checks that the call answers, records and logs exactly what it does for the honest request made
// of the first reads, and that every field was read exactly once. The snapshot functions are tested
// directly: each copy equals its original, is frozen at every node, and shares no node with it.

import assert from "node:assert/strict";
import { test } from "node:test";
import {
  BoundarySystem,
  snapshotBoundaryConfig,
  snapshotHandleSpec,
  TOP_BOUNDARY,
  type BoundaryConfig,
  type HandleSpec,
} from "../src/boundary.ts";
import { admitVerifiedDerivation, snapshotProof, verifyDerivation, type ProofNode } from "../src/deduction.ts";
import {
  InquiryEngine,
  snapshotCoverDependency,
  snapshotGroundDependency,
  snapshotRefinementRequest,
  type CoverDependency,
  type GroundDependency,
  type M1RefinementRequest,
} from "../src/engine.ts";
import { guardOf, type GuardId } from "../src/guards.ts";
import { evaluateClassicalSpecialization } from "../src/specializations.ts";
import {
  alphaKey,
  and,
  atom,
  bottom,
  equiv,
  exists,
  flip,
  forall,
  implies,
  or,
  ref,
  refl,
  reflStatus,
  snapshotItem,
  substituteHandle,
  type Item,
} from "../src/syntax.ts";
import {
  genRStar,
  honest as prepareRefinement,
  observation,
  request as refinementRequest,
  world as governedWorld,
  type World as GovernedWorld,
} from "./governed-world.ts";

/** The reads of each field of a caller's object, by path from `$`. */
type Reads = Map<string, number>;

/**
 * A deep proxy over `value` that counts every read of every field of every node, by path, and
 * answers the first `after` reads of a field that `later` names as `value` does and every read
 * after them with `later`'s value. An array's elements are its fields; its length and its methods
 * are not counted.
 */
function shifting<T>(value: T, later: Readonly<Record<string, unknown>> = {}, after = 1): { readonly value: T; readonly reads: Reads } {
  const reads: Reads = new Map();
  const wrap = (node: unknown, path: string): unknown => {
    if (typeof node !== "object" || node === null) {
      return node;
    }
    return new Proxy(node, {
      get(target, key, receiver) {
        const field: unknown = Reflect.get(target, key, receiver);
        if (typeof key === "symbol" || (Array.isArray(target) && !/^\d+$/.test(key))) {
          return field;
        }
        const at = `${path}.${key}`;
        const n = (reads.get(at) ?? 0) + 1;
        reads.set(at, n);
        return wrap(n > after && Object.hasOwn(later, at) ? later[at] : field, at);
      },
    });
  };
  return { value: wrap(value, "$") as T, reads };
}

/** The path of every field of every node of `node`, from `path`. */
function fieldPaths(node: unknown, path: string): readonly string[] {
  if (typeof node !== "object" || node === null) {
    return [];
  }
  return Object.entries(node).flatMap(([key, field]) => [`${path}.${key}`, ...fieldPaths(field, `${path}.${key}`)]);
}

/** Every field of `honest` was read, and every field read was read exactly once. */
function assertReadOnce(reads: Reads, honest: unknown): void {
  for (const path of fieldPaths(honest, "$")) {
    assert.ok(reads.has(path), `${path} is never read`);
  }
  for (const [path, n] of reads) {
    assert.equal(n, 1, `${path} is read ${n} times`);
  }
}

/** `copy` equals `original`, and each of its nodes is frozen and is not the node of `original`. */
function assertFrozenCopy(copy: unknown, original: unknown): void {
  assert.deepStrictEqual(copy, original);
  const walk = (c: unknown, o: unknown, path: string): void => {
    if (typeof c !== "object" || c === null) {
      return;
    }
    assert.ok(Object.isFrozen(c), `${path} is frozen`);
    assert.notStrictEqual(c, o, `${path} is a copy`);
    for (const [key, field] of Object.entries(c)) {
      walk(field, (o as Record<string, unknown>)[key], `${path}.${key}`);
    }
  };
  walk(copy, original, "$");
}

/** Each node of `value` is frozen. */
function assertDeepFrozen(value: unknown, path = "$"): void {
  if (typeof value !== "object" || value === null) {
    return;
  }
  assert.ok(Object.isFrozen(value), `${path} is frozen`);
  for (const [key, field] of Object.entries(value)) {
    assertDeepFrozen(field, `${path}.${key}`);
  }
}

/** The outcome of `run`: its value, or the message of the error it throws. */
function outcome<T>(run: () => T): { readonly value: T } | { readonly thrown: string } {
  try {
    return { value: run() };
  } catch (error) {
    return { thrown: error instanceof Error ? error.message : String(error) };
  }
}

const el = (relation: string, handle: string): Item => atom(relation, [{ role: "el", handle }]);

// --- Refinement ---------------------------------------------------------------------------------

/**
 * R with the handles 0 and 2, where Invertible(0) is excluded and AddId(0) holds. R_star excises
 * the handle 0 and T2 keeps it, so the refinement R → R_star of ∀x:R.Invertible(x) by the criterion
 * ~AddId(x) is admitted, and R → T2 is refused: T2 keeps a handle whose criterion is excluded.
 */
function refinementWorld(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("R", {
    nativeRelations: ["Invertible", "AddId"],
    handles: [
      { id: "0", criterion: "I_R(add_id)", kind: "structural" },
      { id: "2", criterion: "I_R(2)", kind: "structural" },
    ],
  });
  b.defineBoundary("R_star", { parents: ["R"], handleFilter: (h) => h.id !== "0" });
  b.defineBoundary("T2", { parents: ["R"], handleFilter: (h) => h.id !== "2" });
  const e = new InquiryEngine(b);
  e.observeNegative("R", el("Invertible", "0"), "zero_no_inv");
  e.observePositive("R", el("AddId", "0"), "zero_is_add_id");
  return e;
}

function refinement(toBoundary: string): M1RefinementRequest {
  return {
    fromBoundary: "R",
    toBoundary,
    originalUniversal: forall("x", "R", el("Invertible", "x")),
    targetRelation: "Invertible",
    criterionItem: flip(el("AddId", "x")),
  };
}

/** A request whose every field is a getter that counts its reads and answers `later` after `after` reads. */
function getterRequest(
  first: M1RefinementRequest,
  later: Partial<M1RefinementRequest>,
  after = 1,
): { readonly req: M1RefinementRequest; readonly reads: Reads } {
  const reads: Reads = new Map();
  const req = {} as M1RefinementRequest;
  for (const [key, field] of Object.entries(first)) {
    Object.defineProperty(req, key, {
      enumerable: true,
      get: () => {
        const n = (reads.get(`$.${key}`) ?? 0) + 1;
        reads.set(`$.${key}`, n);
        return n > after && key in later ? later[key as keyof M1RefinementRequest] : field;
      },
    });
  }
  return { req, reads };
}

/** What an engine shows of its refinements: the log, and the provenance and standing of both targets. */
function refinementView(e: InquiryEngine): unknown {
  const snap = e.evaluate();
  return {
    log: e.transitionLog,
    stage: e.stage,
    onStar: snap.narrowingProvenanceOf("R_star", forall("x", "R_star", el("Invertible", "x"))),
    onT2: snap.narrowingProvenanceOf("T2", forall("x", "T2", el("Invertible", "x"))),
    standing: snap.standingObligations(),
  };
}

test("refineBoundary refuses the honest R → T2 and admits R → R_star", () => {
  const refusedT2 = refinementWorld().refineBoundary(refinement("T2"));
  assert.equal(refusedT2.ok, false);
  assert.equal(!refusedT2.ok && refusedT2.violation, "M1-unbound-criterion");
  assert.equal(refinementWorld().refineBoundary(refinement("R_star")).ok, true);
});

test("refineBoundary reads a getter request once, and records and logs the target it checked", () => {
  const honest = refinementWorld();
  const honestResult = honest.refineBoundary(refinement("R_star"));
  // A target that reads R_star for its first k reads and T2 after: whichever read the guards take,
  // the call checks, records and logs one target, R_star, the first read.
  for (let k = 1; k <= 8; k++) {
    const e = refinementWorld();
    const { req, reads } = getterRequest(refinement("R_star"), { toBoundary: "T2" }, k);
    assert.deepStrictEqual(e.refineBoundary(req), honestResult, `[k = ${k}] the result`);
    assert.deepStrictEqual(refinementView(e), refinementView(honest), `[k = ${k}] the record`);
    assert.ok(e.transitionLog.at(-1)?.endsWith("RefineBoundary(R → R_star)"), `[k = ${k}] the log`);
    const once = Object.keys(refinement("R_star")).map((key) => [`$.${key}`, 1]);
    assert.deepStrictEqual(Object.fromEntries(reads), Object.fromEntries(once), `[k = ${k}] the reads`);
  }
});

test("refineBoundary reads a Proxy request once, every field of its items included", () => {
  const honest = refinementWorld();
  const honestResult = honest.refineBoundary(refinement("R_star"));
  const later = {
    "$.toBoundary": "T2",
    "$.originalUniversal.domain": "T2",
    "$.criterionItem.inner.relation": "Invertible",
  };
  for (let k = 1; k <= 8; k++) {
    const e = refinementWorld();
    const { value, reads } = shifting(refinement("R_star"), later, k);
    assert.deepStrictEqual(e.refineBoundary(value), honestResult, `[k = ${k}] the result`);
    assert.deepStrictEqual(refinementView(e), refinementView(honest), `[k = ${k}] the record`);
    assertReadOnce(reads, refinement("R_star"));
  }
});

test("a refinement record keeps its own frozen copy, which the caller's later writes do not reach", () => {
  const honest = refinementWorld();
  honest.refineBoundary(refinement("R_star"));
  const e = refinementWorld();
  const req = refinement("R_star");
  e.refineBoundary(req);
  const universal = req.originalUniversal as { domain: string; body: { relation: string } };
  universal.domain = "T2";
  universal.body.relation = "AddId";
  assert.deepStrictEqual(refinementView(e), refinementView(honest));
  const [entry] = e.evaluate().narrowingProvenanceOf("R_star", forall("x", "R_star", el("Invertible", "x")));
  assert.ok(entry !== undefined);
  assertDeepFrozen(entry.request.originalUniversal);
  assertDeepFrozen(entry.request.criterionItem);
});

// --- Observations, constraints, theorems and queries ---------------------------------------------

/** B with the handle n and its sub-boundaries B1 and B2; Z is defined apart from B. */
function world(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P", "Q"], handles: [{ id: "n", criterion: "I(n)", kind: "structural" }] });
  b.defineBoundary("B1", { parents: ["B"] });
  b.defineBoundary("B2", { parents: ["B"] });
  b.defineBoundary("Z");
  return new InquiryEngine(b);
}

/** What an engine shows of Σ: the log, the stage, the evaluated universe and the constraints in force. */
function sigmaView(e: InquiryEngine, query: readonly Item[] = []): unknown {
  const snap = e.evaluate(query);
  return {
    log: e.transitionLog,
    stage: e.stage,
    universe: snap.universe(),
    statuses: snap.universe().map((item) => snap.localStatus("B", item)),
    incompatibilities: e.incompatibilitiesInForce(),
    collapses: e.collapsesInForce(),
    covers: e.boundaries.witnessedCoversOf("B"),
  };
}

/**
 * Runs `call` on a fresh world with the honest arguments, and with shifting ones that answer later
 * reads after k reads for k from 1 to 4, and checks that both throw or return alike and leave the
 * same Σ, and that every field is read exactly once.
 */
function assertLikeHonest<A>(
  honestArgs: A,
  later: Readonly<Record<string, unknown>>,
  call: (e: InquiryEngine, args: A) => unknown,
  prepare: (e: InquiryEngine) => void = () => {},
): void {
  const honest = world();
  prepare(honest);
  const honestOutcome = outcome(() => call(honest, honestArgs));
  for (let k = 1; k <= 4; k++) {
    const e = world();
    prepare(e);
    const { value, reads } = shifting(honestArgs, later, k);
    assert.deepStrictEqual(outcome(() => call(e, value)), honestOutcome, `[k = ${k}] the outcome`);
    assert.deepStrictEqual(sigmaView(e), sigmaView(honest), `[k = ${k}] Σ`);
    assertReadOnce(reads, honestArgs);
  }
}

test("observePositive and observeNegative read the item once, so a kind or handle a guard passed is the one recorded", () => {
  // ⊥ on a later read must not slip past the guard that refuses a positive ⊥ (G07).
  assertLikeHonest([el("P", "n")], { "$.0.kind": "bottom" }, (e, [item]) => e.observePositive("B", item!, "w"));
  // A first read of ⊥ is refused, whatever later reads answer.
  assertLikeHonest([bottom()], { "$.0.kind": "atom" }, (e, [item]) => e.observePositive("B", item!, "w"));
  // A handle outside Dom(B) on a later read must not slip past the many-sorted guard (G05).
  assertLikeHonest([el("P", "n")], { "$.0.roles.0.handle": "zzz" }, (e, [item]) => e.observeNegative("B", item!, "w"));
  assertLikeHonest([el("P", "n")], { "$.0.relation": "Q" }, (e, [item]) => e.observePositive("B", item!, "w"));
});

test("an observation reads its handle authorization once, and a refusal names the handle it checked", () => {
  assertLikeHonest(
    { handle: "bad", criterion: "I(n)" },
    { "$.handle": "n" },
    (e, auth) => e.observePositive("B", el("P", "n"), "w", auth),
  );
  assertLikeHonest(
    { handle: "n", criterion: "I(n)" },
    { "$.handle": "bad", "$.criterion": "other" },
    (e, auth) => e.observeNegative("B", el("P", "n"), "w", auth),
  );
});

test("addIncompatibility and addStructuralCollapse read their items once and store frozen copies", () => {
  assertLikeHonest(
    [el("P", "n"), el("Q", "n")],
    { "$.0.roles.0.handle": "zzz", "$.1.relation": "P" },
    (e, [left, right]) => e.addIncompatibility("B", left!, right!, "c"),
  );
  assertLikeHonest([el("P", "n")], { "$.0.roles.0.handle": "zzz" }, (e, [item]) => e.addStructuralCollapse("B", item!, "c"));
  const e = world();
  const left = el("P", "n");
  e.addIncompatibility("B", left, el("Q", "n"), "c1");
  e.addStructuralCollapse("B", left, "c2");
  const [constraint] = e.incompatibilitiesInForce();
  const [collapse] = e.collapsesInForce();
  assert.ok(constraint !== undefined && collapse !== undefined);
  assertFrozenCopy(constraint.left, left);
  assertDeepFrozen(constraint.right);
  assertFrozenCopy(collapse.item, left);
});

test("recordTheorem and theoremRefusal read the theorem and its dependencies once", () => {
  const observed = (e: InquiryEngine): void => e.observePositive("B", el("P", "n"), "w");
  const grounds: readonly GroundDependency[] = [{ boundary: "B", polarity: "+", item: el("P", "n") }];
  const covers: readonly CoverDependency[] = [{ boundary: "B", cells: ["B1", "B2"] }];
  const later = {
    "$.item.kind": "bottom",
    "$.baseIds.0": "other",
    "$.grounds.0.item.roles.0.handle": "zzz",
    "$.covers.0.cells.0": "Nowhere",
  };
  const args = { item: el("Q", "n"), baseIds: ["w"], grounds, covers };
  assertLikeHonest(args, later, (e, a) => e.recordTheorem("B", "+", a.item, "t", a.baseIds, a.grounds, a.covers), observed);
  const { baseIds: _unread, ...asked } = args;
  assertLikeHonest(asked, later, (e, a) => e.theoremRefusal("B", "+", a.item, "t", a.grounds, a.covers), observed);
  // A first read of ⊥ is refused (G33), whatever later reads answer.
  assertLikeHonest({ item: bottom() }, { "$.item.kind": "atom" }, (e, a) => e.theoremRefusal("B", "+", a.item, "t"));
  assertLikeHonest({ item: bottom() }, { "$.item.kind": "atom" }, (e, a) => e.recordTheorem("B", "+", a.item, "t"));
  // The theorem recorded is a frozen copy of the item.
  const e = world();
  observed(e);
  const theorem = el("Q", "n");
  e.recordTheorem("B", "+", theorem, "t", ["w"], grounds);
  const entries = e.evaluate().allGrounds("B", "+", theorem);
  assert.equal(entries.length, 1);
  assertFrozenCopy(entries[0]?.item, theorem);
});

test("witnessCover reads its cells once, and logs and registers the cells it checked", () => {
  assertLikeHonest(["B1", "B2"], { "$.1": "Z" }, (e, cells) => e.witnessCover("B", cells, "c"));
  assertLikeHonest(["B1", "Z"], { "$.1": "B2" }, (e, cells) => e.witnessCover("B", cells, "c"));
});

test("evaluate and evaluateAtStage read each query item once, so the items checked are those evaluated", () => {
  const prepare = (e: InquiryEngine): void => e.observePositive("B", el("P", "n"), "w");
  const query = [forall("x", "B", el("P", "x")), and(el("P", "n"), el("Q", "n"))];
  const later = { "$.0.domain": "Nowhere", "$.1.left.roles.0.handle": "zzz" };
  const universe = (snap: ReturnType<InquiryEngine["evaluate"]>): unknown =>
    snap.universe().map((item) => [item, snap.localStatus("B", item)]);
  assertLikeHonest(query, later, (e, q) => universe(e.evaluate(q)), prepare);
  assertLikeHonest(query, later, (e, q) => universe(e.evaluateAtStage(1, q)), prepare);
  assertLikeHonest([equiv("B", "n", "n")], { "$.0.boundary": "Nowhere" }, (e, q) => universe(e.evaluate(q)), prepare);
});

// --- The boundary registry ----------------------------------------------------------------------

/** What a registry shows: its handles, refinements, native relations and witnessed covers. */
function registryView(b: BoundarySystem): unknown {
  const ids = ["B", "B1", "B2", "Z", "D"];
  const defined = ids.filter((id) => "value" in outcome(() => b.handlesOf(id)));
  return {
    defined,
    handles: defined.map((id) => b.handlesOf(id)),
    refines: defined.flatMap((x) => defined.map((y) => b.refines(x, y))),
    relations: defined.map((id) => ["P", "Q", "R"].map((rel) => b.hasNativeRelation(id, rel))),
    covers: defined.map((id) => b.witnessedCoversOf(id)),
  };
}

function registry(): BoundarySystem {
  return world().boundaries;
}

/** As assertLikeHonest, on a fresh registry. */
function assertRegistryLikeHonest<A>(
  honestArgs: A,
  later: Readonly<Record<string, unknown>>,
  call: (b: BoundarySystem, args: A) => unknown,
): void {
  const honest = registry();
  const honestOutcome = outcome(() => call(honest, honestArgs));
  for (let k = 1; k <= 4; k++) {
    const b = registry();
    const { value, reads } = shifting(honestArgs, later, k);
    assert.deepStrictEqual(outcome(() => call(b, value)), honestOutcome, `[k = ${k}] the outcome`);
    assert.deepStrictEqual(registryView(b), registryView(honest), `[k = ${k}] the registry`);
    assertReadOnce(reads, honestArgs);
  }
}

test("defineBoundary reads its declaration once, and stores the parents, relations and handles it checked", () => {
  const config: BoundaryConfig = {
    parents: ["B"],
    nativeRelations: ["R"],
    handles: [{ id: "n", criterion: "I(n)", kind: "structural" }],
  };
  assertRegistryLikeHonest(config, { "$.parents.0": "Z", "$.nativeRelations.0": "P", "$.handles.0.id": "m" }, (b, c) =>
    b.defineBoundary("D", c),
  );
  const foreign: BoundaryConfig = { parents: ["B"], handles: [{ id: "m", criterion: "I(m)", kind: "structural" }] };
  assertRegistryLikeHonest(foreign, { "$.handles.0.id": "n" }, (b, c) =>
    b.defineBoundary("D", c),
  );
  // The registry keeps frozen copies of the handles, which the caller's later writes do not reach.
  const b = registry();
  const handles: HandleSpec[] = [{ id: "n", criterion: "I(n)", kind: "contingent" }];
  b.defineBoundary("D", { parents: ["B"], handles });
  (handles[0] as { kind: string }).kind = "structural";
  handles.push({ id: "m", criterion: "I(m)", kind: "structural" });
  assert.deepStrictEqual(b.handlesOf("D"), [{ id: "n", criterion: "I(n)", kind: "contingent" }]);
  for (const spec of b.handlesOf("D")) {
    assertDeepFrozen(spec);
  }
});

test("a handle whose contingent kind is inherited or read on ⊤_B is a frozen copy, which a caller cannot change", () => {
  // h is structural in X and contingent in Y; Z below both inherits it as contingent (core.md §2
  // item 6), and ⊤_B reads it as contingent in either declaration order (audit-top-boundary-kind).
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [{ id: "h", criterion: "I(h)", kind: "structural" }] });
  b.defineBoundary("Y", { handles: [{ id: "h", criterion: "I(h)", kind: "contingent" }] });
  const contingent: HandleSpec = { id: "h", criterion: "I(h)", kind: "contingent" };
  // The handle filter receives the inherited copy, the one the registry then keeps: a write to it
  // fails, and the registry still holds the contingent kind.
  const seen: HandleSpec[] = [];
  b.defineBoundary("Z", {
    parents: ["X", "Y"],
    handleFilter: (spec) => {
      seen.push(spec);
      assert.equal(Reflect.set(spec, "kind", "structural"), false);
      return true;
    },
  });
  assert.equal(seen.length, 1);
  assertDeepFrozen(seen[0]);
  assert.deepStrictEqual(b.handlesOf("Z"), [contingent]);
  assert.deepStrictEqual(b.getHandle("Z", "h"), contingent);
  // ⊤_B reads the contingent kind into a copy of X's specification; that copy is frozen too.
  const top = b.handlesOf(TOP_BOUNDARY);
  assert.deepStrictEqual(top, [contingent]);
  for (const spec of top) {
    assertDeepFrozen(spec);
    assert.equal(Reflect.set(spec, "kind", "structural"), false);
  }
  assert.deepStrictEqual(b.handlesOf(TOP_BOUNDARY), [contingent]);
  assert.deepStrictEqual(b.handlesOf("X"), [{ id: "h", criterion: "I(h)", kind: "structural" }]);
});

test("registerCover, judgeCover and isWitnessedCover read their cells once", () => {
  assertRegistryLikeHonest(["B1", "B2"], { "$.1": "Z" }, (b, cells) => b.registerCover("B", cells, "c"));
  assertRegistryLikeHonest(["B1", "Z"], { "$.1": "B2" }, (b, cells) => b.registerCover("B", cells, "c"));
  assertRegistryLikeHonest(["B1", "B2"], { "$.1": "Z" }, (b, cells) => b.judgeCover("B", cells));
  assertRegistryLikeHonest(["B1", "Z"], { "$.1": "B2" }, (b, cells) => b.judgeCover("B", cells));
  const covered = (b: BoundarySystem, cells: readonly string[]): boolean => {
    b.declareDisjoint("B1", "B2");
    b.registerCover("B", ["B1", "B2"], "c");
    return b.isWitnessedCover("B", cells);
  };
  assertRegistryLikeHonest(["B1", "B2"], { "$.1": "Z" }, covered);
  assertRegistryLikeHonest(["B1", "B1"], { "$.1": "B2" }, covered);
});

// --- Derivations and the classical specialization -------------------------------------------------

/** A monotone engine where A → ⊥ is Live on B. */
function exFalsoWorld(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("B", implies(atom("A"), bottom()), "na");
  return e;
}

/** B ⊩+ A → C, by ex falso from A and A → ⊥: verified under UL-Intuitionistic, and never admitted. */
function exFalsoProof(): ProofNode {
  return {
    kind: "implies-intro",
    boundary: "B",
    assumptionId: "h",
    antecedent: atom("A"),
    body: {
      kind: "ex-falso-bottom",
      bottomProof: {
        kind: "implies-elim",
        premise: { kind: "assume", assumptionId: "h", boundary: "B" },
        conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(atom("A"), bottom()), baseId: "na" },
      },
      target: atom("C"),
    },
  };
}

test("admitVerifiedDerivation reads the proof once, so a node cannot show ex falso to the verifier and hide it from admission", () => {
  const honest = exFalsoWorld();
  const honestResult = admitVerifiedDerivation(honest, exFalsoProof(), "t", "UL-Intuitionistic");
  assert.equal(honestResult.ok, false);
  assert.equal(!honestResult.ok && honestResult.violation, "mode-only-rule");
  assert.equal(verifyDerivation(exFalsoWorld(), exFalsoProof(), "UL-Intuitionistic").ok, true);
  for (let k = 1; k <= 12; k++) {
    const e = exFalsoWorld();
    const { value, reads } = shifting(exFalsoProof(), { "$.body.kind": "assume" }, k);
    assert.deepStrictEqual(admitVerifiedDerivation(e, value, "t", "UL-Intuitionistic"), honestResult, `[k = ${k}] the result`);
    assert.deepStrictEqual([e.stage, e.transitionLog], [honest.stage, honest.transitionLog], `[k = ${k}] Σ`);
    assertReadOnce(reads, exFalsoProof());
  }
});

test("verifyDerivation reads the proof once, so the proof checked is the proof whose conclusion it returns", () => {
  const honestResult = verifyDerivation(exFalsoWorld(), exFalsoProof(), "UL-Intuitionistic");
  for (let k = 1; k <= 12; k++) {
    const later = { "$.antecedent.relation": "C", "$.body.target.relation": "A", "$.boundary": "Nowhere" };
    const { value, reads } = shifting(exFalsoProof(), later, k);
    assert.deepStrictEqual(verifyDerivation(exFalsoWorld(), value, "UL-Intuitionistic"), honestResult, `[k = ${k}] the result`);
    assertReadOnce(reads, exFalsoProof());
  }
});

/** B, covered by its disjoint atomic cells B1_star and B2_star, where A holds on the one and not on the other. */
function classicalWorld(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B1_star", { parents: ["B"] });
  b.defineBoundary("B2_star", { parents: ["B"] });
  b.declareDisjoint("B1_star", "B2_star");
  b.registerCover("B", ["B1_star", "B2_star"]);
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("B1_star", atom("A"), "w_b1_a");
  e.observeNegative("B2_star", atom("A"), "w_b2_na");
  return e;
}

test("evaluateClassicalSpecialization reads its atoms and queries once, so a level-0 item checked is the item evaluated", () => {
  const args = { atoms: [atom("A")], queries: [or(atom("A"), flip(atom("A")))] };
  const honestResult = evaluateClassicalSpecialization(classicalWorld(), "B", args.atoms, args.queries);
  assert.equal(honestResult.ok, true);
  const later = { "$.queries.0.kind": "refl", "$.atoms.0.relation": "Z" };
  for (let k = 1; k <= 6; k++) {
    const { value, reads } = shifting(args, later, k);
    const result = outcome(() => evaluateClassicalSpecialization(classicalWorld(), "B", value.atoms, value.queries));
    assert.deepStrictEqual(result, { value: honestResult }, `[k = ${k}] the result`);
    assertReadOnce(reads, args);
  }
});

// --- The snapshot functions ---------------------------------------------------------------------

const P = atom("P", [
  { role: "a", handle: "h1" },
  { role: "b", handle: "h2" },
]);
const Q = atom("Q");

test("snapshotItem copies and freezes every kind of item, and leaves out an optional field that reads as undefined", () => {
  const items: readonly Item[] = [
    P,
    Q,
    bottom(),
    equiv("B", "h1", "h2"),
    flip(P),
    and(P, Q),
    or(P, Q),
    implies(P, Q),
    forall("x", "B", P),
    forall("x", "B", P, Q),
    exists("x", "B", P),
    exists("x", "B", P, Q),
    refl(0, "B", "+", P),
    refl(1, "B", "-", P, 3),
    reflStatus(0, 2, "B", P, "Collision"),
    ref("r"),
  ];
  for (const item of items) {
    assertFrozenCopy(snapshotItem(item), item);
  }
  const unset = [
    { kind: "forall", variable: "x", domain: "B", body: P, domainConstraint: undefined },
    { kind: "exists", variable: "x", domain: "B", body: P, domainConstraint: undefined },
    { kind: "refl", reflectedLevel: 0, targetBoundary: "B", targetPolarity: "+", targetItem: P, targetStage: undefined, targetStatus: undefined },
  ] as const;
  assert.deepStrictEqual(snapshotItem(unset[0] as unknown as Item), forall("x", "B", P));
  assert.deepStrictEqual(snapshotItem(unset[1] as unknown as Item), exists("x", "B", P));
  assert.deepStrictEqual(snapshotItem(unset[2] as unknown as Item), refl(0, "B", "+", P));
});

test("snapshotRefinementRequest copies and freezes a request, and leaves out a criterion variable that reads as undefined", () => {
  const request = refinement("R_star");
  assertFrozenCopy(snapshotRefinementRequest(request), request);
  const named = { ...request, criterionVariable: "y" };
  assertFrozenCopy(snapshotRefinementRequest(named), named);
  const unset = { ...request, criterionVariable: undefined } as unknown as M1RefinementRequest;
  const copy = snapshotRefinementRequest(unset);
  assert.deepStrictEqual(copy, request);
  assert.equal("criterionVariable" in copy, false);
});

test("snapshotCoverDependency, snapshotGroundDependency and snapshotHandleSpec copy and freeze their objects", () => {
  const cover: CoverDependency = { boundary: "B", cells: ["B1", "B2"] };
  assertFrozenCopy(snapshotCoverDependency(cover), cover);
  const ground: GroundDependency = { boundary: "B", polarity: "-", item: P };
  assertFrozenCopy(snapshotGroundDependency(ground), ground);
  const spec: HandleSpec = { id: "n", criterion: "I(n)", kind: "contingent" };
  assertFrozenCopy(snapshotHandleSpec(spec), spec);
});

test("snapshotBoundaryConfig copies and freezes the lists it reads, and leaves out the handle filter and any list that reads as undefined", () => {
  assertFrozenCopy(snapshotBoundaryConfig({}), {});
  const lists = {
    parents: ["B", "Z"],
    nativeRelations: ["P"],
    handles: [{ id: "n", criterion: "I(n)", kind: "structural" as const }],
  };
  assertFrozenCopy(snapshotBoundaryConfig({ ...lists, handleFilter: () => true }), lists);
  const copy = snapshotBoundaryConfig({ ...lists, handleFilter: () => true });
  assert.equal("handleFilter" in copy, false);
  const unset = { parents: undefined, nativeRelations: undefined, handles: undefined } as unknown as BoundaryConfig;
  assert.deepStrictEqual(snapshotBoundaryConfig(unset), {});
});

test("snapshotProof copies and freezes a proof's shape, arrays as arrays and every other value as it is", () => {
  const proof = {
    kind: "cover-elim",
    boundary: "B",
    cells: ["B1", "B2"],
    cellProofs: [
      { kind: "assume", assumptionId: "h", boundary: "B1" },
      { kind: "live-ground", boundary: "B2", polarity: "+", item: P },
    ],
    level: 2,
    stage: null,
    unset: undefined,
    target: forall("x", "B", P, Q),
  };
  const copy = snapshotProof(proof as unknown as ProofNode);
  assertFrozenCopy(copy, proof);
  const fields = copy as unknown as typeof proof;
  assert.ok(Array.isArray(fields.cells) && Array.isArray(fields.cellProofs));
  assert.equal(typeof fields.boundary, "string");
  assert.equal("unset" in fields, true);
  assertFrozenCopy(snapshotProof(exFalsoProof()), exFalsoProof());
});

test("snapshotProof copies an object of any prototype, and a function, as it copies a plain object", () => {
  const fields = { kind: "assume", assumptionId: "h", boundary: "B" };
  const bare: object = Object.assign(Object.create(null) as object, fields);
  const callable: object = Object.assign(() => undefined, fields);
  for (const node of [bare, callable]) {
    const proof = { kind: "ex-falso-bottom", bottomProof: node, target: atom("C") };
    const copy = snapshotProof(proof as unknown as ProofNode) as unknown as { readonly bottomProof: object };
    assert.notStrictEqual(copy.bottomProof, node);
    assert.ok(Object.isFrozen(copy.bottomProof));
    assert.deepStrictEqual({ ...copy.bottomProof }, fields);
  }
});

// --- Lists the caller owns ----------------------------------------------------------------------

/** The array methods that return or visit elements, by which a list could pick what a copy keeps. */
const LIST_METHODS = ["map", "filter", "slice", "concat", "flat", "flatMap", "forEach", "reduce", "some", "every", "find", "values", "entries"];

/**
 * `value` with every array in it, at any depth, replaced by a copy that carries each of
 * LIST_METHODS as an own method that throws. A list whose own map answered with elements other
 * than its own would hand them to any copy made by that map, so no copy may call one.
 */
function owning<T>(value: T): T {
  if (Array.isArray(value)) {
    const list: unknown[] = [];
    for (const element of value) {
      list.push(owning(element));
    }
    for (const name of LIST_METHODS) {
      Object.defineProperty(list, name, {
        value: () => {
          throw new Error(`a copy called the caller's own ${name}`);
        },
      });
    }
    return list as T;
  }
  if (typeof value === "object" && value !== null) {
    return Object.fromEntries(Object.entries(value).map(([key, field]) => [key, owning(field)])) as T;
  }
  return value;
}

/** Runs `call` on two fresh worlds, with `args` and with their owning copy, and checks that both answer alike and leave the same view. */
function assertOwningLikeHonest<W, A>(make: () => W, view: (w: W) => unknown, args: A, call: (w: W, args: A) => unknown): void {
  const honest = make();
  const honestOutcome = outcome(() => call(honest, args));
  const owned = make();
  assert.deepStrictEqual(outcome(() => call(owned, owning(args))), honestOutcome);
  assert.deepStrictEqual(view(owned), view(honest));
}

test("no entry copies a caller's list by a method the list carries as its own, so a list cannot pick the elements the kernel keeps", () => {
  const sigma = (e: InquiryEngine): unknown => sigmaView(e);
  const observedWorld = (): InquiryEngine => {
    const e = world();
    e.observePositive("B", el("P", "n"), "w");
    return e;
  };
  const universe = (snap: ReturnType<InquiryEngine["evaluate"]>): unknown =>
    snap.universe().map((item) => [item, snap.localStatus("B", item)]);
  const theorem = {
    item: el("Q", "n"),
    baseIds: ["w"],
    grounds: [{ boundary: "B", polarity: "+" as const, item: el("P", "n") }],
    covers: [{ boundary: "B", cells: ["B1", "B2"] }],
  };
  const query = [forall("x", "B", el("P", "x")), and(el("P", "n"), el("Q", "n"))];
  const config: BoundaryConfig = {
    parents: ["B"],
    nativeRelations: ["R"],
    handles: [{ id: "n", criterion: "I(n)", kind: "structural" }],
  };
  const classical = { atoms: [atom("A")], queries: [or(atom("A"), flip(atom("A")))] };
  assertOwningLikeHonest(refinementWorld, refinementView, refinement("R_star"), (e, req) => e.refineBoundary(req));
  assertOwningLikeHonest(world, sigma, el("P", "n"), (e, item) => e.observePositive("B", item, "w2"));
  assertOwningLikeHonest(world, sigma, el("P", "n"), (e, item) => e.observeNegative("B", item, "w2"));
  assertOwningLikeHonest(world, sigma, [el("P", "n"), el("Q", "n")], (e, [left, right]) =>
    e.addIncompatibility("B", left!, right!, "c"),
  );
  assertOwningLikeHonest(world, sigma, el("P", "n"), (e, item) => e.addStructuralCollapse("B", item, "c"));
  assertOwningLikeHonest(observedWorld, sigma, theorem, (e, t) =>
    e.recordTheorem("B", "+", t.item, "t", t.baseIds, t.grounds, t.covers),
  );
  assertOwningLikeHonest(observedWorld, sigma, theorem, (e, t) => e.theoremRefusal("B", "+", t.item, "t", t.grounds, t.covers));
  assertOwningLikeHonest(world, sigma, ["B1", "B2"], (e, cells) => e.witnessCover("B", cells, "c"));
  assertOwningLikeHonest(observedWorld, sigma, query, (e, q) => universe(e.evaluate(q)));
  assertOwningLikeHonest(observedWorld, sigma, query, (e, q) => universe(e.evaluateAtStage(1, q)));
  assertOwningLikeHonest(registry, registryView, config, (b, c) => b.defineBoundary("D", c));
  assertOwningLikeHonest(registry, registryView, ["B1", "B2"], (b, cells) => b.registerCover("B", cells, "c"));
  assertOwningLikeHonest(registry, registryView, ["B1", "B2"], (b, cells) => b.judgeCover("B", cells));
  assertOwningLikeHonest(registry, registryView, ["B1", "B2"], (b, cells) => b.isWitnessedCover("B", cells));
  assertOwningLikeHonest(exFalsoWorld, (e) => [e.stage, e.transitionLog], exFalsoProof(), (e, proof) =>
    admitVerifiedDerivation(e, proof, "t", "UL-Intuitionistic"),
  );
  assertOwningLikeHonest(exFalsoWorld, (e) => e.stage, exFalsoProof(), (e, proof) => verifyDerivation(e, proof, "UL-Intuitionistic"));
  assertOwningLikeHonest(classicalWorld, (e) => e.stage, classical, (e, a) =>
    evaluateClassicalSpecialization(e, "B", a.atoms, a.queries),
  );
});

// --- Items of unknown kind ------------------------------------------------------------------------

// An item whose kind the grammar does not have (core.md §1 items 2 and 3), such as one read from
// JSON with a misspelt kind, has no copy, so every entry refuses the request that holds it, wherever
// in the request's items it stands, before it records anything (G74). The positions are computed
// from one item of every kind, so a new kind brings its own.

/** One item of every kind, its parts atoms of `relation`; tsc refuses the record while a kind is missing. */
function oneOfEachKind(boundary: string, relation: string, handle: string): Readonly<Record<Item["kind"], Item>> {
  const part = el(relation, handle);
  const bound = el(relation, "x");
  return {
    atom: part,
    bottom: bottom(),
    equiv: equiv(boundary, handle, handle),
    flip: flip(part),
    and: and(part, part),
    or: or(part, part),
    implies: implies(part, part),
    forall: forall("x", boundary, bound, bound),
    exists: exists("x", boundary, bound, bound),
    refl: refl(0, boundary, "+", part, 0),
    ref: ref("r"),
  };
}

/** A place where an item stands: its path of kinds and fields from the top, and the whole with `part` put there. */
type Position = { readonly at: string; readonly put: (part: Item) => Item };

/** The places of the items that `whole` holds as fields. */
function partsOf(whole: Item): readonly Position[] {
  return Object.entries(whole)
    .filter(([, field]) => typeof field === "object" && "kind" in field)
    .map(([key]) => ({ at: `${whole.kind}.${key}`, put: (part) => ({ ...whole, [key]: part }) as Item }));
}

/** The top, every part of an item of every kind, and every part of such an item that is itself a part of one. */
function positionsIn(items: Readonly<Record<Item["kind"], Item>>): readonly Position[] {
  const parts = Object.values(items).flatMap(partsOf);
  const nested = parts.flatMap((outer) =>
    parts.map((inner): Position => ({ at: `${outer.at} > ${inner.at}`, put: (part) => outer.put(inner.put(part)) })),
  );
  return [{ at: "top", put: (part) => part }, ...parts, ...nested];
}

/** An atom of the relation P but for its kind, which no item has. */
const MISSPELT = { kind: "atomm", relation: "P", roles: [{ role: "el", handle: "n" }] } as unknown as Item;

/** The message of G74 for a kind shown as `shown`; tsc refuses the record while a kind is missing. */
function unknownKindMessage(shown: string): string {
  const kinds: Readonly<Record<Item["kind"], true>> = {
    atom: true,
    bottom: true,
    equiv: true,
    flip: true,
    and: true,
    or: true,
    implies: true,
    forall: true,
    exists: true,
    refl: true,
    ref: true,
  };
  return `An item of unknown kind ${shown}: the kind of an item is one of ${Object.keys(kinds).join(", ")} (core.md §1 items 2 and 3).`;
}

/** The guard and message `run` refuses with by a throw, or what it did instead. */
function refusalOf(run: () => unknown): unknown {
  try {
    return { returned: run() };
  } catch (error) {
    return { guard: guardOf(error), message: (error as Error).message };
  }
}

/** A public entry that takes an item, the guard that refuses an unknown kind there, and its check. */
type ItemEntry = { readonly name: string; readonly guard: GuardId; readonly run: () => void };

/**
 * The entry `call`, checked in one world of `make`: it refuses the misspelt item in every position
 * with `refusal`, the world then shows what it showed before, and the honest call, with the ids the
 * refused calls named, does what it does in a world where no call was refused.
 */
function itemEntry<W>(
  name: string,
  make: () => W,
  view: (w: W) => unknown,
  positions: readonly Position[],
  honest: Item,
  call: (w: W, item: Item) => unknown,
  refusal: { readonly guard: GuardId; readonly message: string } = { guard: "G74", message: unknownKindMessage('"atomm"') },
): ItemEntry {
  const run = (): void => {
    const w = make();
    const before = structuredClone(view(w));
    const given = positions.map(({ at, put }) => [at, refusalOf(() => call(w, put(MISSPELT)))]);
    assert.deepStrictEqual(given, positions.map(({ at }) => [at, refusal]));
    assert.deepStrictEqual(view(w), before, "a refused call changed what the world shows");
    const fresh = make();
    assert.deepStrictEqual(outcome(() => call(w, honest)), outcome(() => call(fresh, honest)), "the honest call after the refused ones");
    assert.deepStrictEqual(view(w), view(fresh), "the world after the honest call");
  };
  return { name, guard: refusal.guard, run };
}

const ON_B = positionsIn(oneOfEachKind("B", "P", "n"));
const ON_R = positionsIn(oneOfEachKind("R", "Invertible", "2"));

/** An entry of the inquiry engine, in a world where P(n) is observed on B. */
function engineEntry(name: string, call: (e: InquiryEngine, item: Item) => unknown, honest: Item = el("Q", "n")): ItemEntry {
  const make = (): InquiryEngine => {
    const e = world();
    e.observePositive("B", el("P", "n"), "w");
    return e;
  };
  return itemEntry(name, make, (e) => sigmaView(e), ON_B, honest, call);
}

/** B ⊩+ P(n), cited as a Live ground. */
const LIVE_P: ProofNode = { kind: "live-ground", boundary: "B", polarity: "+", item: el("P", "n") };

/** The proof nodes that take an item as given rather than derive it, each holding `item` there. */
const GIVEN_IN_PROOFS: Readonly<Record<string, (item: Item) => ProofNode>> = {
  "live-ground.item": (item) => ({ kind: "live-ground", boundary: "B", polarity: "+", item }),
  "implies-intro.antecedent": (antecedent) => ({ kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent, body: LIVE_P }),
  "or-intro.other": (other) => ({ kind: "or-intro", witness: LIVE_P, side: "left", other }),
  "or-cover-intro.left": (left) => ({ kind: "or-cover-intro", boundary: "B", left, right: el("P", "n"), cellProofs: [] }),
  "or-cover-intro.right": (right) => ({ kind: "or-cover-intro", boundary: "B", left: el("P", "n"), right, cellProofs: [] }),
  "forall-intro.domainConstraint": (domainConstraint) => ({
    kind: "forall-intro",
    boundary: "B",
    variable: "x",
    domain: "B",
    eigenvar: "e",
    templateBody: el("P", "n"),
    body: LIVE_P,
    domainConstraint,
    constraintAssumpId: "h",
  }),
  "ex-falso-bottom.target": (target) => ({ kind: "ex-falso-bottom", bottomProof: LIVE_P, target }),
};

/** The proof nodes that match an item against what their premises derive, each holding `item` there. */
const MATCHED_IN_PROOFS: Readonly<Record<string, (item: Item) => ProofNode>> = {
  "exists-intro.templateBody": (templateBody) => ({
    kind: "exists-intro",
    witnessTerm: "n",
    variable: "x",
    domain: "B",
    templateBody,
    witnessProof: LIVE_P,
  }),
  "exists-intro.domainConstraint": (domainConstraint) => ({
    kind: "exists-intro",
    witnessTerm: "n",
    variable: "x",
    domain: "B",
    templateBody: el("P", "x"),
    witnessProof: LIVE_P,
    domainConstraint,
    constraintProof: LIVE_P,
  }),
  "forall-intro.templateBody": (templateBody) => ({
    kind: "forall-intro",
    boundary: "B",
    variable: "x",
    domain: "B",
    eigenvar: "e",
    templateBody,
    body: LIVE_P,
  }),
  "cover-glue.item": (item) => ({ kind: "cover-glue", boundary: "B", item, cellProofs: [{ cell: "B", proof: LIVE_P }] }),
};

/** An entry of the governed facade, in a world where the refinement R → R_star is admitted. */
function facadeEntry(
  name: string,
  honest: Item,
  call: (w: GovernedWorld, item: Item) => unknown,
  positions: readonly Position[] = ON_R,
  refusal?: { readonly guard: GuardId; readonly message: string },
): ItemEntry {
  const make = (): GovernedWorld => {
    const w = governedWorld();
    prepareRefinement(w);
    w.cl.refineBoundary(refinementRequest());
    return w;
  };
  return itemEntry(`the facade's ${name}`, make, (w) => observation(w.g), positions, honest, call, refusal);
}

const ITEM_ENTRIES: readonly ItemEntry[] = [
  engineEntry("observePositive", (e, item) => e.observePositive("B", item, "o")),
  engineEntry("observeNegative", (e, item) => e.observeNegative("B", item, "o")),
  engineEntry("addIncompatibility, left", (e, item) => e.addIncompatibility("B", item, el("P", "n"), "c")),
  engineEntry("addIncompatibility, right", (e, item) => e.addIncompatibility("B", el("P", "n"), item, "c")),
  engineEntry("addStructuralCollapse", (e, item) => e.addStructuralCollapse("B", item, "c")),
  engineEntry("recordTheorem, the theorem", (e, item) => e.recordTheorem("B", "+", item, "t", ["w"])),
  engineEntry(
    "recordTheorem, a ground",
    (e, item) => e.recordTheorem("B", "+", el("Q", "n"), "t", ["w"], [{ boundary: "B", polarity: "+", item }]),
    el("P", "n"),
  ),
  engineEntry("theoremRefusal, the theorem", (e, item) => e.theoremRefusal("B", "+", item, "t")),
  engineEntry("theoremRefusal, a ground", (e, item) =>
    e.theoremRefusal("B", "+", el("Q", "n"), "t", [{ boundary: "B", polarity: "+", item }]),
  ),
  engineEntry("closeSlot", (e, item) => e.closeSlot("B", item, "s"), forall("x", "B", el("P", "x"))),
  engineEntry("evaluate", (e, item) => e.evaluate([item]).universe()),
  engineEntry("evaluateAtStage", (e, item) => e.evaluateAtStage(1, [item]).universe()),
  engineEntry("handleOutsideEveryDomain, the item", (e, item) => e.handleOutsideEveryDomain(item, [])),
  engineEntry("handleOutsideEveryDomain, a ground", (e, item) =>
    e.handleOutsideEveryDomain(el("P", "n"), [{ boundary: "B", polarity: "+", item }]),
  ),
  engineEntry("undeclaredBoundary", (e, item) => e.undeclaredBoundary([item])),
  engineEntry("isReflectionWellScopedAtStage", (e, item) => e.isReflectionWellScopedAtStage(1, "B", item)),
  itemEntry("refineBoundary, the universal", refinementWorld, refinementView, ON_R, forall("x", "R", el("Invertible", "x")), (e, item) =>
    e.refineBoundary({ ...refinement("R_star"), originalUniversal: item }),
  ),
  itemEntry("refineBoundary, the criterion", refinementWorld, refinementView, ON_R, flip(el("AddId", "x")), (e, item) =>
    e.refineBoundary({ ...refinement("R_star"), criterionItem: item }),
  ),
  ...Object.entries(GIVEN_IN_PROOFS).flatMap(([given, proof]) => [
    engineEntry(`verifyDerivation, ${given}`, (e, item) => verifyDerivation(e, proof(item)), el("P", "n")),
    engineEntry(`admitVerifiedDerivation, ${given}`, (e, item) => admitVerifiedDerivation(e, proof(item), "t"), el("P", "n")),
  ]),
  itemEntry("evaluateClassicalSpecialization, an atom", classicalWorld, (e) => sigmaView(e), ON_B, atom("A"), (e, item) =>
    evaluateClassicalSpecialization(e, "B", [item], []),
  ),
  itemEntry("evaluateClassicalSpecialization, a query", classicalWorld, (e) => sigmaView(e), ON_B, atom("A"), (e, item) =>
    evaluateClassicalSpecialization(e, "B", [atom("A")], [item]),
  ),
  facadeEntry("observePositive", el("Invertible", "2"), (w, item) => w.ob.observePositive("R", item, "o")),
  facadeEntry("observeNegative", el("Invertible", "2"), (w, item) => w.ob.observeNegative("R", item, "o")),
  facadeEntry("addIncompatibility, left", atom("Q"), (w, item) => w.reg.addIncompatibility("R", item, atom("P"), "c")),
  facadeEntry("addIncompatibility, right", atom("Q"), (w, item) => w.reg.addIncompatibility("R", atom("P"), item, "c")),
  facadeEntry("addStructuralCollapse", atom("Q"), (w, item) => w.reg.addStructuralCollapse("R", item, "c")),
  facadeEntry("recordTheorem", el("Invertible", "2"), (w, item) =>
    w.cl.recordTheorem({ kind: "or-intro", witness: { ...LIVE_P, boundary: "R", item: el("AddId", "0") } as ProofNode, side: "left", other: item }, "t"),
  ),
  facadeEntry("refineBoundary, the universal", refinementRequest().originalUniversal, (w, item) =>
    w.cl.refineBoundary({ ...refinementRequest(), originalUniversal: item }),
  ),
  facadeEntry("refineBoundary, the criterion", refinementRequest().criterionItem, (w, item) =>
    w.cl.refineBoundary({ ...refinementRequest(), criterionItem: item }),
  ),
  // The facade's closeSlot refuses every slot but one of a fixed shape before it asks the engine, so
  // its own guard refuses the item there.
  facadeEntry("closeSlot", genRStar(), (w, item) => w.reg.closeSlot("R_star", item, "s"), positionsIn(oneOfEachKind("R_star", "Invertible", "2")), {
    guard: "G70",
    message: "CloseSlot(R_star, u) is refused: u must be ∀(x : R_star) R(t̄), with no domain constraint and one atom as its body.",
  }),
  facadeEntry("status", el("Invertible", "2"), (w, item) => w.g.status("R", item)),
  facadeEntry("narrowingProvenance", el("Invertible", "2"), (w, item) => w.g.narrowingProvenance("R", item)),
];

test("the positions an unknown kind is put in are the top, every part of every kind, and every part of such a part", () => {
  const parts = [
    "flip.inner",
    "and.left",
    "and.right",
    "or.left",
    "or.right",
    "implies.antecedent",
    "implies.consequent",
    "forall.body",
    "forall.domainConstraint",
    "exists.body",
    "exists.domainConstraint",
    "refl.targetItem",
  ];
  const nested = parts.flatMap((outer) => parts.map((inner) => `${outer} > ${inner}`));
  for (const positions of [ON_B, ON_R]) {
    assert.deepStrictEqual(positions.map(({ at }) => at).sort(), ["top", ...parts, ...nested].sort());
  }
});

for (const { name, guard, run } of ITEM_ENTRIES) {
  test(`${name} refuses an item of unknown kind in every position (${guard}), and records nothing`, run);
}

// The queries of an evaluation snapshot and the checker's rules read an item without copying it:
// they compare items by alphaKey and build instances by substituteHandle, so each of these refuses
// an unknown kind as snapshotItem does. A constraint left out by either would make a constrained
// quantifier the same item as the unconstrained one.
const UNCOPIED_ENTRIES: readonly ItemEntry[] = [
  engineEntry("alphaKey", (_, item) => alphaKey(item)),
  engineEntry("substituteHandle", (_, item) => substituteHandle(item, "n", "m")),
  engineEntry("a snapshot's localStatus", (e, item) => e.evaluate().localStatus("B", item)),
  engineEntry("a snapshot's authorityOf", (e, item) => e.evaluate().authorityOf("B", "+", item)),
  engineEntry("a snapshot's allGrounds", (e, item) => e.evaluate().allGrounds("B", "+", item)),
  engineEntry("a snapshot's liveGrounds", (e, item) => e.evaluate().liveGrounds("B", "+", item)),
  engineEntry("a snapshot's isLive", (e, item) => e.evaluate().isLive("B", "+", item)),
  engineEntry("a snapshot's isCollided", (e, item) => e.evaluate().isCollided("B", item)),
  engineEntry("a snapshot's conflictOf", (e, item) => e.evaluate().conflictOf("B", item)),
  engineEntry("a snapshot's isObstructed", (e, item) => e.evaluate().isObstructed("B", item)),
  engineEntry("a snapshot's narrowingProvenanceOf", (e, item) => e.evaluate().narrowingProvenanceOf("B", item)),
  ...Object.entries(MATCHED_IN_PROOFS).map(([matched, proof]) =>
    engineEntry(`verifyDerivation, ${matched}`, (e, item) => verifyDerivation(e, proof(item)), el("P", "n")),
  ),
];

for (const { name, guard, run } of UNCOPIED_ENTRIES) {
  test(`${name} refuses an item of unknown kind in every position (${guard})`, run);
}

test("a quantifier constrained by an item of unknown kind is not taken for the unconstrained one", () => {
  const e = world();
  const all = forall("x", "B", el("P", "x"));
  e.observePositive("B", all, "w");
  const snap = e.evaluate();
  assert.equal(snap.localStatus("B", all), "Grounded");
  const refusal = { guard: "G74", message: unknownKindMessage('"atomm"') };
  const constrained = forall("x", "B", el("P", "x"), MISSPELT);
  assert.deepStrictEqual(refusalOf(() => snap.localStatus("B", constrained)), refusal);
  // ∃I matches its template against the premise: the template is not the premise's ∀.
  const template: ProofNode = {
    kind: "exists-intro",
    witnessTerm: "n",
    variable: "y",
    domain: "B",
    templateBody: constrained,
    witnessProof: { kind: "live-ground", boundary: "B", polarity: "+", item: all },
  };
  assert.deepStrictEqual(refusalOf(() => verifyDerivation(e, template)), refusal);
});

test("snapshotItem names the kind it refuses, a string as JSON and any other value by its type, and reads it once", () => {
  const hostile = {
    toString: (): string => assert.fail("the refusal called toString"),
    toJSON: (): string => assert.fail("the refusal called toJSON"),
    [Symbol.toPrimitive]: (): string => assert.fail("the refusal called Symbol.toPrimitive"),
  };
  const shown: readonly (readonly [unknown, string])[] = [
    ["atomm", '"atomm"'],
    ["", '""'],
    ['a"\n', '"a\\"\\n"'],
    ["toString", '"toString"'],
    [undefined, "undefined"],
    [null, "object"],
    [Symbol("atom"), "symbol"],
    [1n, "bigint"],
    [hostile, "object"],
    [() => "atom", "function"],
  ];
  for (const [kind, as] of shown) {
    const { value, reads } = shifting({ kind }, { "$.kind": "bottom" });
    const refusal = refusalOf(() => snapshotItem(value as unknown as Item));
    assert.deepStrictEqual(refusal, { guard: "G74", message: unknownKindMessage(as) });
    assert.deepStrictEqual([...reads], [["$.kind", 1]]);
  }
  assert.deepStrictEqual(refusalOf(() => snapshotItem({} as unknown as Item)), { guard: "G74", message: unknownKindMessage("undefined") });
});
