/**
 * MT-9b (spec/metatheory.md): a base that agrees with truth-value assignments on the atomic cells
 * never collides.
 *
 * Each state is built in the order of the statement's hypotheses:
 * 1. Coverage: a boundary system whose atomic cells lie below every boundary and refine a cell of
 *    every witnessed cover.
 * 2. Valuations: each cell `c` gets a total assignment `v₀^c` to the atoms and congruence items,
 *    extended to `v^c` by the clauses of MT-9 (1), with quantifiers over `Dom(D)` as Σ holds it.
 * 3. Congruence: the pairs `v₀^c` relates under `≈_D` are symmetric and transitive for every `D`,
 *    and reflexive on `Dom(D)` and substitutive when `c ⊑ D`.
 * 4. Agreement: observations, incompatibilities and collapses sampled so that they agree with
 *    every cell below their boundary.
 *
 * It then checks the conclusions:
 * (a) every present record `(B, p, A)` has `v^c(A) = p` on every cell `c ⊑ B`;
 * (b) no `(B, A)` is in `Collision`, and the model is two-valued;
 * (c) (a) and (b) still hold once `(c, v^c(A), A)` is added for every cell `c` and item `A` of
 *     `U(Σ, Q)`.
 * The kernel and the oracle of item 14 are checked for (a) and (b), the oracle alone for (c).
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  and,
  atom,
  bottom,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  or,
  substituteHandle,
  type Item,
  type Polarity,
} from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { evaluatePi, type PiCollapse, type PiIncompatibility, type PiObservation } from "./oracle/pi-sigma.ts";

const HANDLES = ["a", "b", "c"] as const;
const NULLARY = ["X0", "X1", "X2", "X3"] as const;
const UNARY = ["P", "Q"] as const;
const VARIABLE = "x";

function handleSpec(id: string): HandleSpec {
  return { id, criterion: `I(${id})`, kind: "structural" };
}

/** A boundary system meeting hypothesis 1 (Coverage), with its atomic cells. */
type World = {
  readonly bs: BoundarySystem;
  /** The declared boundaries, ⊤_B left out. */
  readonly names: readonly string[];
  readonly cells: readonly string[];
  /** The covers to witness, each `[target, cells]`. */
  readonly covers: readonly (readonly [string, readonly string[]])[];
};

function randomWorld(rng: Rng): World {
  const bs = new BoundarySystem();
  const dom = (from: readonly string[], p: number): HandleSpec[] => rng.subset(from, p).map(handleSpec);
  const domT = rng.subset(HANDLES, 0.85);
  bs.defineBoundary("T", { nativeRelations: ["P", "Q", "R"], handles: domT.map(handleSpec) });
  const topology = rng.pick(["flat", "tree", "diamond"] as const);
  if (topology === "flat") {
    const cells = rng.bool(0.5) ? ["C1", "C2"] : ["C1", "C2", "C3"];
    for (const c of cells) {
      bs.defineBoundary(c, { parents: ["T"], handles: dom(domT, 0.7) });
    }
    for (let i = 0; i < cells.length; i++) {
      for (let j = i + 1; j < cells.length; j++) {
        bs.declareDisjoint(cells[i]!, cells[j]!);
      }
    }
    return { bs, names: ["T", ...cells], cells, covers: [["T", cells]] };
  }
  if (topology === "tree") {
    // T ⊒ M ⊒ {C1, C2}, and T ⊒ C3.
    const domM = rng.subset(domT, 0.8);
    bs.defineBoundary("M", { parents: ["T"], handles: domM.map(handleSpec) });
    bs.defineBoundary("C1", { parents: ["M"], handles: dom(domM, 0.7) });
    bs.defineBoundary("C2", { parents: ["M"], handles: dom(domM, 0.7) });
    bs.defineBoundary("C3", { parents: ["T"], handles: dom(domT, 0.7) });
    bs.declareDisjoint("C1", "C2");
    bs.declareDisjoint("M", "C3");
    return {
      bs,
      names: ["T", "M", "C1", "C2", "C3"],
      cells: ["C1", "C2", "C3"],
      covers: [["M", ["C1", "C2"]], ["T", ["M", "C3"]], ["T", ["C1", "C2", "C3"]]],
    };
  }
  // T ⊒ L ⊒ {C1, C2}, T ⊒ R ⊒ {C2, C3}, and L ⊓ R = C2.
  const domL = rng.subset(domT, 0.8);
  const domR = rng.subset(domT, 0.8);
  bs.defineBoundary("L", { parents: ["T"], handles: domL.map(handleSpec) });
  bs.defineBoundary("R", { parents: ["T"], handles: domR.map(handleSpec) });
  bs.defineBoundary("C1", { parents: ["L"], handles: dom(domL, 0.7) });
  bs.defineBoundary("C2", { parents: ["L", "R"], handles: dom(domL.filter((h) => domR.includes(h)), 0.7) });
  bs.defineBoundary("C3", { parents: ["R"], handles: dom(domR, 0.7) });
  bs.declareDisjoint("C1", "R");
  bs.declareDisjoint("C3", "L");
  bs.defineMeet("L", "R", "C2");
  return {
    bs,
    names: ["T", "L", "R", "C1", "C2", "C3"],
    cells: ["C1", "C2", "C3"],
    covers: [
      ["L", ["C1", "C2"]],
      ["R", ["C2", "C3"]],
      ["T", ["L", "R"]],
      ["T", ["L", "C3"]],
      ["T", ["C1", "R"]],
      ["T", ["C1", "C2", "C3"]],
    ],
  };
}

/**
 * The assignment `v₀^c` of one cell (hypotheses 2 and 3) and its extension `v^c`. Atoms take one
 * value on each class of the partition `classOf`, so every relation `≈_D` whose blocks lie inside
 * those classes is substitutive in every relation. The value of an atom depends on its roles by
 * name, not on the order it lists them in.
 */
class CellValuation {
  readonly #bs: BoundarySystem;
  readonly #classOf: ReadonlyMap<string, string>;
  readonly #atoms: ReadonlyMap<string, boolean>;
  /** For each boundary D, the block of each handle the relation `≈_D` relates at all. */
  readonly #congruence: ReadonlyMap<string, ReadonlyMap<string, number>>;

  constructor(
    bs: BoundarySystem,
    classOf: ReadonlyMap<string, string>,
    atoms: ReadonlyMap<string, boolean>,
    congruence: ReadonlyMap<string, ReadonlyMap<string, number>>,
  ) {
    this.#bs = bs;
    this.#classOf = classOf;
    this.#atoms = atoms;
    this.#congruence = congruence;
  }

  #atomKey(relation: string, roles: readonly { readonly role: string; readonly handle: string }[]): string {
    const parts = roles.map((r) => {
      const cls = this.#classOf.get(r.handle);
      if (cls === undefined) {
        throw new Error(`no class for handle "${r.handle}"`);
      }
      return `${r.role}=${cls}`;
    });
    return `${relation}(${parts.sort().join(",")})`;
  }

  /** `v₀^c` on atoms. */
  atomValue(relation: string, roles: readonly { readonly role: string; readonly handle: string }[]): boolean {
    const v = this.#atoms.get(this.#atomKey(relation, roles));
    if (v === undefined) {
      throw new Error(`no value for atom ${relation} with ${roles.length} roles`);
    }
    return v;
  }

  /** `v₀^c(t ≈_D u)`. */
  related(d: string, t: string, u: string): boolean {
    const blocks = this.#congruence.get(d);
    const bt = blocks?.get(t);
    return bt !== undefined && blocks?.get(u) === bt;
  }

  /** `v^c`: the clauses of MT-9 (1), quantifiers ranging over `D_δ ⊆ Dom(D)`. */
  value(item: Item): boolean {
    switch (item.kind) {
      case "atom":
        return this.atomValue(item.relation, item.roles);
      case "equiv":
        return this.related(item.boundary, item.left, item.right);
      case "bottom":
        return false;
      case "flip":
        return !this.value(item.inner);
      case "and":
        return this.value(item.left) && this.value(item.right);
      case "or":
        return this.value(item.left) || this.value(item.right);
      case "implies":
        return !this.value(item.antecedent) || this.value(item.consequent);
      case "forall":
      case "exists": {
        const { variable, body, domainConstraint } = item;
        const range = this.#bs
          .handlesOf(item.domain)
          .map((h) => h.id)
          .filter((w) => domainConstraint === undefined || this.value(substituteHandle(domainConstraint, variable, w)));
        const values = range.map((w) => this.value(substituteHandle(body, variable, w)));
        return item.kind === "forall" ? values.every((v) => v) : values.some((v) => v);
      }
      default:
        throw new Error(`MT-9b leaves out ${item.kind} items ((C2))`);
    }
  }
}

/**
 * One valuation per cell. The cells share a random table that each flips in a quarter of its
 * entries, so that a boundary above several cells often finds them agreeing.
 */
function randomValuations(rng: Rng, w: World): Map<string, CellValuation> {
  const shared = new Map<string, boolean>();
  const sharedValue = (key: string): boolean => {
    let v = shared.get(key);
    if (v === undefined) {
      v = rng.bool();
      shared.set(key, v);
    }
    return v;
  };
  const out = new Map<string, CellValuation>();
  for (const cell of w.cells) {
    // The partition of the handles: identity, one pair merged, or a single class.
    const classOf = new Map<string, string>(HANDLES.map((h) => [h, h]));
    const mode = rng.int(0, 3);
    if (mode === 2) {
      const [h1, h2] = rng.pick([["a", "b"], ["a", "c"], ["b", "c"]] as const);
      classOf.set(h2, h1);
    } else if (mode === 3) {
      for (const h of HANDLES) {
        classOf.set(h, "a");
      }
    }
    const classes = [...new Set(classOf.values())].sort();
    const entry = (key: string): boolean => (rng.bool(0.25) ? !sharedValue(key) : sharedValue(key));
    const atoms = new Map<string, boolean>();
    for (const r of NULLARY) {
      atoms.set(`${r}()`, entry(r));
    }
    for (const k of classes) {
      for (const r of UNARY) {
        atoms.set(`${r}(arg=${k})`, entry(`${r}(${k})`));
      }
      for (const k2 of classes) {
        atoms.set(`R(from=${k},to=${k2})`, entry(`R(${k},${k2})`));
      }
    }
    const congruence = new Map<string, Map<string, number>>();
    for (const d of w.bs.nonEmptyBoundaries()) {
      const blocks = new Map<string, number>();
      if (w.bs.refines(cell, d)) {
        // c ⊑ D: reflexive on Dom(D), and each block inside one class of the partition.
        const support = new Set([...w.bs.handlesOf(d).map((h) => h.id), ...rng.subset(HANDLES, 0.5)]);
        let next = 0;
        for (const k of classes) {
          const members = HANDLES.filter((h) => classOf.get(h) === k && support.has(h));
          const whole = rng.bool(0.6);
          for (const h of members) {
            blocks.set(h, whole ? next : next + members.indexOf(h));
          }
          next += members.length;
        }
      } else if (rng.bool(0.7)) {
        // c ⋢ D: any symmetric, transitive relation (a partition of some of the handles).
        for (const h of rng.subset(HANDLES, 0.7)) {
          blocks.set(h, rng.int(0, 1));
        }
      }
      congruence.set(d, blocks);
    }
    out.set(cell, new CellValuation(w.bs, classOf, atoms, congruence));
  }
  return out;
}

/** The cells below `b`. */
function cellsBelow(w: World, b: string): string[] {
  return w.cells.filter((c) => w.bs.refines(c, b));
}

/** The polarity every cell below `b` gives `item`, or undefined when they disagree. */
function agreedPolarity(w: World, vals: ReadonlyMap<string, CellValuation>, b: string, item: Item): Polarity | undefined {
  const values = new Set(cellsBelow(w, b).map((c) => vals.get(c)!.value(item)));
  return values.size === 1 ? (values.has(true) ? "+" : "-") : undefined;
}

/** A random item naming free handles of `dom` only, with no quantifier inside a quantifier. */
function randomItem(rng: Rng, w: World, dom: readonly string[], depth: number, quantifiers: boolean): Item {
  const leaf = (): Item => {
    const k = rng.int(0, 11);
    if (k < 3 || dom.length === 0) {
      return k === 0 && rng.bool(0.3) ? bottom() : atom(rng.pick(NULLARY));
    }
    if (k < 7) {
      return atom(rng.pick(UNARY), [{ role: "arg", handle: rng.pick(dom) }]);
    }
    if (k < 9) {
      return atom("R", [
        { role: "from", handle: rng.pick(dom) },
        { role: "to", handle: rng.pick(dom) },
      ]);
    }
    return equiv(rng.pick([...w.names, TOP_BOUNDARY]), rng.pick(dom), rng.pick(dom));
  };
  if (depth <= 0 || rng.bool(0.3)) {
    return leaf();
  }
  const k = rng.int(0, quantifiers ? 6 : 4);
  const sub = (): Item => randomItem(rng, w, dom, depth - 1, quantifiers);
  switch (k) {
    case 0:
      return flip(sub());
    case 1:
      return and(sub(), sub());
    case 2:
      return or(sub(), sub());
    case 3:
    case 4:
      return implies(sub(), sub());
    default: {
      const d = rng.pick([...w.names, TOP_BOUNDARY]);
      const body = randomItem(rng, w, [...dom, VARIABLE, VARIABLE], depth - 1, false);
      const constraint = rng.bool(0.4) ? atom(rng.pick(UNARY), [{ role: "arg", handle: VARIABLE }]) : undefined;
      return k === 5 ? forall(VARIABLE, d, body, constraint) : exists(VARIABLE, d, body, constraint);
    }
  }
}

/** Hypothesis 1, checked on the world as built. */
function assertCoverage(ctx: string, w: World): void {
  const atomic = w.bs.nonEmptyBoundaries().filter((b) => w.bs.isAtomic(b));
  assert.deepEqual([...atomic].sort(), [...w.cells].sort(), `${ctx} the atomic cells`);
  for (const b of w.bs.nonEmptyBoundaries()) {
    assert.ok(cellsBelow(w, b).length > 0, `${ctx} Coverage: a cell below ${b}`);
    for (const other of w.bs.nonEmptyBoundaries()) {
      assert.notEqual(w.bs.meetStatus(b, other).kind, "unknown", `${ctx} the meet of ${b} and ${other} is known`);
      assert.notEqual(w.bs.meetStatus(b, other).kind, "ambiguous", `${ctx} the meet of ${b} and ${other} is unique`);
    }
  }
  for (const cover of w.bs.registeredCovers()) {
    for (const c of cellsBelow(w, cover.target)) {
      assert.ok(
        cover.cells.some((ci) => w.bs.refines(c, ci)),
        `${ctx} Coverage: cell ${c} refines a cell of the cover {${cover.cells.join(", ")}} ▷ ${cover.target}`,
      );
    }
  }
}

type Coverage = {
  states: number;
  covers: number;
  closures: number;
  incompatibilities: number;
  collapses: number;
  /** Present records on a boundary that is not a cell. */
  recordsAboveCells: number;
  /** Present records that no observation supplies. */
  derivedRecords: number;
  derivedQuantified: number;
  derivedEquivalences: number;
  derivedImplications: number;
  /** Records checked after the closure facts of (c) were added. */
  closureRecords: number;
};

type Base = {
  readonly observations: readonly PiObservation[];
  readonly incompatibilities: readonly PiIncompatibility[];
  readonly collapses: readonly PiCollapse[];
  readonly closedDomains: readonly string[];
  readonly queries: readonly Item[];
};

/** Hypothesis 4: a base that agrees with every cell below each of its boundaries. */
function randomBase(rng: Rng, w: World, vals: ReadonlyMap<string, CellValuation>): Base {
  const boundaries = [...w.names, TOP_BOUNDARY];
  const domOf = (b: string): string[] => w.bs.handlesOf(b).map((h) => h.id);
  const observations: PiObservation[] = [];
  const target = rng.int(3, 9);
  for (let attempt = 0; attempt < 60 && observations.length < target; attempt++) {
    const b = rng.pick(boundaries);
    const item = randomItem(rng, w, domOf(b), rng.int(0, 2), true);
    const p = agreedPolarity(w, vals, b, item);
    if (p !== undefined) {
      observations.push({ boundary: b, polarity: p, item });
    }
  }
  const incompatibilities: PiIncompatibility[] = [];
  const wantedIncompatibilities = rng.int(0, 2);
  for (let attempt = 0; attempt < 20 && incompatibilities.length < wantedIncompatibilities; attempt++) {
    const b = rng.pick(boundaries);
    // Constraints name only handles of Dom(⊤_B) (audit-constraint-foreign-handles).
    const left = randomItem(rng, w, domOf(TOP_BOUNDARY), rng.int(0, 1), true);
    const right = randomItem(rng, w, domOf(TOP_BOUNDARY), rng.int(0, 1), true);
    if (cellsBelow(w, b).every((c) => !vals.get(c)!.value(left) || !vals.get(c)!.value(right))) {
      incompatibilities.push({ boundary: b, left, right });
    }
  }
  const collapses: PiCollapse[] = [];
  if (rng.bool(0.4)) {
    for (let attempt = 0; attempt < 10; attempt++) {
      const b = rng.pick(boundaries);
      const item = randomItem(rng, w, domOf(TOP_BOUNDARY), rng.int(0, 1), false);
      if (agreedPolarity(w, vals, b, item) === "-") {
        collapses.push({ boundary: b, item });
        break;
      }
    }
  }
  const closedDomains = rng.subset(boundaries, 0.3);
  const queries = Array.from({ length: rng.int(0, 2) }, () => randomItem(rng, w, HANDLES, rng.int(0, 2), true));
  return { observations, incompatibilities, collapses, closedDomains, queries };
}

/** Conclusion (a) for the record `(b, p, item)`. */
function assertSound(where: string, w: World, vals: ReadonlyMap<string, CellValuation>, b: string, p: Polarity, item: Item): void {
  for (const c of cellsBelow(w, b)) {
    assert.equal(vals.get(c)!.value(item), p === "+", `${where}: (a) v^${c} agrees with the record (${b}, ${p}, ${itemKey(item)})`);
  }
}

/** Conclusions (a) and (b) on the kernel, counting what the base reaches. */
function assertKernel(ctx: string, w: World, vals: ReadonlyMap<string, CellValuation>, base: Base, cov: Coverage): void {
  const engine = new InquiryEngine(w.bs);
  base.observations.forEach((o, i) => {
    if (o.polarity === "+") {
      engine.observePositive(o.boundary, o.item, `o${i}`);
    } else {
      engine.observeNegative(o.boundary, o.item, `o${i}`);
    }
  });
  base.incompatibilities.forEach((c) => engine.addIncompatibility(c.boundary, c.left, c.right));
  base.collapses.forEach((c) => engine.addStructuralCollapse(c.boundary, c.item));
  base.closedDomains.forEach((d) => engine.closeDomain(d));
  const snap = engine.evaluate(base.queries);
  const supplied = new Set(base.observations.map((o) => `${o.boundary}|${o.polarity}|${itemKey(o.item)}`));
  assert.ok(snap.isCollisionFree(), `${ctx} kernel: (b) No-Gluts`);
  for (const b of w.bs.nonEmptyBoundaries()) {
    for (const item of snap.universe()) {
      assert.notEqual(snap.localStatus(b, item), "Collision", `${ctx} kernel: (b) (${b}, ${itemKey(item)}) is not in Collision`);
      for (const p of ["+", "-"] as const) {
        if (!snap.hasRecord(b, p, item)) {
          continue;
        }
        assert.equal(snap.authorityOf(b, p, item), "Live", `${ctx} kernel: the record (${b}, ${p}, ${itemKey(item)}) is Live`);
        assertSound(`${ctx} kernel`, w, vals, b, p, item);
        if (!w.cells.includes(b)) {
          cov.recordsAboveCells += 1;
        }
        if (!supplied.has(`${b}|${p}|${itemKey(item)}`)) {
          cov.derivedRecords += 1;
          cov.derivedQuantified += item.kind === "forall" || item.kind === "exists" ? 1 : 0;
          cov.derivedEquivalences += item.kind === "equiv" ? 1 : 0;
          cov.derivedImplications += item.kind === "implies" ? 1 : 0;
        }
      }
    }
  }
}

/**
 * Conclusions (a) and (b) on the oracle's well-founded model of Π(Σ), with the records `extra`
 * added as facts; returns U(Σ, Q).
 */
function assertOracle(
  ctx: string,
  w: World,
  vals: ReadonlyMap<string, CellValuation>,
  base: Base,
  extra: readonly PiObservation[],
): readonly Item[] {
  const model = evaluatePi({
    boundaries: w.bs,
    observations: [...base.observations, ...extra],
    incompatibilities: base.incompatibilities,
    collapses: base.collapses,
    closedDomains: base.closedDomains,
    queries: base.queries,
  });
  for (const row of model.rows) {
    const where = `${ctx} oracle (${row.boundary}, ${itemKey(row.item)})`;
    assert.equal(row.coll, "false", `${where}: (b) coll is false`);
    assert.notEqual(row.localStatus, "Collision", `${where}: (b) not in Collision`);
    for (const p of ["+", "-"] as const) {
      assert.notEqual(row.rec[p], "undefined", `${where}: rec ${p} is two-valued`);
      if (row.rec[p] === "true") {
        assertSound(`${ctx} oracle`, w, vals, row.boundary, p, row.item);
      }
    }
  }
  return model.universe;
}

function test_mt9b_bases_agreeing_with_cell_valuations_never_collide(): void {
  const { seeds, replay } = suiteSeeds(6, 120);
  const cov: Coverage = {
    states: 0,
    covers: 0,
    closures: 0,
    incompatibilities: 0,
    collapses: 0,
    recordsAboveCells: 0,
    derivedRecords: 0,
    derivedQuantified: 0,
    derivedEquivalences: 0,
    derivedImplications: 0,
    closureRecords: 0,
  };
  for (const seed of seeds) {
    const ctx = `[mt9b seed ${seed}; replay with UL_FUZZ_SEED=${seed}]`;
    const rng = new Rng(seed);
    const w = randomWorld(rng);
    // The witnessed covers live in the boundary system, which every engine and the oracle read.
    for (const [target, cells] of w.covers) {
      if (rng.bool(0.5)) {
        w.bs.registerCover(target, cells);
        cov.covers += 1;
      }
    }
    assertCoverage(ctx, w);
    const vals = randomValuations(rng, w);
    const base = randomBase(rng, w, vals);
    cov.states += 1;
    cov.closures += base.closedDomains.length;
    cov.incompatibilities += base.incompatibilities.length;
    cov.collapses += base.collapses.length;

    assertKernel(ctx, w, vals, base, cov);
    const universe = assertOracle(ctx, w, vals, base, []);

    // (c): the record (c, v^c(A), A) for every cell c and every A ∈ U(Σ, Q), as facts of Π(Σ).
    // Only the oracle evaluates this state: with every cell decided on all of U(Σ, Q), the
    // kernel's tracking of grounds takes seconds to minutes per state.
    const facts: PiObservation[] = w.cells.flatMap((c) =>
      universe.map((item) => ({ boundary: c, polarity: vals.get(c)!.value(item) ? ("+" as const) : ("-" as const), item })),
    );
    const closed = assertOracle(`${ctx} with the cell facts of (c)`, w, vals, base, facts);
    assert.deepEqual(closed.map(itemKey).sort(), universe.map(itemKey).sort(), `${ctx} (c) adds no item to U(Σ, Q)`);
    cov.closureRecords += facts.length;
  }
  if (!replay) {
    // The suite reaches every part of the statement it is bound to.
    for (const [name, count] of Object.entries(cov)) {
      assert.ok(count > 0, `mt9b coverage: ${name} is ${count}`);
    }
  }
}

test("MT-9b: bases agreeing with cell valuations never collide", test_mt9b_bases_agreeing_with_cell_valuations_never_collide);
