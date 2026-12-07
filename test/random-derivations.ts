/**
 * Random inquiry states holding recorded theorems that the proof checker admitted, for the property
 * test of test/theorem-chained.test.ts and the theorem suite of the Lean comparison
 * (test/formal/lean-pi.ts).
 *
 * Every state starts from one boundary system, whose boundaries pairwise have a known overlap, so
 * that no evaluation stops at an ambiguous meet:
 * - B holds the handles h1, h2 and zz and the native relations R, Pos and Rel; H ⊑ B is a
 *   quantifier domain with h1 and h2.
 * - L and M lie below B and meet in LM.
 * - K lies below B, covered by its disjoint cells K1 and K2, and K1 by its disjoint cells K11 and
 *   K12; both covers are witnessed by WitnessCover.
 * - H, K and L, and H, K and M, are pairwise disjoint.
 *
 * On it a state makes random base observations, some on both cells of a cover, sometimes a
 * collision or an incompatibility, then builds derivations forward: each step picks a rule kind and
 * derivations from a pool, assembles a candidate and keeps it when `verifyDerivation` accepts it.
 * Some derivations are admitted as theorems (`admitVerifiedDerivation`), and later derivations may
 * cite what they supply. Then a named base observation may be retracted and its fact observed again
 * under a new identifier, a named cover withdrawn (neither in a `monotoneOnly` state), and the
 * opposite of a theorem's conclusion or of a ground it requires observed. Every rule kind of
 * `ProofNode` but ex-falso-bottom has a template. Ex-falso-bottom lies outside UL-Core:
 * `exFalsoRefused` builds a derivation that uses it, which the checker verifies under
 * UL-Intuitionistic and does not admit.
 * `everyKindTheoremStates` admits one fixed derivation for each rule kind of UL-Core, each in a state
 * of its own, so that every kind is used whatever the number of random states.
 */

import { BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { admitVerifiedDerivation, type DerivationResult, type ProofNode, verifyDerivation } from "../src/deduction.ts";
import { InquiryEngine, type CoverDependency, type EngineOptions, type GroundDependency } from "../src/engine.ts";
import { alphaKey, and, atom, bottom, equiv, exists, forall, implies, or, refl, type Item, type Polarity } from "../src/syntax.ts";
import { Rng } from "./differential-states.ts";

/** Every rule kind of the proof checker. */
export const RULE_KINDS: readonly ProofNode["kind"][] = Object.keys({
  "live-ground": true,
  assume: true,
  "weaken-boundary": true,
  "implies-intro": true,
  "implies-elim": true,
  "and-intro": true,
  "and-elim": true,
  "or-intro": true,
  "or-cover-intro": true,
  "or-elim": true,
  "cover-glue": true,
  "forall-intro": true,
  "forall-elim": true,
  "exists-intro": true,
  "exists-elim": true,
  "flip-intro": true,
  "flip-elim": true,
  "equiv-refl": true,
  "equiv-subst": true,
  "refl-intro": true,
  "ex-falso-bottom": true,
} satisfies Record<ProofNode["kind"], true>) as ProofNode["kind"][];

type Accepted = Extract<DerivationResult, { ok: true }>;

/** A base observation as it was made, retracted or not; `id` is its number for Lean. */
export type ObservationRecord = {
  readonly baseId: string;
  readonly id: number;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
};

/** A recorded theorem: what `admitVerifiedDerivation` recorded, and the rule kinds of its proof. */
export type TheoremRecord = {
  readonly theoremId: string;
  readonly boundary: string;
  readonly polarity: Polarity;
  readonly item: Item;
  readonly requiredBaseIds: readonly string[];
  readonly requiredGrounds: readonly GroundDependency[];
  readonly requiredCovers: readonly CoverDependency[];
  readonly kinds: ReadonlySet<string>;
};

export type TheoremState = {
  readonly boundaries: BoundarySystem;
  readonly engine: InquiryEngine;
  /** Every base observation made, in order, retracted ones included. */
  readonly observed: ObservationRecord[];
  /** The base identifiers in G±. */
  readonly current: Set<string>;
  readonly incompatibilities: { readonly boundary: string; readonly left: Item; readonly right: Item }[];
  readonly theorems: TheoremRecord[];
  /** The covers witnessed by WitnessCover, by constraint identifier; withdrawn ones are removed. */
  readonly covers: Map<string, CoverDependency>;
  /** Whether a named base observation was retracted and its fact observed again under a new identifier. */
  reobserved: boolean;
  /** Whether a cover a theorem names was withdrawn. */
  withdrewNamedCover: boolean;
  /** The last number used for a fresh identifier. */
  serial: number;
};

const HANDLES = ["h1", "h2", "zz"] as const;
const DOMAIN_HANDLES = ["h1", "h2"] as const;
const P = atom("P");
const Q = atom("Q");
const C = atom("C");
const r = (h: string): Item => atom("R", [{ role: "arg", handle: h }]);
const pos = (h: string): Item => atom("Pos", [{ role: "arg", handle: h }]);
const rel = (from: string, to: string): Item => atom("Rel", [{ role: "from", handle: from }, { role: "to", handle: to }]);

/** The cover cells of each covered boundary. */
const COVERS: readonly CoverDependency[] = [
  { boundary: "K", cells: ["K1", "K2"] },
  { boundary: "K1", cells: ["K11", "K12"] },
];

export function theoremWorld(options: EngineOptions = {}): { readonly boundaries: BoundarySystem; readonly engine: InquiryEngine; readonly covers: Map<string, CoverDependency> } {
  const b = new BoundarySystem();
  const handles = (ids: readonly string[]) => ids.map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const }));
  b.defineBoundary("B", { nativeRelations: ["R", "Pos", "Rel"], handles: handles(HANDLES) });
  b.defineBoundary("H", { parents: ["B"], handles: handles(DOMAIN_HANDLES) });
  b.defineBoundary("L", { parents: ["B"] });
  b.defineBoundary("M", { parents: ["B"] });
  b.defineBoundary("LM", { parents: ["L", "M"] });
  b.defineMeet("L", "M", "LM");
  b.defineBoundary("K", { parents: ["B"] });
  b.defineBoundary("K1", { parents: ["K"] });
  b.defineBoundary("K2", { parents: ["K"] });
  b.declareDisjoint("K1", "K2");
  b.defineBoundary("K11", { parents: ["K1"] });
  b.defineBoundary("K12", { parents: ["K1"] });
  b.declareDisjoint("K11", "K12");
  for (const [x, y] of [["H", "K"], ["H", "L"], ["H", "M"], ["K", "L"], ["K", "M"]] as const) {
    b.declareDisjoint(x, y);
  }
  const engine = new InquiryEngine(b, options);
  const covers = new Map<string, CoverDependency>();
  for (const c of COVERS) {
    covers.set(engine.witnessCover(c.boundary, c.cells), c);
  }
  return { boundaries: b, engine, covers };
}

function randomItem(rng: Rng): Item {
  const h = rng.pick(HANDLES);
  switch (rng.int(0, 11)) {
    case 0:
      return P;
    case 1:
      return Q;
    case 2:
      return C;
    case 3:
    case 4:
      return r(h);
    case 5:
      return pos(h);
    case 6:
      return rel(h, rng.pick(HANDLES));
    case 7:
      return and(rng.pick([P, Q, r(h)]), rng.pick([P, Q, C]));
    case 8:
      return implies(rng.pick([P, Q, r(h)]), rng.pick([P, Q, C, pos(h)]));
    case 9:
      return or(rng.pick([P, Q]), rng.pick([C, r(h)]));
    case 10:
      return rng.bool() ? forall("x", "H", r("x")) : exists("x", "H", r("x"));
    default:
      return equiv("B", "h1", "h2");
  }
}

/** The boundaries a proof may name: 𝔅(Σ) without ⊤_B. */
function proofBoundaries(bs: BoundarySystem): string[] {
  return bs.nonEmptyBoundaries().filter((b) => b !== TOP_BOUNDARY);
}

/** The rule kinds of every node of `proof`. */
export function proofKinds(proof: ProofNode): Set<string> {
  const out = new Set<string>();
  const kinds = new Set<string>(RULE_KINDS);
  const visit = (node: ProofNode): void => {
    out.add(node.kind);
    for (const value of Object.values(node)) {
      if (Array.isArray(value)) {
        for (const el of value) {
          visit((el as { readonly proof: ProofNode }).proof);
        }
      } else if (value !== null && typeof value === "object" && kinds.has((value as { readonly kind: string }).kind)) {
        visit(value as ProofNode);
      }
    }
  };
  visit(proof);
  return out;
}

type Fact = { readonly proof: ProofNode; readonly res: Accepted };

/**
 * Whether the theorem is chained: every premise, the record of a named base observation or a
 * required ground, lies on a boundary that the theorem's boundary reaches by the proof checker's
 * boundary moves read from the conclusion, up to a boundary it refines or into a cell of a cover the
 * theorem names (formal/ULFormal/Pi/Flow.lean, `Climb`).
 */
export function isChained(bs: BoundarySystem, observed: readonly ObservationRecord[], t: TheoremRecord): boolean {
  const bounds = bs.nonEmptyBoundaries();
  const reach = new Set([t.boundary]);
  const queue = [t.boundary];
  for (let c = queue.pop(); c !== undefined; c = queue.pop()) {
    const next = [
      ...bounds.filter((d) => bs.refines(c, d)),
      ...t.requiredCovers.filter((cv) => cv.boundary === c).flatMap((cv) => cv.cells.filter((d) => bounds.includes(d))),
    ];
    for (const d of next) {
      if (!reach.has(d)) {
        reach.add(d);
        queue.push(d);
      }
    }
  }
  const premises = [
    ...t.requiredBaseIds.map((id) => observed.find((o) => o.baseId === id)?.boundary),
    ...t.requiredGrounds.map((g) => g.boundary),
  ];
  return premises.every((b) => b !== undefined && reach.has(b));
}

/** Whether the theorem is in force: every base observation it names is in G± and every cover it names is witnessed. */
export function isInForce(state: TheoremState, t: TheoremRecord): boolean {
  return t.requiredBaseIds.every((id) => state.current.has(id)) && t.requiredCovers.every((c) => state.boundaries.isWitnessedCover(c.boundary, c.cells));
}

/** The theorem world with no observation and no theorem yet. */
export function emptyTheoremState(options: EngineOptions = {}): TheoremState {
  const { boundaries, engine, covers } = theoremWorld(options);
  return {
    boundaries,
    engine,
    observed: [],
    current: new Set(),
    incompatibilities: [],
    theorems: [],
    covers,
    reobserved: false,
    withdrewNamedCover: false,
    serial: 0,
  };
}

/** A fresh identifier with `prefix`. */
function freshIn(state: TheoremState, prefix: string): string {
  state.serial += 1;
  return `${prefix}${state.serial}`;
}

/**
 * Observe±(boundary, item) under a fresh base identifier; an observation the kernel refuses, such as
 * one naming a handle outside its boundary, is left out. Returns its base identifier, if made.
 */
export function observeIn(state: TheoremState, boundary: string, polarity: Polarity, item: Item): string | undefined {
  const baseId = freshIn(state, "w");
  try {
    if (polarity === "+") {
      state.engine.observePositive(boundary, item, baseId);
    } else {
      state.engine.observeNegative(boundary, item, baseId);
    }
  } catch {
    return undefined;
  }
  state.observed.push({ baseId, id: state.observed.length + 1, boundary, polarity, item });
  state.current.add(baseId);
  return baseId;
}

/**
 * Admits `proof` as a theorem under a fresh identifier, if the checker accepts it. `onAttempt`, if
 * given, sees the candidate before admission and, through the function it returns, the result.
 */
export function admitIn(state: TheoremState, proof: ProofNode, onAttempt?: OnAttempt): TheoremRecord | undefined {
  const theoremId = freshIn(state, "t");
  const admitted = onAttempt?.(state.engine, proof);
  const res = admitVerifiedDerivation(state.engine, proof, theoremId);
  admitted?.(res);
  if (!res.ok) {
    return undefined;
  }
  const t: TheoremRecord = {
    theoremId,
    boundary: res.boundary,
    polarity: res.polarity,
    item: res.item,
    requiredBaseIds: res.requiredBaseIds,
    requiredGrounds: res.requiredGrounds,
    requiredCovers: res.requiredCovers ?? [],
    kinds: proofKinds(proof),
  };
  state.theorems.push(t);
  return t;
}

/**
 * A watcher of the candidate derivations of a random state, called with the engine before the
 * checker sees each one, accepted or not; for a candidate about to be admitted, the function it
 * returns is called with the result of `admitVerifiedDerivation`. It must leave the engine as it
 * found it. The Lean comparison of MT-8a (test/formal/lean-pi.ts) reads the state here.
 */
export type OnAttempt = (engine: InquiryEngine, proof: ProofNode) => ((admitted: DerivationResult) => void) | undefined;

export type TheoremStateOptions = {
  /** Whether derivations may use refl-intro and so admit reflections into Σ. */
  readonly reflections: boolean;
  /** Sees every candidate derivation; the state built is the same with or without it. */
  readonly onAttempt?: OnAttempt;
  /**
   * Whether the engine is `monotoneOnly`, so that the modes UL-Minimal and UL-Intuitionistic apply;
   * such a state retracts and withdraws nothing.
   */
  readonly monotone?: boolean;
};

export function randomTheoremState(rng: Rng, options: TheoremStateOptions): TheoremState {
  const state = emptyTheoremState(options.monotone === true ? { monotoneOnly: true } : {});
  const { boundaries: bs, engine } = state;
  const bounds = proofBoundaries(bs);
  const freshId = (prefix: string): string => freshIn(state, prefix);
  const observe = (boundary: string, polarity: Polarity, item: Item): boolean => observeIn(state, boundary, polarity, item) !== undefined;

  // Base observations, some on both cells of a cover, sometimes a collision.
  for (let i = rng.int(3, 7); i > 0; i--) {
    observe(rng.pick(bounds), rng.bool(0.85) ? "+" : "-", randomItem(rng));
  }
  for (const cover of COVERS) {
    if (rng.bool(0.6)) {
      const item = randomItem(rng);
      for (const cell of cover.cells) {
        observe(cell, "+", rng.bool(0.8) ? item : randomItem(rng));
      }
    }
  }
  if (state.observed.length === 0) {
    observe("B", "+", P);
  }
  if (rng.bool(0.25)) {
    const o = rng.pick(state.observed);
    observe(o.boundary, o.polarity === "+" ? "-" : "+", o.item);
  }
  if (rng.bool(0.25)) {
    const left = rng.pick(state.observed).item;
    const right = randomItem(rng);
    const boundary = rng.pick(bounds);
    try {
      engine.addIncompatibility(boundary, left, right);
      state.incompatibilities.push({ boundary, left, right });
    } catch {
      // The kernel refuses it, as one naming a handle outside its boundary.
    }
  }

  const pool: Fact[] = [];
  const attempt = (proof: ProofNode): Fact | undefined => {
    options.onAttempt?.(engine, proof);
    const res = verifyDerivation(engine, proof);
    if (!res.ok) {
      return undefined;
    }
    const fact = { proof, res };
    pool.push(fact);
    return fact;
  };
  const positive = (): Fact[] => pool.filter((f) => f.res.polarity === "+");
  const pickFact = (facts: readonly Fact[]): Fact | undefined => (facts.length === 0 ? undefined : rng.pick(facts));
  const liveGrounds = (): void => {
    for (const o of state.observed.filter((x) => state.current.has(x.baseId))) {
      attempt({ kind: "live-ground", boundary: o.boundary, polarity: o.polarity, item: o.item, ...(rng.bool() ? { baseId: o.baseId } : {}) });
    }
    for (const t of state.theorems) {
      attempt({ kind: "live-ground", boundary: t.boundary, polarity: t.polarity, item: t.item });
    }
    for (let i = 0; i < 3; i++) {
      attempt({ kind: "live-ground", boundary: rng.pick(bounds), polarity: rng.bool(0.8) ? "+" : "-", item: randomItem(rng) });
    }
  };
  /** A + derivation on `cell`: one already there, or one weakened from a boundary `cell` refines. */
  const onCell = (cell: string, item?: Item): ProofNode | undefined => {
    const fits = (f: Fact): boolean => item === undefined || alphaKey(f.res.item) === alphaKey(item);
    const here = positive().filter((f) => f.res.boundary === cell && fits(f));
    if (here.length > 0 && rng.bool(0.5)) {
      return rng.pick(here).proof;
    }
    const above = positive().filter((f) => bs.refines(cell, f.res.boundary) && fits(f));
    const f = pickFact(above);
    return f === undefined ? undefined : f.res.boundary === cell ? f.proof : { kind: "weaken-boundary", proof: f.proof, toBoundary: cell };
  };

  /** ∀(x : H) (R(x) → R(x)) on `boundary`, through an eigenvariable and a discharged assumption. */
  const identityOverH = (boundary: string): ProofNode => {
    const eigenvar = freshId("e");
    const a = freshId("a");
    return {
      kind: "forall-intro",
      boundary,
      variable: "x",
      domain: "H",
      eigenvar,
      templateBody: implies(r("x"), r("x")),
      body: { kind: "implies-intro", boundary, assumptionId: a, antecedent: r(eigenvar), body: { kind: "assume", assumptionId: a, boundary } },
    };
  };

  const step = (kind: ProofNode["kind"]): void => {
    const f = pickFact(positive());
    const g = pickFact(positive());
    switch (kind) {
      case "live-ground":
        liveGrounds();
        return;
      case "assume": {
        // assume stands in a body that discharges it: (X → X) on a boundary.
        const boundary = rng.pick(bounds);
        const a = freshId("a");
        attempt({ kind: "implies-intro", boundary, assumptionId: a, antecedent: randomItem(rng), body: { kind: "assume", assumptionId: a, boundary } });
        return;
      }
      case "weaken-boundary": {
        const h = pickFact(pool);
        if (h !== undefined) {
          const below = bounds.filter((b) => bs.refines(b, h.res.boundary));
          attempt({ kind: "weaken-boundary", proof: h.proof, toBoundary: rng.pick(below.length > 0 ? below : bounds) });
        }
        return;
      }
      case "implies-intro":
        if (f !== undefined) {
          attempt({ kind: "implies-intro", boundary: f.res.boundary, assumptionId: freshId("a"), antecedent: randomItem(rng), body: f.proof });
        }
        return;
      case "implies-elim":
        if (f !== undefined && g !== undefined) {
          const conditional: ProofNode =
            g.res.item.kind === "implies" && alphaKey(g.res.item.antecedent) === alphaKey(f.res.item)
              ? g.proof
              : { kind: "implies-intro", boundary: g.res.boundary, assumptionId: freshId("a"), antecedent: f.res.item, body: g.proof };
          attempt({ kind: "implies-elim", premise: f.proof, conditional });
        }
        return;
      case "and-intro":
        if (f !== undefined && g !== undefined) {
          attempt({ kind: "and-intro", left: f.proof, right: g.proof });
        }
        return;
      case "and-elim": {
        const pair = pickFact(positive().filter((x) => x.res.item.kind === "and"));
        const proof: ProofNode | undefined =
          pair !== undefined ? pair.proof : f !== undefined && g !== undefined ? { kind: "and-intro", left: f.proof, right: g.proof } : undefined;
        if (proof !== undefined) {
          attempt({ kind: "and-elim", pair: proof, side: rng.bool() ? "left" : "right" });
        }
        return;
      }
      case "or-intro":
        if (f !== undefined) {
          attempt({ kind: "or-intro", witness: f.proof, side: rng.bool() ? "left" : "right", other: randomItem(rng) });
        }
        return;
      case "or-cover-intro": {
        const cover = rng.pick(COVERS);
        const proofs = cover.cells.map((cell) => onCell(cell));
        const [left, right] = proofs;
        if (left === undefined || right === undefined) {
          return;
        }
        const items = proofs.map((p) => (p === undefined ? undefined : verifyDerivation(engine, p)));
        const [l, rr] = items;
        if (l?.ok === true && rr?.ok === true) {
          attempt({
            kind: "or-cover-intro",
            boundary: cover.boundary,
            left: l.item,
            right: rr.item,
            cellProofs: cover.cells.map((cell, i) => ({ cell, proof: i === 0 ? left : right })),
          });
        }
        return;
      }
      case "or-elim": {
        const d = pickFact(positive().filter((x) => x.res.item.kind === "or"));
        const disjunction: ProofNode | undefined =
          d !== undefined ? d.proof : f !== undefined ? { kind: "or-intro", witness: f.proof, side: "left", other: randomItem(rng) } : undefined;
        const res = disjunction === undefined ? undefined : verifyDerivation(engine, disjunction);
        const branch = res?.ok === true ? pickFact(positive().filter((x) => x.res.boundary === res.boundary)) : undefined;
        if (disjunction !== undefined && branch !== undefined) {
          attempt({ kind: "or-elim", disjunction, leftAssumpId: freshId("a"), leftBranch: branch.proof, rightAssumpId: freshId("a"), rightBranch: branch.proof });
        }
        return;
      }
      case "cover-glue": {
        const cover = rng.pick(COVERS);
        const seed = pickFact(positive().filter((x) => cover.cells.some((cell) => x.res.boundary === cell || bs.refines(cell, x.res.boundary))));
        if (seed === undefined) {
          return;
        }
        const cellProofs = cover.cells.map((cell) => ({ cell, proof: onCell(cell, seed.res.item) }));
        if (cellProofs.every((cp) => cp.proof !== undefined)) {
          attempt({
            kind: "cover-glue",
            boundary: cover.boundary,
            item: seed.res.item,
            cellProofs: cellProofs.map((cp) => ({ cell: cp.cell, proof: cp.proof as ProofNode })),
          });
        }
        return;
      }
      case "forall-intro": {
        const boundary = f?.res.boundary ?? "B";
        if (f !== undefined && rng.bool()) {
          attempt({ kind: "forall-intro", boundary, variable: "x", domain: "H", eigenvar: freshId("e"), templateBody: f.res.item, body: f.proof });
        } else {
          attempt(identityOverH(boundary));
        }
        return;
      }
      case "forall-elim": {
        const u = pickFact(positive().filter((x) => x.res.item.kind === "forall" && x.res.item.domainConstraint === undefined));
        attempt({ kind: "forall-elim", universal: u?.proof ?? identityOverH(rng.pick(bounds)), term: rng.pick(HANDLES) });
        return;
      }
      case "exists-intro":
        if (f !== undefined) {
          const term = rng.pick(DOMAIN_HANDLES);
          const it = f.res.item;
          const templateBody =
            it.kind === "atom" && it.roles.some((role) => role.handle === term)
              ? atom(it.relation, it.roles.map((role) => (role.handle === term ? { ...role, handle: "x" } : role)))
              : it;
          attempt({ kind: "exists-intro", witnessTerm: term, variable: "x", domain: "H", templateBody, witnessProof: f.proof });
        }
        return;
      case "exists-elim": {
        const e = pickFact(positive().filter((x) => x.res.item.kind === "exists" && x.res.item.domainConstraint === undefined));
        const body = e === undefined ? undefined : pickFact(positive().filter((x) => x.res.boundary === e.res.boundary));
        if (e !== undefined && body !== undefined) {
          attempt({ kind: "exists-elim", existential: e.proof, witnessVar: freshId("v"), assumptionId: freshId("a"), body: body.proof });
        }
        return;
      }
      case "flip-intro": {
        const h = pickFact(pool);
        if (h !== undefined) {
          attempt({ kind, inner: h.proof });
        }
        return;
      }
      case "flip-elim": {
        const flipped = pickFact(pool.filter((x) => x.res.item.kind === "flip"));
        const h = pickFact(pool);
        const inner: ProofNode | undefined = flipped !== undefined && rng.bool(0.7) ? flipped.proof : h === undefined ? undefined : { kind: "flip-intro", inner: h.proof };
        if (inner !== undefined) {
          attempt({ kind, inner });
        }
        return;
      }
      case "equiv-refl":
        attempt({ kind: "equiv-refl", boundary: rng.pick(bounds), term: rng.pick(HANDLES) });
        return;
      case "equiv-subst": {
        const eq = pickFact(positive().filter((x) => x.res.item.kind === "equiv"));
        const target = pickFact(positive().filter((x) => x.res.item.kind === "atom" && x.res.item.roles.length > 0));
        const it = target?.res.item;
        if (target === undefined || it?.kind !== "atom") {
          return;
        }
        const equivProof: ProofNode =
          eq !== undefined && rng.bool(0.6) ? eq.proof : { kind: "equiv-refl", boundary: target.res.boundary, term: rng.pick(it.roles).handle };
        attempt({ kind: "equiv-subst", equivProof, targetProof: target.proof, direction: rng.bool() ? "left-to-right" : "right-to-left" });
        return;
      }
      case "refl-intro":
        if (options.reflections && engine.stage > 0) {
          // Mostly an observation's own judgment at the last stage before this one, which has a value.
          const o = rng.pick(state.observed);
          const reflItem = rng.bool(0.6)
            ? refl(0, o.boundary, o.polarity, o.item, engine.stage - 1)
            : refl(0, rng.pick(bounds), rng.bool(0.8) ? "+" : "-", o.item, rng.int(0, engine.stage - 1));
          attempt({ kind: "refl-intro", boundary: rng.pick(bounds), reflItem });
        }
        return;
      case "ex-falso-bottom":
        // UL-Intuitionistic needs a monotone engine, and admits no derivation that uses ex-falso-bottom
        // (exFalsoRefused); the states here retract and withdraw.
        return;
    }
  };

  /** Admits a derivation of the pool, mostly one that uses the most rule kinds no theorem of the state used yet. */
  const admit = (): void => {
    const used = new Set(state.theorems.flatMap((t) => [...t.kinds]));
    const candidates = pool.filter((x) => x.res.item.kind !== "bottom" || x.res.polarity === "-");
    const novelty = (x: Fact): number => [...proofKinds(x.proof)].filter((k) => !used.has(k)).length;
    const best = Math.max(0, ...candidates.map(novelty));
    const fact = pickFact(rng.bool(0.7) && best > 0 ? candidates.filter((x) => novelty(x) === best) : candidates);
    if (fact === undefined) {
      return;
    }
    admitIn(state, fact.proof, options.onAttempt);
  };

  const kinds = RULE_KINDS.filter((k) => k !== "ex-falso-bottom" && (options.reflections || k !== "refl-intro"));
  liveGrounds();
  for (let round = rng.int(1, 3); round > 0; round--) {
    for (let i = rng.int(6, 12); i > 0; i--) {
      step(rng.pick(kinds));
    }
    for (let i = rng.int(1, 2); i > 0; i--) {
      admit();
    }
    // A reflection admitted as a theorem is tracked, and the kernel gives it its value.
    if (options.reflections && rng.bool(0.5)) {
      const reflection = pickFact(pool.filter((x) => x.proof.kind === "refl-intro"));
      if (reflection !== undefined) {
        admitIn(state, reflection.proof, options.onAttempt);
      }
    }
    liveGrounds();
  }

  // Retract a named base observation, sometimes observing its fact again under a new identifier.
  const named = state.theorems.flatMap((t) => t.requiredBaseIds).filter((id) => state.current.has(id));
  if (!engine.monotoneOnly && rng.bool(0.4)) {
    const baseId = named.length > 0 && rng.bool(0.8) ? rng.pick(named) : rng.pick(state.observed).baseId;
    const o = state.observed.find((x) => x.baseId === baseId);
    if (o !== undefined && state.current.has(baseId) && engine.retract(baseId)) {
      state.current.delete(baseId);
      if (rng.bool(0.7) && observe(o.boundary, o.polarity, o.item)) {
        state.reobserved ||= named.includes(baseId);
      }
    }
  }
  // Withdraw a cover, preferably one a theorem names.
  if (!engine.monotoneOnly && rng.bool(0.3)) {
    const namedCovers = [...state.covers].filter(([, c]) =>
      state.theorems.some((t) => t.requiredCovers.some((n) => n.boundary === c.boundary && n.cells.join() === [...c.cells].sort().join())),
    );
    const entries = namedCovers.length > 0 && rng.bool(0.8) ? namedCovers : [...state.covers];
    const [id] = rng.pick(entries);
    if (engine.withdraw(id)) {
      state.withdrewNamedCover ||= namedCovers.some(([n]) => n === id);
      state.covers.delete(id);
    }
  }
  // Observe the opposite of a theorem's conclusion, or of a ground it requires, on its boundary: a
  // collision that obstructs the theorem's slot or its ground while the theorem stays in force.
  if (state.theorems.length > 0 && rng.bool(0.3)) {
    const t = rng.pick(state.theorems);
    const g = rng.pick([{ boundary: t.boundary, polarity: t.polarity, item: t.item }, ...t.requiredGrounds]);
    observe(g.boundary, g.polarity === "+" ? "-" : "+", g.item);
  }
  return state;
}

/** What a planted derivation may use: a base observation of `+item` on `boundary`, cited by name; a fresh identifier; the engine's current stage. */
type Plant = {
  readonly base: (boundary: string, item: Item) => ProofNode;
  readonly fresh: (prefix: string) => string;
  readonly stage: () => number;
};

/** ∀(x : H) (R(x) → R(x)) on B, through an eigenvariable and a discharged assumption. */
const plantedIdentity = ({ fresh }: Plant): ProofNode => {
  const e = fresh("e");
  const a = fresh("a");
  return {
    kind: "forall-intro",
    boundary: "B",
    variable: "x",
    domain: "H",
    eigenvar: e,
    templateBody: implies(r("x"), r("x")),
    body: { kind: "implies-intro", boundary: "B", assumptionId: a, antecedent: r(e), body: { kind: "assume", assumptionId: a, boundary: "B" } },
  };
};

/** ∃(x : H) R(x) on H, from +R(h1) on H. */
const plantedExists = ({ base }: Plant): ProofNode => ({ kind: "exists-intro", witnessTerm: "h1", variable: "x", domain: "H", templateBody: r("x"), witnessProof: base("H", r("h1")) });

/**
 * One derivation for each rule kind of UL-Core, using that kind. Together they take every boundary
 * move of the checker: the same boundary, a boundary weakened to, the meet LM of L and M
 * (implies-elim, and-intro), and the cells of the cover of K (cover-glue, or-cover-intro).
 */
const PLANTED: Record<Exclude<ProofNode["kind"], "ex-falso-bottom">, (plant: Plant) => ProofNode> = {
  "live-ground": ({ base }) => base("B", P),
  assume: ({ fresh }) => {
    const a = fresh("a");
    return { kind: "implies-intro", boundary: "B", assumptionId: a, antecedent: C, body: { kind: "assume", assumptionId: a, boundary: "B" } };
  },
  "weaken-boundary": ({ base }) => ({ kind: "weaken-boundary", proof: base("B", P), toBoundary: "H" }),
  "implies-intro": ({ base, fresh }) => ({ kind: "implies-intro", boundary: "B", assumptionId: fresh("a"), antecedent: C, body: base("B", P) }),
  "implies-elim": ({ base, fresh }) => ({
    kind: "implies-elim",
    premise: base("L", P),
    conditional: { kind: "implies-intro", boundary: "M", assumptionId: fresh("a"), antecedent: P, body: base("M", Q) },
  }),
  "and-intro": ({ base }) => ({ kind: "and-intro", left: base("L", P), right: base("M", Q) }),
  "and-elim": ({ base }) => ({ kind: "and-elim", pair: { kind: "and-intro", left: base("B", P), right: base("B", Q) }, side: "left" }),
  "or-intro": ({ base }) => ({ kind: "or-intro", witness: base("B", P), side: "left", other: C }),
  "or-cover-intro": ({ base }) => ({
    kind: "or-cover-intro",
    boundary: "K",
    left: P,
    right: C,
    cellProofs: [
      { cell: "K1", proof: base("K1", P) },
      { cell: "K2", proof: base("K2", C) },
    ],
  }),
  "or-elim": ({ base, fresh }) => {
    const q = base("B", Q);
    return { kind: "or-elim", disjunction: { kind: "or-intro", witness: base("B", P), side: "left", other: C }, leftAssumpId: fresh("a"), leftBranch: q, rightAssumpId: fresh("a"), rightBranch: q };
  },
  "cover-glue": ({ base }) => ({
    kind: "cover-glue",
    boundary: "K",
    item: P,
    cellProofs: [
      { cell: "K1", proof: base("K1", P) },
      { cell: "K2", proof: base("K2", P) },
    ],
  }),
  "forall-intro": plantedIdentity,
  "forall-elim": (plant) => ({ kind: "forall-elim", universal: plantedIdentity(plant), term: "h1" }),
  "exists-intro": plantedExists,
  "exists-elim": (plant) => ({
    kind: "exists-elim",
    existential: plantedExists(plant),
    witnessVar: plant.fresh("v"),
    assumptionId: plant.fresh("a"),
    body: { kind: "weaken-boundary", proof: plant.base("B", P), toBoundary: "H" },
  }),
  "flip-intro": ({ base }) => ({ kind: "flip-intro", inner: base("B", P) }),
  "flip-elim": ({ base }) => ({ kind: "flip-elim", inner: { kind: "flip-intro", inner: base("B", P) } }),
  "equiv-refl": () => ({ kind: "equiv-refl", boundary: "B", term: "h1" }),
  "equiv-subst": ({ base }) => ({ kind: "equiv-subst", equivProof: { kind: "equiv-refl", boundary: "H", term: "h1" }, targetProof: base("H", r("h1")), direction: "left-to-right" }),
  "refl-intro": ({ base, stage }) => {
    base("B", P);
    return { kind: "refl-intro", boundary: "B", reflItem: refl(0, "B", "+", P, stage() - 1) };
  },
};

/**
 * For each rule kind of UL-Core, a state of the theorem world holding one admitted derivation that
 * uses it (`PLANTED`), over the base observations it cites. Each kind has a state of its own, so
 * that each evaluation stays small. Throws if the checker refuses one, naming its kind.
 */
export function everyKindTheoremStates(): { readonly kind: string; readonly state: TheoremState }[] {
  return Object.entries(PLANTED).map(([kind, plant]) => {
    const state = emptyTheoremState();
    const base = (boundary: string, item: Item): ProofNode => {
      const baseId = observeIn(state, boundary, "+", item);
      if (baseId === undefined) {
        throw new Error(`the theorem world refuses +${alphaKey(item)} on ${boundary}`);
      }
      return { kind: "live-ground", boundary, polarity: "+", item, baseId };
    };
    const proof = plant({ base, fresh: (prefix) => freshIn(state, prefix), stage: () => state.engine.stage });
    if (admitIn(state, proof) === undefined) {
      throw new Error(`the checker refuses the planted derivation for ${kind}`);
    }
    return { kind, state };
  });
}

/**
 * Whether a derivation that uses ex-falso-bottom, `(A → ⊥) → (A → C)`-style on `boundary` from a
 * base observation of `A → ⊥`, is verified under UL-Intuitionistic on a monotone engine of the
 * theorem world and refused by `admitVerifiedDerivation`, leaving no theorem recorded.
 */
export function exFalsoRefused(rng: Rng): boolean {
  const { boundaries: bs, engine } = theoremWorld({ monotoneOnly: true });
  const boundary = rng.pick(proofBoundaries(bs));
  // The handle comes from Dom(boundary): H does not hold zz, and the observation below must be admitted.
  const inDomain = bs.handlesOf(boundary).map((h) => h.id);
  const antecedent = rng.pick([P, Q, r(rng.pick(inDomain))]);
  const target = randomItem(rng);
  engine.observePositive(boundary, implies(antecedent, bottom()), "na");
  const proof: ProofNode = {
    kind: "implies-intro",
    boundary,
    assumptionId: "h",
    antecedent,
    body: {
      kind: "ex-falso-bottom",
      bottomProof: {
        kind: "implies-elim",
        premise: { kind: "assume", assumptionId: "h", boundary },
        conditional: { kind: "live-ground", boundary, polarity: "+", item: implies(antecedent, bottom()), baseId: "na" },
      },
      target,
    },
  };
  const stage = engine.stage;
  const verified = verifyDerivation(engine, proof, "UL-Intuitionistic").ok;
  const admitted = admitVerifiedDerivation(engine, proof, "x", "UL-Intuitionistic");
  return verified && !admitted.ok && admitted.violation === "mode-only-rule" && engine.stage === stage;
}

/**
 * The theorem of formal/ULFormal/Pi/ExamplesThm.lean (`crossState`) on the theorem world: +P observed
 * on the cells K1 and K2 of the cover of K, glued over the cover and weakened onto K1, so that the
 * theorem on K1 has a premise on the disjoint K2. Then, apart, the same state after Retract of the
 * observation on K2 and +P observed there again under a new identifier, and after Withdraw of the
 * cover. `live` is whether the record the theorem supplies is Live.
 */
export function crossingTheoremStates(): { readonly label: string; readonly state: TheoremState; readonly live: boolean }[] {
  const build = (after: (state: TheoremState, onK2: string) => void): TheoremState => {
    const state = emptyTheoremState();
    const onK1 = observeIn(state, "K1", "+", P);
    const onK2 = observeIn(state, "K2", "+", P);
    if (onK1 === undefined || onK2 === undefined) {
      throw new Error("the theorem world refuses +P on K1 or K2");
    }
    const cell = (boundary: string, baseId: string): ProofNode => ({ kind: "live-ground", boundary, polarity: "+", item: P, baseId });
    const proof: ProofNode = {
      kind: "weaken-boundary",
      toBoundary: "K1",
      proof: { kind: "cover-glue", boundary: "K", item: P, cellProofs: [{ cell: "K1", proof: cell("K1", onK1) }, { cell: "K2", proof: cell("K2", onK2) }] },
    };
    if (admitIn(state, proof) === undefined) {
      throw new Error("the checker refuses the crossing theorem");
    }
    after(state, onK2);
    return state;
  };
  return [
    { label: "crossing theorem", state: build(() => {}), live: true },
    {
      label: "crossing theorem, its base on K2 retracted and +P observed there again",
      state: build((state, onK2) => {
        state.engine.retract(onK2);
        state.current.delete(onK2);
        observeIn(state, "K2", "+", P);
        state.reobserved = true;
      }),
      live: false,
    },
    {
      label: "crossing theorem, its cover withdrawn",
      state: build((state) => {
        const [id] = [...state.covers].find(([, c]) => c.boundary === "K") ?? [];
        if (id === undefined || !state.engine.withdraw(id)) {
          throw new Error("the cover of K cannot be withdrawn");
        }
        state.covers.delete(id);
        state.withdrewNamedCover = true;
      }),
      live: false,
    },
  ];
}
