/**
 * Definition systems for the comparison of the formation check of MT-2 (spec/metatheory.md) with
 * the kernel's `checkRecursiveDefinitionSystem` (src/syntax.ts), in test/formal/lean-pi.ts.
 *
 * `namedDefinitionSystems` holds the four vectors of MT-2, cross-stage reflection, and every system
 * of the audit of MT-2's statement: the contravariant positions the kernel flags, the system that
 * meets MT-2 (1) and (2) but not CORE-3's level cover, and the systems that show `minLevel` reading
 * bodies with the external levels alone. `randomDefinitionSystem` draws one to four definitions over
 * `K0`…`K3` at levels 0 to 3, a duplicate name now and then, external names `E0` and `E1` at levels
 * 0 to 3 and an unknown name `U`, with bodies of depth at most four over atoms, `⊥`, `≈`, `~`, `∧`,
 * `∨`, `→`, quantifiers with and without a domain constraint, reflections (level 0 to 3, with or
 * without a stage, of a polarity or a status, nested) and references to all three kinds of names.
 * Three systems in five keep the levels consistent (each definition at least the level its body reads
 * and above its reflections), so that some systems pass the level checks and reach the cycle check.
 */

import {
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
  type Item,
  type RecursiveDef,
} from "../src/syntax.ts";
import type { Rng } from "./differential-states.ts";

export type DefinitionSystem = {
  readonly label: string;
  readonly defs: readonly RecursiveDef[];
  readonly external: ReadonlyMap<string, number>;
};

const A = atom("A");
const Z = atom("MoonIsCheese");
const NO_EXTERNAL: ReadonlyMap<string, number> = new Map();

/** The named systems: the vectors, cross-stage reflection, and the audit's systems. */
export function namedDefinitionSystems(): DefinitionSystem[] {
  const one = (label: string, body: Item, level = 0): DefinitionSystem => ({
    label,
    defs: [{ name: "K", level, body }],
    external: NO_EXTERNAL,
  });
  const K = ref("K");
  return [
    one("V1 K := K → Z", implies(K, Z)),
    one("V2 K(1) := Refl_1(B ⊩+ K) → Z", implies(refl(1, "B", "+", K), Z), 1),
    one("V2' K(1) := Refl_0(B ⊩+ K) → Z", implies(refl(0, "B", "+", K), Z), 1),
    one("V3 K := (~K) → Z", implies(flip(K), Z)),
    one("V4 K := ∀(y : B ⊓ [K]) Z", forall("y", "B", Z, K)),
    {
      label: "cross-stage, K0 external at 0",
      defs: [{ name: "K1", level: 1, body: implies(refl(0, "B", "+", ref("K0")), Z) }],
      external: new Map([["K0", 0]]),
    },
    {
      label: "cross-stage as one system",
      defs: [
        { name: "K0", level: 0, body: A },
        { name: "K1", level: 1, body: implies(refl(0, "B", "+", ref("K0")), Z) },
      ],
      external: NO_EXTERNAL,
    },
    one("K := ~K", flip(K)),
    one("K := ~~K", flip(flip(K))),
    one("K := A ∨ ~K", or(A, flip(K))),
    {
      label: "X := ~Y, Y := X",
      defs: [
        { name: "X", level: 0, body: flip(ref("Y")) },
        { name: "Y", level: 0, body: ref("X") },
      ],
      external: NO_EXTERNAL,
    },
    one("K := ∃(y : B ⊓ [K]) Z", exists("y", "B", Z, K)),
    one("K := ∃(y : B) K", exists("y", "B", K)),
    one("K := (K → Z) → Z", implies(implies(K, Z), Z)),
    one("K := ~(K → Z)", flip(implies(K, Z))),
    one("K := ∀(y : B ⊓ [~K]) Z", forall("y", "B", Z, flip(K))),
    {
      label: "X := Y → Z, Y := A",
      defs: [
        { name: "X", level: 0, body: implies(ref("Y"), Z) },
        { name: "Y", level: 0, body: A },
      ],
      external: NO_EXTERNAL,
    },
    ...[0, 1, 2].map((y) => ({
      label: `G1 X(1) := Refl_0(B ⊩- Y), Y(${y}) := X`,
      defs: [
        { name: "X", level: 1, body: refl(0, "B", "-", ref("Y")) },
        { name: "Y", level: y, body: ref("X") },
      ],
      external: NO_EXTERNAL,
    })),
    {
      label: "X(0) := Y, Y(1) := Refl_0(B ⊩+ A)",
      defs: [
        { name: "X", level: 0, body: ref("Y") },
        { name: "Y", level: 1, body: refl(0, "B", "+", A) },
      ],
      external: NO_EXTERNAL,
    },
    {
      label: "A(5) := A0, K(5) := A",
      defs: [
        { name: "A", level: 5, body: atom("A0") },
        { name: "K", level: 5, body: ref("A") },
      ],
      external: NO_EXTERNAL,
    },
    {
      label: "K(5) := Ext, Ext external at 5",
      defs: [{ name: "K", level: 5, body: ref("Ext") }],
      external: new Map([["Ext", 5]]),
    },
    one("K := ⊥", bottom()),
  ];
}

const DEFINED = ["K0", "K1", "K2", "K3"] as const;
const STATUSES = ["Open", "Grounded", "Excluded", "Collision"] as const;

/** A random body of depth at most `depth`, with `vars` the variables bound around it. */
function randomBody(rng: Rng, defined: readonly string[], depth: number, vars: readonly string[]): Item {
  const handle = (): string => (vars.length > 0 && rng.bool(0.7) ? rng.pick(vars) : "h");
  if (depth === 0 || rng.bool(0.25)) {
    const r = rng.next();
    if (r < 0.4) {
      const u = rng.next();
      return ref(u < 0.75 ? rng.pick(defined) : u < 0.92 ? rng.pick(["E0", "E1"]) : "U");
    }
    if (r < 0.55) return A;
    if (r < 0.7) return Z;
    if (r < 0.8) return atom("P", [{ role: "arg", handle: handle() }]);
    if (r < 0.9) return bottom();
    return equiv("B", handle(), "h");
  }
  const sub = (v: readonly string[] = vars): Item => randomBody(rng, defined, depth - 1, v);
  const r = rng.next();
  if (r < 0.18) return flip(sub());
  if (r < 0.33) return and(sub(), sub());
  if (r < 0.45) return or(sub(), sub());
  if (r < 0.64) return implies(sub(), sub());
  if (r < 0.84) {
    const x = vars.includes("x") ? "y" : "x";
    const inner = [x, ...vars];
    const constraint = rng.bool(0.6) ? sub(inner) : undefined;
    return rng.bool(0.5) ? forall(x, "D", sub(inner), constraint) : exists(x, "D", sub(inner), constraint);
  }
  const level = rng.int(0, 3);
  const stage = rng.bool(0.3) ? rng.int(0, 2) : undefined;
  const target = sub();
  if (rng.bool(0.2)) {
    const status = rng.pick(STATUSES);
    return stage === undefined
      ? { kind: "refl", reflectedLevel: level, targetBoundary: "B", targetPolarity: "+", targetItem: target, targetStatus: status }
      : { kind: "refl", reflectedLevel: level, targetBoundary: "B", targetPolarity: "+", targetItem: target, targetStage: stage, targetStatus: status };
  }
  return refl(level, "B", rng.bool(0.5) ? "+" : "-", target, stage);
}

/** The level an item reads (the kernel's `computeItemLevel`), for the consistent profile. */
function itemLevel(item: Item, levels: ReadonlyMap<string, number>): number {
  switch (item.kind) {
    case "ref":
      return levels.get(item.name) ?? 0;
    case "flip":
      return itemLevel(item.inner, levels);
    case "and":
    case "or":
      return Math.max(itemLevel(item.left, levels), itemLevel(item.right, levels));
    case "implies":
      return Math.max(itemLevel(item.antecedent, levels), itemLevel(item.consequent, levels));
    case "forall":
    case "exists":
      return Math.max(itemLevel(item.body, levels), item.domainConstraint === undefined ? 0 : itemLevel(item.domainConstraint, levels));
    case "refl":
      return Math.max(item.reflectedLevel + 1, itemLevel(item.targetItem, levels) + 1);
    default:
      return 0;
  }
}

/** A random definition system. */
export function randomDefinitionSystem(rng: Rng, label: string): DefinitionSystem {
  const count = rng.int(1, 4);
  const names = DEFINED.slice(0, count);
  const external = new Map<string, number>();
  for (const e of ["E0", "E1"]) {
    if (rng.bool(0.7)) external.set(e, rng.int(0, 3));
  }
  let defs: RecursiveDef[] = names.map((name) => ({ name, level: rng.int(0, 3), body: randomBody(rng, names, rng.int(1, 4), []) }));
  if (rng.bool(0.6)) {
    // Raise each level to what its body reads, until nothing changes or a bound is reached.
    for (let round = 0; round < 6; round++) {
      const levels = new Map(external);
      for (const d of defs) levels.set(d.name, d.level);
      const next = defs.map((d) => ({ ...d, level: Math.max(d.level, itemLevel(d.body, levels)) }));
      if (next.every((d, i) => d.level === defs[i]?.level)) break;
      defs = next;
    }
  }
  if (count > 1 && rng.bool(0.05)) {
    const [first, second] = defs;
    if (first !== undefined && second !== undefined) defs[1] = { ...second, name: first.name };
  }
  return { label, defs, external };
}
