/**
 * Readings of the oracle's ground program (`PiModel.groundProgram` in test/oracle/pi-sigma.ts)
 * beside its well-founded model, for the tests of MT-6 and of the possible conflicts of item 14:
 * - the negation-free relaxation `Π⁺(Σ)`, `Π(Σ)` with every `not obs` literal read as satisfied,
 *   whose least model holds the atoms that MT-1 (2) calls derivable;
 * - the two-valued (stable) models of `Π(Σ)`, by enumeration of its undefined negated atoms.
 */
import { itemKey, type Item } from "../src/syntax.ts";
import type { PiGroundProgram, PiGroundSlot } from "./oracle/pi-sigma.ts";

/** The least model of the rules of `g` whose negated atoms `usable` admits, as atom numbers. */
export function leastModel(g: PiGroundProgram, usable: (neg: readonly number[]) => boolean = () => true): ReadonlySet<number> {
  const rules = g.rules.filter((r) => usable(r.neg));
  const model = new Set<number>();
  for (let changed = true; changed; ) {
    changed = false;
    for (const r of rules) {
      if (!model.has(r.head) && r.pos.every((p) => model.has(p))) {
        model.add(r.head);
        changed = true;
      }
    }
  }
  return model;
}

/** The atoms derivable in `Π⁺(Σ)`: the least model of `g` with every `not obs` literal read as satisfied. */
export function relaxation(g: PiGroundProgram): ReadonlySet<number> {
  return leastModel(g);
}

/** The names of a set of atoms of `g`, which stay the same across the programs of one universe. */
export function atomNames(g: PiGroundProgram, atoms: ReadonlySet<number>): ReadonlySet<string> {
  return new Set([...atoms].map((i) => g.atoms[i]!));
}

/**
 * The stable models of `g`. An atom that the well-founded model makes true or false has that value
 * in every stable model, so only the negated atoms it leaves undefined are guessed. Throws past
 * `maxUndefined` of them, since the enumeration doubles with each.
 */
export function stableModels(g: PiGroundProgram, maxUndefined = 16): readonly ReadonlySet<number>[] {
  const negated = [...new Set(g.rules.flatMap((r) => r.neg))];
  const open = negated.filter((x) => g.truth[x] === "undefined");
  if (open.length > maxUndefined) {
    throw new Error(`stableModels: ${open.length} undefined negated atoms exceed ${maxUndefined}`);
  }
  const models: ReadonlySet<number>[] = [];
  for (let mask = 0; mask < 1 << open.length; mask++) {
    const guess = new Set(negated.filter((x) => g.truth[x] === "true"));
    open.forEach((x, i) => {
      if ((mask & (1 << i)) !== 0) {
        guess.add(x);
      }
    });
    const model = leastModel(g, (neg) => neg.every((n) => !guess.has(n)));
    if (negated.every((n) => model.has(n) === guess.has(n))) {
      models.push(model);
    }
  }
  return models;
}

/** The atoms of the slot `(boundary, item)` of `g`, or undefined if `item` is not in its universe. */
export function slotOf(g: PiGroundProgram, boundary: string, item: Item): PiGroundSlot | undefined {
  const key = itemKey(item);
  return g.slots.find((s) => s.boundary === boundary && itemKey(s.item) === key);
}
