/**
 * Random inquiry states full of links between a splitting criterion and the claim it narrows, for
 * the tests of CORE-22 (test/m1-links.test.ts). A case is what stands first (`base`), the laws after
 * it (`links`) and one request, all as steps of test/random-refinements.ts, so a test can play the
 * request before the laws and after them. The criterion instance that the claim could rest on is no
 * step of the case: `play` puts `+δ(h)` in front of the others on the boundary a test names, or a
 * filler of no relation to the rest, so that both plays give each step the same stage.
 *
 * `randomLinkCase` draws `W ⊒ B ⊒ M ⊒ T` with `T` keeping every handle but `w`, a sibling `C` of
 * `B`, sometimes two cells of `T` whose cover is witnessed, and a domain `E` of one handle for
 * quantifiers. The claim's body may hold a constrained quantifier, a reflection or `⊥`, and the laws
 * are conditionals, constrained universals, incompatibilities, recorded theorems, reflections of the
 * stage that `base` leaves current, congruences and disjunctions, on any of the boundaries.
 *
 * `randomNotKnownCase` draws `B ⊒ M ⊒ T`, facts that the criterion may contradict, and laws that read
 * through a reflection of that stage that something was, or was not, known.
 */
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import type { M1RefinementRequest } from "../src/engine.ts";
import { and, atom, bottom, computeItemLevel, equiv, exists, flip, forall, implies, or, refl, reflStatus, type Item } from "../src/syntax.ts";
import type { Rng } from "./differential-states.ts";
import { RefineWorld, type RefineStep } from "./random-refinements.ts";

export type Predicate = (h: string) => Item;
export const predicate = (relation: string): Predicate => (h) => atom(relation, [{ role: "arg", handle: h }]);

export type LinkCase = {
  readonly label: string;
  readonly boundaries: () => BoundarySystem;
  readonly base: readonly RefineStep[];
  readonly links: readonly RefineStep[];
  readonly request: M1RefinementRequest;
  readonly criterion: Predicate;
  /** The claim at a handle. */
  readonly instance: Predicate;
  /** The items a test compares two plays on. */
  readonly items: readonly Item[];
};

/** Where `+δ(h)` is observed, under the identifier KNOWN that a theorem of the case may name. */
export type Known = { readonly boundary: string; readonly handle: string };
export const KNOWN = "known";
const FILLER = predicate("Fill")("w");

const observed = (boundary: string, item: Item, polarity: "+" | "-" = "+", id?: string): RefineStep => ({
  kind: "observe",
  boundary,
  polarity,
  item,
  ...(id !== undefined ? { id } : {}),
});

/** Plays `+δ(h)` where `known` says, or the filler, and then `steps`. */
export function play(c: LinkCase, known: Known | undefined, steps: readonly RefineStep[]): RefineWorld {
  const world = new RefineWorld(c.boundaries());
  world.apply(known === undefined ? observed("B", FILLER, "+", "filler") : observed(known.boundary, c.criterion(known.handle), "+", KNOWN));
  steps.forEach((s) => world.apply(s));
  return world;
}

const handles = (ids: readonly string[], kind: HandleSpec["kind"]): HandleSpec[] => ids.map((id) => ({ id, criterion: "I", kind }));
const requestFor = (body: Predicate, criterion: Predicate, targetRelation: string): M1RefinementRequest => ({
  fromBoundary: "B",
  toBoundary: "T",
  originalUniversal: forall("x", "B", body("x")),
  targetRelation,
  criterionItem: criterion("x"),
});

export function randomLinkCase(rng: Rng, label: string): LinkCase {
  const relations = ["P", "Q", "R", "Z", "S"] as const;
  const [P, Q, R, Z, S] = relations.map(predicate) as [Predicate, Predicate, Predicate, Predicate, Predicate];
  const kind = rng.bool() ? "contingent" : "structural";
  const cells = rng.bool(0.4) ? ["C1", "C2"] : [];
  const boundaries = (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("W", { nativeRelations: [...relations, "Fill"], handles: [...handles(["w", "h1", "h2"], kind), ...handles(["e"], "structural")] });
    bs.defineBoundary("E", { parents: ["W"], handleFilter: (h) => h.id === "e" });
    for (const id of ["B", "C"]) {
      bs.defineBoundary(id, { parents: ["W"], handleFilter: (h) => h.id !== "e" });
    }
    bs.defineBoundary("M", { parents: ["B"] });
    bs.defineBoundary("T", { parents: ["M"], handleFilter: (h) => h.id !== "w" });
    for (const id of cells) {
      bs.defineBoundary(id, { parents: ["T"] });
    }
    return bs;
  };

  const criterion = rng.pick<Predicate>([Q, Q, (x) => flip(Q(x)), (x) => and(Q(x), Z(x)), (x) => forall("z", "E", or(Q(x), Z("z")))]);
  // The observation of +δ(h) or of the filler, four more, the closure of E and the cover come first.
  const baseStage = cells.length > 0 ? 7 : 6;
  const body = rng.pick<Predicate>([
    P,
    P,
    P,
    (x) => and(P(x), R(x)),
    (x) => or(P(x), R(x)),
    (x) => implies(R(x), P(x)),
    (x) => or(P(x), forall("y", "E", S("y"), criterion(x))),
    (x) => or(P(x), exists("y", "E", S("y"), R(x))),
    (x) => or(P(x), refl(computeItemLevel(criterion(x)), "B", "+", criterion(x), baseStage)),
    (x) => or(P(x), bottom()),
    (x) => forall("y", "E", P(x), R(x)),
  ]);

  const literal = (h: string): Item => {
    const r = rng.next();
    return r < 0.4 ? criterion(h) : r < 0.65 ? body(h) : rng.bool(0.2) ? flip(predicate(rng.pick(relations))(h)) : predicate(rng.pick(relations))(h);
  };
  const withoutRelation = (): Item => rng.pick([exists("y", "E", bottom()), implies(bottom(), bottom()), bottom()]);
  const item = (h: string): Item => {
    const r = rng.next();
    if (r < 0.7) {
      return literal(h);
    }
    if (r < 0.8) {
      return forall("y", "E", rng.pick([S("y"), flip(bottom()), literal(h)]), literal(h));
    }
    if (r < 0.86) {
      return exists("y", "E", S("y"), literal(h));
    }
    return r < 0.95 ? withoutRelation() : or(literal(h), withoutRelation());
  };
  const place = (): string => rng.pick(["W", "B", "C", "M", "T", "T", ...cells, ...cells]);

  const base: RefineStep[] = [
    observed("B", body("w"), "-"),
    observed("B", criterion("w"), "-"),
    observed("B", P("w"), "-"),
    { kind: "close", domain: "E", id: "closeE" },
    observed("W", rng.bool(0.6) ? S("e") : FILLER),
    ...(cells.length > 0 ? [{ kind: "witness", target: "T", cells, id: "cover" } as const] : []),
  ];
  const links: RefineStep[] = [];
  const kinds = rng.int(1, 3);
  for (let i = 0; i < kinds; i++) {
    const at = place();
    const [x, y, z] = [item("h1"), item("h1"), item("h1")];
    const read = (judged: Item): Item => {
      const level = computeItemLevel(judged) + 1;
      const reflection = refl(level, at, "+", judged, baseStage);
      return rng.pick([reflection, reflection, flip(reflection), reflStatus(level, baseStage, at, judged, rng.pick(["Grounded", "Excluded"]))]);
    };
    switch (rng.pick(["or", "if", "if", "forall", "incompatibility", "theorem", "theorem", "reflection", "reflection", "congruence"])) {
      case "or":
        links.push(observed(at, or(x, y)), observed(at, implies(x, z)), observed(at, implies(y, z)));
        break;
      case "if":
        links.push(observed(at, implies(x, y)), ...(rng.bool() ? [observed(place(), implies(y, z))] : []));
        break;
      case "forall":
        links.push(observed(at, forall("u", at, item("u"), literal("u"))));
        break;
      case "incompatibility":
        links.push({ kind: "incompatibility", boundary: at, left: x, right: y, id: `i${i}` });
        break;
      case "theorem":
        links.push({
          kind: "theorem",
          boundary: place(),
          polarity: rng.bool(0.85) ? "+" : "-",
          // No theorem supplies a positive record of ⊥.
          item: x.kind === "bottom" ? flip(x) : x,
          id: `t${i}`,
          bases: rng.bool(0.4) ? [KNOWN] : [],
          grounds: [{ boundary: at, polarity: rng.bool(0.85) ? "+" : "-", item: y }],
        });
        break;
      case "reflection":
        links.push(observed(place(), implies(read(x), y)));
        break;
      case "congruence":
        links.push(observed(at, implies(x, equiv(rng.pick(["B", "T"]), "h1", "h2"))), observed(place(), literal("h2")));
        break;
    }
  }
  const items = ["h1", "h2"].flatMap((h) => [body(h), criterion(h), ...relations.map((r) => predicate(r)(h))]);
  return { label, boundaries, base, links, request: requestFor(body, criterion, "P"), criterion, instance: body, items };
}

export function randomNotKnownCase(rng: Rng, label: string): LinkCase {
  const facts = ["R", "Z", "S"] as const;
  const Q = predicate("Q");
  const boundaries = (): BoundarySystem => {
    const bs = new BoundarySystem();
    bs.defineBoundary("B", { nativeRelations: ["P", "Q", ...facts, "Fill"], handles: handles(["w", "h1", "h2"], "contingent") });
    bs.defineBoundary("M", { parents: ["B"] });
    bs.defineBoundary("T", { parents: ["M"], handleFilter: (h) => h.id !== "w" });
    return bs;
  };
  const criterion = rng.pick<Predicate>([Q, (x) => flip(Q(x))]);
  const place = (): string => rng.pick(["B", "B", "M", "T"]);
  const known = criterion("h1");
  const base: RefineStep[] = [observed("B", predicate("P")("w"), "-"), observed("B", criterion("w"), "-"), observed("B", criterion("h2"))];
  /** What the reflections judge: the facts of `base` and the criterion's own relation. */
  const judgeable: Item[] = [Q("h1")];
  const count = rng.int(1, 3);
  for (let i = 0; i < count; i++) {
    const [f, g] = [predicate(rng.pick(facts))("h1"), predicate(rng.pick(facts))("h1")];
    const [at, above] = [place(), place()];
    judgeable.push(f, f);
    switch (rng.pick(["fact", "incompatibility", "incompatibility", "theorem", "conjunction", "law"])) {
      case "fact":
        base.push(observed(at, f));
        break;
      case "incompatibility":
        base.push(observed(at, f), { kind: "incompatibility", boundary: above, left: known, right: f, id: `i${i}` });
        break;
      case "theorem":
        base.push(observed(at, f), { kind: "theorem", boundary: above, polarity: "-", item: f, id: `t${i}`, bases: [], grounds: [{ boundary: "B", polarity: "+", item: known }] });
        break;
      case "conjunction":
        base.push(observed(at, and(flip(known), f)));
        break;
      case "law":
        base.push(observed(at, f), observed(at, implies(f, g)));
        judgeable.push(g);
        break;
    }
  }
  // The observation of +δ(h1) or of the filler comes first, so this is the stage that `base` leaves current.
  const stage = base.length + 1;
  const links: RefineStep[] = [];
  const laws = rng.int(1, 2);
  for (let i = 0; i < laws; i++) {
    const judged = rng.pick(judgeable);
    const at = place();
    const read = rng.pick([
      flip(refl(1, at, "+", judged, stage)),
      flip(refl(1, at, "+", judged, stage)),
      reflStatus(1, stage, at, judged, rng.pick(["Open", "Excluded", "Collision", "Grounded"])),
      refl(1, at, "-", judged, stage),
    ]);
    links.push(observed(place(), implies(read, predicate(rng.bool(0.85) ? "P" : rng.pick(facts))("h1"))));
  }
  const items = ["h1", "h2"].flatMap((h) => ["P", "Q", ...facts].map((r) => predicate(r)(h)));
  return { label, boundaries, base, links, request: requestFor(predicate("P"), criterion, "P"), criterion, instance: predicate("P"), items };
}
