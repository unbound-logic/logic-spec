/**
 * Known order dependences as seeded pre-states, for the order-agreement property test: from each
 * pre-state the test applies one or two further steps drawn from the seed's alphabet and swaps pairs
 * of alphabet steps.
 *
 * Each seed is the inquiry state of a two-order reproduction just before the step whose order
 * matters: a refinement request `r` (or a derivation) and a later transition `t` that changes `r`'s
 * verdict when it comes first, or that leaves `r` standing on a state where it would now be refused
 * when it comes after. The boundary system is the one declared before the inquiry starts; every step
 * of the pre-state is admitted.
 */

import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import type { ProofNode } from "../src/deduction.ts";
import { and, atom, bottom, equiv, flip, forall, implies, or, type Item, type Polarity } from "../src/syntax.ts";
import type { RefineCase, RefineStep } from "./random-refinements.ts";

/** A pre-state of a known order dependence, and the steps the seeded runs draw after it. */
export type OrderSeed = RefineCase & { readonly alphabet: readonly RefineStep[] };

// ---------------------------------------------------------------- items and steps

const el = (relation: string, h: string): Item => atom(relation, [{ role: "el", handle: h }]);
const subject = (relation: string, h: string): Item => atom(relation, [{ role: "subject", handle: h }]);
const structural = (id: string, criterion = `I(${id})`): HandleSpec => ({ id, criterion, kind: "structural" });
const contingent = (id: string, criterion = `I(${id})`): HandleSpec => ({ id, criterion, kind: "contingent" });

const observe = (boundary: string, polarity: Polarity, item: Item, id: string): RefineStep => ({ kind: "observe", boundary, polarity, item, id });
const retract = (id: string): RefineStep => ({ kind: "retract", observation: id });
const close = (domain: string, id: string): RefineStep => ({ kind: "close", domain, id });
const closeSlot = (domain: string, item: Item, id: string): RefineStep => ({ kind: "close-slot", domain, item, id });
const withdraw = (id: string): RefineStep => ({ kind: "withdraw", id });
const ask = (fromBoundary: string, toBoundary: string, originalUniversal: Item, targetRelation: string, criterionItem: Item): RefineStep => ({
  kind: "request",
  request: { fromBoundary, toBoundary, originalUniversal, targetRelation, criterionItem },
});
const ground = (boundary: string, polarity: Polarity, item: Item, baseId?: string): ProofNode => ({
  kind: "live-ground",
  boundary,
  polarity,
  item,
  ...(baseId !== undefined ? { baseId } : {}),
});

// ---------------------------------------------------------------- the Marked shapes

const genB = forall("x", "B", el("A", "x"));
/** The alias of the target, `∀(u : B) (Marked(u) → A(u))`. */
const alias = forall("u", "B", implies(el("Marked", "u"), el("A", "u")));
/** `B → B_star`, excising `c` by the criterion `Marked`. */
const refineMarked = ask("B", "B_star", genB, "A", el("Marked", "x"));
const markedHandles: readonly HandleSpec[] = [structural("c", "I_B(c)"), structural("h", "I_B(h)")];

/** `B` with the structural handles `c` and `h`, and `B_star` without `c`. */
function markedSystem(): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("B", { nativeRelations: ["A", "Marked"], handles: markedHandles });
  bs.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
  return bs;
}

/** The counterexample `-A(c)` under `counterexample`, and the evidence of the criterion: `-Marked(c)`, `+Marked(h)`. */
const markedEvidence = (counterexample: string): RefineStep[] => [
  observe("B", "-", el("A", "c"), counterexample),
  observe("B", "-", el("Marked", "c"), "c_not_marked"),
  observe("B", "+", el("Marked", "h"), "h_marked"),
];

function fieldLaw(): OrderSeed {
  const genR = forall("x", "R", el("Invertible", "x"));
  const law = forall("u", "R", implies(flip(el("AddId", "u")), el("Invertible", "u")));
  return {
    label: "a field law observed after the refinement of R that it would make circular",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("R", { nativeRelations: ["Invertible", "AddId"], handles: [structural("0", "I_R(add_id)"), structural("2", "I_R(2)")] });
      bs.defineBoundary("R_star", { parents: ["R"], handleFilter: (h) => h.id !== "0" });
      return bs;
    },
    steps: [observe("R", "-", el("Invertible", "0"), "zero_no_inv"), observe("R", "+", el("AddId", "0"), "zero_is_add_id")],
    alphabet: [
      ask("R", "R_star", genR, "Invertible", flip(el("AddId", "x"))),
      observe("R", "+", law, "field_law"),
      retract("zero_is_add_id"),
      observe("R", "+", el("Invertible", "2"), "two_inv"),
      close("R_star", "close_r_star"),
      closeSlot("R_star", forall("y", "R_star", el("Invertible", "y")), "slot_r_star"),
    ],
  };
}

function aliasObserved(): OrderSeed {
  return {
    label: "an alias Marked → A observed after the refinement that it would make circular",
    boundaries: markedSystem,
    steps: markedEvidence("c_not_A"),
    alphabet: [
      refineMarked,
      observe("B", "+", alias, "alias"),
      close("B_star", "close_star"),
      closeSlot("B_star", forall("x", "B_star", el("A", "x")), "slot_star"),
      observe("B", "+", el("A", "h"), "h_A"),
      retract("h_marked"),
    ],
  };
}

function theoremPremise(): OrderSeed {
  return {
    label: "a theorem Marked → A on B, weakened from an alias whose premise is observed above B after the refinement",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("P", { nativeRelations: ["A", "Marked"], handles: [structural("c"), structural("h")] });
      bs.defineBoundary("B", { parents: ["P"] });
      bs.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
      bs.defineBoundary("B1", { parents: ["B"], handleFilter: (h) => h.id === "c" });
      bs.defineBoundary("B2", { parents: ["B"], handleFilter: (h) => h.id === "h" });
      return bs;
    },
    steps: markedEvidence("c_not_A"),
    alphabet: [
      refineMarked,
      observe("P", "+", alias, "alias_on_P"),
      { kind: "derive", proof: { kind: "weaken-boundary", toBoundary: "B", proof: ground("P", "+", alias) }, id: "t_alias" },
      close("B_star", "close_star"),
      {
        kind: "theorem",
        boundary: "B_star",
        polarity: "+",
        item: el("Marked", "h"),
        id: "t_marked_on_star",
        bases: ["h_marked"],
        grounds: [{ boundary: "B", polarity: "+", item: el("Marked", "h") }],
      },
    ],
  };
}

function coverGlue(): OrderSeed {
  return {
    label: "an alias on a cell of a witnessed cover of B, disjoint from B_star, observed after the refinement",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("P", { nativeRelations: ["A", "Marked"], handles: [structural("c"), structural("h")] });
      bs.defineBoundary("B", { parents: ["P"] });
      bs.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
      bs.defineBoundary("B1", { parents: ["B"], handleFilter: (h) => h.id === "c" });
      bs.declareDisjoint("B1", "B_star");
      return bs;
    },
    steps: [
      ...markedEvidence("c_not_A"),
      { kind: "witness", target: "B", cells: ["B1", "B_star"], id: "cov" },
    ],
    alphabet: [
      refineMarked,
      observe("B1", "+", alias, "alias_on_B1"),
      observe("B_star", "+", alias, "alias_on_B_star"),
      withdraw("cov"),
      close("B_star", "close_star"),
    ],
  };
}

function incompatibilityLater(): OrderSeed {
  return {
    label: "an incompatibility of Marked(h) with ~A(h) registered after the refinement that it would make circular",
    boundaries: markedSystem,
    steps: markedEvidence("c_not_A"),
    alphabet: [
      refineMarked,
      { kind: "incompatibility", boundary: "B", left: el("Marked", "h"), right: flip(el("A", "h")), id: "inc" },
      close("B_star", "close_star"),
      retract("c_not_marked"),
      { kind: "collapse", boundary: "B", item: el("A", "c"), id: "col_A_c" },
    ],
  };
}

function meetAbove(): OrderSeed {
  const aliasM = forall("u", "M", implies(el("Marked", "u"), el("A", "u")));
  return {
    label: "a meet registered after the refinement that puts M, carrying Marked → A, above B",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("X", { nativeRelations: ["A", "Marked"], handles: [structural("c", "I(c)"), structural("h", "I(h)")] });
      bs.defineBoundary("Y", { nativeRelations: ["A", "Marked"], handles: [structural("c", "I(c)"), structural("h", "I(h)")] });
      bs.defineBoundary("M", { parents: ["X", "Y"] });
      bs.defineBoundary("B", { parents: ["X", "Y"] });
      bs.defineBoundary("B_star", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
      return bs;
    },
    steps: [observe("M", "+", aliasM, "alias_on_M"), ...markedEvidence("c_not_A")],
    alphabet: [
      refineMarked,
      { kind: "declare", edit: { op: "meet", a: "X", b: "Y", meet: "M" } },
      close("B_star", "close_star"),
      retract("alias_on_M"),
    ],
  };
}

function meetKind(): OrderSeed {
  const handles = [structural("s"), structural("u")];
  return {
    label: "a meet that would make the excised default-kind handle s contingent, refused before and after the refinement",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("X", { nativeRelations: ["A", "Ok"], handles });
      bs.defineBoundary("Y", { nativeRelations: ["A", "Ok"], handles });
      bs.defineBoundary("M", { parents: ["X", "Y"], handles: [contingent("s"), structural("u")] });
      bs.defineBoundary("B", { parents: ["X", "Y"] });
      bs.defineBoundary("B_prime", { parents: ["B"], handleFilter: (h) => h.id !== "s" });
      return bs;
    },
    steps: [observe("B", "-", el("A", "s"), "s_not_A"), observe("B", "-", el("Ok", "s"), "s_not_ok")],
    alphabet: [
      ask("B", "B_prime", genB, "A", flip(equiv("B", "x", "s"))),
      { kind: "declare", edit: { op: "meet", a: "X", b: "Y", meet: "M" } },
      close("B_prime", "close_prime"),
      observe("B", "+", el("A", "u"), "u_A"),
      retract("s_not_A"),
    ],
  };
}

/** `Birds` with the structural `swan_402` and `swan_101`, and `Rest` without `swan_402`. */
function birds(criterion: string): () => BoundarySystem {
  return () => {
    const bs = new BoundarySystem();
    bs.defineBoundary("Birds", { nativeRelations: ["White"], handles: [structural("swan_402", criterion), structural("swan_101", criterion)] });
    bs.defineBoundary("Rest", { parents: ["Birds"], handleFilter: (h) => h.id !== "swan_402" });
    return bs;
  };
}

const genTopWhite = forall("x", TOP_BOUNDARY, subject("White", "x"));
const refineTop = ask(TOP_BOUNDARY, "Rest", genTopWhite, "White", flip(equiv(TOP_BOUNDARY, "x", "swan_402")));
const declareSwans = (criterion: string): RefineStep => ({
  kind: "declare",
  edit: { op: "boundary", id: "Swans", nativeRelations: ["White"], handles: [contingent("swan_402", criterion)] },
});

function topKind(): OrderSeed {
  return {
    label: "a boundary declared after the refinement from ⊤_B that makes the excised swan_402 contingent on ⊤_B",
    boundaries: birds("I_Birds"),
    steps: [observe(TOP_BOUNDARY, "-", subject("White", "swan_402"), "black")],
    alphabet: [refineTop, declareSwans("I_Swans"), observe("Birds", "+", subject("White", "swan_101"), "white_101"), close(TOP_BOUNDARY, "close_top")],
  };
}

function topKindMonotone(): OrderSeed {
  return {
    label: "a boundary declared after the refinement from ⊤_B that makes the excised swan_402 contingent on ⊤_B, under monotoneOnly",
    boundaries: birds("I"),
    options: { monotoneOnly: true },
    steps: [observe(TOP_BOUNDARY, "-", subject("White", "swan_402"), "black")],
    alphabet: [refineTop, declareSwans("I2"), observe("Birds", "+", subject("White", "swan_101"), "white_101"), close("Rest", "close_rest")],
  };
}

function witnessLost(): OrderSeed {
  return {
    label: "the only positive witness of the criterion on a surviving handle, retracted or refuted after the refinement",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("B", { nativeRelations: ["A", "D"], handles: [structural("u"), contingent("c")] });
      bs.defineBoundary("B_prime", { parents: ["B"], handleFilter: (h) => h.id !== "c" });
      return bs;
    },
    steps: [observe("B", "-", el("A", "c"), "c_not_A"), observe("B", "-", el("D", "c"), "c_not_D"), observe("B", "+", el("D", "u"), "g")],
    alphabet: [
      ask("B", "B_prime", genB, "A", el("D", "x")),
      retract("g"),
      observe("B", "-", el("A", "u"), "u_not_A"),
      close("B_prime", "close_prime"),
      observe("B", "+", el("D", "u"), "g_again"),
    ],
  };
}

function excisionLost(): OrderSeed {
  const genR = forall("x", "R", el("Invertible", "x"));
  return {
    label: "the exclusion of the excised handle 0 lost after the refinement, by Retract of its evidence or Withdraw of its incompatibility",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("R", {
        nativeRelations: ["Invertible", "AddId", "Ok", "Zero"],
        handles: [structural("0", "I_R(add_id)"), structural("2", "I_R(2)")],
      });
      bs.defineBoundary("R_star", { parents: ["R"], handleFilter: (h) => h.id !== "0" });
      return bs;
    },
    steps: [
      observe("R", "-", el("Invertible", "0"), "zero_no_inv"),
      observe("R", "+", el("AddId", "0"), "g"),
      observe("R", "+", el("Zero", "0"), "z"),
      { kind: "incompatibility", boundary: "R", left: el("Zero", "0"), right: el("Ok", "0"), id: "inc" },
    ],
    alphabet: [
      ask("R", "R_star", genR, "Invertible", flip(el("AddId", "x"))),
      retract("g"),
      ask("R", "R_star", genR, "Invertible", el("Ok", "x")),
      withdraw("inc"),
      { kind: "collapse", boundary: "R", item: el("Ok", "0"), id: "col" },
      close("R_star", "close_star"),
    ],
  };
}

function closureWithdrawn(): OrderSeed {
  const genD = forall("x", "D", el("A", "x"));
  return {
    label: "a theorem over a closed domain, the closure withdrawn after it",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("D", { nativeRelations: ["A"], handles: [structural("a"), structural("b")] });
      return bs;
    },
    steps: [observe("D", "+", el("A", "a"), "ga"), observe("D", "+", el("A", "b"), "gb"), close("D", "cl")],
    alphabet: [
      { kind: "derive", proof: ground("D", "+", genD), id: "t_all" },
      withdraw("cl"),
      { kind: "derive", proof: { kind: "and-intro", left: ground("D", "+", el("A", "a"), "ga"), right: ground("D", "+", genD) }, id: "t_conj" },
      retract("gb"),
      close("D", "cl_again"),
    ],
  };
}

function topClosureInvalidated(): OrderSeed {
  const genTop = forall("x", TOP_BOUNDARY, el("A", "x"));
  return {
    label: "a theorem over the closed ⊤_B, the closure invalidated by a later Declare of a new handle",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("D", { nativeRelations: ["A"], handles: [structural("a")] });
      return bs;
    },
    steps: [observe("D", "+", el("A", "a"), "ga"), observe(TOP_BOUNDARY, "+", el("A", "a"), "gta"), close(TOP_BOUNDARY, "clt")],
    alphabet: [
      { kind: "derive", proof: ground(TOP_BOUNDARY, "+", genTop), id: "t_top" },
      { kind: "declare", edit: { op: "boundary", id: "E", nativeRelations: ["A"], handles: [structural("z")] } },
      withdraw("clt"),
      retract("gta"),
    ],
  };
}

function collapseWithdrawn(): OrderSeed {
  return {
    label: "a theorem through a collapse of P(a), the collapse withdrawn after it",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("B", { nativeRelations: ["P", "Q"], handles: [structural("a")] });
      return bs;
    },
    steps: [{ kind: "collapse", boundary: "B", item: el("P", "a"), id: "col" }],
    alphabet: [
      { kind: "derive", proof: ground("B", "+", implies(el("P", "a"), bottom())), id: "t_bot" },
      withdraw("col"),
      { kind: "derive", proof: { kind: "flip-intro", inner: ground("B", "-", el("P", "a")) }, id: "t_flip" },
      observe("B", "+", el("Q", "a"), "q"),
      { kind: "incompatibility", boundary: "B", left: el("Q", "a"), right: el("P", "a"), id: "inc" },
    ],
  };
}

function refutationLost(): OrderSeed {
  return {
    label: "the only counterexample to the universal retracted after the refinement it licensed",
    boundaries: markedSystem,
    steps: markedEvidence("g"),
    alphabet: [
      refineMarked,
      retract("g"),
      observe("B", "+", el("A", "c"), "c_A"),
      observe("B", "+", el("A", "h"), "h_A"),
      close("B", "close_b"),
    ],
  };
}

function secondMeet(): OrderSeed {
  return {
    label: "a theorem weakened to x along the registered meet of a and b, and a second meet of the two",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("a", { nativeRelations: ["P"], handles: [structural("h")] });
      bs.defineBoundary("b", { nativeRelations: ["P"], handles: [structural("h")] });
      for (const id of ["m1", "m2", "x"]) {
        bs.defineBoundary(id, { parents: ["a", "b"] });
      }
      bs.defineMeet("a", "b", "m1");
      return bs;
    },
    steps: [observe("m1", "+", el("P", "h"), "g")],
    alphabet: [
      { kind: "derive", proof: { kind: "weaken-boundary", toBoundary: "x", proof: ground("m1", "+", el("P", "h"), "g") }, id: "t_x" },
      { kind: "declare", edit: { op: "meet", a: "a", b: "b", meet: "m2" } },
      observe("x", "-", el("P", "h"), "x_not_P"),
      retract("g"),
      close("x", "close_x"),
    ],
  };
}

function crossWired(): OrderSeed {
  const arg = (relation: string) => (h: string): Item => atom(relation, [{ role: "arg", handle: h }]);
  const family = (suffix: string) => ({ P: arg(`P${suffix}`), Q: arg(`Q${suffix}`), R: arg(`R${suffix}`), A: arg(`A${suffix}`) });
  const first = family("");
  const second = family("2");
  /** `∀(y : X | ~P(y)) ~Q(y)` of a family. */
  const guardOf = (f: typeof first): Item => forall("y", "X", flip(f.P("y")), flip(f.Q("y")));
  /**
   * The criterion of one family's refinement, which names the other family's guarded universal: a
   * transition that tracks that item erases the other family's refutation, and a refinement tracks
   * nothing (core.md CORE-18).
   */
  const criterion = (own: typeof first, other: typeof first): Item => and(own.R("x"), or(guardOf(other), own.R("x")));
  const familySteps = (f: typeof first, suffix: string): RefineStep[] => [
    observe("X", "+", f.P("b"), `wp${suffix}`),
    observe("X", "-", f.Q("b"), `wq${suffix}`),
    { kind: "theorem", boundary: "X", polarity: "+", item: f.Q("b"), id: `t${suffix}`, bases: [], grounds: [{ boundary: "X", polarity: "+", item: f.P("b") }] },
    observe("X", "+", f.Q("w"), `qw${suffix}`),
    observe("X", "+", f.Q("u"), `qu${suffix}`),
  ];
  return {
    label: "the cross-wired pair of refinements, neither of which tracks what would erase the other's refutation",
    boundaries: () => {
      const bs = new BoundarySystem();
      bs.defineBoundary("X", {
        nativeRelations: ["P", "Q", "R", "A", "P2", "Q2", "R2", "A2"],
        handles: [structural("b"), contingent("w", "I(c)"), contingent("u", "I(c)")],
      });
      bs.defineBoundary("X1", { parents: ["X"], handleFilter: (h) => h.id !== "w" });
      bs.defineBoundary("X2", { parents: ["X"], handleFilter: (h) => h.id !== "w" });
      return bs;
    },
    steps: [
      ...familySteps(first, ""),
      ...familySteps(second, "2"),
      close("X", "close_x"),
      { kind: "incompatibility", boundary: "X", left: first.P("b"), right: first.A("w"), id: "inc" },
      { kind: "incompatibility", boundary: "X", left: second.P("b"), right: second.A("w"), id: "inc2" },
      observe("X", "-", first.R("w"), "rw"),
      observe("X", "+", first.R("u"), "ru"),
      observe("X", "-", second.R("w"), "rw2"),
      observe("X", "+", second.R("u"), "ru2"),
    ],
    alphabet: [
      ask("X", "X1", forall("x", "X", first.A("x")), "A", criterion(first, second)),
      ask("X", "X2", forall("x", "X", second.A("x")), "A2", criterion(second, first)),
      close("X1", "close_x1"),
      observe("X", "+", first.A("u"), "u_A"),
      withdraw("inc2"),
    ],
  };
}

/**
 * One seed per shape of the two-order reproductions. Every alphabet opens with the pair: the
 * request `r` (for the theorem shapes, the derivation) and the transition `t` whose order against it
 * matters. The other steps are of other kinds and fit the state: a closure, a further observation or
 * counterexample, a retraction or withdrawal, a theorem, a constraint. Three reproductions hold two
 * clearly different shapes and give two seeds each: the alias reproduction (the field law of `R`,
 * and the `Marked` alias on `B`), the theorem reproduction (the premise of a weakened theorem, and
 * the alias glued from the cells of a witnessed cover), and the closure reproduction (a closure
 * withdrawn, and the closure of `⊤_B` invalidated by a Declare). In the theorem seed the step that
 * changes `r`'s verdict is the premise, the alphabet's second step: the derivation that follows it
 * is no route of its own. Two seeds carry a second pair: the witness seed also refutes `A(u)` (its
 * third step against `r`), and the excision seed asks a second request on the incompatibility
 * (its third step) against the Withdraw (its fourth). Five seeds end in the same state in either
 * order and stay as controls: the meet on a default-kind handle, refused in either order, the three
 * theorems over a closure or a collapse, whose item turns Open in either order, and the cross-wired
 * pair of refinements, both admitted in either order.
 */
export function orderSeeds(): OrderSeed[] {
  return [
    fieldLaw(),
    aliasObserved(),
    theoremPremise(),
    coverGlue(),
    incompatibilityLater(),
    meetAbove(),
    meetKind(),
    topKind(),
    topKindMonotone(),
    witnessLost(),
    excisionLost(),
    closureWithdrawn(),
    topClosureInvalidated(),
    collapseWithdrawn(),
    refutationLost(),
    secondMeet(),
    crossWired(),
  ];
}
