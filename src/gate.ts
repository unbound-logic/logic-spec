/**
 * What the gate of RefineBoundary may read as settled, what may speak for a request, and what may
 * contest it (spec/core.md §2 item 7, CORE-23).
 *
 * A claimant can record theorems, declare refinement targets, close slots and bring items with its
 * request. So the gate reads Π(Σ, Q) as three programs, each within the next: EV, whose rules only the
 * evidence can make, Π′, and ALL. This file says which acts are the evidence's, what a check leaves
 * out, and which of the programs hold a rule instance. src/engine.ts builds the instances and takes the
 * fixpoint over them; the gate, the standing verdict and the revision obligation all read it there.
 */

import type { BoundarySystem } from "./boundary.ts";
import type { RuleName } from "./engine.ts";
import { collectBoundaryRefs, type Item } from "./syntax.ts";
import type { TransitionKind } from "./transitions.ts";

// ---------------------------------------------------------------- the acts of the evidence

/** A transition as the gate counts it. The withdrawal of a slot closure is one of its own, though the log gives it the kind of a closed domain's. */
export type ActKind = TransitionKind | "withdraw-slot-closure";

/** One act of a transition: a Declare holds one for each edit of the registry. */
export type Act = {
  readonly kind: ActKind;
  /** The boundaries the act names. An act that does not tell them counts as naming a refinement target. */
  readonly names?: readonly string[] | undefined;
};

/**
 * Which acts are the evidence's: always, only when they name no refinement target, or never. A kind of
 * transition that is not placed here does not compile.
 */
const EVIDENCE_ACTS: Readonly<Record<ActKind, "always" | "untargeted" | "never">> = {
  "observe-positive": "always",
  "observe-negative": "always",
  retract: "always",
  "constrain-incompatibility": "always",
  "constrain-collapse": "always",
  "withdraw-incompatibility": "always",
  "withdraw-collapse": "always",
  "witness-cover": "untargeted",
  "withdraw-cover": "untargeted",
  "close-domain": "untargeted",
  "withdraw-closure": "untargeted",
  "declare-boundary": "untargeted",
  "declare-disjointness": "untargeted",
  "declare-meet": "untargeted",
  "declare-cover": "untargeted",
  // mutation-equivalent next-line StringLiteral `"never"` -> `""`: isEvidenceAct is the one reader of the table, and it answers false for every value but "always" and "untargeted".
  "refine-boundary": "never",
  // mutation-equivalent next-line StringLiteral `"never"` -> `""`: isEvidenceAct is the one reader of the table, and it answers false for every value but "always" and "untargeted".
  "close-slot": "never",
  // mutation-equivalent next-line StringLiteral `"never"` -> `""`: isEvidenceAct is the one reader of the table, and it answers false for every value but "always" and "untargeted".
  "withdraw-slot-closure": "never",
  // mutation-equivalent next-line StringLiteral `"never"` -> `""`: isEvidenceAct is the one reader of the table, and it answers false for every value but "always" and "untargeted".
  "record-theorem": "never",
};

/** Whether `act` is the evidence's, when `targets` are the refinement targets. A kind the table does not hold is not. */
export function isEvidenceAct({ kind, names }: Act, targets: ReadonlySet<string>): boolean {
  switch (EVIDENCE_ACTS[kind]) {
    case "always":
      return true;
    case "untargeted":
      return names !== undefined && !names.some((b) => targets.has(b));
    default:
      return false;
  }
}

/** The kind under which the transition log enters an act. */
export function loggedKind({ kind }: Act): TransitionKind {
  return kind === "withdraw-slot-closure" ? "withdraw-closure" : kind;
}

// ---------------------------------------------------------------- what a check leaves out

/** The refinement targets of a check: every marked one, and the target of the request that is checked. */
export type Scope = {
  /** All of them. None is asked when a cover is judged, and neither a closure of one nor an act that names one is evidence. */
  readonly targets: ReadonlySet<string>;
  /** Those the evidence is read without: all but B and what lies above B. */
  readonly leftOut: ReadonlySet<string>;
};

/** The scope of a request from `from` to `to` on the registry `bounds`. */
export function scopeOf(bounds: BoundarySystem, from: string, to: string): Scope {
  const targets = new Set([...bounds.refinementTargets(), to]);
  return { targets, leftOut: new Set([...targets].filter((b) => !bounds.refines(from, b))) };
}

/** A refinement target of `scope` that `bounds` declares below more than one parent, or undefined when there is none. */
export function targetWithParents(bounds: BoundarySystem, { targets }: Scope): string | undefined {
  return [...targets].find((b) => bounds.declaredParents(b).length > 1);
}

/** Whether `item` names one of `boundaries`, at any depth. */
export const namesAny = (item: Item, boundaries: ReadonlySet<string>): boolean =>
  [...collectBoundaryRefs(item)].some((b) => boundaries.has(b));

// ---------------------------------------------------------------- the three programs

/** How many of the three programs hold a rule instance. EV ⊆ Π′ ⊆ ALL, so the number says which. */
export type Programs = 0 | 1 | 2 | 3;
export const NO_PROGRAM = 0;
/** ALL: the instance may contest a request. */
export const CONTESTS = 1;
/** Π′ and ALL: it may speak for one too. */
export const SPEAKS = 2;
/** EV, Π′ and ALL: it may settle a conflict too. */
export const SETTLES = 3;

// mutation-equivalent next-line EqualityOperator `x < y` -> `x <= y`: for equal x and y both branches give the same number.
export const least = (x: Programs, y: Programs): Programs => (x < y ? x : y);

/**
 * What a rule rests on beside its conclusion and its premises, by which CORE-23 places it:
 * - `nothing`: the rule is the calculus's own;
 * - `registry`: an order, a meet, a domain, a native relation or the reach of a constraint;
 * - `cover`: a cover it glues over;
 * - `closure`: a closure of the domain it enumerates;
 * - `stage`: the value of a reflection at a closed stage;
 * - `theorem`: a recorded theorem, which never settles.
 * A kind of rule that is not placed here does not compile.
 */
const RESTS_ON: Readonly<Record<RuleName, "nothing" | "registry" | "cover" | "closure" | "stage" | "theorem">> = {
  base: "nothing",
  "bottom-excl": "nothing",
  "struct-imposs": "nothing",
  flip: "nothing",
  "flip-elim": "nothing",
  "and-intro": "nothing",
  "and-elim-l": "nothing",
  "and-elim-r": "nothing",
  "and-excl-l": "nothing",
  "and-excl-r": "nothing",
  "or-excl": "nothing",
  "or-elim": "nothing",
  "counter-implies": "nothing",
  "imposs-excl": "nothing",
  "equiv-sym": "nothing",
  "equiv-trans": "nothing",
  down: "registry",
  mp: "registry",
  "forall-elim": "registry",
  "forall-counter": "registry",
  "exists-intro": "registry",
  incompat: "registry",
  "equiv-refl": "registry",
  congruence: "registry",
  "or-cover": "cover",
  "cover-glue": "cover",
  "forall-generic": "closure",
  "exists-excl": "closure",
  "refl-eval": "stage",
  theorem: "theorem",
};

/**
 * The most programs that can hold an instance of `rule`. `basis` are those in which what it rests on
 * counts; an instance that does not tell it, and one of a kind the table does not hold, may only contest.
 */
function mostOf(rule: RuleName, basis: Programs | undefined): Programs {
  switch (RESTS_ON[rule]) {
    case "nothing":
      return SETTLES;
    case "registry":
    case "cover":
    case "closure":
    case "stage":
      return basis ?? CONTESTS;
    case "theorem":
      return least(basis ?? CONTESTS, SPEAKS);
    default:
      return CONTESTS;
  }
}

/** The rows of an evaluation, a slot being `boundary * items + item`, by what CORE-23 asks of them. */
export type Rows = {
  /** Whether each boundary is a target that is left out. */
  readonly leftOut: readonly boolean[];
  /** Whether each item is an evidence item: one the evidence tracks, or a part of one. */
  readonly evidence: readonly boolean[];
  /**
   * Whether EV may read each item: an evidence item, or one that the query holds as, or as a part of, an item
   * that names no boundary left out, and that nothing or only theorems track.
   */
  readonly readable: readonly boolean[];
  /** Whether Σ tracks each item, or an item it is a part of; every other item is one of the query. */
  readonly tracked: readonly boolean[];
};

/**
 * The programs that hold an instance of `rule` that concludes on the slot `to` (CORE-23). `fixed` are the
 * slots of the premises it must have, `chosen` those of its choices of premises, undefined for an
 * alternative that names no row: EV wants every alternative.
 */
export function programsOf(
  { leftOut, evidence, readable, tracked }: Rows,
  rule: RuleName,
  basis: Programs | undefined,
  to: number,
  fixed: readonly number[],
  chosen: readonly (number | undefined)[],
): Programs {
  const items = tracked.length;
  const item = to % items;
  let held = mostOf(rule, basis);
  if (tracked[item] && fixed.some((s) => !tracked[s % items])) {
    // CORE-18: an item of the query supplies no record to an item Σ tracks. It may contest over one that
    // is no evidence item: only a theorem tracks that, or an act on a target left out or on an item that
    // names one.
    if (evidence[item]) {
      return NO_PROGRAM;
    }
    held = least(held, CONTESTS);
  }
  const isEvidence = (s: number | undefined): boolean =>
    // mutation-equivalent next-line ConditionalExpression `s !== undefined` -> `true`: an undefined slot reads readable[NaN], which is undefined, so the conjunction is not true for it either.
    s !== undefined && !leftOut[Math.floor(s / items)] && readable[s % items]! && (evidence[s % items]! || !evidence[item]);
  return [to, ...fixed, ...chosen].every(isEvidence) ? held : least(held, SPEAKS);
}

/**
 * The instances of a recorded theorem, each with the programs in which its grounds count. `required` are
 * the grounds that the theorem requires, `introduced` the reflections and the identities that its own
 * derivation introduced: those are grounds of what speaks for a request, and what contests one does without
 * them.
 */
export function theoremInstances<Ground>(
  required: readonly Ground[],
  introduced: readonly Ground[],
): readonly { readonly grounds: readonly Ground[]; readonly basis: Programs }[] {
  return introduced.length === 0
    ? [{ grounds: required, basis: SPEAKS }]
    : [
        { grounds: required, basis: CONTESTS },
        { grounds: [...required, ...introduced], basis: SPEAKS },
      ];
}

// ---------------------------------------------------------------- the value of a reflection

/** The records of a slot in one reading of a stage, and whether the one that a reflection names is Live. */
export type Judged = { readonly plus: boolean; readonly minus: boolean; readonly live: boolean };

/** A reflection's value, with the programs that hold it. */
export type ReflectionValue = { readonly polarity: "+" | "-"; readonly programs: Programs };

/**
 * The values of a reflection at its closed stage, read in the three sets of that stage: what is settled
 * there, what is certain and what is possible (CORE-23). `status` is the status the reflection names, if
 * it names one. While no act of the evidence has closed the stage (`closed`), a value only contests.
 */
export function reflectionValues(
  status: "Open" | "Grounded" | "Excluded" | "Collision" | undefined,
  { settled, certain, possible }: { readonly settled: Judged; readonly certain: Judged; readonly possible: Judged },
  closed: boolean,
): readonly ReflectionValue[] {
  /** Whether the judgment holds, and whether it may, when the records lie anywhere between `low` and what is possible. */
  const between = (low: Judged): { readonly sure: boolean; readonly may: boolean } => {
    if (status === undefined) {
      return { sure: low.live, may: possible.live };
    }
    const plus = status === "Grounded" || status === "Collision";
    const minus = status === "Excluded" || status === "Collision";
    const may = (plus ? possible.plus : !low.plus) && (minus ? possible.minus : !low.minus);
    return { sure: may && low.plus === possible.plus && low.minus === possible.minus, may };
  };
  const { sure, may } = between(settled);
  const most = closed ? SETTLES : CONTESTS;
  const positive = sure ? SETTLES : between(certain).sure ? SPEAKS : may ? CONTESTS : NO_PROGRAM;
  const negative = !may ? SETTLES : sure ? NO_PROGRAM : CONTESTS;
  return [
    { polarity: "+", programs: least(positive, most) },
    { polarity: "-", programs: least(negative, most) },
  ];
}
