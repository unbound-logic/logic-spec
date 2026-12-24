/**
 * The outcome record of the guard inventory (design K8, §10.1): for every guard of `GUARD_IDS`, how
 * an order or a later transition can affect what it admitted. The record is total over `GuardId`, so
 * the typecheck refuses a guard with no outcome and an outcome for no guard.
 *
 * This is the first classification. It does not prove a classification right: the pair checks do
 * within their bounds, and review beyond them. `offTransitionPath` is the exception, which the AST
 * test of `test/guard-inventory.test.ts` checks whole.
 */
import type { GuardId } from "../../src/guards.ts";

/** Why a guard's verdict on an admitted transition cannot change. */
export type UnaffectedArgument =
  // The guard reads no part of Σ: only the request, constants such as ⊥_B, or what the request's own
  // code did while the call ran.
  | "readsRequestOnly"
  // The guard belongs to evaluation (item 14) or a query, which is recomputed on every state.
  | "recomputedEachState"
  // Every part of Σ the guard reads only grows under every transition of the pair alphabet, and a
  // pass stays a pass as it grows. A flip under an open row's transition is allowed only for the
  // guards listed under that row in OPEN_ROWS.
  | "monotone"
  // The guard reads only the set of spent identifiers, which only grows (F3): the transition spends
  // its own identifier, and no later transition can spend it again.
  | "spentIdentifier"
  // A later transition that would break the pass is itself refused, by this guard or its
  // counterpart, in either order (core:80, core:101).
  | "refusedInEitherOrder"
  // No input reaches the guard: it reports a kernel fault.
  | "internalInvariant";

export type Outcome =
  | { readonly kind: "replayed" }
  | {
      readonly kind: "credited";
      readonly mechanism: "standing" | "revision" | "refinementObligation" | "coverWitness" | "theoremDependency" | "collision";
    }
  | {
      readonly kind: "byIntent";
      readonly cell: "G11" | "G12" | "G25" | "G29" | "G44a" | "G44d" | "MT7-2" | "MT7-3" | "MT7-4" | "MT7-5";
    }
  | { readonly kind: "unaffected"; readonly argument: UnaffectedArgument }
  | { readonly kind: "offTransitionPath" };

const replayed: Outcome = { kind: "replayed" };
const offTransitionPath: Outcome = { kind: "offTransitionPath" };
const unaffected = (argument: UnaffectedArgument): Outcome => ({ kind: "unaffected", argument });
const credited = (mechanism: Extract<Outcome, { kind: "credited" }>["mechanism"]): Outcome => ({
  kind: "credited",
  mechanism,
});

export const GUARD_OUTCOMES: Record<GuardId, Outcome> = {
  G01: unaffected("monotone"), // 𝔅(Σ) only grows: defineMeet replaces a meet, never a boundary.
  G02: unaffected("monotone"), // as G01, for the boundaries of a required cover.
  G03: unaffected("spentIdentifier"),
  G04: unaffected("readsRequestOnly"), // ⊥_B is a constant.
  G05: unaffected("monotone"), // Dom(B) only grows, and only for ⊤_B (F1).
  G06: unaffected("monotone"), // I_B is fixed with B's declaration (F1).
  G07: unaffected("readsRequestOnly"),
  G08: replayed,
  G09: replayed,
  G10: replayed,
  G13: replayed,
  G14: replayed,
  G16: replayed,
  G16k: replayed,
  G17b: replayed,
  G17c: replayed,
  G18: replayed,
  G19: unaffected("monotone"), // Dom(⊤_B) only grows.
  G20: unaffected("monotone"), // refinements only grow, except under T7c′: OPEN_ROWS.
  G21: credited("coverWitness"), // validity is judged against the current system (core:101).
  G22: unaffected("monotone"), // D ≠ ⊥_B reads the request; 𝔅(Σ) only grows.
  G25: { kind: "byIntent", cell: "G25" },
  G26: unaffected("monotone"), // a parent's kinds are fixed with its declaration.
  G27: unaffected("refusedInEitherOrder"),
  G28: unaffected("refusedInEitherOrder"),
  G29: { kind: "byIntent", cell: "G29" },
  G30: unaffected("monotone"), // reads the edits of the Declare itself and the mode, which is fixed.
  G32: unaffected("monotone"), // Dom(⊤_B) only grows.
  G33: unaffected("readsRequestOnly"), // B ≠ ⊥_B and the item ⊥.
  G34: unaffected("readsRequestOnly"), // the rules the derivation uses.
  G35: unaffected("monotone"), // 𝔅(Σ) only grows.
  G36: credited("theoremDependency"),
  G37: credited("theoremDependency"),
  G38: credited("theoremDependency"),
  G41: unaffected("monotone"), // refinements only grow, except under T7c′: OPEN_ROWS.
  G42: credited("theoremDependency"),
  G43: unaffected("monotone"), // registered meets only grow, except under T7c′: OPEN_ROWS.
  G44a: { kind: "byIntent", cell: "G44a" },
  G44b: offTransitionPath,
  G44c: offTransitionPath,
  G44d: { kind: "byIntent", cell: "G44d" },
  G44e: offTransitionPath,
  G45: replayed,
  G46: replayed,
  G47: unaffected("monotone"), // a boundary's native relations are fixed with its declaration.
  G48: offTransitionPath,
  G49: offTransitionPath,
  G50: unaffected("readsRequestOnly"), // the parents named, against the constant ⊥_B.
  G51: unaffected("readsRequestOnly"), // the cells named, against the constant ⊥_B.
  G52: unaffected("recomputedEachState"), // a query of the current covers.
  G53: unaffected("recomputedEachState"), // limits of evaluation and cover closure.
  G54: unaffected("internalInvariant"),
  G55: unaffected("readsRequestOnly"), // the proof tree alone.
  G56: unaffected("monotone"), // domains only grow, and a handle keeps its criterion.
  G57: unaffected("monotone"), // the checks of recordTheorem, as G02, G32 and G35 (G03 and G33 also apply).
  G58: unaffected("monotone"), // the mode is fixed with the inquiry.
  G59: unaffected("readsRequestOnly"), // the boundary named, against the constant ⊥_B.
  G60: unaffected("recomputedEachState"), // a query of the archived stages.
  G61: replayed,
  G62: unaffected("readsRequestOnly"),
  G63: replayed,
  // The policy is fixed with Σ₀, and a meet replacement is the only kind whose holding reads Σ (the
  // pair's registered meet): once a pair has a meet, every other meet for it is a replacement, which
  // no role holds, so it is refused in either order.
  G64: unaffected("refusedInEitherOrder"),
  G65: unaffected("monotone"), // the target mark, set when the target is declared and never cleared.
  G66: unaffected("readsRequestOnly"), // the arguments alone, before any state is read.
  G67: unaffected("monotone"), // D ≠ ⊥_B reads the request; 𝔅(Σ) only grows.
  G68: unaffected("readsRequestOnly"), // the shape of u against the D named.
  G69: unaffected("monotone"), // as G01.
  // The target mark and its parent are fixed at declaration, and the record of admitted refinements
  // only grows; the guard reads no entry's standing (slot closure, rule 3).
  G70: unaffected("monotone"),
  G72: unaffected("monotone"), // the edits behind the registry's state, which every transition only adds to; restore is no transition.
  G73: unaffected("readsRequestOnly"), // what the request's own handle filter did to the registry while the call ran.
};

/**
 * Open rows of the design review ledger whose transition may flip a guard that `GUARD_OUTCOMES`
 * classifies otherwise. An overlay applies only in pairs that hold its transition, and only to the
 * guards it lists; a guard joins a list only with a fact line of the row.
 */
export const OPEN_ROWS: Record<"kernel-meet-replacement", { readonly transition: "T7c′"; readonly guards: readonly GuardId[] }> = {
  // G31 (cover Axiom 1 by Declare) has no site of its own: its sites are G20's and G21's.
  "kernel-meet-replacement": { transition: "T7c′", guards: ["G20", "G41", "G43"] },
};
