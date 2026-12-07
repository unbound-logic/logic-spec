import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation, type DerivationResult, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { and, atom, bottom, flip, implies, itemKey, or, refl } from "../src/syntax.ts";

// audit-mt8a-statement (repro-retract-state-all-live, repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-strong-negation-is-flip, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal): what MT-8a says about `UL-Minimal` and `UL-Intuitionistic`, read on
// the kernel (metatheory.md MT-8a; core.md §4 item 13). repro-retract-state-all-live, repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-strong-negation-is-flip, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal are the reproductions R1–R6 of the
// review of MT-8a, under which names `ULFormal.ND.Examples` and `test/formal/lean-pi.ts` evaluate them.

const S = atom("S");
const P = atom("P");
const Q = atom("Q");
const Z = atom("MoonIsCheese");
const BOT = bottom();

/** A verdict as `B ⊩± item`, or the refusal's violation. */
function verdict(r: DerivationResult): string {
  return r.ok ? `${r.boundary} ⊩${r.polarity} ${itemKey(r.item)}` : r.violation;
}

function boundaries(...ids: readonly string[]): BoundarySystem {
  const b = new BoundarySystem();
  for (const id of ids) {
    b.defineBoundary(id);
  }
  return b;
}

/** `S → S` on `B`, closed: `implies-intro` discharging `assume S`. */
const tautology: ProofNode = {
  kind: "implies-intro",
  boundary: "B",
  assumptionId: "a",
  antecedent: S,
  body: { kind: "assume", assumptionId: "a", boundary: "B" },
};

const assumeH: ProofNode = { kind: "assume", assumptionId: "h", boundary: "B" };

/** `⊥ → MoonIsCheese` on `B`: `implies-intro` over `ex-falso-bottom` on the assumption `⊥`. */
const exFalso: ProofNode = {
  kind: "implies-intro",
  boundary: "B",
  assumptionId: "a",
  antecedent: BOT,
  body: { kind: "ex-falso-bottom", bottomProof: { kind: "assume", assumptionId: "a", boundary: "B" }, target: Z },
};

function test_mt8a_part_one_holds_whatever_the_history(): void {
  // repro-retract-state-all-live: a state with a Retract, which UL-Minimal's closure conditions forbid, still has No-Gluts,
  // and in it every present record is Live, the Scoped Cut conclusion +Q among them.
  const b = boundaries("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w_p");
  e.observePositive("B", implies(P, Q), "w_pq");
  e.observeNegative("B", S, "w_s");
  e.retract("w_p");
  e.observePositive("B", P, "w_p2");
  const snap = e.evaluate();
  assert.equal(snap.isCollisionFree(), true);
  const present: string[] = [];
  for (const boundary of b.nonEmptyBoundaries()) {
    for (const item of snap.universe()) {
      for (const polarity of ["+", "-"] as const) {
        const authority = snap.authorityOf(boundary, polarity, item);
        if (authority !== null) {
          present.push(`${boundary} ${polarity}${itemKey(item)} ${authority}`);
        }
      }
    }
  }
  assert.ok(present.length >= 4, present.join("; "));
  assert.deepEqual(present.filter((r) => !r.endsWith(" Live")), []);
  assert.equal(snap.authorityOf("B", "+", Q), "Live");
  // The checker's UL-Minimal mode keeps CORE-13's closure conditions: it refuses the state.
  const ground: ProofNode = { kind: "live-ground", boundary: "B", polarity: "+", item: Q };
  assert.equal(verdict(verifyDerivation(e, ground, "UL-Minimal")), "mode-precondition");
  assert.equal(verdict(verifyDerivation(e, ground, "UL-Core")), "B ⊩+ Q()");
}

function test_mt8a_cut_needs_a_known_overlap(): void {
  // repro-cut-needs-known-overlap: under No-Gluts every ground is Live, yet a Cut across disjoint boundaries, or across
  // boundaries whose overlap is unknown, is refused; across a declared meet it is accepted.
  const b = boundaries("L", "M", "N", "K");
  b.declareDisjoint("L", "M");
  b.defineBoundary("LK", { parents: ["L", "K"] });
  b.defineMeet("L", "K", "LK");
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("L", P, "w_p");
  for (const boundary of ["M", "N", "K"]) {
    e.observePositive(boundary, implies(P, Q), `w_pq_${boundary}`);
  }
  assert.equal(e.evaluate().isCollisionFree(), true);
  const cut = (other: string): ProofNode => ({
    kind: "implies-elim",
    premise: { kind: "live-ground", boundary: "L", polarity: "+", item: P },
    conditional: { kind: "live-ground", boundary: other, polarity: "+", item: implies(P, Q) },
  });
  assert.equal(verdict(verifyDerivation(e, cut("M"), "UL-Minimal")), "disjoint-meet");
  assert.equal(verdict(verifyDerivation(e, cut("N"), "UL-Minimal")), "unknown-meet");
  assert.equal(verdict(verifyDerivation(e, cut("K"), "UL-Minimal")), "LK ⊩+ Q()");
}

function test_mt8a_reflection_decides_excluded_middle(): void {
  // repro-refl-intro-excluded-middle: refl-intro decides a reflection, so UL-Minimal derives R ∨ ~R and ((R → ⊥) → ⊥) → R for a
  // reflection R; and P ∨ ~P from a Live ground +P, which names P.
  const e = new InquiryEngine(boundaries("B"), { monotoneOnly: true });
  e.observePositive("B", S, "w_s");
  e.observePositive("B", atom("Tick"), "w_t");
  const decidedNo = refl(0, "B", "+", S, 0);
  const decidedYes = refl(0, "B", "+", S, 1);
  const lemNo: ProofNode = {
    kind: "or-intro",
    side: "right",
    other: decidedNo,
    witness: { kind: "flip-intro", inner: { kind: "refl-intro", boundary: "B", reflItem: decidedNo } },
  };
  const lemYes: ProofNode = {
    kind: "or-intro",
    side: "left",
    other: flip(decidedYes),
    witness: { kind: "refl-intro", boundary: "B", reflItem: decidedYes },
  };
  const dne: ProofNode = {
    kind: "implies-intro",
    boundary: "B",
    assumptionId: "h",
    antecedent: implies(implies(decidedYes, BOT), BOT),
    body: { kind: "refl-intro", boundary: "B", reflItem: decidedYes },
  };
  for (const [proof, conclusion] of [
    [lemNo, or(decidedNo, flip(decidedNo))],
    [lemYes, or(decidedYes, flip(decidedYes))],
    [dne, implies(implies(implies(decidedYes, BOT), BOT), decidedYes)],
  ] as const) {
    assert.equal(verdict(verifyDerivation(e, proof, "UL-Minimal")), `B ⊩+ ${itemKey(conclusion)}`);
  }
  e.observePositive("B", P, "w_p");
  const pLem: ProofNode = {
    kind: "or-intro",
    side: "left",
    other: flip(P),
    witness: { kind: "live-ground", boundary: "B", polarity: "+", item: P },
  };
  assert.equal(verdict(verifyDerivation(e, pLem, "UL-Minimal")), `B ⊩+ ${itemKey(or(P, flip(P)))}`);
}

function test_mt8a_strong_negation_is_a_polarity_flip(): void {
  // repro-strong-negation-is-flip: ~ flips the polarity of a judgment and has no rule for the exclusion of a compound; that
  // exclusion reaches the checker only as a Live ground of Π(Σ).
  const e = new InquiryEngine(boundaries("B"), { monotoneOnly: true });
  e.observePositive("B", S, "w_s");
  const flipBack: ProofNode = {
    kind: "implies-intro",
    boundary: "B",
    assumptionId: "h",
    antecedent: flip(P),
    body: { kind: "flip-intro", inner: { kind: "flip-elim", inner: assumeH } },
  };
  assert.equal(verdict(verifyDerivation(e, flipBack, "UL-Minimal")), `B ⊩+ ${itemKey(implies(flip(P), flip(P)))}`);
  const toConjunction: ProofNode = {
    kind: "implies-intro",
    boundary: "B",
    assumptionId: "h",
    antecedent: flip(P),
    body: { kind: "flip-intro", inner: { kind: "and-elim", side: "left", pair: { kind: "flip-elim", inner: assumeH } } },
  };
  assert.equal(verdict(verifyDerivation(e, toConjunction, "UL-Minimal")), "type-mismatch");
  e.observeNegative("B", P, "w_np");
  const fromGround: ProofNode = { kind: "flip-intro", inner: { kind: "live-ground", boundary: "B", polarity: "-", item: and(P, Q) } };
  assert.equal(verdict(verifyDerivation(e, fromGround, "UL-Minimal")), `B ⊩+ ${itemKey(flip(and(P, Q)))}`);
}

function test_mt8a_closed_bottom_under_no_gluts(): void {
  // repro-closed-bottom-under-no-gluts: with only +((S → S) → ⊥) observed, No-Gluts holds and no +⊥ record is present, yet
  // UL-Minimal derives a closed B ⊩⁺ ⊥, and UL-Intuitionistic applies ⊥E to it. Neither is admitted.
  const e = new InquiryEngine(boundaries("B"), { monotoneOnly: true });
  e.observePositive("B", implies(implies(S, S), BOT), "w_k");
  const snap = e.evaluate([implies(S, S)]);
  assert.equal(snap.isCollisionFree(), true);
  assert.equal(snap.hasRecord("B", "+", BOT), false);
  const closedBottom: ProofNode = {
    kind: "implies-elim",
    premise: tautology,
    conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(implies(S, S), BOT) },
  };
  const explosion: ProofNode = { kind: "ex-falso-bottom", bottomProof: closedBottom, target: Z };
  assert.equal(verdict(verifyDerivation(e, closedBottom, "UL-Minimal")), "B ⊩+ ⊥");
  assert.equal(verdict(verifyDerivation(e, explosion, "UL-Intuitionistic")), "B ⊩+ MoonIsCheese()");
  const stage = e.stage;
  assert.equal(verdict(admitVerifiedDerivation(e, explosion, "t_boom", "UL-Intuitionistic")), "mode-only-rule");
  assert.equal(verdict(admitVerifiedDerivation(e, closedBottom, "t_bot", "UL-Minimal")), "unrecordable-theorem");
  assert.equal(e.stage, stage);
}

function test_ul_minimal_is_not_closed_under_admission(): void {
  // repro-closed-bottom-under-no-gluts, second part: a theorem that UL-Minimal admits can collide with an observation, after which
  // the state no longer meets UL-Minimal's closure conditions.
  const e = new InquiryEngine(boundaries("B"), { monotoneOnly: true });
  e.observeNegative("B", implies(S, S), "w_n");
  assert.equal(e.evaluate().isCollisionFree(), true);
  assert.equal(verdict(admitVerifiedDerivation(e, tautology, "t_taut", "UL-Minimal")), `B ⊩+ ${itemKey(implies(S, S))}`);
  assert.equal(e.evaluate().isCollisionFree(), false);
  assert.equal(verdict(verifyDerivation(e, tautology, "UL-Minimal")), "mode-precondition");
}

function test_mt8a_ex_falso_separates_minimal_from_intuitionistic(): void {
  // repro-ex-falso-separates-minimal: on a state where no ground names MoonIsCheese, ⊥ → MoonIsCheese is refused without ⊥E and
  // accepted with it, and never admitted.
  const e = new InquiryEngine(boundaries("B"), { monotoneOnly: true });
  assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Minimal")), "ex-falso-disallowed");
  assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Core")), "ex-falso-disallowed");
  assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Intuitionistic")), `B ⊩+ ${itemKey(implies(BOT, Z))}`);
  assert.equal(verdict(admitVerifiedDerivation(e, exFalso, "t_efq", "UL-Intuitionistic")), "mode-only-rule");
}

test("MT-8a part 1 holds whatever the history (repro-retract-state-all-live)", test_mt8a_part_one_holds_whatever_the_history);
test("MT-8a: a Cut needs a known overlap (repro-cut-needs-known-overlap)", test_mt8a_cut_needs_a_known_overlap);
test("MT-8a: a reflection decides excluded middle (repro-refl-intro-excluded-middle)", test_mt8a_reflection_decides_excluded_middle);
test("MT-8a: strong negation is a polarity flip (repro-strong-negation-is-flip)", test_mt8a_strong_negation_is_a_polarity_flip);
test("MT-8a: a closed ⊥ under No-Gluts (repro-closed-bottom-under-no-gluts)", test_mt8a_closed_bottom_under_no_gluts);
test("UL-Minimal is not closed under admission (repro-closed-bottom-under-no-gluts)", test_ul_minimal_is_not_closed_under_admission);
test("MT-8a: ⊥E separates UL-Minimal from UL-Intuitionistic (repro-ex-falso-separates-minimal)", test_mt8a_ex_falso_separates_minimal_from_intuitionistic);
