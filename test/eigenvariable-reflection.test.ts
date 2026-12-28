import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation, type DeductionMode, type DerivationResult, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { guardOf } from "../src/guards.ts";
import { and, atom, equiv, exists, flip, forall, itemKey, refl, reflStatus, type Item } from "../src/syntax.ts";

// audit-eigenvariable-reflection (review of 2026-11-30, F-1): a reflection value is read from a frozen
// stage, where an eigenvariable or witness variable has no record, so it is the value of a handle
// absent there. No instance need share it, and ∀I or ∃E that read it generalise a false fact over
// every handle of the domain. refl-intro and live-ground refuse an item in which a variable in scope
// occurs inside a reflection, and no variable or unregistered handle enters Σ through a theorem.

const MODES: readonly DeductionMode[] = ["UL-Core", "UL-Minimal", "UL-Intuitionistic"];

const P = (h: string): Item => atom("P", [{ role: "r", handle: h }]);
const Q = atom("Q");
const R = atom("R");
/** Refl_0@Σ1(B ⊩+ P(h)). */
const reflP = (h: string): Item => refl(0, "B", "+", P(h), 1);
/** Refl_0@Σ1(B : P(h) == Open). */
const openP = (h: string): Item => reflStatus(0, 1, "B", P(h), "Open");
/** Refl_1@Σ2(B ⊩- Refl_0@Σ1(B ⊩+ P(h))), which needs Σ_2 frozen. */
const nested = (h: string): Item => refl(1, "B", "-", reflP(h), 2);

/**
 * B admits the handle a and the native relations P and R. P(a) is observed at stage 1 and Q at stage
 * 2, so Σ_1 is frozen: there Refl_0@Σ1(B ⊩+ P(a)) holds, and a reflection on P of any handle without
 * a record takes the value -.
 */
function frozen(options: { readonly monotoneOnly?: boolean; readonly close?: boolean } = {}): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P", "R"], handles: [{ id: "a", criterion: "I(a)", kind: "structural" }] });
  const e = new InquiryEngine(b, { monotoneOnly: options.monotoneOnly ?? true });
  e.observePositive("B", P("a"), "w1");
  if (options.close === true) {
    e.closeDomain("B", "closeB");
  }
  e.observePositive("B", Q, "w2");
  return e;
}

/** The frozen engine with a third stage, so Σ_2 is frozen too. */
function deep(): InquiryEngine {
  const e = frozen();
  e.observePositive("B", atom("S"), "w3");
  return e;
}

/** ∀(x : B) templateBody(x) by forall-intro with eigenvariable alpha. */
function overB(templateBody: (h: string) => Item, body: ProofNode): ProofNode {
  return { kind: "forall-intro", boundary: "B", variable: "x", domain: "B", eigenvar: "alpha", templateBody: templateBody("x"), body };
}

const reflIntro = (reflItem: Item): ProofNode => ({ kind: "refl-intro", boundary: "B", reflItem });
const flipIntro = (inner: ProofNode): ProofNode => ({ kind: "flip-intro", inner });
const flipElim = (inner: ProofNode): ProofNode => ({ kind: "flip-elim", inner });
const instance = (universal: ProofNode, term: string): ProofNode => ({ kind: "forall-elim", universal, term });
const ground = (item: Item, polarity: "+" | "-" = "+"): ProofNode => ({ kind: "live-ground", boundary: "B", polarity, item });

/** ∃(x : B) P(x) from the Live P(a), eliminated with witness variable w into body. */
function fromWitness(body: ProofNode): ProofNode {
  return {
    kind: "exists-elim",
    existential: { kind: "exists-intro", witnessTerm: "a", variable: "x", domain: "B", templateBody: P("x"), witnessProof: ground(P("a")) },
    witnessVar: "w",
    assumptionId: "h",
    body,
  };
}

/** ∃(x : B) templateBody(x) from the witness variable w, whose instance `proof` proves. */
function someW(templateBody: (h: string) => Item, proof: ProofNode): ProofNode {
  return { kind: "exists-intro", witnessTerm: "w", variable: "x", domain: "B", templateBody: templateBody("x"), witnessProof: proof };
}

/** ∃(x : B) (P(x) ∧ ~Refl_0@Σ1(B ⊩+ P(x))) from the witness w, whose second conjunct `second` proves. */
function glutBody(second: ProofNode): ProofNode {
  return {
    kind: "exists-intro",
    witnessTerm: "w",
    variable: "x",
    domain: "B",
    templateBody: and(P("x"), flip(reflP("x"))),
    witnessProof: { kind: "and-intro", left: { kind: "assume", assumptionId: "h", boundary: "B" }, right: second },
  };
}

const outcome = (res: DerivationResult): string => (res.ok ? "accepted" : res.violation);

// The attacks of the review: each, if accepted, gives a theorem from no premises that collides with
// the structural reflection value at a.
const ATTACKS: readonly { readonly name: string; readonly close?: boolean; readonly proof: ProofNode }[] = [
  { name: "A: ~Refl(P(alpha)) by refl-intro, instantiated at a", proof: flipElim(instance(overB((h) => flip(reflP(h)), flipIntro(reflIntro(reflP("alpha")))), "a")) },
  { name: "A2: the universal ∀x ~Refl(P(x)) alone", proof: overB((h) => flip(reflP(h)), flipIntro(reflIntro(reflP("alpha")))) },
  { name: "B: Refl(P(alpha)) == Open, instantiated at a", proof: instance(overB(openP, reflIntro(openP("alpha"))), "a") },
  { name: "C: a glut existential by refl-intro on w", proof: fromWitness(glutBody(flipIntro(reflIntro(reflP("w"))))) },
  { name: "D: the glut existential on a closed domain", close: true, proof: fromWitness(glutBody(flipIntro(reflIntro(reflP("w"))))) },
  { name: "L1: live-ground ~Refl(P(alpha))", proof: flipElim(instance(overB((h) => flip(reflP(h)), ground(flip(reflP("alpha")))), "a")) },
  { name: "L2: live-ground -Refl(P(alpha)), flipped", proof: overB((h) => flip(reflP(h)), flipIntro(ground(reflP("alpha"), "-"))) },
  { name: "L3: live-ground Refl(P(alpha)) == Open", proof: instance(overB(openP, ground(openP("alpha"))), "a") },
  { name: "L4: live-ground -(Refl(P(alpha)) ∧ Q)", proof: flipElim(instance(overB((h) => flip(and(reflP(h), Q)), flipIntro(ground(and(reflP("alpha"), Q), "-"))), "a")) },
  { name: "L5: live-ground ~Refl(P(w)) in ∃E on a closed domain", close: true, proof: fromWitness(glutBody(ground(flip(reflP("w"))))) },
];

function test_refl_intro_refuses_a_reflection_naming_a_scoped_variable(): void {
  // The review's recipe (A), its status form (B) and a nested reflection, in every mode.
  for (const mode of MODES) {
    const e = deep();
    assert.equal(outcome(verifyDerivation(e, overB((h) => flip(reflP(h)), flipIntro(reflIntro(reflP("alpha")))), mode)), "inadmissible-term", `A, ${mode}`);
    assert.equal(outcome(verifyDerivation(e, overB(openP, reflIntro(openP("alpha"))), mode)), "inadmissible-term", `B, ${mode}`);
    assert.equal(outcome(verifyDerivation(e, overB(nested, reflIntro(nested("alpha"))), mode)), "inadmissible-term", `nested, ${mode}`);
  }
  // The witness variable of ∃E (C, and D on a closed domain).
  assert.equal(outcome(verifyDerivation(frozen(), fromWitness(glutBody(flipIntro(reflIntro(reflP("w"))))), "UL-Minimal")), "inadmissible-term", "C");
  assert.equal(outcome(verifyDerivation(frozen({ close: true }), fromWitness(glutBody(flipIntro(reflIntro(reflP("w"))))), "UL-Minimal")), "inadmissible-term", "D");
  // Its status and nested forms.
  for (const [name, body] of [
    ["∃E status", someW(openP, reflIntro(openP("w")))],
    ["∃E nested", someW(nested, reflIntro(nested("w")))],
  ] as const) {
    const res = verifyDerivation(deep(), fromWitness(body), "UL-Minimal");
    assert.ok(!res.ok && res.violation === "inadmissible-term" && res.reason.includes('refl-intro cannot evaluate'), name);
  }

  // Outside any scope the same reflections keep their values: the refusal is the scope's.
  const e = frozen();
  const free = verifyDerivation(e, reflIntro(reflP("alpha")), "UL-Minimal");
  assert.equal(free.ok && free.polarity, "-");
  const honest = verifyDerivation(e, reflIntro(reflP("a")), "UL-Minimal");
  assert.equal(honest.ok && honest.polarity, "+");
}

function test_live_ground_refuses_a_reflection_naming_a_scoped_variable(): void {
  // The snapshot values every reflection in its universe, so live-ground reached the same value
  // without refl-intro (L1–L5 of the review).
  for (const attack of ATTACKS.filter((a) => a.name.startsWith("L"))) {
    const res = verifyDerivation(frozen({ close: attack.close ?? false }), attack.proof, "UL-Minimal");
    assert.equal(outcome(res), "inadmissible-term", attack.name);
    assert.ok(!res.ok && res.reason.includes("live-ground"), `${attack.name}: refused by live-ground`);
  }
  // The nested form under ∀I, and the status and nested forms under ∃E.
  const forms: readonly (readonly [string, ProofNode])[] = [
    ["∀I nested", overB(nested, ground(nested("alpha")))],
    ["∃E status", fromWitness(someW(openP, ground(openP("w"))))],
    ["∃E nested", fromWitness(someW(nested, ground(nested("w"))))],
  ];
  for (const [name, proof] of forms) {
    const res = verifyDerivation(deep(), proof, "UL-Minimal");
    assert.equal(outcome(res), "inadmissible-term", name);
    assert.ok(!res.ok && res.reason.includes("live-ground"), `${name}: refused by live-ground`);
  }
  // Outside any scope the cited item is a Live ground.
  assert.equal(outcome(verifyDerivation(frozen(), ground(flip(reflP("alpha"))), "UL-Minimal")), "accepted");
}

function test_schematic_proofs_keep_concrete_reflections_and_reflection_free_grounds(): void {
  // A reflection on a concrete handle inside a ∀I body has one value for every instance.
  const e = frozen();
  const concrete = overB(() => and(Q, reflP("a")), { kind: "and-intro", left: ground(Q), right: reflIntro(reflP("a")) });
  const res = admitVerifiedDerivation(e, concrete, "thm_concrete", "UL-Minimal");
  assert.equal(outcome(res), "accepted");
  assert.equal(e.evaluate([forall("x", "B", and(Q, reflP("a")))]).isCollisionFree(), true);

  // A ground with no reflection may name the eigenvariable: what Σ records of P(alpha) it records
  // of every instance (case F of the review).
  const f = frozen();
  f.observeNegative("B", R, "wr");
  const parametric = verifyDerivation(f, overB((h) => flip(and(P(h), R)), ground(flip(and(P("alpha"), R)))), "UL-Minimal");
  assert.equal(outcome(parametric), "accepted");
  assert.equal(parametric.ok && itemKey(parametric.item), itemKey(forall("x", "B", flip(and(P("x"), R)))));

  // A handle declared after the reflected stage has no record there, so its reflection is -.
  const g = frozen();
  g.boundaries.defineBoundary("B2", { nativeRelations: ["P"], handles: [{ id: "n", criterion: "I(n)", kind: "structural" }] });
  g.observePositive("B2", P("n"), "wn");
  const later = verifyDerivation(g, reflIntro(refl(0, TOP_BOUNDARY, "+", P("n"), 1)), "UL-Minimal");
  assert.equal(later.ok && later.polarity, "-");
}

function test_reflection_attacks_leave_ul_minimal_collision_free(): void {
  // Each attack of the review is refused in UL-Minimal and records nothing, so No-Gluts holds and
  // UL-Minimal stays available: an honest proof is still verified and admitted afterwards.
  for (const attack of ATTACKS) {
    const e = frozen({ close: attack.close ?? false });
    const stage = e.stage;
    const res = admitVerifiedDerivation(e, attack.proof, "thm_attack", "UL-Minimal");
    assert.equal(res.ok, false, attack.name);
    assert.equal(e.stage, stage, `${attack.name}: nothing recorded`);
    const probes = [reflP("a"), flip(reflP("a")), openP("a"), and(reflP("a"), Q), exists("x", "B", and(P("x"), flip(reflP("x"))))];
    assert.equal(e.evaluate(probes).isCollisionFree(), true, `${attack.name}: no collision`);
    const honest = admitVerifiedDerivation(e, reflIntro(reflP("a")), "thm_honest", "UL-Minimal");
    assert.equal(honest.ok && honest.polarity, "+", `${attack.name}: UL-Minimal still holds`);
    assert.equal(e.evaluate(probes).isCollisionFree(), true, `${attack.name}: no collision after the honest theorem`);
  }
}

function test_the_witness_variable_escapes_into_no_required_ground(): void {
  // γ stands for no handle outside its box: a ground naming it is refused like a conclusion naming
  // it, also when the ground holds no reflection.
  const e = frozen();
  e.observeNegative("B", R, "wr");
  const viaGround: ProofNode = fromWitness({
    kind: "exists-intro",
    witnessTerm: "w",
    variable: "x",
    domain: "B",
    templateBody: flip(and(P("x"), R)),
    witnessProof: ground(flip(and(P("w"), R))),
  });
  const res = verifyDerivation(e, viaGround, "UL-Minimal");
  assert.equal(outcome(res), "eigenvariable-escape");
  assert.ok(!res.ok && res.reason.includes("required ground"), "the reason names the ground");
  // The conclusion check is unchanged.
  assert.equal(outcome(verifyDerivation(e, fromWitness({ kind: "assume", assumptionId: "h", boundary: "B" }), "UL-Minimal")), "eigenvariable-escape");
  // A body whose grounds name only handles of Σ passes.
  const clean = verifyDerivation(e, fromWitness(ground(Q)), "UL-Minimal");
  assert.equal(clean.ok && itemKey(clean.item), itemKey(Q));
}

function test_admission_refuses_a_theorem_naming_a_handle_outside_every_domain(): void {
  // No eigenvariable, witness variable or handle outside every domain enters Σ through a recorded
  // theorem, in its item or in the item of a ground it requires.
  // A free handle outside every domain (case E of the review) is verified but not admitted.
  const e = frozen();
  const stage = e.stage;
  const free = reflIntro(reflP("zzz"));
  assert.equal(outcome(verifyDerivation(e, free, "UL-Minimal")), "accepted");
  const freeAdm = admitVerifiedDerivation(e, free, "thm_free", "UL-Minimal");
  assert.equal(outcome(freeAdm), "inadmissible-term");
  assert.ok(!freeAdm.ok && freeAdm.reason.includes('"zzz"'), "the reason names the handle");
  assert.equal(e.stage, stage);
  assert.equal(e.mentionedHandles().has("zzz"), false);

  // An eigenvariable in a required ground (case F): verified, not admitted, so the name stays fresh.
  e.observeNegative("B", R, "wr");
  const parametric = overB((h) => flip(and(P(h), R)), ground(flip(and(P("alpha"), R))));
  const fStage = e.stage;
  assert.equal(outcome(verifyDerivation(e, parametric, "UL-Minimal")), "accepted");
  const fAdm = admitVerifiedDerivation(e, parametric, "thm_f", "UL-Minimal");
  assert.equal(outcome(fAdm), "inadmissible-term");
  assert.ok(!fAdm.ok && fAdm.reason.includes('"alpha"'), "the reason names the eigenvariable");
  assert.equal(e.stage, fStage);
  assert.equal(e.mentionedHandles().has("alpha"), false);

  // A handle that some domain holds is admitted, on any boundary: G1, a reflection on a handle
  // declared after the reflected stage, is admitted on B although only B2 admits n.
  e.boundaries.defineBoundary("B2", { nativeRelations: ["P"], handles: [{ id: "n", criterion: "I(n)", kind: "structural" }] });
  e.observePositive("B2", P("n"), "wn");
  const onB = admitVerifiedDerivation(e, reflIntro(refl(0, TOP_BOUNDARY, "+", P("n"), 1)), "thm_n_on_B", "UL-Minimal");
  assert.equal(onB.ok && onB.polarity, "-");
  const onTop: ProofNode = { kind: "refl-intro", boundary: TOP_BOUNDARY, reflItem: refl(0, TOP_BOUNDARY, "+", P("n"), 1) };
  const topAdm = admitVerifiedDerivation(e, onTop, "thm_n_on_top", "UL-Minimal");
  assert.equal(topAdm.ok && topAdm.polarity, "-");
  assert.equal(e.evaluate([refl(0, TOP_BOUNDARY, "+", P("n"), 1)]).isCollisionFree(), true);

  // recordTheorem refuses a handle outside every domain in the item and in a required ground alike.
  const before = e.stage;
  assert.throws(() => e.recordTheorem("B", "+", P("zzz"), "thm_item"), /Theorem "thm_item" names "zzz" in .*, a handle in no domain/);
  assert.throws(
    () => e.recordTheorem("B", "+", Q, "thm_ground", [], [{ boundary: "B", polarity: "+", item: P("nowhere") }]),
    /Theorem "thm_ground" names "nowhere" in .*, a handle in no domain/,
  );
  assert.equal(e.stage, before);
  e.recordTheorem("B", "+", Q, "thm_ok", [], [{ boundary: "B", polarity: "+", item: P("n") }]);
  assert.equal(e.stage, before + 1);
}

function test_a_theorem_introduces_only_what_a_derivation_can(): void {
  const admitting = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P"], handles: [admitting("a"), admitting("b")] });
  b.defineBoundary("Part", { parents: ["B"], handleFilter: ({ id }) => id === "a" });
  b.defineBoundary("None", { parents: ["B"], handleFilter: () => false });
  b.defineBoundary("D", { handles: [admitting("c")] });
  const e = new InquiryEngine(b);
  e.observePositive("B", P("a"), "w1");
  type Form = { readonly on?: string; readonly polarity?: "+" | "-"; readonly item: Item; readonly over?: readonly [variable: string, domain: string] };
  const introduce = (id: string, { on = "B", polarity = "+", item, over }: Form) => (): void =>
    e.recordTheorem("B", "+", Q, id, [], [], [], [
      { boundary: on, polarity, item, ...(over === undefined ? {} : { over: { variable: over[0], domain: over[1] } }) },
    ]);
  const same = (term: string, boundary = "B"): Item => equiv(boundary, term, term);
  const refused: Readonly<Record<string, readonly ["G32" | "G01", Form]>> = {
    "a handle of no domain": ["G32", { item: same("zzz") }],
    "a handle of another domain": ["G32", { item: same("c") }],
    "a variable without its domain": ["G32", { item: same("x") }],
    "a variable that does not occur": ["G32", { item: same("a"), over: ["x", "B"] }],
    "a variable that does not occur, beside a handle of no domain": ["G32", { item: same("zzz"), over: ["x", "None"] }],
    "a variable over a domain that the boundary does not hold": ["G32", { item: same("x"), over: ["x", "D"] }],
    "the name of a handle over such a domain": ["G32", { item: same("a"), over: ["a", "D"] }],
    "a variable over an undeclared domain": ["G01", { item: same("x"), over: ["x", "Nowhere"] }],
    "a variable over ⊥_B": ["G01", { item: same("x"), over: ["x", BOT_BOUNDARY] }],
    "an identity of an undeclared boundary": ["G01", { item: same("a", "Nowhere") }],
    "an identity of ⊥_B": ["G01", { item: same("a", BOT_BOUNDARY) }],
    "an identity on a boundary other than its own": ["G32", { on: "Part", item: same("a") }],
    "an identity on an undeclared boundary": ["G32", { on: "Nowhere", item: same("a") }],
    "an excluded identity": ["G32", { polarity: "-", item: same("a") }],
    "an equality of two handles": ["G32", { item: equiv("B", "a", "b") }],
    "an equality of a variable and a handle": ["G32", { item: equiv("B", "x", "a"), over: ["x", "B"] }],
    "an equality of a handle and a variable": ["G32", { item: equiv("B", "a", "x"), over: ["x", "B"] }],
    "an atom": ["G32", { item: P("a") }],
    "an atom of a variable": ["G32", { item: P("x"), over: ["x", "B"] }],
    "an identity within another item": ["G32", { item: flip(same("a")) }],
    "an identity under a quantifier": ["G32", { item: forall("x", "B", same("x")) }],
    "a reflection over a variable": ["G32", { item: reflP("a"), over: ["x", "B"] }],
    "a reflection on an undeclared boundary": ["G32", { on: "Nowhere", item: reflP("a") }],
    "a reflection on ⊥_B": ["G32", { on: BOT_BOUNDARY, item: reflP("a") }],
  };
  const before = e.stage;
  for (const [name, [guard, form]] of Object.entries(refused)) {
    assert.throws(introduce("thm", form), (error) => guardOf(error) === guard, name);
  }
  assert.throws(introduce("thm", { item: same("x"), over: ["x", "D"] }), /^Error: Theorem "thm" introduces B ⊩\+ \(x ≈_B x\) over x : D, which no derivation introduces/);
  assert.throws(introduce("thm", { polarity: "-", item: same("a") }), /introduces B ⊩- \(a ≈_B a\), which no derivation/);
  assert.equal(e.stage, before);
  const accepted: Readonly<Record<string, Form>> = {
    "a handle that the boundary admits": { item: same("a") },
    "a variable over the boundary": { item: same("x"), over: ["x", "B"] },
    "a variable over a boundary below it": { item: same("x"), over: ["x", "Part"] },
    "a variable over a boundary below it that holds no handle": { item: same("x"), over: ["x", "None"] },
    "a variable with the name of a handle": { item: same("b"), over: ["b", "Part"] },
    "a handle on ⊤_B, which admits those of every domain": { on: TOP_BOUNDARY, item: same("c", TOP_BOUNDARY) },
    "a reflection": { item: reflP("a") },
    "a reflection of an item of any handle, on another boundary": { on: "D", polarity: "-", item: reflP("zzz") },
  };
  for (const [name, form] of Object.entries(accepted)) {
    assert.doesNotThrow(introduce(name, form), name);
  }
  assert.equal(e.stage, before + Object.keys(accepted).length);
  assert.equal(e.mentionedHandles().has("x"), false);

  // A reflection has a value for an item of any handle, so a derivation may introduce one and drop it.
  const pair: ProofNode = { kind: "and-intro", left: ground(P("a")), right: reflIntro(openP("zzz")) };
  assert.equal(outcome(admitVerifiedDerivation(frozen(), { kind: "and-elim", pair, side: "left" }, "thm_dropped")), "accepted");
}

test("refl-intro refuses a reflection naming a scoped variable", test_refl_intro_refuses_a_reflection_naming_a_scoped_variable);
test("live-ground refuses a reflection naming a scoped variable", test_live_ground_refuses_a_reflection_naming_a_scoped_variable);
test("schematic proofs keep concrete reflections and reflection-free grounds", test_schematic_proofs_keep_concrete_reflections_and_reflection_free_grounds);
test("reflection attacks leave UL-Minimal collision-free", test_reflection_attacks_leave_ul_minimal_collision_free);
test("the witness variable escapes into no required ground", test_the_witness_variable_escapes_into_no_required_ground);
test("admission refuses a theorem naming a handle outside every domain", test_admission_refuses_a_theorem_naming_a_handle_outside_every_domain);
test("a theorem introduces only what a derivation can", test_a_theorem_introduces_only_what_a_derivation_can);
