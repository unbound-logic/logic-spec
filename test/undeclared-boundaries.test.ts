import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { verifyDerivation, type DeductionMode, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import { and, atom, bottom, equiv, exists, flip, forall, implies, refl, type Item } from "../src/syntax.ts";

// audit-undeclared-boundary-references (repro-undeclared-boundary-items): every entry point refuses an item that names a
// boundary outside 𝔅(Σ), the non-empty boundaries Σ declares: the boundary of a congruence, the
// domain of a quantifier and the boundary of a reflection, at any depth of the item, the items of a
// reflection's judgment included (core.md §2 item 7, §3 item 12). A refused item leaves Σ as it was,
// and a boundary declared just before is accepted.

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const P = (x: string) => atom("P", [{ role: "r", handle: x }]);
const Q = atom("Q");

/** Every kind of reference to the boundary `name`, each in an item whose handles lie in Dom(B). */
const references = (name: string): readonly Item[] => [
  equiv(name, "d1", "d2"),
  forall("x", name, P("x")),
  exists("x", name, P("x")),
  refl(1, name, "+", P("d1"), 0),
  // In a reflection's judgment, and deep in an item, in a quantifier's domain constraint.
  refl(1, "B", "+", equiv(name, "d1", "d1"), 0),
  and(P("d1"), flip(forall("x", "B", P("x"), equiv(name, "x", "x")))),
];

/** B admits d1 and d2, Rest ⊑ B excises d2, and -P(d2) is observed on B. */
function world(): { readonly b: BoundarySystem; readonly e: InquiryEngine } {
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [h("d1"), h("d2")] });
  b.defineBoundary("Rest", { parents: ["B"], handles: [h("d1")] });
  const e = new InquiryEngine(b);
  e.observeNegative("B", P("d2"), "w0");
  return { b, e };
}

const refinement = (universal: Item, criterionItem: Item) => ({
  fromBoundary: "B",
  toBoundary: "Rest",
  originalUniversal: universal,
  targetRelation: "P",
  criterionItem,
});

/** Each entry point, the name its refusal gives it, and how it takes an item. */
const entryPoints: readonly (readonly [string, (e: InquiryEngine, item: Item) => unknown])[] = [
  ["Observation", (e, item) => e.observePositive("B", item, "id")],
  ["Observation", (e, item) => e.observeNegative("B", item, "id")],
  ["Incompatibility", (e, item) => e.addIncompatibility("B", item, P("d1"), "id")],
  ["Incompatibility", (e, item) => e.addIncompatibility("B", P("d1"), item, "id")],
  ["Structural collapse", (e, item) => e.addStructuralCollapse("B", item, "id")],
  ['Theorem "id"', (e, item) => e.recordTheorem("B", "+", item, "id")],
  ['Theorem "id"', (e, item) => e.recordTheorem("B", "+", P("d1"), "id", [], [{ boundary: "B", polarity: "+", item }])],
  ["RefineBoundary", (e, item) => e.refineBoundary(refinement(and(forall("x", "B", P("x")), item), flip(equiv("B", "x", "d2"))))],
  ["RefineBoundary", (e, item) => e.refineBoundary(refinement(forall("x", "B", P("x")), and(flip(equiv("B", "x", "d2")), item)))],
];

function test_transitions_refuse_undeclared_boundaries(): void {
  for (const [what, enter] of entryPoints) {
    for (const name of ["Nowhere", BOT_BOUNDARY]) {
      for (const item of references(name)) {
        const { e } = world();
        const stage = e.stage;
        assert.throws(() => enter(e, item), new RegExp(`^Error: ${what} names the boundary "${name}" in `), `${what}: ${name}`);
        // Σ is as it was: no stage, an evaluation that does not throw, and no identifier spent.
        assert.equal(e.stage, stage);
        assert.equal(e.evaluate().isCollisionFree(), true);
        enter(e, P("d1"));
      }
    }
    // ⊤_B, and a boundary that a Declare just before introduces, are declared.
    const { b, e } = world();
    b.defineBoundary("Late", { handles: [h("d1")] });
    enter(e, and(equiv(TOP_BOUNDARY, "d1", "d2"), forall("x", "Late", P("x"))));
    assert.equal(e.transitionLog[1], "Σ2:Declare(boundaries)");
  }
  // The covers a theorem requires name only boundaries of 𝔅(Σ), target and cells alike, since every
  // evaluation judges them.
  const covers: readonly (readonly [{ readonly boundary: string; readonly cells: readonly string[] }, string])[] = [
    [{ boundary: "Nowhere", cells: ["Rest"] }, "Nowhere"],
    [{ boundary: "B", cells: ["Rest", "Nowhere"] }, "Nowhere"],
    [{ boundary: "B", cells: [BOT_BOUNDARY] }, BOT_BOUNDARY],
  ];
  for (const [cover, name] of covers) {
    const { e } = world();
    const stage = e.stage;
    const refused = new RegExp(`^Error: Theorem "id" names the boundary "${name}" in a cover of "${cover.boundary}" it requires, which 𝔅\\(Σ\\) does not declare`);
    assert.throws(() => e.recordTheorem("B", "+", P("d1"), "id", [], [], [cover]), refused);
    assert.equal(e.stage, stage);
    assert.equal(e.evaluate().isCollisionFree(), true);
    // A declared cover passes, under the identifier the refused theorem did not spend.
    e.recordTheorem("B", "+", P("d1"), "id", [], [], [{ boundary: "B", cells: ["Rest"] }]);
    assert.equal(e.evaluate().isCollisionFree(), true);
  }
}

/** A world for derivations: +P(d1) and +∀(x : B) P(x) on B, +Q on both cells of a cover of K. */
function proofWorld(monotoneOnly = false): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [h("d1"), h("d2")] });
  b.defineBoundary("K");
  b.defineBoundary("K1", { parents: ["K"] });
  b.defineBoundary("K2", { parents: ["K"] });
  b.declareDisjoint("K1", "K2");
  const e = new InquiryEngine(b, { monotoneOnly });
  e.witnessCover("K", ["K1", "K2"]);
  e.observePositive("B", P("d1"), "w1");
  e.observePositive("B", forall("x", "B", P("x")), "w2");
  e.observePositive("K1", Q, "w3");
  e.observePositive("K2", Q, "w4");
  return e;
}

const live = (boundary: string, item: Item): ProofNode => ({ kind: "live-ground", boundary, polarity: "+", item });
const assume = (assumptionId: string, boundary = "B"): ProofNode => ({ kind: "assume", assumptionId, boundary });

/** Each rule that introduces an item, with a proof whose introduced item names the boundary `name`. */
const introducing: readonly (readonly [string, (name: string) => ProofNode, DeductionMode?])[] = [
  ["live-ground", (name) => live("B", forall("x", name, P("x")))],
  ["live-ground under another rule", (name) => ({ kind: "flip-intro", inner: live("B", forall("x", name, P("x"))) })],
  ["implies-intro", (name) => ({ kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: forall("x", name, P("x")), body: assume("a") })],
  ["or-intro", (name) => ({ kind: "or-intro", witness: live("B", P("d1")), side: "left", other: forall("x", name, P("x")) })],
  [
    "or-cover-intro",
    (name) => ({
      kind: "or-cover-intro",
      boundary: "K",
      left: Q,
      right: forall("x", name, P("x")),
      cellProofs: [
        { cell: "K1", proof: live("K1", Q) },
        { cell: "K2", proof: live("K2", Q) },
      ],
    }),
  ],
  [
    "forall-intro",
    (name) => ({
      kind: "forall-intro",
      boundary: "B",
      variable: "x",
      domain: "B",
      eigenvar: "α",
      templateBody: implies(P("x"), P("x")),
      domainConstraint: equiv(name, "x", "x"),
      constraintAssumpId: "c",
      body: { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: P("α"), body: assume("a") },
    }),
  ],
  [
    "ex-falso-bottom",
    (name) => ({
      kind: "implies-intro",
      boundary: "B",
      assumptionId: "a",
      antecedent: bottom(),
      body: { kind: "ex-falso-bottom", bottomProof: assume("a"), target: forall("x", name, P("x")) },
    }),
    "UL-Intuitionistic",
  ],
];

function test_derivations_refuse_undeclared_boundaries(): void {
  const outcome = (e: InquiryEngine, proof: ProofNode, mode?: DeductionMode): string => {
    const res = verifyDerivation(e, proof, mode);
    return res.ok ? "accepted" : `${res.violation}: ${res.reason}`;
  };
  for (const [rule, proof, mode] of introducing) {
    const e = proofWorld(mode !== undefined);
    // The same proof over a declared boundary is accepted, so the boundary alone refuses it.
    assert.equal(outcome(e, proof("B"), mode), "accepted", rule);
    for (const name of ["Nowhere", BOT_BOUNDARY]) {
      assert.match(outcome(e, proof(name), mode), new RegExp(`^invalid-boundary: The derivation names the boundary "${name}" in `), `${rule}: ${name}`);
    }
  }
  // Every kind of reference, in an assumed antecedent and in a cited item, whose evaluation would
  // otherwise throw.
  const e = proofWorld();
  const stage = e.stage;
  for (const item of references("Nowhere")) {
    const antecedent: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: item, body: assume("a") };
    assert.match(outcome(e, antecedent), /^invalid-boundary: The derivation names the boundary "Nowhere" in /);
    assert.match(outcome(e, live("B", item)), /^invalid-boundary: The derivation names the boundary "Nowhere" in /);
  }
  // refl-intro checks the boundaries of its reflection at the reflected stage itself.
  assert.match(outcome(e, { kind: "refl-intro", boundary: "B", reflItem: refl(1, "Nowhere", "+", P("d1"), 0) }), /^invalid-boundary: /);
  // The cells of a cover step: a violation, where the cover check would throw on an undeclared one.
  const coverStep = (kind: "or-cover-intro" | "cover-glue", cell: string): ProofNode => {
    const cellProofs = [
      { cell: "K1", proof: live("K1", Q) },
      { cell, proof: live("K2", Q) },
    ];
    return kind === "or-cover-intro"
      ? { kind, boundary: "K", left: Q, right: Q, cellProofs }
      : { kind, boundary: "K", item: Q, cellProofs };
  };
  for (const kind of ["or-cover-intro", "cover-glue"] as const) {
    assert.equal(outcome(e, coverStep(kind, "K2")), "accepted", kind);
    for (const cell of ["Nowhere", BOT_BOUNDARY]) {
      assert.equal(outcome(e, coverStep(kind, cell)), `invalid-boundary: Cover cell "${cell}" must be defined and non-empty.`, `${kind}: ${cell}`);
    }
  }
  assert.equal(e.stage, stage);
  // A refused derivation applies the pending Declare first, as the engine's reads do, and a
  // boundary that Declare introduces is accepted.
  e.boundaries.defineBoundary("D1");
  assert.match(outcome(e, live("B", forall("x", "Nowhere", P("x")))), /^invalid-boundary: /);
  e.boundaries.defineBoundary("Late", { handles: [h("d1")] });
  const late: ProofNode = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: forall("x", "Late", P("x")), body: assume("a") };
  assert.equal(outcome(e, late), "accepted");
  assert.deepEqual(e.transitionLog.slice(stage), [`Σ${stage + 1}:Declare(boundaries)`, `Σ${stage + 2}:Declare(boundaries)`]);
}

test("transitions refuse undeclared boundaries", test_transitions_refuse_undeclared_boundaries);
test("derivations refuse undeclared boundaries", test_derivations_refuse_undeclared_boundaries);
