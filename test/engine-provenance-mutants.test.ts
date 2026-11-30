import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { type EvaluationSnapshot, type GroundEntry, InquiryEngine } from "../src/engine.ts";
import {
  and,
  atom,
  bottom,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  or,
  refl,
  type Item,
  type Polarity,
} from "../src/syntax.ts";

const A = atom("A");
const C = atom("C");
const E = atom("E");
const P = atom("P");
const Q = atom("Q");
const R = atom("R");
const rel = (relation: string, handle: string): Item => atom(relation, [{ role: "subject", handle }]);

/** Each witnessing entry of (b, p, item) as `kind:rule` or `base:id`, checking that it carries p. */
function grounds(snap: EvaluationSnapshot, b: string, p: Polarity, item: Item): string[] {
  return snap
    .allGrounds(b, p, item)
    .map((e) => {
      assert.equal(e.polarity, p, `polarity of ${e.entryId}`);
      assert.equal(e.boundary, b);
      assert.equal(e.key, itemKey(item));
      const pr = e.provenance;
      return pr.kind === "base" ? `base:${pr.baseId}` : `${pr.kind}:${pr.rule}`;
    })
    .sort();
}

/** The distinct rules of the witnessing entries of (b, p, item). */
function rules(snap: EvaluationSnapshot, b: string, p: Polarity, item: Item): string[] {
  return [...new Set(grounds(snap, b, p, item))];
}

/** The single entry of (b, p, item). */
function only(snap: EvaluationSnapshot, b: string, p: Polarity, item: Item): GroundEntry {
  const all = snap.allGrounds(b, p, item);
  assert.equal(all.length, 1, `${b} ${p} ${itemKey(item)}: ${all.length} entries`);
  const entry = all[0] as GroundEntry;
  assert.equal(entry.polarity, p);
  return entry;
}

/** The entry of (b, p, item) that the base observation `id` makes. */
function baseEntry(snap: EvaluationSnapshot, b: string, p: Polarity, item: Item, id: string): string | undefined {
  return snap.allGrounds(b, p, item).find((x) => x.provenance.kind === "base" && x.provenance.baseId === id)?.entryId;
}

function derived(entry: GroundEntry): { readonly rule: string; readonly deps: readonly string[]; readonly leaves: readonly string[] } {
  const pr = entry.provenance;
  assert.equal(pr.kind, "derived");
  if (pr.kind !== "derived") {
    throw new Error("not derived");
  }
  return { rule: pr.rule, deps: pr.depEntryIds, leaves: pr.baseLeaves };
}

function test_structural_entries_name_their_rule(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [{ id: "d", criterion: "I(d)", kind: "structural" }] });
  const e = new InquiryEngine(b);
  e.addStructuralCollapse("B", C);
  const snap = e.evaluate([equiv("B", "d", "d"), and(bottom(), A)]);
  assert.deepEqual(grounds(snap, "B", "-", bottom()), ["structural:bottom-excl"]);
  assert.deepEqual(grounds(snap, "B", "+", implies(C, bottom())), ["structural:struct-imposs"]);
  assert.deepEqual(grounds(snap, "B", "-", C), ["structural:struct-imposs"]);
  assert.deepEqual(grounds(snap, "B", "+", equiv("B", "d", "d")), ["structural:equiv-refl"]);
  // A structural entry is the leaf of what it derives.
  const excl = only(snap, "B", "-", and(bottom(), A));
  assert.deepEqual(derived(excl), {
    rule: "and-excl-l",
    deps: [only(snap, "B", "-", bottom()).entryId],
    leaves: ["@bottom-excl"],
  });
}

function test_derived_entries_name_rule_dependencies_and_leaves(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B1", { parents: ["B"] });
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  e.observeNegative("B", Q, "wq");
  const snap = e.evaluate();
  const base = only(snap, "B", "+", P);
  assert.deepEqual(base.provenance, { kind: "base", baseId: "wp" });
  const down = only(snap, "B1", "+", P);
  // A derivation without cover cells carries no coverCells field.
  assert.deepEqual(down.provenance, { kind: "derived", rule: "down", depEntryIds: [base.entryId], baseLeaves: ["wp"] });
  assert.deepEqual(grounds(snap, "B1", "-", Q), ["derived:down"]);
  // Entry identifiers count from e1, and every dependency names an entry.
  for (const entry of [base, down, only(snap, "B1", "-", Q)]) {
    assert.match(entry.entryId, /^e[1-9]\d*$/);
    assert.equal(snap.entryById(entry.entryId), entry);
  }
  assert.notEqual(snap.entryById("e1"), undefined);
}

function test_connective_rules(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  const [X, Y, P2, Q2, P3, Q3, P4, Q4, A5, E5, C6, A6, A7, Z] = [
    "X", "Y", "P2", "Q2", "P3", "Q3", "P4", "Q4", "A5", "E5", "C6", "A6", "A7", "Z",
  ].map((r) => atom(r)) as [Item, Item, Item, Item, Item, Item, Item, Item, Item, Item, Item, Item, Item, Item];
  e.observePositive("B", P, "w2");
  e.observePositive("B", Q, "w1");
  e.observePositive("B", and(X, Y), "wxy");
  e.observeNegative("B", P2, "np2");
  e.observeNegative("B", Q3, "nq3");
  e.observeNegative("B", P4, "np4");
  e.observeNegative("B", Q4, "nq4");
  e.observePositive("B", A5, "wa5");
  e.observePositive("B", implies(A5, E5), "wa5e5");
  e.observeNegative("B", C6, "nc6");
  e.observePositive("B", A6, "wa6");
  e.observePositive("B", implies(A7, bottom()), "wa7");
  e.observeNegative("B", flip(R), "nnr");
  const snap = e.evaluate([and(P, Q), and(P2, Q2), and(P3, Q3), or(P, Z), or(P4, Q4), implies(A6, C6), flip(P)]);
  const intro = only(snap, "B", "+", and(P, Q));
  // The leaves are sorted, whatever the order of the premises.
  assert.deepEqual(derived(intro).leaves, ["w1", "w2"]);
  assert.equal(derived(intro).rule, "and-intro");
  assert.deepEqual(grounds(snap, "B", "+", X), ["derived:and-elim-l"]);
  assert.deepEqual(grounds(snap, "B", "+", Y), ["derived:and-elim-r"]);
  assert.deepEqual(grounds(snap, "B", "-", and(P2, Q2)), ["derived:and-excl-l"]);
  assert.deepEqual(grounds(snap, "B", "-", and(P3, Q3)), ["derived:and-excl-r"]);
  assert.deepEqual(grounds(snap, "B", "-", or(P4, Q4)), ["derived:or-excl"]);
  assert.deepEqual(grounds(snap, "B", "+", E5), ["derived:mp"]);
  assert.deepEqual(grounds(snap, "B", "-", implies(A6, C6)), ["derived:counter-implies"]);
  assert.deepEqual(grounds(snap, "B", "-", A7), ["derived:imposs-excl"]);
  assert.deepEqual(rules(snap, "B", "-", flip(P)), ["derived:flip"]);
  assert.deepEqual(grounds(snap, "B", "+", R), ["derived:flip-elim"]);
  const cover = only(snap, "B", "+", or(P, Z));
  assert.deepEqual(cover.provenance, {
    kind: "derived",
    rule: "or-cover",
    depEntryIds: [baseEntry(snap, "B", "+", P, "w2")],
    baseLeaves: ["w2"],
    coverCells: ["B"],
  });
}

function test_or_elimination(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", or(A, C), "wor");
  e.observePositive("B", implies(A, E), "wae");
  e.observePositive("B", implies(C, E), "wce");
  // A → Q has no partner C → Q.
  e.observePositive("B", implies(A, Q), "waq");
  const snap = e.evaluate();
  const elim = only(snap, "B", "+", E);
  assert.deepEqual(derived(elim), {
    rule: "or-elim",
    deps: [
      only(snap, "B", "+", or(A, C)).entryId,
      only(snap, "B", "+", implies(A, E)).entryId,
      only(snap, "B", "+", implies(C, E)).entryId,
    ],
    leaves: ["wae", "wce", "wor"],
  });
  assert.equal(snap.localStatus("B", Q), "Open");
}

function test_quantifier_rules(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", {
    handles: ["d1", "d2"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })),
  });
  const e = new InquiryEngine(b);
  const W = (x: string): Item => rel("W", x);
  const V = (x: string): Item => rel("V", x);
  const allW = forall("x", "B", W("x"));
  const someV = exists("x", "B", V("x"));
  e.observePositive("B", W("d1"), "w1");
  e.observePositive("B", W("d2"), "w2");
  e.observeNegative("B", V("d1"), "v1");
  e.observeNegative("B", V("d2"), "v2");
  const T = (x: string): Item => rel("T", x);
  e.observePositive("B", forall("x", "B", T("x")), "wall");
  const open = e.evaluate([allW, someV, exists("x", "B", W("x")), forall("x", "B", V("x"))]);
  assert.deepEqual(grounds(open, "B", "+", T("d1")), ["derived:forall-elim"]);
  assert.deepEqual(grounds(open, "B", "-", forall("x", "B", V("x"))), ["derived:forall-counter", "derived:forall-counter"]);
  assert.deepEqual(grounds(open, "B", "+", exists("x", "B", W("x"))), ["derived:exists-intro", "derived:exists-intro"]);
  // Enumeration needs the closure of the domain.
  assert.equal(open.localStatus("B", allW), "Open");
  assert.equal(open.localStatus("B", someV), "Open");
  e.closeDomain("B");
  const closed = e.evaluate([allW, someV]);
  const generic = only(closed, "B", "+", allW);
  assert.deepEqual(derived(generic).rule, "forall-generic");
  assert.deepEqual(derived(generic).leaves, ["@closure:B", "w1", "w2"]);
  const excl = only(closed, "B", "-", someV);
  assert.deepEqual(derived(excl).rule, "exists-excl");
  assert.deepEqual(derived(excl).leaves, ["@closure:B", "v1", "v2"]);
}

function test_incompatibility_entries_carry_their_tag(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  e.observePositive("B", R, "wr");
  e.addIncompatibility("B", P, Q);
  e.addIncompatibility("B", C, R);
  const snap = e.evaluate();
  const forward = only(snap, "B", "-", Q);
  assert.deepEqual(derived(forward), {
    rule: "incompat",
    deps: [only(snap, "B", "+", P).entryId],
    leaves: [`@incompat:${itemKey(P)}⊥${itemKey(Q)}`, "wp"],
  });
  const backward = only(snap, "B", "-", C);
  assert.deepEqual(derived(backward).rule, "incompat");
  assert.deepEqual(derived(backward).leaves, [`@incompat:${itemKey(C)}⊥${itemKey(R)}`, "wr"]);
}

function test_congruence_rules(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", {
    nativeRelations: ["W"],
    handles: ["d1", "d2", "d3"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })),
  });
  const e = new InquiryEngine(b);
  e.observePositive("B", equiv("B", "d1", "d2"), "e12");
  e.observePositive("B", equiv("B", "d2", "d3"), "e23");
  e.observePositive("B", rel("W", "d1"), "w1");
  const snap = e.evaluate();
  assert.deepEqual(rules(snap, "B", "+", equiv("B", "d2", "d1")), ["derived:equiv-sym"]);
  assert.ok(grounds(snap, "B", "+", equiv("B", "d1", "d3")).includes("derived:equiv-trans"));
  assert.ok(grounds(snap, "B", "+", rel("W", "d2")).includes("derived:congruence"));
  // t ≈ t rewrites nothing: W(d1) keeps its single entry.
  const lone = new InquiryEngine(b.clone());
  lone.observePositive("B", rel("W", "d1"), "w1");
  const refl1 = lone.evaluate([equiv("B", "d1", "d1")]);
  assert.deepEqual(grounds(refl1, "B", "+", equiv("B", "d1", "d1")), ["structural:equiv-refl"]);
  assert.deepEqual(grounds(refl1, "B", "+", rel("W", "d1")), ["base:w1"]);
}

function test_a_tracked_reflexive_congruence_rewrites_nothing(): void {
  // A queried d1 ≈_B d1 supplies no instance to W(d1), which Σ tracks (core.md §5 item 14, Atoms), so
  // only a tracked one would reach it. Σ tracks this one through its observation: a congruence through
  // it would rewrite W(d1) to itself and add entries to it.
  const b = new BoundarySystem();
  b.defineBoundary("B", {
    nativeRelations: ["W"],
    handles: ["d1", "d2"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })),
  });
  const e = new InquiryEngine(b);
  e.observePositive("B", rel("W", "d1"), "w1");
  e.observePositive("B", equiv("B", "d1", "d1"), "r11");
  const snap = e.evaluate();
  assert.deepEqual(grounds(snap, "B", "+", equiv("B", "d1", "d1")), ["base:r11", "structural:equiv-refl"]);
  assert.deepEqual(grounds(snap, "B", "+", rel("W", "d1")), ["base:w1"]);
}

function test_cover_rules_take_one_witness_per_cell(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("B1", { parents: ["B"] });
  b.defineBoundary("B2", { parents: ["B"] });
  const e = new InquiryEngine(b);
  e.witnessCover("B", ["B1", "B2"]);
  const G = atom("G");
  e.observePositive("B1", G, "g1a");
  e.observePositive("B1", G, "g1b");
  e.observePositive("B2", G, "g2");
  e.observePositive("B", A, "a1");
  e.observePositive("B", A, "a2");
  const snap = e.evaluate([or(A, A)]);
  const glued = only(snap, "B", "+", G);
  const baseOf = (cell: string, id: string): string | undefined =>
    snap.allGrounds(cell, "+", G).find((x) => x.provenance.kind === "base" && x.provenance.baseId === id)?.entryId;
  assert.deepEqual(glued.provenance, {
    kind: "derived",
    rule: "cover-glue",
    depEntryIds: [baseOf("B1", "g1a"), baseOf("B2", "g2")],
    baseLeaves: ["g1a", "g2"],
    coverCells: ["B1", "B2"],
  });
  // ∨ by the identity cover takes the first witness of A, not one entry per witness.
  assert.deepEqual(grounds(snap, "B", "+", or(A, A)), ["derived:or-cover"]);
}

function test_enumeration_takes_one_witness_per_instance(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B", {
    handles: ["d1", "d2"].map((id) => ({ id, criterion: `I(${id})`, kind: "structural" as const })),
  });
  const e = new InquiryEngine(b);
  const W = (x: string): Item => rel("W", x);
  const V = (x: string): Item => rel("V", x);
  e.observePositive("B", W("d1"), "w1a");
  e.observePositive("B", W("d1"), "w1b");
  e.observePositive("B", W("d2"), "w2");
  e.observeNegative("B", V("d1"), "v1a");
  e.observeNegative("B", V("d1"), "v1b");
  e.observeNegative("B", V("d2"), "v2");
  e.closeDomain("B");
  const snap = e.evaluate([forall("x", "B", W("x")), exists("x", "B", V("x"))]);
  assert.deepEqual(grounds(snap, "B", "+", forall("x", "B", W("x"))), ["derived:forall-generic"]);
  assert.deepEqual(grounds(snap, "B", "-", exists("x", "B", V("x"))), ["derived:exists-excl"]);
}

function test_derivations_with_distinct_leaves_stay_apart(): void {
  // Leaves {a, b} and {ab} must not collapse into one entry.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", A, "a");
  e.observePositive("B", C, "b");
  e.observePositive("B", and(A, C), "ab");
  const snap = e.evaluate();
  assert.deepEqual(rules(snap, "B", "+", and(A, C)), ["base:ab", "derived:and-intro"]);
  const leaves = snap.allGrounds("B", "+", and(A, C)).map((x) => (x.provenance.kind === "derived" ? x.provenance.baseLeaves : []));
  assert.equal(leaves.some((l) => l.length === 2 && l[0] === "a" && l[1] === "b"), true);
}

function test_theorem_premises_pin_their_base_entries(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w1");
  e.observePositive("B", P, "w2");
  e.recordTheorem("B", "+", Q, "t", ["w1"]);
  const snap = e.evaluate();
  const thm = only(snap, "B", "+", Q);
  assert.deepEqual(derived(thm), {
    rule: "theorem",
    deps: [snap.allGrounds("B", "+", P).find((x) => x.provenance.kind === "base" && x.provenance.baseId === "w1")?.entryId ?? ""],
    leaves: ["@thm:t", "w1"],
  });
  assert.equal(snap.authorityOf("B", "+", Q), "Live");
  // A base record that is present but not Live still grounds the theorem's record.
  e.observeNegative("B", P, "n1");
  assert.equal(e.evaluate().authorityOf("B", "+", Q), "Quarantined");
  e.retract("w1");
  assert.equal(e.evaluate().localStatus("B", Q), "Open");
}

function test_reflection_values_are_structural_entries(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  const t = e.stage;
  e.observePositive("B", Q, "wq");
  const yes = refl(0, "B", "+", P, t);
  const no = refl(0, "B", "-", P, t);
  const snap = e.evaluate([yes, no]);
  assert.deepEqual(grounds(snap, "B", "+", yes), ["structural:refl-eval"]);
  assert.deepEqual(grounds(snap, "B", "-", no), ["structural:refl-eval"]);
}

test("structural entries name their rule", test_structural_entries_name_their_rule);
test("derived entries name rule, dependencies and leaves", test_derived_entries_name_rule_dependencies_and_leaves);
test("connective rules", test_connective_rules);
test("or elimination", test_or_elimination);
test("quantifier rules", test_quantifier_rules);
test("incompatibility entries carry their tag", test_incompatibility_entries_carry_their_tag);
test("congruence rules", test_congruence_rules);
test("a tracked reflexive congruence rewrites nothing", test_a_tracked_reflexive_congruence_rewrites_nothing);
test("cover rules take one witness per cell", test_cover_rules_take_one_witness_per_cell);
test("enumeration takes one witness per instance", test_enumeration_takes_one_witness_per_instance);
test("derivations with distinct leaves stay apart", test_derivations_with_distinct_leaves_stay_apart);
test("theorem premises pin their base entries", test_theorem_premises_pin_their_base_entries);
test("reflection values are structural entries", test_reflection_values_are_structural_entries);
