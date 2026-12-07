import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  alphaKey,
  and,
  atom,
  bottom,
  collectRelations,
  equiv,
  exists,
  flip,
  forall,
  implies,
  itemKey,
  nameKey,
  or,
  ref,
  refl,
  reflStatus,
} from "../src/syntax.ts";

// audit-item-key-injectivity: itemKey is the key the kernel shows an item by (alphaKey, which reads
// bound variables without their names, decides whether two items are the same), so it writes a
// name as a JSON string literal when the name is empty or holds a character that ends a name or
// opens a form in a key, and as it is otherwise. collectRelations writes relations by the same
// rule, so a relation named ≈_B is no congruence. audit-item-key-role-order: both keys order an
// atom's roles by code units.

const PUNCTUATION = [" ", "\t", '"', "(", ")", "[", "]", ",", ":", "@", "~", "∀", "∃", "≈", "⊓", "⊩", "∧", "∨", "→"];

function handle(id: string): HandleSpec {
  return { id, criterion: `I(${id})`, kind: "structural" };
}

function test_names_that_hold_punctuation_are_quoted_and_keep_items_apart(): void {
  const one = atom("P", [{ role: "a", handle: "b,c:d" }]);
  const two = atom("P", [{ role: "a", handle: "b" }, { role: "c", handle: "d" }]);
  assert.equal(itemKey(one), 'P(a:"b,c:d")');
  assert.equal(itemKey(two), "P(a:b,c:d)");
  // Each place a name stands in a key.
  assert.equal(itemKey(atom("R x")), '"R x"()');
  assert.equal(itemKey(atom("P", [{ role: "r:s", handle: "h" }])), 'P("r:s":h)');
  assert.equal(itemKey(equiv("B x", "a", "b")), '(a ≈_"B x" b)');
  assert.equal(itemKey(equiv("B", "a", "x b")), '(a ≈_B "x b")');
  assert.equal(itemKey(equiv("B", "a b", "c")), '("a b" ≈_B c)');
  assert.equal(itemKey(forall("x y", "D", atom("P"))), '∀("x y":D).P()');
  assert.equal(itemKey(exists("x", "D)", atom("P"))), '∃(x:"D)").P()');
  assert.equal(itemKey(forall("x", "D ⊓", atom("P"), atom("Q"))), '∀(x:"D ⊓" ⊓ [Q()]).P()');
  assert.equal(itemKey(refl(0, "B ⊩", "+", atom("P"))), 'Refl_0("B ⊩" ⊩+ P())');
  assert.equal(itemKey(refl(0, "B:", "+", atom("P"), 1)), 'Refl_0@Σ1("B:" ⊩+ P())');
  assert.equal(itemKey(reflStatus(0, 1, "B :", atom("P"), "Open")), 'Refl_0@Σ1("B :" : P() == Open)');
  assert.equal(itemKey(ref("K)")), '@"K)"');
  // A quote is escaped inside a quoted name, and an empty name is quoted.
  assert.equal(itemKey(atom('a"(b')), '"a\\"(b"()');
  assert.equal(itemKey(atom("")), '""()');
  assert.equal(nameKey(""), '""');
  // Every character that ends a name or opens a form makes a name quoted.
  for (const c of PUNCTUATION) {
    const name = `a${c}b`;
    assert.equal(nameKey(name), JSON.stringify(name), JSON.stringify(c));
    assert.equal(itemKey(atom(name)), `${JSON.stringify(name)}()`, JSON.stringify(c));
  }
}

function test_items_whose_names_differ_only_in_punctuation_are_different_items(): void {
  const one = atom("P", [{ role: "a", handle: "b,c:d" }]);
  const two = atom("P", [{ role: "a", handle: "b" }, { role: "c", handle: "d" }]);
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [handle("b,c:d"), handle("b"), handle("d")] });
  const e = new InquiryEngine(b);
  e.observePositive("B", one, "o1");
  e.observeNegative("B", two, "o2");
  const snap = e.evaluate([one, two]);
  assert.equal(snap.localStatus("B", one), "Grounded");
  assert.equal(snap.localStatus("B", two), "Excluded");
  // Two congruences whose names split differently are two items as well.
  const c = new BoundarySystem();
  c.defineBoundary("B", { handles: [handle("a"), handle("x b")] });
  c.defineBoundary("B x", { handles: [handle("a"), handle("b")] });
  const g = new InquiryEngine(c);
  const left = equiv("B x", "a", "b");
  const right = equiv("B", "a", "x b");
  g.observePositive(TOP_BOUNDARY, left, "e1");
  g.observeNegative(TOP_BOUNDARY, right, "e2");
  const s = g.evaluate([left, right]);
  assert.equal(s.localStatus(TOP_BOUNDARY, left), "Grounded");
  assert.equal(s.localStatus(TOP_BOUNDARY, right), "Excluded");
}

function test_keys_of_ordinary_names_are_unchanged(): void {
  // Names of letters, digits, `_`, `-`, `'`, `.`, Greek letters, the reserved boundaries and NUL
  // are written as they are: these keys are those itemKey gave before names were quoted.
  for (const name of ["P", "swan_402", "x_1", "α_good", "B-1", "h'", "v1.2", TOP_BOUNDARY, "⊥_B", "x\0y", "s\0+\0R"]) {
    assert.equal(nameKey(name), name, JSON.stringify(name));
  }
  const P = (h: string) => atom("P", [{ role: "of", handle: h }]);
  const cases: [ReturnType<typeof atom>, string][] = [
    [atom("R", [{ role: "r2", handle: "a" }, { role: "r1", handle: "z" }]), "R(r1:z,r2:a)"],
    [bottom(), "⊥"],
    [equiv("B", "a", "b"), "(a ≈_B b)"],
    [flip(P("h1")), "~(P(of:h1))"],
    [and(P("a"), or(P("b"), implies(P("c"), bottom()))), "(P(of:a) ∧ (P(of:b) ∨ (P(of:c) → ⊥)))"],
    [forall("x", TOP_BOUNDARY, P("x")), "∀(x:⊤_B).P(of:x)"],
    [exists("y_2", "D", P("y_2"), atom("Q")), "∃(y_2:D ⊓ [Q()]).P(of:y_2)"],
    [refl(0, "B", "+", P("h"), 2), "Refl_0@Σ2(B ⊩+ P(of:h))"],
    [refl(1, "B", "-", ref("K")), "Refl_1(B ⊩- @K)"],
    [reflStatus(0, 0, "B", atom("A"), "Open"), "Refl_0@Σ0(B : A() == Open)"],
  ];
  for (const [item, key] of cases) {
    assert.equal(itemKey(item), key);
  }
}

function test_no_relation_reads_as_a_congruence(): void {
  // A relation named ≈_B is quoted; the congruence on B keeps its entry ≈_B.
  assert.deepEqual([...collectRelations(atom("≈_B"))], ['"≈_B"']);
  assert.deepEqual([...collectRelations(equiv("B", "x", "y"))], ["≈_B"]);
  assert.deepEqual([...collectRelations(and(atom("≈_B"), equiv("B", "x", "y")))].sort(), ['"≈_B"', "≈_B"].sort());
  assert.deepEqual([...collectRelations(equiv("B x", "a", "b"))], ['≈_"B x"']);
  assert.deepEqual([...collectRelations(and(atom("P"), equiv("B1", "a", "b")))], ["P", "≈_B1"]);
}

/** B with handles h1, h2, and B2 ⊑ B keeping h2 only; +c ≈_B h1 and -c ≈_B h2 refute the universal. */
function m1(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [handle("h1"), handle("h2"), handle("c")] });
  b.defineBoundary("B2", { parents: ["B"], handles: [handle("h2"), handle("c")] });
  return new InquiryEngine(b);
}

function test_m1_takes_a_relation_named_like_a_congruence_for_a_relation(): void {
  // The universal mentions the congruence on B and no relation named ≈_B, so that target is absent.
  const universal = forall("x", "B", equiv("B", "x", "c"));
  const absent = m1().refineBoundary({
    fromBoundary: "B",
    toBoundary: "B2",
    originalUniversal: universal,
    targetRelation: "≈_B",
    criterionItem: atom("Q", [{ role: "of", handle: "x" }]),
    criterionVariable: "x",
  });
  assert.equal(absent.ok ? "accepted" : absent.violation, "M1-target-absent");
  // A relation that is named ≈_B is found, and the check goes on to the refutation.
  const named = forall("x", "B", atom("≈_B", [{ role: "of", handle: "x" }]));
  const found = m1().refineBoundary({
    fromBoundary: "B",
    toBoundary: "B2",
    originalUniversal: named,
    targetRelation: "≈_B",
    criterionItem: atom("Q", [{ role: "of", handle: "x" }]),
    criterionVariable: "x",
  });
  assert.equal(found.ok ? "accepted" : found.violation, "M2-not-refuted");
  // A criterion that mentions the congruence on B does not reference a relation named ≈_B.
  const e = m1();
  e.observeNegative("B", atom("≈_B", [{ role: "of", handle: "h1" }]), "n1");
  const circular = e.refineBoundary({
    fromBoundary: "B",
    toBoundary: "B2",
    originalUniversal: named,
    targetRelation: "≈_B",
    criterionItem: equiv("B", "x", "h2"),
    criterionVariable: "x",
  });
  assert.notEqual(circular.ok ? "accepted" : circular.violation, "M1-circular");
}

function test_an_atom_has_one_key_whatever_the_order_of_its_roles(): void {
  // repro-locale-compare-ties-roles: localeCompare ties these names (NUL is ignorable); code units do not.
  const one = atom("P", [{ role: "r", handle: "a" }, { role: "r\u0000", handle: "a\u0000" }]);
  const two = atom("P", [{ role: "r\u0000", handle: "a\u0000" }, { role: "r", handle: "a" }]);
  assert.equal(itemKey(one), "P(r:a,r\u0000:a\u0000)");
  assert.equal(itemKey(two), itemKey(one));
  assert.equal(alphaKey(two), alphaKey(one));
  // Roles in code-unit order, role first, whatever order they come in: upper case before lower case.
  const mixed = [{ role: "b", handle: "h" }, { role: "B", handle: "h" }];
  assert.equal(itemKey(atom("P", mixed)), "P(B:h,b:h)");
  assert.equal(itemKey(atom("P", [...mixed].reverse())), "P(B:h,b:h)");
  // A repeated role orders by handle.
  const repeated = [{ role: "r", handle: "b" }, { role: "r", handle: "a" }];
  assert.equal(itemKey(atom("P", repeated)), "P(r:a,r:b)");
  assert.equal(itemKey(atom("P", [...repeated].reverse())), "P(r:a,r:b)");
  assert.equal(alphaKey(atom("P", repeated)), alphaKey(atom("P", [...repeated].reverse())));
  // Names are compared as written, with no normalization: é and e + U+0301 stay two handles.
  const composed = atom("P", [{ role: "r", handle: "é" }]);
  const decomposed = atom("P", [{ role: "r", handle: "é" }]);
  assert.notEqual(itemKey(composed), itemKey(decomposed));
  assert.notEqual(alphaKey(composed), alphaKey(decomposed));
  // The kernel takes one and two for one atom: +one and -two on B collide.
  const b = new BoundarySystem();
  b.defineBoundary("B", { handles: [handle("a"), handle("a\u0000")] });
  const e = new InquiryEngine(b);
  e.observePositive("B", one, "o1");
  e.observeNegative("B", two, "o2");
  assert.equal(e.evaluate().localStatus("B", one), "Collision");
}

test("names that hold punctuation are quoted and keep items apart", test_names_that_hold_punctuation_are_quoted_and_keep_items_apart);
test("an atom has one key whatever the order of its roles", test_an_atom_has_one_key_whatever_the_order_of_its_roles);
test("items whose names differ only in punctuation are different items", test_items_whose_names_differ_only_in_punctuation_are_different_items);
test("keys of ordinary names are unchanged", test_keys_of_ordinary_names_are_unchanged);
test("no relation reads as a congruence", test_no_relation_reads_as_a_congruence);
test("M1 takes a relation named like a congruence for a relation", test_m1_takes_a_relation_named_like_a_congruence_for_a_relation);
