import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, type HandleSpec } from "../src/boundary.ts";
import { verifyDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine } from "../src/engine.ts";
import {
  alphaKey,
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
  ref,
  refl,
  reflStatus,
  substituteHandle,
  type Item,
  type Polarity,
  type ReflectionStatus,
} from "../src/syntax.ts";
import { Rng } from "./differential-states.ts";
import { evaluatePi } from "./oracle/pi-sigma.ts";

// audit-alpha-equivalent-items: two items that differ only in the names of the handle variables
// their quantifiers bind are the same item (core.md §1 item 2). alphaKey decides whether two items
// are the same; itemKey shows them.

function handle(id: string): HandleSpec {
  return { id, criterion: `I(${id})`, kind: "structural" };
}

const p = (h: string): Item => atom("P", [{ role: "s", handle: h }]);
const q = (s: string, o: string): Item => atom("Q", [{ role: "s", handle: s }, { role: "o", handle: o }]);
const C = atom("C");

/** A boundary system with a quantifier domain D holding `handles` and a boundary B. */
function engineOver(handles: readonly string[] = ["a"]): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("D", { handles: handles.map(handle) });
  b.defineBoundary("B");
  return new InquiryEngine(b);
}

function test_items_that_differ_only_in_bound_variable_names_share_a_key(): void {
  const same = (one: Item, two: Item, what: string): void => {
    assert.notEqual(itemKey(one), itemKey(two), `${what}: the spellings show apart`);
    assert.equal(alphaKey(one), alphaKey(two), `${what}: one item`);
  };
  same(forall("x", "D", p("x")), forall("y", "D", p("y")), "a universal");
  same(exists("x", "D", p("x")), exists("y", "D", p("y")), "an existential");
  // The binder reaches its constraint as well as its body.
  same(forall("x", "D", p("x"), q("x", "a")), forall("y", "D", p("y"), q("y", "a")), "a constrained universal");
  same(
    forall("x", "D", exists("y", "D", q("x", "y"))),
    forall("u", "D", exists("v", "D", q("u", "v"))),
    "nested binders",
  );
  // The innermost binder of a name binds it.
  same(forall("x", "D", forall("x", "D", p("x"))), forall("y", "D", forall("z", "D", p("z"))), "a shadowed binder");
  // A binder that binds no occurrence.
  same(forall("x", "D", p("a")), forall("y", "D", p("a")), "an unused binder");
  // Binders inside compounds, congruences and reflections.
  same(and(forall("x", "D", p("x")), C), and(forall("y", "D", p("y")), C), "a conjunction");
  same(or(C, exists("x", "D", p("x"))), or(C, exists("y", "D", p("y"))), "a disjunction");
  same(implies(forall("x", "D", p("x")), C), implies(forall("y", "D", p("y")), C), "a conditional");
  same(flip(forall("x", "D", p("x"))), flip(forall("y", "D", p("y"))), "a flip");
  same(forall("x", "D", equiv("B", "x", "a")), forall("y", "D", equiv("B", "y", "a")), "a congruence");
  same(refl(0, "B", "+", forall("x", "D", p("x")), 0), refl(0, "B", "+", forall("y", "D", p("y")), 0), "a reflection");
  same(
    reflStatus(0, 0, "B", forall("x", "D", p("x")), "Grounded"),
    reflStatus(0, 0, "B", forall("y", "D", p("y")), "Grounded"),
    "a status reflection",
  );
  // A binder outside a reflection binds into its target.
  same(forall("x", "D", refl(0, "B", "+", p("x"))), forall("y", "D", refl(0, "B", "+", p("y"))), "a reflection under a binder");
}

function test_items_that_differ_otherwise_keep_apart(): void {
  const apart = (one: Item, two: Item, what: string): void => {
    assert.notEqual(alphaKey(one), alphaKey(two), what);
  };
  // A free handle is not a bound one, even when it bears the binder's name elsewhere.
  apart(forall("x", "D", p("x")), forall("x", "D", p("y")), "a bound and a free occurrence");
  apart(forall("x", "D", p("y")), forall("y", "D", p("y")), "a free handle and the binder it would meet");
  apart(forall("x", "D", p("a")), forall("x", "D", p("b")), "two free handles");
  // A free handle named like the depth of a binder is still a name.
  apart(forall("x", "D", p("x")), forall("x", "D", p("0")), "a bound occurrence and a handle named 0");
  // Which binder an occurrence refers to.
  apart(
    forall("x", "D", forall("y", "D", q("x", "y"))),
    forall("x", "D", forall("y", "D", q("y", "x"))),
    "the binder each role refers to",
  );
  apart(forall("x", "D", forall("y", "D", p("x"))), forall("x", "D", forall("y", "D", p("y"))), "the outer or the inner binder");
  // Everything but bound names counts as written.
  apart(forall("x", "D", p("x")), forall("x", "E", p("x")), "two domains");
  apart(forall("x", "D", p("x")), exists("x", "D", p("x")), "a universal and an existential");
  apart(forall("x", "D", p("x")), forall("x", "D", p("x"), p("x")), "a constraint and none");
  apart(forall("x", "D", p("x"), p("x")), forall("x", "D", p("x"), q("x", "x")), "two constraints");
  apart(forall("x", "D", p("x"), q("x", "a")), forall("x", "D", q("x", "a"), p("x")), "a constraint and a body swapped");
  apart(atom("P", [{ role: "s", handle: "a" }]), atom("P", [{ role: "o", handle: "a" }]), "two roles");
  apart(atom("P", [{ role: "s", handle: "a" }]), atom("Q", [{ role: "s", handle: "a" }]), "two relations");
  apart(equiv("B", "a", "b"), equiv("D", "a", "b"), "two congruence boundaries");
  apart(equiv("B", "a", "b"), equiv("B", "b", "a"), "a congruence reversed");
  apart(and(p("a"), p("b")), or(p("a"), p("b")), "a conjunction and a disjunction");
  apart(and(p("a"), p("b")), and(p("b"), p("a")), "a conjunction reversed");
  apart(implies(p("a"), p("b")), implies(p("b"), p("a")), "a conditional reversed");
  apart(flip(p("a")), flip(p("b")), "two flips");
  apart(ref("r"), ref("s"), "two references");
  apart(bottom(), ref("bottom"), "⊥ and a reference named like it");
  apart(refl(0, "B", "+", p("a")), refl(0, "B", "-", p("a")), "two polarities");
  apart(refl(0, "B", "+", p("a")), refl(1, "B", "+", p("a")), "two levels");
  apart(refl(Number.NaN, "B", "+", p("a")), refl(Number.POSITIVE_INFINITY, "B", "+", p("a")), "levels NaN and ∞");
  apart(refl(0, "B", "+", p("a")), refl(0, "B", "+", p("a"), 0), "a stage and none");
  apart(refl(0, "B", "+", p("a"), 0), refl(0, "B", "+", p("a"), 1), "two stages");
  apart(refl(0, "B", "+", p("a")), refl(0, "D", "+", p("a")), "two target boundaries");
  apart(refl(0, "B", "+", p("a")), refl(0, "B", "+", p("b")), "two targets");
  apart(reflStatus(0, 0, "B", p("a"), "Open"), reflStatus(0, 0, "B", p("a"), "Grounded"), "two statuses");
  apart(reflStatus(0, 0, "B", p("a"), "Grounded"), refl(0, "B", "+", p("a"), 0), "a status reflection and a judgment");
  // A status reflection's polarity plays no part, as in itemKey.
  const status = reflStatus(0, 0, "B", p("a"), "Open") as Extract<Item, { kind: "refl" }>;
  assert.equal(alphaKey({ ...status, targetPolarity: "-" }), alphaKey(status));
  assert.equal(itemKey({ ...status, targetPolarity: "-" }), itemKey(status));
}

function test_alpha_key_writes_the_nameless_tree(): void {
  // The encoding itself: every tree starts with its item's kind, ⊥ is its kind alone, a binder keeps
  // its domain and no name, a bound occurrence is the level of its binder (outermost 0), a free
  // handle is its name, and an atom's role-handle pairs are written as JSON and ordered by code units.
  const tree = (value: unknown): string => JSON.stringify(value);
  const pair = (role: string, h: string | number): string => JSON.stringify([role, h]);
  assert.equal(alphaKey(bottom()), tree("bottom"));
  assert.equal(alphaKey(C), tree(["atom", "C", []]));
  assert.equal(alphaKey(ref("r")), tree(["ref", "r"]));
  assert.equal(alphaKey(equiv("B", "a", "b")), tree(["equiv", "B", "a", "b"]));
  assert.equal(
    alphaKey(forall("x", "D", q("x", "a"), p("x"))),
    tree(["forall", "D", ["atom", "P", [pair("s", 0)]], ["atom", "Q", [pair("o", "a"), pair("s", 0)]]]),
  );
  assert.equal(
    alphaKey(exists("x", "D", forall("y", "D", q("x", "y")))),
    tree(["exists", "D", null, ["forall", "D", null, ["atom", "Q", [pair("o", 1), pair("s", 0)]]]]),
  );
  assert.equal(
    alphaKey(implies(and(C, flip(C)), or(bottom(), C))),
    tree(["implies", ["and", ["atom", "C", []], ["flip", ["atom", "C", []]]], ["or", "bottom", ["atom", "C", []]]]),
  );
  assert.equal(alphaKey(refl(0, "B", "+", p("a"), 1)), tree(["refl", "0", "1", "B", ["atom", "P", [pair("s", "a")]], "+"]));
  assert.equal(
    alphaKey(reflStatus(0, 1, "B", p("a"), "Open")),
    tree(["refl", "0", "1", "B", ["atom", "P", [pair("s", "a")]], "Open"]),
  );
}

function test_capture_renaming_changes_no_item(): void {
  // Substituting x for y under a binder x renames the binder, and the instance stays the same item.
  const open = forall("x", "D", q("x", "y"));
  const instance = substituteHandle(open, "y", "x");
  assert.equal(itemKey(instance), "∀(x_1:D).Q(o:x,s:x_1)");
  assert.equal(alphaKey(instance), alphaKey(forall("z", "D", q("z", "x"))));
  // In Π(Σ): ∀E of ∀(y : D) ∀(x : D) Q(s: x, o: y) at the handle x yields that instance, which
  // answers a query spelled with another binder.
  const e = engineOver(["x", "a"]);
  e.observePositive("B", forall("y", "D", open), "w");
  const query = forall("z", "D", q("z", "x"));
  const snap = e.evaluate([query]);
  assert.equal(snap.localStatus("B", query), "Grounded");
  assert.equal(snap.isLive("B", "+", instance), true);
  assert.equal(snap.universe().filter((it) => alphaKey(it) === alphaKey(query)).length, 1, "one row for the instance");
}

function test_alpha_variant_observations_collide(): void {
  // repro-bound-renaming-hides-conflict: opposite observations of two spellings of one item collide.
  const fx = forall("x", "D", p("x"));
  const fy = forall("y", "D", p("y"));
  const e = engineOver();
  e.observePositive("B", fx, "w1");
  e.observeNegative("B", fy, "w2");
  const snap = e.evaluate();
  assert.equal(snap.localStatus("B", fx), "Collision");
  assert.equal(snap.localStatus("B", fy), "Collision");
  assert.equal(snap.isCollisionFree(), false);
  assert.deepEqual(
    snap.revisionObligations().map((r) => `${r.boundary} ${r.itemKey}`).filter((r) => r.startsWith("B ")),
    ["B ∀(x:D).P(s:x)"],
    "one revision obligation, for the item",
  );
  // Each record's authority reads the same through either spelling.
  for (const pol of ["+", "-"] as const) {
    assert.equal(snap.authorityOf("B", pol, fy), snap.authorityOf("B", pol, fx));
  }
}

function test_an_observation_answers_every_spelling_of_its_item(): void {
  const fx = forall("x", "D", p("x"));
  const fy = forall("y", "D", p("y"));
  const ex = exists("x", "D", q("x", "a"));
  const ey = exists("y", "D", q("y", "a"));
  const e = engineOver();
  e.observePositive("D", fx, "w1");
  e.observeNegative("D", ex, "w2");
  const snap = e.evaluate([fy, ey]);
  assert.equal(snap.localStatus("D", fy), "Grounded");
  assert.equal(snap.authorityOf("D", "+", fy), "Live");
  assert.deepEqual(
    snap.liveGrounds("D", "+", fy).map((g) => (g.provenance.kind === "base" ? g.provenance.baseId : g.provenance.kind)),
    ["w1"],
  );
  assert.equal(snap.localStatus("D", ey), "Excluded");
  // One row per item, whichever spellings were tracked or queried.
  assert.equal(snap.universe().filter((it) => alphaKey(it) === alphaKey(fx)).length, 1);
  assert.equal(snap.universe().filter((it) => alphaKey(it) === alphaKey(ex)).length, 1);
  // The instance of either spelling is one item too.
  assert.equal(snap.localStatus("D", p("a")), "Grounded");
}

function test_each_item_is_shown_by_its_least_spelling(): void {
  const fx = forall("x", "D", p("x"));
  const fy = forall("y", "D", p("y"));
  for (const order of [
    [fy, fx],
    [fx, fy],
  ]) {
    const e = engineOver();
    order.forEach((it, i) => e.observePositive("B", it, `w${i}`));
    // Spellings that arise only as sub-items, in either order.
    e.addIncompatibility("B", and(order[0]!, C), atom("N"));
    e.addIncompatibility("B", and(order[1]!, C), atom("N"));
    const keys = e.evaluate().universe().map(itemKey);
    const label = `observed ${order.map(itemKey).join(", then ")}`;
    assert.ok(keys.includes("∀(x:D).P(s:x)"), `${label}: the least spelling is shown`);
    assert.ok(!keys.includes("∀(y:D).P(s:y)"), `${label}: no other spelling is shown`);
    assert.ok(keys.includes("(∀(x:D).P(s:x) ∧ C())"), `${label}: the least spelling of a compound is shown`);
    assert.ok(!keys.includes("(∀(y:D).P(s:y) ∧ C())"), `${label}: no other spelling of a compound is shown`);
  }
}

function test_the_oracle_takes_items_up_to_the_renaming_of_bound_variables(): void {
  // reading-alpha-equivalent-items: the oracle reads items through alphaKey and shows each by its least spelling.
  const fx = forall("x", "D", p("x"));
  const fy = forall("y", "D", p("y"));
  const fz = forall("z", "D", p("z"));
  const domains = (): BoundarySystem => {
    const b = new BoundarySystem();
    b.defineBoundary("D", { handles: [handle("a")] });
    b.defineBoundary("B");
    return b;
  };
  for (const [plus, minus] of [
    [fx, fy],
    [fy, fx],
  ] as const) {
    const label = `+${itemKey(plus)}, -${itemKey(minus)}`;
    const m = evaluatePi({
      boundaries: domains(),
      observations: [
        { boundary: "B", polarity: "+", item: plus },
        { boundary: "B", polarity: "-", item: minus },
      ],
      queries: [fz],
    });
    for (const spelling of [fx, fy, fz]) {
      assert.equal(m.at("B", spelling).localStatus, "Collision", `${label}: ${itemKey(spelling)} collides`);
    }
    const keys = m.universe.map(itemKey);
    assert.ok(keys.includes("∀(x:D).P(s:x)"), `${label}: the least spelling is shown`);
    assert.ok(!keys.includes(itemKey(fy)) && !keys.includes(itemKey(fz)), `${label}: no other spelling is shown`);
    assert.deepEqual(
      m.revisionObligations.filter((o) => o.boundary === "B").map((o) => itemKey(o.item)),
      ["∀(x:D).P(s:x)"],
      `${label}: one revision obligation, for the item`,
    );
    const atoms = m.groundProgram().atoms;
    assert.ok(atoms.includes("coll(B, ∀(x:D).P(s:x))"), `${label}: the ground atoms write the least spelling`);
    assert.ok(!atoms.some((name) => name.includes("∀(y:") || name.includes("∀(z:")), `${label}: and no other`);
    // The kernel agrees.
    const e = engineOver();
    e.observePositive("B", plus, "w1");
    e.observeNegative("B", minus, "w2");
    const snap = e.evaluate([fz]);
    assert.equal(snap.localStatus("B", fz), "Collision", `${label}: the kernel agrees`);
    assert.deepEqual(snap.universe().map(itemKey).sort(), [...keys].sort(), `${label}: the kernel shows the same spellings`);
  }
  // ∨E ranges over implications whose consequents are two spellings of one item.
  const disjunction = or(atom("A"), C);
  const m = evaluatePi({
    boundaries: domains(),
    observations: [
      { boundary: "B", polarity: "+", item: disjunction },
      { boundary: "B", polarity: "+", item: implies(atom("A"), fx) },
      { boundary: "B", polarity: "+", item: implies(C, fy) },
    ],
    queries: [fz],
  });
  assert.equal(m.at("B", fz).localStatus, "Grounded", "∨E in the oracle");
  const e = engineOver();
  e.observePositive("B", disjunction, "w1");
  e.observePositive("B", implies(atom("A"), fx), "w2");
  e.observePositive("B", implies(C, fy), "w3");
  assert.equal(e.evaluate([fz]).localStatus("B", fz), "Grounded", "∨E in the kernel");
}

// ----------------------------------------------------------------------------- proof steps

/** B holds h1 and h2 and the relations R and Rel; H ⊑ B is a domain; K is covered by K1 and K2. */
function proofWorld(): InquiryEngine {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["R", "Rel"], handles: [handle("h1"), handle("h2")] });
  b.defineBoundary("H", { parents: ["B"], handles: [handle("h1"), handle("h2")] });
  b.defineBoundary("K");
  b.defineBoundary("K1", { parents: ["K"] });
  b.defineBoundary("K2", { parents: ["K"] });
  b.declareDisjoint("K1", "K2");
  const e = new InquiryEngine(b);
  e.witnessCover("K", ["K1", "K2"]);
  return e;
}

const r = (h: string): Item => atom("R", [{ role: "arg", handle: h }]);
const rel = (from: string, to: string): Item => atom("Rel", [{ role: "from", handle: from }, { role: "to", handle: to }]);
const allR = (v: string): Item => forall(v, "H", r(v));

function live(boundary: string, item: Item, polarity: Polarity = "+"): ProofNode {
  return { kind: "live-ground", boundary, polarity, item };
}

function accepted(e: InquiryEngine, proof: ProofNode, what: string): Item {
  const res = verifyDerivation(e, proof);
  assert.equal(res.ok ? "accepted" : `${res.violation}: ${res.reason}`, "accepted", what);
  return res.ok ? res.item : bottom();
}

function test_proof_steps_match_items_up_to_bound_variable_names(): void {
  // implies-elim: the premise spells the antecedent's binder differently.
  {
    const e = proofWorld();
    e.observePositive("B", allR("y"), "w1");
    e.observePositive("B", implies(allR("x"), C), "w2");
    const item = accepted(e, { kind: "implies-elim", premise: live("B", allR("y")), conditional: live("B", implies(allR("x"), C)) }, "implies-elim");
    assert.equal(itemKey(item), "C()");
  }
  // A step whose item differs otherwise is still refused.
  {
    const e = proofWorld();
    const swapped = forall("x", "H", forall("y", "H", rel("y", "x")));
    e.observePositive("B", forall("x", "H", forall("y", "H", rel("x", "y"))), "w1");
    e.observePositive("B", implies(swapped, C), "w2");
    const res = verifyDerivation(e, {
      kind: "implies-elim",
      premise: live("B", forall("x", "H", forall("y", "H", rel("x", "y")))),
      conditional: live("B", implies(swapped, C)),
    });
    assert.equal(res.ok ? "accepted" : res.violation, "type-mismatch", "a premise whose binders refer elsewhere");
  }
  // forall-intro: the body derives the template with its inner binder spelled differently.
  {
    const e = proofWorld();
    e.observePositive("B", forall("x", "H", forall("w", "H", rel("x", "w"))), "w1");
    const item = accepted(
      e,
      {
        kind: "forall-intro",
        boundary: "B",
        variable: "x",
        domain: "H",
        eigenvar: "e",
        templateBody: forall("z", "H", rel("x", "z")),
        body: { kind: "forall-elim", universal: live("B", forall("x", "H", forall("w", "H", rel("x", "w")))), term: "e" },
      },
      "forall-intro",
    );
    assert.equal(alphaKey(item), alphaKey(forall("u", "H", forall("v", "H", rel("u", "v")))));
  }
  // forall-elim: the constraint proof spells the constraint's binder differently.
  {
    const e = proofWorld();
    const universal = forall("x", "H", r("x"), forall("y", "H", rel("x", "y")));
    e.observePositive("B", universal, "w1");
    e.observePositive("B", forall("w", "H", rel("h1", "w")), "w2");
    const item = accepted(
      e,
      { kind: "forall-elim", universal: live("B", universal), term: "h1", constraintProof: live("B", forall("w", "H", rel("h1", "w"))) },
      "forall-elim with a constraint",
    );
    assert.equal(itemKey(item), "R(arg:h1)");
  }
  // exists-intro: the witness proof and the constraint proof spell the template's binders differently.
  {
    const e = proofWorld();
    e.observePositive("B", forall("w", "H", rel("h1", "w")), "w1");
    e.observePositive("B", forall("v", "H", rel("v", "h1")), "w2");
    const item = accepted(
      e,
      {
        kind: "exists-intro",
        witnessTerm: "h1",
        variable: "x",
        domain: "H",
        templateBody: forall("z", "H", rel("x", "z")),
        witnessProof: live("B", forall("w", "H", rel("h1", "w"))),
        domainConstraint: forall("z", "H", rel("z", "x")),
        constraintProof: live("B", forall("v", "H", rel("v", "h1"))),
      },
      "exists-intro",
    );
    assert.equal(alphaKey(item), alphaKey(exists("u", "H", forall("v", "H", rel("u", "v")), forall("v", "H", rel("v", "u")))));
  }
  // or-elim: the branches derive two spellings of one item.
  {
    const e = proofWorld();
    e.observePositive("B", or(atom("A"), C), "w1");
    e.observePositive("B", allR("x"), "w2");
    const item = accepted(
      e,
      {
        kind: "or-elim",
        disjunction: live("B", or(atom("A"), C)),
        leftAssumpId: "l",
        leftBranch: live("B", allR("x")),
        rightAssumpId: "r",
        rightBranch: live("B", allR("y")),
      },
      "or-elim",
    );
    assert.equal(alphaKey(item), alphaKey(allR("z")));
  }
  // or-cover-intro and cover-glue: the cells witness spellings of the item the step names.
  {
    const e = proofWorld();
    e.observePositive("K1", allR("y"), "w1");
    e.observePositive("K2", allR("z"), "w2");
    accepted(
      e,
      {
        kind: "or-cover-intro",
        boundary: "K",
        left: allR("x"),
        right: atom("A"),
        cellProofs: [
          { cell: "K1", proof: live("K1", allR("y")) },
          { cell: "K2", proof: live("K2", allR("z")) },
        ],
      },
      "or-cover-intro",
    );
    accepted(
      e,
      {
        kind: "cover-glue",
        boundary: "K",
        item: allR("x"),
        cellProofs: [
          { cell: "K1", proof: live("K1", allR("y")) },
          { cell: "K2", proof: live("K2", allR("z")) },
        ],
      },
      "cover-glue",
    );
  }
  // The grounds a proof requires are listed once per item, whichever spellings its leaves use.
  {
    const e = proofWorld();
    e.observePositive("B", allR("x"), "w1");
    const res = verifyDerivation(e, { kind: "and-intro", left: live("B", allR("x")), right: live("B", allR("y")) });
    assert.ok(res.ok, "and-intro");
    assert.equal(res.ok ? res.requiredGrounds.length : -1, 1, "one ground dependency");
  }
}

// ------------------------------------------------------------- alphaKey against renaming

const HIDDEN = "⁣";

/**
 * The item with every binder renamed to a name made of its depth and a character no generated
 * name holds: an independent way to compare items up to bound variable names, through itemKey.
 */
function canonical(item: Item, env: ReadonlyMap<string, string> = new Map(), depth = 0): Item {
  const h = (name: string): string => env.get(name) ?? name;
  switch (item.kind) {
    case "atom":
      return atom(item.relation, item.roles.map((role) => ({ role: role.role, handle: h(role.handle) })));
    case "bottom":
    case "ref":
      return item;
    case "equiv":
      return equiv(item.boundary, h(item.left), h(item.right));
    case "flip":
      return flip(canonical(item.inner, env, depth));
    case "and":
      return and(canonical(item.left, env, depth), canonical(item.right, env, depth));
    case "or":
      return or(canonical(item.left, env, depth), canonical(item.right, env, depth));
    case "implies":
      return implies(canonical(item.antecedent, env, depth), canonical(item.consequent, env, depth));
    case "forall":
    case "exists": {
      const name = `${HIDDEN}${depth}`;
      const inner = new Map(env).set(item.variable, name);
      const body = canonical(item.body, inner, depth + 1);
      const constraint = item.domainConstraint === undefined ? undefined : canonical(item.domainConstraint, inner, depth + 1);
      return item.kind === "forall" ? forall(name, item.domain, body, constraint) : exists(name, item.domain, body, constraint);
    }
    case "refl":
      return { ...item, targetItem: canonical(item.targetItem, env, depth) };
  }
}

const VARIABLES = ["x", "y"] as const;
const HANDLES = ["a", "x", "y"] as const;

function randomItem(rng: Rng, depth: number): Item {
  const kind = rng.int(0, depth > 0 ? 10 : 2);
  switch (kind) {
    case 0:
      return atom(
        rng.pick(["P", "Q"] as const),
        Array.from({ length: rng.int(1, 2) }, () => ({ role: rng.pick(["s", "o"] as const), handle: rng.pick(HANDLES) })),
      );
    case 1:
      return rng.bool(0.5) ? bottom() : ref(rng.pick(["r", "s"] as const));
    case 2:
      return equiv(rng.pick(["B", "D"] as const), rng.pick(HANDLES), rng.pick(HANDLES));
    case 3:
      return flip(randomItem(rng, depth - 1));
    case 4:
      return and(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
    case 5:
      return or(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
    case 6:
      return implies(randomItem(rng, depth - 1), randomItem(rng, depth - 1));
    case 7:
    case 8: {
      const make = kind === 7 ? forall : exists;
      const constraint = rng.bool(0.3) ? randomItem(rng, depth - 1) : undefined;
      return make(rng.pick(VARIABLES), rng.pick(["D", "E"] as const), randomItem(rng, depth - 1), constraint);
    }
    case 9: {
      const status = rng.bool(0.4) ? rng.pick(["Open", "Grounded"] as const) : undefined;
      const stage = rng.bool(0.5) ? 0 : undefined;
      return {
        kind: "refl",
        reflectedLevel: rng.pick([0, 1, Number.NaN]),
        targetBoundary: rng.pick(["B", "D"] as const),
        targetPolarity: rng.pick(["+", "-"] as const),
        targetItem: randomItem(rng, depth - 1),
        ...(stage === undefined ? {} : { targetStage: stage }),
        ...(status === undefined ? {} : { targetStatus: status as ReflectionStatus }),
      };
    }
    default:
      return forall(rng.pick(VARIABLES), "D", randomItem(rng, depth - 1));
  }
}

let freshCount = 0;

/** The item with its binders renamed to fresh names and its roles shuffled: the same item. */
function respell(item: Item, rng: Rng, env: ReadonlyMap<string, string> = new Map()): Item {
  const h = (name: string): string => env.get(name) ?? name;
  switch (item.kind) {
    case "atom": {
      const roles = item.roles.map((role) => ({ role: role.role, handle: h(role.handle) }));
      return atom(item.relation, rng.bool(0.5) ? roles.reverse() : roles);
    }
    case "bottom":
    case "ref":
      return item;
    case "equiv":
      return equiv(item.boundary, h(item.left), h(item.right));
    case "flip":
      return flip(respell(item.inner, rng, env));
    case "and":
      return and(respell(item.left, rng, env), respell(item.right, rng, env));
    case "or":
      return or(respell(item.left, rng, env), respell(item.right, rng, env));
    case "implies":
      return implies(respell(item.antecedent, rng, env), respell(item.consequent, rng, env));
    case "forall":
    case "exists": {
      freshCount += 1;
      const name = `v${freshCount}`;
      const inner = new Map(env).set(item.variable, name);
      const body = respell(item.body, rng, inner);
      const constraint = item.domainConstraint === undefined ? undefined : respell(item.domainConstraint, rng, inner);
      return item.kind === "forall" ? forall(name, item.domain, body, constraint) : exists(name, item.domain, body, constraint);
    }
    case "refl":
      return { ...item, targetItem: respell(item.targetItem, rng, env) };
  }
}

function test_alpha_key_agrees_with_comparison_after_renaming_binders(): void {
  const rng = new Rng(20261129);
  let equal = 0;
  let differ = 0;
  for (let i = 0; i < 3000; i++) {
    const one = randomItem(rng, rng.int(0, 3));
    const two = rng.bool(0.4) ? respell(one, rng) : randomItem(rng, rng.int(0, 3));
    assert.equal(typeof alphaKey(one), "string", "every item has a string key");
    const same = itemKey(canonical(one)) === itemKey(canonical(two));
    assert.equal(alphaKey(one) === alphaKey(two), same, `${itemKey(one)} and ${itemKey(two)}`);
    if (same) {
      equal += 1;
    } else {
      differ += 1;
    }
  }
  assert.ok(equal > 500 && differ > 500, `both outcomes are exercised (${equal} equal, ${differ} apart)`);
}

test("items that differ only in bound variable names share a key", test_items_that_differ_only_in_bound_variable_names_share_a_key);
test("items that differ otherwise keep apart", test_items_that_differ_otherwise_keep_apart);
test("alphaKey writes the nameless tree", test_alpha_key_writes_the_nameless_tree);
test("capture renaming changes no item", test_capture_renaming_changes_no_item);
test("α-variant observations collide", test_alpha_variant_observations_collide);
test("an observation answers every spelling of its item", test_an_observation_answers_every_spelling_of_its_item);
test("each item is shown by its least spelling", test_each_item_is_shown_by_its_least_spelling);
test("the oracle takes items up to the renaming of bound variables", test_the_oracle_takes_items_up_to_the_renaming_of_bound_variables);
test("proof steps match items up to bound variable names", test_proof_steps_match_items_up_to_bound_variable_names);
test("alphaKey agrees with comparison after renaming binders", test_alpha_key_agrees_with_comparison_after_renaming_binders);
