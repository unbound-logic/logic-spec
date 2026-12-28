/**
 * CORE-22 (spec/core.md §2 item 7), the links that M1 (i) follows from the splitting criterion to the
 * narrowed claim, on the kernel. The named cases play the laws before the request, where a link
 * refuses it, and after it, where the record stands with the same code as an obligation. One property
 * test reads the rule instances that fire and finds a link, a move or a kept literal for each premise,
 * so the links cover the rules of core.md §5 item 14; two others look for a claim that the criterion
 * supports and no check reports, on the states of test/random-links.ts, whose number
 * UL_FUZZ_MULTIPLIER scales. The oracle (test/oracle/pi-sigma.ts) says what `+δ(h)` supports; on a
 * state with a recorded theorem or a reflection, which the oracle does not evaluate, the kernel's own
 * evaluation does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { BoundarySystem, TOP_BOUNDARY, type HandleSpec } from "../src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation, type ProofNode } from "../src/deduction.ts";
import { InquiryEngine, type GroundDependency, type Link, type LocalStatus, type M1RefinementRequest, type RuleName } from "../src/engine.ts";
import { GovernedInquiry } from "../src/governed.ts";
import { guardOf } from "../src/guards.ts";
import { and, bottom, computeItemLevel, equiv, exists, flip, forall, implies, itemKey, or, ref, refl, reflStatus, signedLiterals, type Item, type Polarity } from "../src/syntax.ts";
import { Rng, suiteSeeds } from "./differential-states.ts";
import { evaluatePi } from "./oracle/pi-sigma.ts";
import { KNOWN, play, predicate, randomLinkCase, randomNotKnownCase, type Known, type LinkCase, type Predicate } from "./random-links.ts";
import { kernelRefine, namedRefineCases, runRefineCase, type RefineWorld } from "./random-refinements.ts";

const RELATIONS = ["A", "Marked", "P", "Q", "R", "Z"] as const;
const A = predicate("A");
const Marked = predicate("Marked");
const P = predicate("P");
const Q = predicate("Q");
const R = predicate("R");
const Z = predicate("Z");
const POLARITIES = ["+", "-"] as const;

const without = (...ids: string[]) => ({ handleFilter: (h: HandleSpec) => !ids.includes(h.id) });

/** `W ⊒ B ⊒ M ⊒ T`, where `T` has no `c`; `N` beside `M`; `C1` and `C2` below `T`. */
function regimes(kind: HandleSpec["kind"] = "contingent"): BoundarySystem {
  const bs = new BoundarySystem();
  bs.defineBoundary("W", { nativeRelations: RELATIONS, handles: ["c", "h", "k"].map((id) => ({ id, criterion: "I", kind })) });
  bs.defineBoundary("B", { parents: ["W"] });
  bs.defineBoundary("M", { parents: ["B"] });
  bs.defineBoundary("N", { parents: ["B"] });
  bs.defineBoundary("T", { parents: ["M"], ...without("c") });
  bs.defineBoundary("C1", { parents: ["T"] });
  bs.defineBoundary("C2", { parents: ["T"] });
  return bs;
}

type Laws = (e: InquiryEngine) => void;

const inquiry = (...laws: Laws[]): InquiryEngine => played(new InquiryEngine(regimes()), laws);
const played = (e: InquiryEngine, laws: readonly Laws[]): InquiryEngine => {
  laws.forEach((law) => law(e));
  return e;
};
const refuteA: Laws = (e) => e.observeNegative("W", A("c"), "ac");
const excise: Laws = (e) => {
  e.observeNegative("W", Marked("c"), "mc");
  e.observePositive("W", Marked("h"), "mh");
};
/** An observation that no case reads: it closes a stage. */
const wait: Laws = (e) => e.observePositive("W", P("k"), `wait${e.stage}`);

/** Narrows `∀(x : from) body(x)` to `T` by `criterion`. */
const ask = (over: { from?: string; body?: Predicate; target?: string; criterion?: Predicate } = {}): M1RefinementRequest => {
  const { from = "B", body = A, target = "A", criterion = Marked } = over;
  return { fromBoundary: from, toBoundary: "T", originalUniversal: forall("x", from, body("x")), targetRelation: target, criterionItem: criterion("x") };
};
const verdict = (e: InquiryEngine, request: M1RefinementRequest): string => {
  const r = e.refineBoundary(request);
  return r.ok ? "admitted" : r.violation;
};
const standing = (e: InquiryEngine): readonly string[] => e.evaluate().standingObligations().map((o) => o.code);

type Judged = { readonly first: string; readonly after: readonly string[] };
/** The laws link the criterion to the claim: refused after them, and flagged when they come later. */
const LINKED: Judged = { first: "M1-circular", after: ["M1-circular"] };
const CLEAR: Judged = { first: "admitted", after: [] };

/** An inquiry in which `request` is admitted before `laws`. */
function admittedFirst(laws: Laws, request = ask(), before: Laws = refuteA): InquiryEngine {
  const e = inquiry(before, excise);
  assert.equal(verdict(e, request), "admitted", "nothing links the criterion to the claim before the laws");
  laws(e);
  return e;
}

/** One rule, two verdicts (core.md §2 item 7): on the request after `laws`, and on the record of one before them. */
const judge = (laws: Laws, request = ask(), before: Laws = refuteA): Judged => ({
  first: verdict(inquiry(before, excise, laws), request),
  after: standing(admittedFirst(laws, request, before)),
});

/** Whether `laws` make `A(h)` `Live` on the target, once the stage they leave current has closed. */
const supported = (laws: Laws): boolean => inquiry(refuteA, excise, laws, wait).evaluate([A("h")]).isLive("T", "+", A("h"));

/** The status and the authorities of every relation at every handle on every boundary. */
function statuses(e: InquiryEngine): readonly string[] {
  const items = RELATIONS.flatMap((r) => ["c", "h", "k"].map(predicate(r)));
  const snap = e.evaluate(items);
  return e.boundaries.nonEmptyBoundaries().flatMap((b) =>
    items.map((it) => `${b} ${itemKey(it)} ${snap.localStatus(b, it)} ${snap.authorityOf(b, "+", it)} ${snap.authorityOf(b, "-", it)}`),
  );
}

/** From `Marked(h)` to `A(h)`, by laws of one kind on the boundary `at`. */
const LINKS: Readonly<Record<string, (at: string) => Laws>> = {
  conditional: (at) => (e) => e.observePositive(at, implies(Marked("h"), A("h")), "l"),
  "constrained universal": (at) => (e) => e.observePositive(at, forall("y", "W", A("y"), Marked("y")), "l"),
  incompatibility: (at) => (e) => void e.addIncompatibility(at, Marked("h"), flip(A("h")), "l"),
  "incompatibility, the other way round": (at) => (e) => void e.addIncompatibility(at, flip(A("h")), Marked("h"), "l"),
  congruence: (at) => (e) => {
    e.observePositive(at, implies(Marked("h"), equiv(at, "h", "k")), "l");
    e.observePositive(at, A("k"), "ak");
  },
  "recorded theorem, by a ground": (at) => (e) => e.recordTheorem(at, "+", A("h"), "l", [], [{ boundary: at, polarity: "+", item: Marked("h") }]),
  "recorded theorem, by a named observation": (at) => (e) => e.recordTheorem(at, "+", A("h"), "l", ["mh"]),
  "reflection of a closed stage": (at) => (e) => e.observePositive(at, implies(refl(1, "W", "+", Marked("h"), e.stage), A("h")), "l"),
  "status reflection of a closed stage": (at) => (e) =>
    e.observePositive(at, implies(reflStatus(1, e.stage, "W", Marked("h"), "Grounded"), A("h")), "l"),
  "named reference": (at) => (e) => {
    e.observePositive(at, implies(Marked("h"), ref("N")), "l1");
    e.observePositive(at, implies(ref("N"), A("h")), "l2");
  },
  "an item without a relation": (at) => (e) => {
    e.observePositive(at, implies(Marked("h"), implies(bottom(), bottom())), "l1");
    e.observePositive(at, implies(implies(bottom(), bottom()), A("h")), "l2");
  },
};

function test_each_link_kind_is_refused_first_and_flagged_after(): void {
  for (const [kind, link] of Object.entries(LINKS)) {
    assert.ok(supported(link("W")), `${kind} takes the criterion to the claim`);
    // The record of the request is all that differs between the two orders, and no status reads it.
    assert.deepEqual(statuses(admittedFirst(link("T"))), statuses(inquiry(refuteA, excise, link("T"))), kind);
    // On the target, between target and source, and above the source: the move down reaches the target.
    for (const at of ["T", "M", "W"]) {
      assert.deepEqual(judge(link(at)), LINKED, `${kind} on ${at}`);
    }
  }
  const fromCells: Laws = (e) => {
    e.observePositive("C1", implies(Marked("h"), A("h")), "l");
    e.observePositive("C2", A("h"), "a");
    e.witnessCover("T", ["C1", "C2"], "cover");
  };
  assert.ok(supported(fromCells));
  assert.deepEqual(judge(fromCells), LINKED, "the move from a cell to the boundary it covers");
  const ahead: Laws = (e) => e.observePositive("T", implies(refl(1, "W", "+", Marked("h"), 20), A("h")), "l");
  assert.deepEqual(judge(ahead), LINKED, "a reflection of a stage that lies ahead");
  const current: Laws = (e) => e.observePositive("T", implies(refl(1, "W", "+", Marked("h"), e.stage + 1), A("h")), "l");
  assert.deepEqual(judge(current), LINKED, "a reflection of the stage that the request reads");
  const conjunction: Laws = (e) => e.observePositive("T", implies(refl(1, "W", "+", and(Marked("h"), Z("h")), 40), A("h")), "l");
  assert.deepEqual(judge(conjunction), LINKED, "a reflection that judges more than the criterion touches");
  const noSuchStage: Laws = (e) => e.observePositive("T", implies(refl(1, "W", "+", Marked("h"), -1), A("h")), "l");
  assert.deepEqual(judge(noSuchStage), LINKED, "a reflection of a stage that no inquiry has");
  const negative: Laws = (e) => {
    e.observePositive("T", implies(Marked("h"), equiv("T", "h", "k")), "l");
    e.observeNegative("T", Q("k"), "qk");
  };
  const notQ = ask({ body: (x) => flip(Q(x)), target: "Q" });
  const refuteNotQ: Laws = (e) => e.observePositive("W", Q("c"), "qc");
  assert.deepEqual(judge(negative, notQ, refuteNotQ), LINKED, "a congruence, for a negative claim");
  for (const [left, right] of [[Marked("h"), Q("h")], [Q("h"), Marked("h")]] as const) {
    const exclusion: Laws = (e) => void e.addIncompatibility("T", left, right, "l");
    assert.deepEqual(judge(exclusion, notQ, refuteNotQ), LINKED, `an incompatibility of ${itemKey(left)}, for a negative claim`);
  }
  const noStage: Laws = (e) => e.observePositive("T", implies(refl(1, "W", "+", Marked("h")), A("h")), "l");
  assert.equal(supported(noStage), false);
  assert.deepEqual(judge(noStage), CLEAR, "a reflection without a stage takes no value");
}

function test_a_theorem_links_while_its_cover_is_witnessed(): void {
  const onACover: Laws = (e) => {
    e.witnessCover("T", ["C1", "C2"], "cover");
    e.recordTheorem("T", "+", A("h"), "l", [], [{ boundary: "T", polarity: "+", item: Marked("h") }], [{ boundary: "T", cells: ["C1", "C2"] }]);
  };
  assert.deepEqual(judge(onACover), LINKED);
  assert.deepEqual(judge(together(onACover, (e) => e.withdraw("cover"))), CLEAR);
}

const onB = (item: Item): GroundDependency => ({ boundary: "B", polarity: "+", item });
const cite = (item: Item, baseId?: string): ProofNode => ({ kind: "live-ground", ...onB(item), ...(baseId === undefined ? {} : { baseId }) });
const assumed = (assumptionId: string): ProofNode => ({ kind: "assume", assumptionId, boundary: "B" });
const admit = (proof: ProofNode, id: string): Laws => (e) => {
  const r = admitVerifiedDerivation(e, proof, id);
  assert.ok(r.ok, r.ok ? "" : r.reason);
};

function test_a_theorem_links_from_a_reflection_its_proof_introduces(): void {
  // Marked(h) is on record from stage 3, which is where the reflection reads it.
  const marked = refl(0, "W", "+", Marked("h"), 3);
  const either = or(implies(marked, A("h")), A("h"));
  const law: Laws = (e) => e.observePositive("B", either, "l");
  const claimBy = (premise: ProofNode): ProofNode => ({
    kind: "or-elim",
    disjunction: cite(either),
    leftAssumpId: "l",
    leftBranch: { kind: "implies-elim", conditional: assumed("l"), premise },
    rightAssumpId: "r",
    rightBranch: assumed("r"),
  });
  const theorem = admit(claimBy({ kind: "refl-intro", boundary: "B", reflItem: marked }), "t");
  assert.deepEqual(judge(law), CLEAR, "the law without the theorem");
  assert.deepEqual(judge(together(law, theorem)), LINKED);
  // A reflection that the proof introduces and then drops is one of what it introduces all the same.
  const pair: ProofNode = { kind: "and-intro", left: claimBy({ kind: "refl-intro", boundary: "B", reflItem: marked }), right: { kind: "refl-intro", boundary: "B", reflItem: marked } };
  assert.deepEqual(judge(together(law, admit({ kind: "and-elim", pair, side: "left" }, "t"))), LINKED);
}

/** `k ≈_B k ∧ (A(h) → A(h))`, by a proof of its first part. */
const withTautology = (left: ProofNode): ProofNode => ({
  kind: "and-intro",
  left,
  right: { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: A("h"), body: assumed("a") },
});
const IDENTITY: ProofNode = { kind: "equiv-refl", boundary: "B", term: "k" };
/** A criterion with an equality in it; nothing records `A` of a handle that stays. */
const markedAndSame = ask({ criterion: (x) => and(Marked(x), equiv("B", x, x)) });

function test_a_theorem_does_not_link_from_an_identity_its_proof_introduces(): void {
  assert.deepEqual(judge(admit(withTautology(IDENTITY), "t"), markedAndSame), CLEAR);
  // Over a variable too, which stands for each handle of its domain.
  const each: ProofNode = {
    kind: "forall-intro",
    boundary: "B",
    variable: "x",
    domain: "B",
    eigenvar: "y",
    templateBody: equiv("B", "x", "x"),
    body: { kind: "equiv-refl", boundary: "B", term: "y" },
  };
  assert.deepEqual(judge(admit(withTautology(each), "t"), markedAndSame), CLEAR);
}

function test_a_theorem_links_from_an_identity_it_cites(): void {
  const same = equiv("B", "k", "k");
  const record: Laws = (e) => e.observePositive("B", same, "s");
  const cited: Readonly<Record<string, Laws>> = {
    "from a theorem": together(admit(IDENTITY, "s"), admit(withTautology(cite(same)), "t")),
    "from a record": together(record, admit(withTautology(cite(same)), "t")),
    "from an observation it names": together(record, admit(withTautology(cite(same, "s")), "t")),
    "beside the same one introduced": together(record, admit({ kind: "and-intro", left: IDENTITY, right: withTautology(cite(same)) }, "t")),
  };
  for (const [name, laws] of Object.entries(cited)) {
    assert.deepEqual(judge(laws, markedAndSame), LINKED, name);
    assert.deepEqual(judge(laws), CLEAR, `${name}, without the equality in the criterion`);
  }
}

function test_a_link_on_the_target_is_seen_from_the_parent_and_from_a_grandparent(): void {
  const link = LINKS["conditional"]!;
  for (const from of ["M", "B", "W"]) {
    for (const at of ["T", "M"]) {
      assert.deepEqual(judge(link(at), ask({ from })), LINKED, `on ${at}, from ${from}`);
    }
    for (const at of ["N", "C1"]) {
      assert.deepEqual(judge(link(at), ask({ from })), CLEAR, `on ${at}, beside the target or below it, from ${from}`);
    }
    const onSibling: Laws = (e) => {
      e.boundaries.defineBoundary("Sibling", { parents: ["M"], ...without("c") });
      link("Sibling")(e);
    };
    assert.deepEqual(judge(onSibling, ask({ from })), CLEAR, `on a sibling of the target, from ${from}`);
  }
}

/** Laws that no rule takes from the criterion to the claim. */
function test_what_leads_nowhere_links_nothing(): void {
  const apart: Readonly<Record<string, Laws>> = {
    "a shared consequence": (e) => {
      e.observePositive("T", implies(Marked("h"), Z("h")), "l1");
      e.observePositive("T", implies(A("h"), Z("h")), "l2");
    },
    "a shared exclusion": (e) => {
      e.addIncompatibility("T", Marked("h"), Z("h"), "l1");
      e.addIncompatibility("T", A("h"), Z("h"), "l2");
    },
    "a claim that leads to the criterion": (e) => e.observePositive("T", implies(A("h"), Marked("h")), "l"),
    "a constrained existential": (e) => e.observePositive("T", exists("y", "W", A("y"), Marked("y")), "l"),
    "a conditional that is contradicted": (e) => {
      e.observePositive("M", implies(Marked("h"), A("h")), "l1");
      e.observeNegative("M", implies(Marked("h"), A("h")), "l2");
    },
    "a constrained universal that is contradicted": (e) => {
      e.observePositive("M", forall("y", "W", A("y"), Marked("y")), "l1");
      e.observeNegative("M", forall("y", "W", A("y"), Marked("y")), "l2");
    },
    "a congruence of a boundary below": (e) => {
      e.observePositive("T", implies(Marked("h"), equiv("C1", "h", "k")), "l");
      e.observePositive("T", A("k"), "ak");
    },
    "a congruence of a boundary that does not have the relation": (e) => {
      e.observePositive("T", implies(Marked("h"), equiv(TOP_BOUNDARY, "h", "k")), "l");
      e.observePositive("T", A("k"), "ak");
    },
    "a congruence, and a claim with no Live instance": (e) => {
      e.observePositive("T", implies(Marked("h"), equiv("T", "h", "k")), "l");
      e.observePositive("T", implies(P("h"), A("h")), "pa");
    },
    "two laws that do not meet": (e) => {
      e.observePositive("N", implies(Marked("h"), R("h")), "l1");
      e.observePositive("T", implies(R("h"), A("h")), "l2");
    },
    "an incompatibility beside the target": (e) => void e.addIncompatibility("N", Marked("h"), flip(A("h")), "l"),
    "a law beside the target, which a cover witnesses": (e) => {
      e.observePositive("N", implies(Marked("h"), A("h")), "l");
      e.witnessCover("T", ["C1", "C2"], "cover");
    },
    "a theorem on an observation that is retracted": (e) => {
      e.observePositive("T", R("h"), "r");
      e.recordTheorem("T", "+", A("h"), "l", ["r"], [{ boundary: "T", polarity: "+", item: Marked("h") }]);
      e.retract("r");
    },
  };
  for (const [name, laws] of Object.entries(apart)) {
    assert.deepEqual(judge(laws), CLEAR, name);
  }
  // The refinements that the worked examples ratify.
  let admitted = 0;
  for (const c of namedRefineCases().filter(({ label }) => /^(worked example|Corollary)/.test(label))) {
    const world = runRefineCase(c, (_world, step, answer) => {
      admitted += step.kind === "request" && answer?.verdict === "admitted" ? 1 : 0;
    });
    assert.deepEqual(standing(world.engine), [], c.label);
  }
  assert.equal(admitted, 4);
}

/** Every kind of item, with a name that holds a character of another literal's spelling. */
function test_signed_literals_of_every_kind(): void {
  const literals = (item: Item, polarity: "+" | "-" = "+"): readonly string[] => [...signedLiterals(item, polarity)];
  const [a, m, r] = [A("x"), Marked("x"), R("x")];
  const cases: readonly (readonly [Item, readonly string[], readonly string[]])[] = [
    [a, ["+A"], ["-A"]],
    [equiv("T", "h", "k"), ["+≈_T"], ["-≈_T"]],
    [bottom(), ["+(⊥)"], ["-(⊥)"]],
    [ref("N"), ["+ref N"], ["-ref N"]],
    [refl(1, "B", "+", implies(a, m)), ["+⊩A", "+⊩Marked"], ["-⊩A", "-⊩Marked"]],
    [reflStatus(1, 3, "B", equiv("T", "h", "k"), "Open"), ["+⊩(⊥)"], ["-⊩(⊥)"]],
    [flip(a), ["-A"], ["+A"]],
    [and(a, m), ["+A", "+Marked"], ["-A", "-Marked"]],
    [or(a, flip(m)), ["+A", "-Marked"], ["-A", "+Marked"]],
    [implies(a, m), ["-A", "+Marked"], ["+A", "-Marked"]],
    [exists("y", "B", a), ["+A"], ["-A"]],
    [exists("y", "B", a, m), ["+Marked", "+A"], ["-Marked", "-A"]],
    [forall("y", "B", a), ["+A"], ["-A"]],
    [forall("y", "B", a, implies(m, r)), ["-Marked", "+R", "+Marked", "-R", "+A"], ["-Marked", "+R", "+Marked", "-R", "-A"]],
  ];
  for (const [item, plus, minus] of cases) {
    assert.deepEqual([literals(item), literals(item, "-")], [plus, minus], itemKey(item));
  }
  assert.throws(() => signedLiterals({ kind: "atomm" } as never, "+"), (error) => guardOf(error) === "G74");
  // A relation is no other literal, whatever it is called.
  const others = [bottom(), ref("N"), equiv("T", "h", "k"), refl(1, "B", "+", a), refl(1, "B", "+", bottom())].flatMap((it) => literals(it));
  for (const other of others) {
    assert.notDeepEqual(literals(predicate(other.slice(1))("x")), [other]);
  }
}

function test_the_constraint_of_a_universal_counts_with_both_signs(): void {
  // A closed domain with the one handle h.
  const closed: Laws = (e) => {
    e.boundaries.defineBoundary("D", { parents: ["C1"], ...without("k") });
    e.closeDomain("D", "d");
  };
  // Every y in D with Marked(y) is Q: Live once Marked(h) is decided and Q(h) known.
  const law: Laws = (e) => {
    closed(e);
    e.observePositive("T", Q("h"), "q");
    e.observePositive("T", implies(forall("y", "D", Q("y"), Marked("y")), A("h")), "l");
  };
  assert.ok(supported(law));
  assert.deepEqual(judge(law), LINKED, "a law that starts from a constrained universal");
  // The claim ∀(x)(A(x) ∨ ∀(y : D [Marked(x)]) Q(y)), narrowed by either sign of what the constraint says.
  const body = (x: string): Item => or(A(x), forall("y", "D", Q("y"), Marked(x)));
  for (const criterion of [Marked, (x: string) => flip(Marked(x))]) {
    const e = inquiry(closed, (i) => {
      i.observeNegative("B", body("c"), "c");
      i.observeNegative("W", criterion("c"), "dc");
      i.observePositive("W", criterion("h"), "dh");
    });
    assert.equal(verdict(e, ask({ body, criterion })), "M1-circular", itemKey(criterion("x")));
  }
}

function test_the_claims_own_literals_are_the_goal(): void {
  const refute = (item: Item, id = "refuted"): Laws => (e) => e.observeNegative("W", item, id);
  // The criterion supports the part of the claim that the target relation does not name.
  const toR: Laws = (e) => e.observePositive("W", forall("u", "W", implies(Marked("u"), R("u"))), "l");
  const both = (x: string): Item => and(A(x), R(x));
  assert.deepEqual(judge(toR, ask({ body: both }), refute(R("c"))), LINKED);
  // The target relation is one that no rule supports, and the claim holds by the other one.
  const toA: Laws = (e) => e.observePositive("W", forall("u", "W", implies(Marked("u"), A("u"))), "l");
  const conditional = (x: string): Item => implies(Q(x), A(x));
  const refuted: Laws = (e) => {
    e.observePositive("W", Q("c"), "q");
    refuteA(e);
  };
  for (const target of ["Q", "A"]) {
    assert.deepEqual(judge(toA, ask({ body: conditional, target }), refuted), LINKED, target);
  }
  // A claim that holds the criterion itself, or a reflection of it that nothing tracks.
  const reflected = (x: string, stage: number): Item => refl(1, "W", "+", Marked(x), stage);
  for (const [name, body] of [
    ["the criterion", (x: string): Item => or(A(x), Marked(x))],
    ["its reflection at a closed stage", (x: string): Item => or(A(x), reflected(x, 2))],
    ["its reflection at a stage that lies ahead", (x: string): Item => and(A(x), reflected(x, 20))],
  ] as const) {
    assert.equal(verdict(inquiry(refuteA, excise, wait), ask({ body })), "M1-circular", name);
  }
  // A claim whose instances share a part: whichever part refutes it, the request goes through, and what
  // stays refuted on the target stays so there.
  const shared = (x: string): Item => and(and(A(x), or(R(x), A("k"))), or(P("k"), A(x)));
  const cases: readonly (readonly [readonly Item[], LocalStatus])[] = [
    [[A("c")], "Open"],
    [[A("k"), R("c")], "Excluded"],
  ];
  for (const [refuting, onTarget] of cases) {
    const e = played(new InquiryEngine(regimes("structural")), [...refuting.map((item) => refute(item, itemKey(item))), excise]);
    assert.equal(verdict(e, ask({ body: shared })), "admitted");
    const narrowed = forall("x", "T", shared("x"));
    e.closeSlot("T", narrowed);
    assert.equal(e.evaluate([narrowed]).localStatus("T", narrowed), onTarget);
    assert.deepEqual(standing(e), []);
  }
}

// ---------------------------------------------------------------- reflections

const INNER = refl(1, "B", "+", Marked("h"), 12);
const lawOn = (reflection: Item): Laws => (e) => e.observePositive("T", implies(reflection, A("h")), "l");
const together = (...laws: Laws[]): Laws => (e) => laws.forEach((law) => law(e));

function test_a_reflection_reads_the_links_of_its_stage(): void {
  // At its stage a recorded theorem led from the criterion to Q(h); the observation it names is gone since.
  const retracted = (theorem: boolean, law: (reflection: Item) => Laws = lawOn): Laws => (e) => {
    e.observePositive("B", R("h"), "r");
    if (theorem) {
      e.recordTheorem("B", "+", Q("h"), "t", ["r"], [{ boundary: "B", polarity: "+", item: Marked("h") }]);
    } else {
      e.observePositive("B", Q("h"), "q");
    }
    const stage = e.stage;
    law(refl(1, "B", "+", Q("h"), stage))(e);
    e.retract("r");
  };
  assert.ok(supported(retracted(true)));
  assert.deepEqual(judge(retracted(true)), LINKED);
  assert.deepEqual(judge(retracted(false)), CLEAR);
  // An item leads from that reflection to what another one judges, whose stage lies ahead.
  const ahead = (r: Item): Laws => together((e) => e.observePositive("B", or(r, Z("h")), "i"), lawOn(refl(1, "B", "+", Z("h"), 40)));
  assert.deepEqual(judge(retracted(true, ahead)), LINKED);
  assert.deepEqual(judge(retracted(false, ahead)), CLEAR);
  // A theorem that comes after the stage is no link there, though it is one at the stage of another reflection.
  const later: Laws = (e) => {
    e.observePositive("B", Q("h"), "q");
    lawOn(refl(1, "B", "+", Q("h"), e.stage))(e);
    e.recordTheorem("B", "+", Q("h"), "t", [], [{ boundary: "B", polarity: "+", item: Marked("h") }]);
    e.observePositive("B", implies(refl(1, "B", "+", Z("h"), e.stage), P("h")), "l2");
  };
  assert.deepEqual(judge(later), CLEAR);
  // A reflection takes no value where its stage did not declare the boundary it names, and links as the others.
  const undeclared = (judged: Item): Laws => (e) => {
    const { stage } = e;
    e.boundaries.defineBoundary("Late", { parents: ["B"] });
    e.observePositive("T", implies(refl(1, "Late", "+", judged, stage), A("h")), "l");
  };
  assert.equal(supported(undeclared(Marked("h"))), false);
  assert.deepEqual(judge(undeclared(Marked("h"))), LINKED);
  assert.deepEqual(judge(undeclared(Q("h"))), CLEAR);
  assert.deepEqual(judge(undeclared(forall("y", "Late", Marked("y")))), LINKED, "nor the one that the judged item names");
  // What the reflections of one stage judge is read together: one of them leads from Z(h) to R(h) and one from R(h) to P(h), and no record of the stage does.
  const joint = (middle: boolean): Laws => (e) => {
    const { stage } = e;
    const reads = (judged: Item, then: Item, id: string): void => e.observePositive("T", implies(refl(1, "W", "+", judged, stage), then), id);
    reads(or(Marked("h"), Z("h")), Q("k"), "l1");
    if (middle) {
      reads(or(Z("h"), R("h")), Q("k"), "l2");
    }
    reads(or(R("h"), P("h")), Q("k"), "l4");
    reads(P("h"), A("h"), "l3");
  };
  assert.deepEqual(judge(joint(true)), LINKED);
  assert.deepEqual(judge(joint(false)), CLEAR);
}

function test_a_reflection_that_lies_ahead_is_read_through_another(): void {
  const byALaw = together((e) => e.observePositive("B", implies(INNER, P("h")), "i"), lawOn(refl(1, "B", "+", P("h"), 14)));
  assert.deepEqual(judge(byALaw), LINKED, "a law between two reflections");
  const outer = lawOn(refl(2, "B", "+", INNER, 14));
  assert.deepEqual(judge(together((e) => e.observePositive("B", or(INNER, R("h")), "i"), outer)), LINKED, "one inside another");
  // Where nothing tracks the inner one, the outer one is linked once its stage has closed.
  const e = inquiry(refuteA, excise);
  assert.equal(verdict(e, ask()), "admitted");
  outer(e);
  while (e.stage < 14) {
    wait(e);
    assert.deepEqual(standing(e), [], `stage ${e.stage}`);
  }
  wait(e);
  assert.deepEqual(standing(e), ["M1-circular"]);
  assert.equal(verdict(e, ask()), "M1-circular");
}

/** What the comparison with Lean's model takes from the kernel (test/formal/lean-pi.ts). */
function test_the_links_of_closed_reflections_are_reported_by_literal(): void {
  const e = inquiry(refuteA, excise);
  e.observePositive("B", implies(Marked("h"), Q("h")), "mq");
  const { stage } = e;
  const both = (x: string): Item => and(Marked(x), flip(Z(x)));
  const judged = [Q("h"), Z("h"), P("h")];
  const reflections = judged.map((item) => refl(1, "B", "+", item, stage));
  reflections.forEach((r, i) => e.observePositive("B", implies(r, R("h")), `l${i}`));
  e.observePositive("B", implies(refl(1, "B", "+", Marked("h"), 40), R("h")), "ahead");
  const links = e.closedReflectionLinks(ask({ criterion: both }));
  assert.deepEqual(
    reflections.map((r) => links.filter(({ reflection }) => itemKey(reflection) === itemKey(r)).map(({ literals }) => literals)),
    [[["+Marked"]], [["-Z"]], [[]]],
  );
  assert.equal(links.length, reflections.length);
  // A Declare closes the stage that it follows.
  const last = refl(1, "B", "+", Q("h"), e.stage + 1);
  e.observePositive("B", implies(last, R("h")), "last");
  e.boundaries.defineBoundary("Late", { parents: ["B"] });
  const then = e.closedReflectionLinks(ask({ criterion: both }));
  assert.ok(then.some(({ reflection, literals }) => itemKey(reflection) === itemKey(last) && literals.length === 1));
}

function test_what_the_criterion_touches_reads_the_queried_items(): void {
  const body = (x: string): Item => or(A(x), R(x));
  const refuted: Laws = (e) => {
    refuteA(e);
    e.observeNegative("W", R("c"), "rc");
  };
  const laws = (stage: "ahead" | "closed", tracked = false): Laws => (e) => {
    e.addIncompatibility("B", Marked("h"), R("h"), "i");
    if (tracked) {
      e.recordTheorem("B", "+", implies(body("h"), body("h")), "t");
    }
    lawOn(refl(1, "B", "+", A("h"), stage === "ahead" ? 20 : e.stage))(e);
  };
  assert.deepEqual(judge(laws("ahead"), ask({ body }), refuted), LINKED);
  const e = admittedFirst(laws("ahead"), ask({ body }), refuted);
  while (e.stage <= 20) {
    assert.deepEqual(standing(e), ["M1-circular"], `stage ${e.stage}`);
    wait(e);
  }
  assert.deepEqual(standing(e), [], "the stage of the reflection has closed");
  assert.deepEqual(judge(laws("closed"), ask({ body }), refuted), CLEAR, "the closed stage did not track the claim");
  assert.deepEqual(judge(laws("closed", true), ask({ body }), refuted), LINKED, "the closed stage tracked the claim");
}

function test_a_law_on_what_was_not_known_is_a_link(): void {
  const notKnown = (at: string, stage: number): Laws => lawOn(flip(refl(1, at, "+", Q("h"), stage)));
  const cases: Readonly<Record<string, Laws>> = {
    "+δ(h) contradicts what is known on the target": (e) => {
      e.observePositive("B", Q("h"), "q");
      e.recordTheorem("T", "-", Q("h"), "t", [], [{ boundary: "T", polarity: "+", item: Marked("h") }]);
      notKnown("B", e.stage)(e);
    },
    "+δ(h) contradicts what it followed from": (e) => {
      e.observePositive("B", Z("h"), "z");
      e.observePositive("B", implies(Z("h"), Q("h")), "zq");
      e.addIncompatibility("T", Marked("h"), Z("h"), "i");
      notKnown("T", e.stage)(e);
    },
  };
  for (const [name, laws] of Object.entries(cases)) {
    assert.ok(supported(laws), name);
    assert.deepEqual(judge(laws), LINKED, name);
  }
  // Nothing of the criterion met Q(h) at that stage, and what met Z(h) there is judged by no law.
  const untouched: Laws = (e) => {
    e.addIncompatibility("T", Marked("h"), Z("h"), "i");
    notKnown("T", e.stage)(e);
  };
  assert.ok(supported(untouched));
  assert.deepEqual(judge(untouched), CLEAR);
}

// ---------------------------------------------------------------- the stated limits

function test_what_the_criterion_takes_away_is_no_link(): void {
  // The claim has a ground of its own, and an objection that the criterion contradicts.
  const objection = and(flip(Marked("h")), P("h"));
  for (const at of ["M", "B"]) {
    const freed: Laws = (e) => {
      e.observePositive(at, R("h"), "r");
      e.observePositive(at, implies(R("h"), A("h")), "ra");
      e.observePositive(at, objection, "o");
      e.addIncompatibility(at, objection, A("h"), "i");
    };
    assert.ok(supported(freed), at);
    assert.deepEqual(judge(freed), CLEAR, at);
  }
  // "Not Q" contradicts what the law "whatever is Q is not A" starts from.
  const law: Laws = (e) => e.observePositive("B", forall("y", "B", implies(Q("y"), flip(A("y")))), "law");
  const notQ = (x: string): Item => flip(Q(x));
  const refuted: Laws = (e) => {
    refuteA(e);
    e.observePositive("W", Q("c"), "qc");
    e.observePositive("W", notQ("h"), "qh");
  };
  assert.deepEqual(judge(law, ask({ criterion: notQ }), refuted), CLEAR);
  // A law of the criterion in a conflict that the evidence settles, until an observation of it is
  // retracted; and one that recorded theorems alone contest, which settle nothing (CORE-23).
  const alias = implies(Marked("k"), A("k"));
  const settled: Laws = (e) => {
    e.observePositive("B", alias, "l");
    e.observeNegative("B", alias, "against");
  };
  assert.deepEqual(judge(settled), CLEAR);
  assert.deepEqual(judge(together(settled, (e) => void e.retract("against"))), LINKED);
  const contested: Laws = (e) => {
    e.observePositive("B", alias, "l");
    e.observePositive("B", Z("k"), "z");
    e.recordTheorem("B", "-", alias, "t1", [], [{ boundary: "B", polarity: "+", item: Z("k") }]);
    e.recordTheorem("B", "-", Z("k"), "t2", [], [{ boundary: "B", polarity: "+", item: Marked("k") }]);
  };
  assert.deepEqual(judge(contested), LINKED);
  assert.deepEqual(judge(together(contested, (e) => e.observePositive("B", Marked("k"), "mk"))), LINKED);
}

/** A claim narrowed from `B` to `T` by `Marked` and from there to `T2` by `Other`, or at once by both. */
function test_a_narrowing_in_several_steps_is_judged_step_by_step(): void {
  const Other = predicate("Other");
  const claim = (domain: string): Item => forall("x", domain, A("x"));
  type Step = { readonly from: string; readonly to: string; readonly criterion: Item };
  const run = (steps: readonly Step[], aliasAt: number) => {
    const g = new GovernedInquiry({
      policy: { c: ["claimant"], o: ["observer"], r: ["registrar"], a: ["arbiter"] },
      boundaries: [
        { id: "W", config: { nativeRelations: ["A", "Marked", "Other"], handles: ["v1", "v2", "h"].map((id) => ({ id, criterion: "I", kind: "contingent" })) } },
        { id: "B", config: { parents: ["W"] } },
      ],
    });
    const [claimant, observer, registrar] = [g.handleFor("c"), g.handleFor("o"), g.handleFor("r")];
    [A("v1"), A("v2"), Marked("v1"), Other("v2")].forEach((item, i) => observer.observeNegative("B", item, `n${i}`));
    [Marked("v2"), Marked("h"), Other("h")].forEach((item, i) => observer.observePositive("B", item, `p${i}`));
    if (steps.length === 2) {
      registrar.declareRefinementTarget("T", "B", ["v1"]);
      registrar.declareRefinementTarget("T2", "T", ["v2"]);
    } else {
      registrar.declareRefinementTarget("T2", "B", ["v1", "v2"]);
    }
    const alias = () => observer.observePositive("T2", forall("x", "T2", implies(Marked("x"), A("x"))), "alias");
    const verdicts = steps.map(({ from, to, criterion }, i) => {
      if (i === aliasAt) {
        alias();
      }
      const r = claimant.refineBoundary({ fromBoundary: from, toBoundary: to, originalUniversal: claim(from), targetRelation: "A", criterionItem: criterion });
      return r.ok ? "admitted" : r.violation;
    });
    if (aliasAt === steps.length) {
      alias();
    }
    return { g, registrar, verdicts };
  };
  const inTwo: readonly Step[] = [
    { from: "B", to: "T", criterion: Marked("x") },
    { from: "T", to: "T2", criterion: Other("x") },
  ];
  for (const aliasAt of [0, 1, 2]) {
    const { g, registrar, verdicts } = run(inTwo, aliasAt);
    assert.deepEqual(verdicts, ["admitted", "admitted"], `the alias comes before request ${aliasAt}`);
    registrar.closeSlot("T2", claim("T2"), "closure");
    assert.equal(g.status("T2", claim("T2")), "Grounded");
    assert.deepEqual(g.standingObligations(), []);
  }
  const atOnce: readonly Step[] = [{ from: "B", to: "T2", criterion: and(Marked("x"), Other("x")) }];
  assert.deepEqual(run(atOnce, 0).verdicts, ["M1-circular"]);
  const last = run(atOnce, 1);
  assert.deepEqual(last.verdicts, ["admitted"]);
  assert.deepEqual(last.g.standingObligations().map((o) => o.code), ["M1-circular"]);
}

// ---------------------------------------------------------------- coverage of the rules

/**
 * Each rule of core.md §5 item 14, with the places among its premises of the item that it takes apart:
 * that item may have literals its conclusion lacks. A rule name without an entry does not compile.
 */
const TAKES_APART: Readonly<Record<RuleName, readonly number[]>> = {
  "bottom-excl": [],
  "struct-imposs": [],
  "refl-eval": [],
  "equiv-refl": [],
  base: [],
  theorem: [],
  down: [],
  flip: [],
  "flip-elim": [],
  "and-intro": [],
  "and-elim-l": [0],
  "and-elim-r": [0],
  "and-excl-l": [],
  "and-excl-r": [],
  "or-cover": [],
  "or-excl": [],
  "or-elim": [1, 2],
  mp: [1],
  "counter-implies": [],
  "imposs-excl": [0],
  "forall-elim": [0],
  "forall-counter": [],
  "forall-generic": [],
  "exists-intro": [],
  "exists-excl": [],
  incompat: [],
  "equiv-sym": [],
  "equiv-trans": [],
  congruence: [],
  "cover-glue": [],
};

/** The rules that conclude something from nothing; a theorem may do so too, and a quantifier over a domain without a handle. */
const WITHOUT_PREMISES: ReadonlySet<RuleName> = new Set<RuleName>(["bottom-excl", "struct-imposs", "refl-eval", "equiv-refl", "base"]);
const MAY_HAVE_NONE: ReadonlySet<RuleName> = new Set<RuleName>(["theorem", "forall-generic", "exists-excl"]);

/** Whether a kind of proof has a sub-proof, in a field of its own or in one for each cell. */
type HasSubProof<Node> = true extends { [Field in keyof Node]-?: NonNullable<Node[Field]> extends ProofNode | readonly { proof: ProofNode }[] ? true : false }[keyof Node]
  ? true
  : false;

/** Each kind of proof, with whether it has a sub-proof. A kind without a row does not compile. */
const HAS_SUB_PROOF: { readonly [Node in ProofNode as Node["kind"]]: HasSubProof<Node> } = {
  "live-ground": false,
  assume: false,
  "equiv-refl": false,
  "refl-intro": false,
  "weaken-boundary": true,
  "implies-intro": true,
  "implies-elim": true,
  "and-intro": true,
  "and-elim": true,
  "or-intro": true,
  "or-cover-intro": true,
  "or-elim": true,
  "cover-glue": true,
  "forall-intro": true,
  "forall-elim": true,
  "exists-intro": true,
  "exists-elim": true,
  "flip-intro": true,
  "flip-elim": true,
  "equiv-subst": true,
  "ex-falso-bottom": true,
};

function test_every_kind_of_proof_has_a_row(): void {
  const without = Object.entries(HAS_SUB_PROOF).filter(([, has]) => !has);
  assert.deepEqual(without.map(([kind]) => kind), ["live-ground", "assume", "equiv-refl", "refl-intro"]);
}

/**
 * Each kind of proof, with what it reports to the theorem: the item that it concludes, as cited or as
 * introduced, or nothing of its own. A kind without a row does not compile. No kind introduces an identity
 * of two names: `equiv-refl` takes one term, and `equiv-subst` rewrites a relation, never an identity.
 */
const REPORTS: Readonly<Record<ProofNode["kind"], "cited" | "introduced" | "nothing">> = {
  "live-ground": "cited",
  "equiv-refl": "introduced",
  "refl-intro": "introduced",
  assume: "nothing",
  "weaken-boundary": "nothing",
  "implies-intro": "nothing",
  "implies-elim": "nothing",
  "and-intro": "nothing",
  "and-elim": "nothing",
  "or-intro": "nothing",
  "or-cover-intro": "nothing",
  "or-elim": "nothing",
  "cover-glue": "nothing",
  "forall-intro": "nothing",
  "forall-elim": "nothing",
  "exists-intro": "nothing",
  "exists-elim": "nothing",
  "flip-intro": "nothing",
  "flip-elim": "nothing",
  "equiv-subst": "nothing",
  "ex-falso-bottom": "nothing",
};

/** `proof` and every proof within it. */
const proofsIn = (proof: ProofNode): readonly ProofNode[] => [
  proof,
  ...Object.values(proof).flatMap((field: unknown) =>
    Array.isArray(field)
      ? field.flatMap((cell: { proof: ProofNode }) => proofsIn(cell.proof))
      : typeof field === "object" && field !== null && (field as ProofNode).kind in REPORTS
        ? proofsIn(field as ProofNode)
        : [],
  ),
];

function test_every_kind_of_proof_reports_what_its_row_says(): void {
  const [p, marked] = [cite(P("h")), cite(Marked("h"))];
  const [either, conditional, same] = [or(P("h"), Q("h")), implies(P("h"), Q("h")), equiv("B", "h", "k")];
  const [some, every, notZ] = [exists("x", "B", P("x")), forall("x", "B", Q("x")), flip(Z("h"))];
  const evidence: Laws = (e) => {
    [P("h"), Marked("h"), either, conditional, same, some, every, notZ].forEach((item, i) => e.observePositive("B", item, `o${i}`));
    e.observeNegative("B", Z("k"), "z");
    e.witnessCover("T", ["C1", "C2"], "cover");
  };
  const cellProofs = ["C1", "C2"].map((cell) => ({ cell, proof: { kind: "weaken-boundary", proof: p, toBoundary: cell } as const }));
  const from = (antecedent: Item, body: ProofNode): ProofNode => ({ kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent, body });
  /** For each kind, a small proof with one of it. */
  const proofs: Readonly<Record<ProofNode["kind"], ProofNode>> = {
    "live-ground": p,
    "equiv-refl": IDENTITY,
    "refl-intro": { kind: "refl-intro", boundary: "B", reflItem: refl(0, "B", "+", P("h"), 1) },
    assume: from(Z("h"), assumed("a")),
    "weaken-boundary": { kind: "weaken-boundary", proof: p, toBoundary: "T" },
    "implies-intro": from(Z("h"), p),
    "implies-elim": { kind: "implies-elim", conditional: cite(conditional), premise: p },
    "and-intro": { kind: "and-intro", left: p, right: marked },
    "and-elim": { kind: "and-elim", pair: { kind: "and-intro", left: p, right: marked }, side: "left" },
    "or-intro": { kind: "or-intro", witness: p, side: "left", other: Z("h") },
    "or-cover-intro": { kind: "or-cover-intro", boundary: "T", left: P("h"), right: Z("h"), cellProofs },
    "or-elim": { kind: "or-elim", disjunction: cite(either), leftAssumpId: "l", leftBranch: marked, rightAssumpId: "r", rightBranch: marked },
    "cover-glue": { kind: "cover-glue", boundary: "T", item: P("h"), cellProofs },
    "forall-intro": { kind: "forall-intro", boundary: "B", variable: "x", domain: "B", eigenvar: "y", templateBody: P("h"), body: p },
    "forall-elim": { kind: "forall-elim", universal: cite(every), term: "h" },
    "exists-intro": { kind: "exists-intro", witnessTerm: "h", variable: "x", domain: "B", templateBody: P("x"), witnessProof: p },
    "exists-elim": { kind: "exists-elim", existential: cite(some), witnessVar: "w", assumptionId: "a", body: marked },
    "flip-intro": { kind: "flip-intro", inner: { kind: "live-ground", boundary: "B", polarity: "-", item: Z("k") } },
    "flip-elim": { kind: "flip-elim", inner: cite(notZ) },
    "equiv-subst": { kind: "equiv-subst", equivProof: cite(same), targetProof: p, direction: "left-to-right" },
    "ex-falso-bottom": from(bottom(), { kind: "ex-falso-bottom", bottomProof: assumed("a"), target: Z("h") }),
  };
  const written = (grounds: readonly GroundDependency[]): readonly string[] =>
    [...new Set(grounds.map(({ boundary, polarity, item }) => `${boundary} ${polarity}${itemKey(item)}`))].sort();
  for (const kind of Object.keys(REPORTS) as ProofNode["kind"][]) {
    const e = played(new InquiryEngine(regimes(), { monotoneOnly: true }), [evidence]);
    const within = proofsIn(proofs[kind]);
    assert.ok(within.some((node) => node.kind === kind), kind);
    const concluded = (report: "cited" | "introduced"): readonly string[] =>
      written(
        within.filter((node) => REPORTS[node.kind] === report).map((node) => {
          const r = verifyDerivation(e, node);
          assert.ok(r.ok, `${kind}: ${node.kind} does not stand alone`);
          return r;
        }),
      );
    const [cites, introduces] = [concluded("cited"), concluded("introduced")];
    const r = verifyDerivation(e, proofs[kind], "UL-Intuitionistic");
    assert.ok(r.ok, `${kind}: ${r.ok ? "" : r.reason}`);
    assert.deepEqual([written(r.requiredGrounds), written(r.introducedGrounds ?? [])], [cites, introduces], kind);
    if (kind === "ex-falso-bottom") {
      continue; // verified and never recorded (core.md §3 item 10)
    }
    admit(proofs[kind], "t")(e);
    // What contests by a theorem needs what it cites alone; what speaks needs what it introduces as well (CORE-23).
    const instances = e.evidenceReading(ask()).rules.filter(({ rule }) => rule === "theorem").map(({ premises }) => written(premises));
    assert.deepEqual(instances, introduces.length === 0 ? [cites] : [cites, [...cites, ...introduces].sort()], `${kind}, on record`);
  }
}

/**
 * Every premise of every rule instance that fires in what M1 (i) reads for `request`, against its links.
 * One premise has no link: an identity `t ≈_B t` that the proof of a theorem introduces (CORE-23). `cited`
 * says how many premises of the theorems of the state come before what a proof introduces, all of them by
 * default, and `reads` which of the links the check reads.
 */
function checkCoverage(
  e: InquiryEngine,
  request: M1RefinementRequest,
  seen: Set<RuleName>,
  where: string,
  { cited = Infinity, reads = () => true }: { readonly cited?: number; readonly reads?: (link: Link) => boolean } = {},
): void {
  const { fired, links: found } = e.firedInstancesAndLinks(request);
  const links = found.filter(reads);
  const bs = e.boundaries;
  const all = bs.nonEmptyBoundaries();
  // The instances are those that fire: they conclude the possible records and no others, from possible records (CORE-23).
  const node = (boundary: string, polarity: Polarity, item: Item): string => `${boundary} ${polarity}${itemKey(item)}`;
  const snap = e.evidenceReading(request).sets.possible;
  const records = all.flatMap((b) => snap.universe().flatMap((it) => POLARITIES.filter((p) => snap.hasRecord(b, p, it)).map((p) => node(b, p, it))));
  assert.deepEqual(new Set(fired.map(({ conclusion: c }) => node(c.boundary, c.polarity, c.item))), new Set(records), where);
  for (const { rule, premises } of fired) {
    assert.ok(premises.every((p) => snap.hasRecord(p.boundary, p.polarity, p.item)), `${where} ${rule}: a premise that is no record`);
    assert.ok(MAY_HAVE_NONE.has(rule) || (premises.length === 0) === WITHOUT_PREMISES.has(rule), `${where} ${rule}: ${premises.length} premises`);
  }
  // Moves: down to every boundary below, and from a cell to the boundary it covers, while the cover stands.
  const standingCovers = bs.withCoversStanding(new Set([...bs.refinementTargets(), request.toBoundary]));
  const moves = new Map(
    all.map((from) => {
      const reached = new Set([from]);
      for (const b of reached) {
        all.filter((c) => bs.refines(c, b) || standingCovers.witnessedCoversOf(c).some((cells) => cells.includes(b))).forEach((c) => reached.add(c));
      }
      return [from, reached] as const;
    }),
  );
  const introducedIdentity = (rule: RuleName, i: number, { item }: GroundDependency): boolean =>
    rule === "theorem" && i >= cited && item.kind === "equiv" && item.left === item.right;
  const contains = (some: ReadonlySet<string>, others: ReadonlySet<string>): boolean => [...others].every((l) => some.has(l));
  for (const { rule, conclusion, premises } of fired) {
    seen.add(rule);
    const to = signedLiterals(conclusion.item, conclusion.polarity);
    premises.forEach((premise, i) => {
      const from = signedLiterals(premise.item, premise.polarity);
      const moved = moves.get(premise.boundary)!;
      const kept = moved.has(conclusion.boundary) && (contains(to, from) || (TAKES_APART[rule].includes(i) && contains(from, to)));
      const linked = (l: string): boolean => {
        const taken = links.filter((k: Link) => k.from.literals.has(l) && moved.has(k.from.boundary) && moves.get(k.to.boundary)!.has(conclusion.boundary));
        return contains(new Set(taken.flatMap((k) => [...k.to.literals])), to);
      };
      assert.ok(
        kept || introducedIdentity(rule, i, premise) || [...from].every(linked),
        `${where} ${rule}, premise ${i}: (${premise.boundary}, ${premise.polarity}${itemKey(premise.item)}) to (${conclusion.boundary}, ${conclusion.polarity}${itemKey(conclusion.item)})`,
      );
    });
  }
}

function test_of_the_premises_of_a_theorem_only_an_introduced_identity_has_no_link(): void {
  // The law has every literal that `A(h) → A(h)` has, and no other.
  const [same, tautology] = [equiv("B", "h", "h"), implies(A("h"), A("h"))];
  const seen = refl(1, "W", "+", Marked("h"), 3);
  const theorem = (cites: readonly Item[], introduces: readonly Item[], item = tautology): Laws => (e) => {
    e.recordTheorem("B", "+", item, "t", [], cites.map(onB), [], introduces.map(onB));
  };
  const check = (laws: Laws, cited: number, reads: (link: Link) => boolean = () => true) => (): void =>
    checkCoverage(inquiry(refuteA, excise, laws), ask(), new Set(), "a theorem", { cited, reads });
  /** No link that starts from an identity on `B`, or from a reflection. */
  const noneFrom = (literal: string) => (link: Link): boolean => !link.from.literals.has(literal);
  const [noIdentity, noReflection] = [noneFrom("+≈_B"), noneFrom("+⊩Marked")];
  const fails = (rule: string, premise: number) => (error: unknown): boolean =>
    error instanceof assert.AssertionError && error.message.startsWith(`a theorem ${rule}, premise ${premise}: `);

  // An identity that the proof introduces: no link, whether the conclusion keeps it, and beside a cited ground.
  assert.doesNotThrow(check(theorem([], [same]), 0));
  assert.doesNotThrow(check(theorem([], [same], and(same, tautology)), 0));
  assert.doesNotThrow(check(theorem([Marked("h")], [same]), 1));
  assert.throws(check(theorem([], [same]), Infinity), fails("theorem", 0), "it has none, so the check must know that it is introduced");
  // One that the theorem cites and a reflection that the proof introduces each have a link, and the check misses it.
  assert.doesNotThrow(check(theorem([same], []), 1));
  assert.throws(check(theorem([same], []), 1, noIdentity), fails("theorem", 0));
  assert.doesNotThrow(check(theorem([], [seen]), 0));
  assert.throws(check(theorem([], [seen]), 0, noReflection), fails("theorem", 0));
  // An identity is a premise of other rules too, and there it links.
  const law: Laws = (e) => e.observePositive("B", implies(same, P("k")), "law");
  assert.doesNotThrow(check(together(theorem([], [same]), law), 0));
  assert.throws(check(together(theorem([], [same]), law), 0, noIdentity), fails("mp", 0));
}

function test_every_premise_of_every_rule_is_a_link_a_move_or_kept(): void {
  const seen = new Set<RuleName>();
  // Two rules that the random states do not draw.
  const collapsed = inquiry((e) => {
    e.addStructuralCollapse("B", and(P("h"), Z("h")), "collapse");
    e.observeNegative("B", Z("h"), "z");
  });
  checkCoverage(collapsed, ask(), seen, "a collapse");
  const { seeds, replay } = suiteSeeds(54, 30);
  for (const seed of seeds) {
    const where = `links seed=${seed}; replay with UL_FUZZ_SEED=${seed}`;
    const c = randomLinkCase(new Rng(seed), where);
    checkCoverage(play(c, { boundary: "B", handle: "h1" }, [...c.base, ...c.links]).engine, c.request, seen, where);
  }
  if (!replay) {
    assert.deepEqual(Object.keys(TAKES_APART).filter((rule) => !seen.has(rule as RuleName)), [], "every rule fires");
  }
}

// ---------------------------------------------------------------- random states

/** Whether an item is `Live`, and the records, 2 when present and 1 when possible. */
type Reading = { readonly isLive: (boundary: string, item: Item) => boolean; readonly records: ReadonlyMap<string, number> };

/** A state with a recorded theorem or a reflection is read by the kernel, any other by the oracle. */
function read(world: RefineWorld, items: readonly Item[]): Reading {
  const records = new Map<string, number>();
  const key = (boundary: string, polarity: string, item: Item): string => `${boundary} ${polarity}${itemKey(item)}`;
  const snap = world.engine.evaluate(items);
  if (world.theorems.length > 0 || snap.universe().some((it) => it.kind === "refl")) {
    // A reflection's own value turns with what it reads, so it is no record that `+δ(h)` takes away.
    const plain = snap.universe().filter((it) => computeItemLevel(it) === 0);
    for (const b of world.boundaries.nonEmptyBoundaries()) {
      for (const it of plain) {
        POLARITIES.forEach((p) => records.set(key(b, p, it), snap.hasRecord(b, p, it) ? 2 : 0));
      }
    }
    return { isLive: (b, it) => snap.isLive(b, "+", it), records };
  }
  const model = evaluatePi({
    boundaries: world.boundaries,
    observations: world.inForce(),
    incompatibilities: world.incompatibilities,
    closedDomains: world.boundaries.nonEmptyBoundaries().filter((b) => world.engine.isDomainClosed(b)),
    queries: items,
    historyItems: world.tracked,
  });
  for (const row of model.rows) {
    POLARITIES.forEach((p) => records.set(key(row.boundary, p, row.item), { false: 0, undefined: 1, true: 2 }[row.rec[p]]));
  }
  return { isLive: (b, it) => model.rows.some((r) => r.boundary === b && itemKey(r.item) === itemKey(it) && r.live["+"] === "true"), records };
}

const LINKED_VERDICTS = new Set(["circular", "notRefuted"]);

/** The verdict on the request after the laws, and on the record of a request before them, where there is one. */
function assertReported(c: LinkCase, known: Known | undefined, laws: LinkCase["links"]): void {
  const first = kernelRefine(play(c, known, [...c.base, ...laws]).engine, c.request);
  // A claim that nothing refutes is refused before M1 (i) is read.
  assert.ok(LINKED_VERDICTS.has(first.verdict), `${c.label} the request after the laws: ${first.verdict}`);
  const world = play(c, known, c.base);
  if (kernelRefine(world.engine, c.request).verdict === "admitted") {
    laws.forEach((law) => world.apply(law));
    assert.deepEqual(standing(world.engine), [first.code], `${c.label} the request before the laws`);
  }
}

function test_no_semantic_alias_passes_on_random_states(): void {
  const { seeds, replay } = suiteSeeds(55, 50);
  let found = 0;
  for (const seed of seeds) {
    const rng = new Rng(seed);
    const c = randomLinkCase(rng, `links seed=${seed}; replay with UL_FUZZ_SEED=${seed}`);
    const known: Known = rng.bool(0.6) ? { boundary: "B", handle: "h1" } : { boundary: rng.pick(["W", "B", "C", "M", "T"]), handle: rng.pick(["h1", "h1", "h2"]) };
    const steps = [...c.base, ...c.links];
    const claim = c.instance(known.handle);
    const supporting = read(play(c, known, steps), c.items);
    if (!supporting.isLive("T", claim)) {
      continue;
    }
    const bare = read(play(c, undefined, steps), c.items);
    const lost = [...bare.records].some(([k, value]) => value > (supporting.records.get(k) ?? value));
    if (!bare.isLive("T", claim) && !lost) {
      found += 1;
      assertReported(c, known, c.links);
    }
  }
  assert.ok(replay || found >= seeds.length / 10, `${found} semantic aliases`);
}

function test_no_alias_through_a_reflection_passes_on_random_states(): void {
  const { seeds, replay } = suiteSeeds(56, 40);
  const known: Known = { boundary: "B", handle: "h1" };
  let found = 0;
  for (const seed of seeds) {
    const c = randomNotKnownCase(new Rng(seed), `not-known seed=${seed}; replay with UL_FUZZ_SEED=${seed}`);
    const claim = c.instance("h1");
    const live = (world: RefineWorld): boolean => world.engine.evaluate([claim]).isLive("T", "+", claim);
    const retract = { kind: "retract", observation: KNOWN } as const;
    const steps = [...c.base, ...c.links];
    if (live(play(c, known, steps)) && live(play(c, known, [...steps, retract])) && !live(play(c, undefined, steps))) {
      found += 1;
      assertReported(c, known, c.links);
      assertReported(c, known, [...c.links, retract]);
    }
  }
  assert.ok(replay || found >= seeds.length / 10, `${found} aliases through a reflection`);
}

test("CORE-22: each link kind refuses the request after it and flags the record before it", test_each_link_kind_is_refused_first_and_flagged_after);
test("CORE-22: a link on the target is seen from the parent and from a grandparent", test_a_link_on_the_target_is_seen_from_the_parent_and_from_a_grandparent);
test("CORE-22: laws that lead nowhere link nothing", test_what_leads_nowhere_links_nothing);
test("CORE-22: a recorded theorem links while its cover is witnessed", test_a_theorem_links_while_its_cover_is_witnessed);
test("CORE-23: a theorem links from a reflection that its proof introduces", test_a_theorem_links_from_a_reflection_its_proof_introduces);
test("CORE-23: a theorem does not link from an identity that its proof introduces", test_a_theorem_does_not_link_from_an_identity_its_proof_introduces);
test("CORE-23: a theorem links from an identity that it cites", test_a_theorem_links_from_an_identity_it_cites);
test("CORE-22: the signed literals of every kind of item", test_signed_literals_of_every_kind);
test("CORE-22: the constraint of a universal counts with both signs", test_the_constraint_of_a_universal_counts_with_both_signs);
test("M1 (i): every literal of the claim is a goal", test_the_claims_own_literals_are_the_goal);
test("CORE-22: a reflection of a closed stage reads the links of that stage", test_a_reflection_reads_the_links_of_its_stage);
test("CORE-22: a reflection whose stage lies ahead is read through another", test_a_reflection_that_lies_ahead_is_read_through_another);
test("CORE-22: the links of closed reflections are reported by literal", test_the_links_of_closed_reflections_are_reported_by_literal);
test("CORE-22: what the criterion touches reads the queried items", test_what_the_criterion_touches_reads_the_queried_items);
test("CORE-22: a law on what was not known is a link", test_a_law_on_what_was_not_known_is_a_link);
test("CORE-22: what the criterion takes away on a boundary is no link", test_what_the_criterion_takes_away_is_no_link);
test("CORE-22: a narrowing in several steps is judged step by step", test_a_narrowing_in_several_steps_is_judged_step_by_step);
test("every kind of proof has a row", test_every_kind_of_proof_has_a_row);
test("every kind of proof reports to its theorem what its row says", test_every_kind_of_proof_reports_what_its_row_says);
test("CORE-22: of the premises of a theorem, only an identity that its proof introduces has no link", test_of_the_premises_of_a_theorem_only_an_introduced_identity_has_no_link);
test("CORE-22: every premise of every rule is a link, a move or kept", test_every_premise_of_every_rule_is_a_link_a_move_or_kept);
test("CORE-22: no semantic alias passes on random states", test_no_semantic_alias_passes_on_random_states);
test("CORE-22: no alias through a reflection passes on random states", test_no_alias_through_a_reflection_passes_on_random_states);
