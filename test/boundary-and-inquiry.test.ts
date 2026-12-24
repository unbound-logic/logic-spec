import assert from "node:assert/strict";
import { test } from "node:test";
import { BOT_BOUNDARY, BoundarySystem, TOP_BOUNDARY } from "../src/boundary.ts";
import { InquiryEngine, type M1RefinementRequest } from "../src/engine.ts";
import { guardOf } from "../src/guards.ts";
import { evaluateClassicalSpecialization } from "../src/specializations.ts";
import { alphaKey, and, atom, bottom, equiv, exists, flip, forall, implies, itemKey, or, type Item } from "../src/syntax.ts";

function test_boundary_meet_semilattice_and_non_witnessing_bottom(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B_all");
  b.defineBoundary("B_1atm", { parents: ["B_all"] });
  b.defineBoundary("B_2atm", { parents: ["B_all"] });
  b.declareDisjoint("B_1atm", "B_2atm");

  assert.equal(b.refines("B_1atm", "B_all"), true);
  assert.equal(b.refines("B_all", TOP_BOUNDARY), true);
  assert.equal(b.refines(BOT_BOUNDARY, "B_1atm"), true);
  assert.equal(b.refines("B_all", "B_1atm"), false);

  assert.equal(b.meet("B_1atm", "B_all"), "B_1atm");
  assert.equal(b.meet("B_1atm", "B_2atm"), BOT_BOUNDARY);
  assert.equal(b.overlaps("B_1atm", "B_2atm"), false);
  assert.equal(b.overlaps("B_1atm", "B_all"), true);

  // Non-Witnessing Law: ⊥_B cannot supply any genuine positive Witness (+)
  const engine = new InquiryEngine(b);
  assert.throws(
    () => engine.observePositive(BOT_BOUNDARY, atom("Anything"), "bad_w"),
    /Non-Witnessing Law/,
  );
}

function test_registered_meet_is_the_greatest_lower_bound(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });

  // A boundary defined below both members of a pair lies below their registered meet, so Bpp
  // cannot be declared disjoint from M, and the base change {M} ▷ Bp of the valid cover
  // {C1, C2} ▷ B stays valid (clean-room oracle reading reading-meet-is-greatest-lower-bound).
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  b.defineBoundary("Bp", { parents: ["B"] });
  b.declareDisjoint("Bp", "C2");
  b.defineBoundary("M", { parents: ["Bp", "C1"] });
  b.defineMeet("Bp", "C1", "M");
  b.defineBoundary("Bpp", { parents: ["Bp"] });
  b.defineBoundary("N", { parents: ["Bpp", "C1"] });
  assert.equal(b.refines("N", "M"), true);
  assert.deepEqual(b.meetStatus("Bpp", "M"), { kind: "overlap", meet: "N" });
  assert.throws(() => b.declareDisjoint("Bpp", "M"), /common non-empty sub-boundaries/);
  const cov = b.registerCover("B", ["C1", "C2"]);
  assert.deepEqual(b.coverValidity(cov), { kind: "valid" });
  assert.equal(b.isWitnessedCover("Bp", ["M"]), true);
  assert.deepEqual(b.judgeCover("Bp", ["M"]), { kind: "valid" });

  // Registering a meet settles an ambiguity: the maximal common sub-boundaries lie below it.
  const a = new BoundarySystem();
  a.defineBoundary("Lab");
  a.defineBoundary("Field");
  a.defineBoundary("M1", { parents: ["Lab", "Field"] });
  a.defineBoundary("M2", { parents: ["Lab", "Field"] });
  // The refusals list every candidate, so a caller can tell which meet to register.
  assert.throws(() => a.meetStatus("Lab", "Field"), /Ambiguous meet for "Lab" and "Field": candidates \[M1, M2\];/);
  assert.throws(() => a.declareDisjoint("Lab", "Field"), /common non-empty sub-boundaries \[M1, M2\] exist/);
  a.defineBoundary("M", { parents: ["Lab", "Field"] });
  a.defineMeet("Lab", "Field", "M");
  assert.deepEqual(a.meetStatus("Lab", "Field"), { kind: "overlap", meet: "M" });
  assert.equal(a.refines("M1", "M"), true);
  assert.equal(a.refines("M2", "M"), true);
  assert.deepEqual(a.meetStatus("M1", "M2"), { kind: "unknown" });

  // Inferred refinements obey domain monotonicity (item 6): a meet whose domain misses a handle of
  // a common sub-boundary is refused, and a later boundary below both members takes its default
  // handles from the meet as well, or is refused with a handle outside it.
  const d = new BoundarySystem();
  d.defineBoundary("P", { handles: [h("x"), h("y")] });
  d.defineBoundary("Q", { handles: [h("x"), h("y")] });
  d.defineBoundary("Wide", { parents: ["P", "Q"], handles: [h("x"), h("y")] });
  d.defineBoundary("Narrow", { parents: ["P", "Q"], handles: [h("x")] });
  assert.throws(() => d.defineMeet("P", "Q", "Narrow"), /domain monotonicity/);
  assert.equal(d.refines("Wide", "Narrow"), false);
  const e = new BoundarySystem();
  e.defineBoundary("P", { handles: [h("x"), h("y")] });
  e.defineBoundary("Q", { handles: [h("x"), h("y")] });
  e.defineBoundary("M", { parents: ["P", "Q"], handles: [h("x")] });
  e.defineMeet("P", "Q", "M");
  e.defineBoundary("R", { parents: ["P", "Q"] });
  assert.deepEqual(e.handlesOf("R").map((x) => x.id), ["x"]);
  assert.throws(
    () => e.defineBoundary("S", { parents: ["P", "Q"], handles: [h("y")] }),
    /Domain monotonicity violation: handle "y" of "S" is not in Dom\("M"\)/,
  );
  // A meet that would make two distinct boundaries refine each other is refused: for a comparable
  // pair the meet is the smaller one, and a common sub-boundary above the meet would equal it.
  const c = new BoundarySystem();
  c.defineBoundary("Big");
  c.defineBoundary("Small", { parents: ["Big"] });
  c.defineBoundary("Tiny", { parents: ["Small"] });
  assert.throws(() => c.defineMeet("Big", "Small", "Tiny"), /refine each other/);
  c.defineBoundary("Other");
  c.defineBoundary("Shared", { parents: ["Big", "Other"] });
  c.defineBoundary("Inner", { parents: ["Shared"] });
  assert.throws(() => c.defineMeet("Big", "Other", "Inner"), /refine each other/);
  assert.equal(c.refines("Shared", "Inner"), false);
  // A boundary below a meet and below a boundary declared disjoint from it is refused, whether the
  // partner's name sorts after the meet's (Z) or before it (A); the refusal names the pair in key order.
  e.defineBoundary("Z", { handles: [h("x")] });
  e.declareDisjoint("M", "Z");
  assert.throws(
    () => e.defineBoundary("W", { parents: ["P", "Q", "Z"], handles: [h("x")] }),
    /below disjoint boundaries "M" and "Z"/,
  );
  e.defineBoundary("A", { handles: [h("x")] });
  e.declareDisjoint("M", "A");
  assert.throws(
    () => e.defineBoundary("W", { parents: ["P", "Q", "A"], handles: [h("x")] }),
    /below disjoint boundaries "A" and "M"/,
  );
}

function test_identifiers_are_unique_for_the_life_of_an_inquiry(): void {
  // audit-identifier-reuse (repro-identifier-reuse-erases): an identifier names one observation or theorem, also after
  // Retract, so reuse can no longer erase an observation under monotoneOnly.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const P = atom("P");
  const Q = atom("Q");
  const X = atom("X");
  const Y = atom("Y");
  const mono = new InquiryEngine(b, { monotoneOnly: true });
  mono.observeNegative("B", P, "w1");
  assert.throws(() => mono.observePositive("B", Q, "w1"), /already used/);
  assert.equal(mono.evaluate([P]).localStatus("B", P), "Excluded");
  mono.recordTheorem("B", "+", X, "t1");
  assert.throws(() => mono.recordTheorem("B", "+", Y, "t1"), /already used/);
  assert.equal(mono.evaluate([X]).localStatus("B", X), "Grounded");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "w1");
  e.retract("w1");
  assert.throws(() => e.observePositive("B", P, "w1"), /already used/);
}

function test_ambiguous_meets_are_errors_only_where_needed(): void {
  // audit-eager-ambiguous-meet (repro-eager-ambiguous-meet-throws): an ambiguous pair is an error only where item 14 needs its meet.
  const lab = (): BoundarySystem => {
    const b = new BoundarySystem();
    b.defineBoundary("Lab");
    b.defineBoundary("Field");
    b.defineBoundary("M1", { parents: ["Lab", "Field"] });
    b.defineBoundary("M2", { parents: ["Lab", "Field"] });
    return b;
  };
  const P = atom("P");
  const quiet = new InquiryEngine(lab());
  quiet.observePositive("Lab", P, "w");
  assert.equal(quiet.evaluate().localStatus("M1", P), "Grounded"); // no rule needs Lab ⊓ Field
  // Scoped Cut needs Lab ⊓ Field only when an instance over the pair can fire: a queried conditional
  // that holds nowhere needs nothing, a Live conditional on Field does.
  const cut = new InquiryEngine(lab());
  cut.observePositive("Lab", P, "w");
  assert.equal(cut.evaluate([implies(P, atom("C"))]).localStatus("Lab", P), "Grounded");
  cut.observePositive("Field", implies(P, atom("C")), "wc");
  assert.throws(() => cut.evaluate(), /Scoped Cut needs the meet of/);
  const crossed = new InquiryEngine(lab());
  crossed.observePositive("Lab", P, "w");
  crossed.observeNegative("Field", P, "nw");
  assert.throws(() => crossed.evaluate(), /Ambiguous meet for "Lab" and "Field"/);

  // A cover whose sub-boundaries all lie below a cell needs no meet of C1 and C2.
  const c = new BoundarySystem();
  c.defineBoundary("B");
  c.defineBoundary("C1", { parents: ["B"] });
  c.defineBoundary("C2", { parents: ["B"] });
  c.defineBoundary("S", { parents: ["C1"] });
  c.defineBoundary("T1", { parents: ["S", "C2"] });
  c.defineBoundary("T2", { parents: ["S", "C2"] });
  const id = c.registerCover("B", ["C1", "C2"]);
  assert.deepEqual(c.coverValidity(id), { kind: "valid" });
  // Where the ambiguous pair decides whether a sub-boundary leaves the cover unsettled, it is an error.
  const d = new BoundarySystem();
  d.defineBoundary("B");
  d.defineBoundary("C1", { parents: ["B"] });
  d.defineBoundary("C2", { parents: ["B"] });
  d.declareDisjoint("C1", "C2");
  d.defineBoundary("B3", { parents: ["B"] });
  d.declareDisjoint("B3", "C2");
  d.defineBoundary("N1", { parents: ["B3", "C1"] });
  d.defineBoundary("N2", { parents: ["B3", "C1"] });
  const decided = d.registerCover("B", ["C1", "C2"]);
  assert.throws(() => d.coverValidity(decided), /Ambiguous meet/);
}

function test_m1_refuses_mistargeted_and_empty_refinements(): void {
  // audit-m1-indirect-overblocking (repro-m1-indirect-overblocking, request checks): the target relation must occur in the
  // universal, and a refinement must excise a handle.
  const b = new BoundarySystem();
  b.defineBoundary("Swan", {
    nativeRelations: ["White", "Lake", "Big"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  b.defineBoundary("Swan_Same", { parents: ["Swan"] });
  const rel = (name: string, h: string) => atom(name, [{ role: "subject", handle: h }]);
  const auth = (h: string) => ({ handle: h, criterion: "I_Swan" });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
  e.observePositive("Swan", rel("Lake", "swan_101"), "lake101", auth("swan_101"));
  e.observeNegative("Swan", rel("Lake", "swan_402"), "lake402", auth("swan_402"));
  const split = (to: string, target: string, criterion: string) =>
    e.refineBoundary({
      fromBoundary: "Swan",
      toBoundary: to,
      originalUniversal: forall("x", "Swan", rel("White", "x")),
      targetRelation: target,
      criterionItem: rel(criterion, "x"),
    });
  const mistargeted = split("Swan_Rest", "Big", "Lake");
  assert.equal(mistargeted.ok ? "admitted" : mistargeted.violation, "M1-target-absent");
  const empty = split("Swan_Same", "White", "Big");
  assert.equal(empty.ok ? "admitted" : empty.violation, "M1-empty-excision");
  assert.equal(split("Swan_Rest", "White", "Lake").ok, true);
}

function test_unverified_cover_keeps_no_gluts_query_conservative(): void {
  // audit-unverified-cover-authority (repro-unverified-cover-no-gluts): an unverified cover witnesses nothing, so querying P ∨ Q
  // no longer creates a collision that Q = ∅ does not have.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  b.defineBoundary("B3", { parents: ["B"] });
  const e = new InquiryEngine(b);
  e.witnessCover("B", ["C1", "C2"]);
  const P = atom("P");
  const Q = atom("Q");
  e.observePositive("C1", P, "p1");
  e.observePositive("C2", Q, "q2");
  e.observeNegative("B3", P, "np3");
  e.observeNegative("B3", Q, "nq3");
  const plain = e.evaluate();
  const queried = e.evaluate([or(P, Q)]);
  assert.equal(plain.coverObligations()[0]?.validity, "unverified");
  assert.equal(plain.isCollisionFree(), true);
  assert.equal(queried.isCollisionFree(), true);
  assert.equal(queried.localStatus("B", or(P, Q)), "Open");
  assert.equal(queried.localStatus("B3", or(P, Q)), "Excluded");
}

function test_observations_are_many_sorted(): void {
  // audit-free-handle-policy: every handle an observed item names belongs to Dom(B); ⊤_B admits the
  // handles of every declared boundary; HandleAuth still authenticates a handle under I_B.
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "contingent" as const });
  const b = new BoundarySystem();
  b.defineBoundary("Swan", { nativeRelations: ["White"], handles: [h("s1"), h("s2")] });
  b.defineBoundary("Lake", { handles: [h("l1")] });
  const white = (x: string) => atom("White", [{ role: "subject", handle: x }]);
  const e = new InquiryEngine(b);
  e.observePositive("Swan", white("s1"), "w1");
  assert.throws(() => e.observePositive("Swan", white("l1"), "w2"), /Many-sorted observation: handle "l1"/);
  assert.throws(() => e.observeNegative("Swan", white("ghost"), "w3"), /not in Dom\("Swan"\)/);
  assert.throws(() => e.observePositive("Swan", equiv("Swan", "s1", "l1"), "w4"), /handle "l1"/);
  // Bound variables are not handles of the item.
  e.observePositive("Swan", forall("x", "Swan", white("x")), "w5");
  // ⊤_B admits the handles of every declared boundary, and nothing else.
  e.observePositive(TOP_BOUNDARY, white("l1"), "w6");
  assert.throws(() => e.observePositive(TOP_BOUNDARY, white("ghost"), "w7"), /not in Dom/);
  // HandleAuth still checks the criterion of an admitted handle.
  assert.throws(() => e.observePositive("Swan", white("s2"), "w8", { handle: "s2", criterion: "wrong" }), /Anti-Equivocation/);
  assert.equal(e.evaluate([white("s1")]).localStatus("Swan", white("s1")), "Grounded");
  // HandleAuth authenticates a handle of the observed boundary's own domain: a sibling's handle is
  // refused there, and ⊤_B, whose domain is the union, admits it.
  assert.throws(() => e.observePositive("Swan", white("s1"), "w9", { handle: "l1", criterion: "I(l1)" }), /Anti-Equivocation/);
  e.observePositive(TOP_BOUNDARY, white("s1"), "w10", { handle: "l1", criterion: "I(l1)" });
}

function test_boundary_edits_become_declare_stages(): void {
  // audit-boundary-mutation-staging (repro-direct-boundary-edits): editing the boundary system outside a transition is a
  // Declare stage, so evaluate() and evaluateAtStage at the current stage agree.
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  const e = new InquiryEngine(b);
  e.witnessCover("B", ["C1", "C2"]);
  const P = atom("P");
  const Q = atom("Q");
  const PQ = or(P, Q);
  e.observePositive("C1", P, "p1");
  e.observePositive("C2", Q, "q2");
  const before = e.stage;
  b.defineBoundary("B3", { parents: ["B"] });
  b.declareDisjoint("B3", "C1");
  b.declareDisjoint("B3", "C2");
  assert.equal(e.evaluate([PQ]).localStatus("B", PQ), "Open");
  assert.equal(e.stage, before + 1); // the three edits form one Declare stage
  assert.match(e.transitionLog.at(-1) ?? "", /Declare/);
  assert.equal(e.evaluateAtStage(e.stage, [PQ]).localStatus("B", PQ), "Open");
  assert.equal(e.evaluateAtStage(before, [PQ]).localStatus("B", PQ), "Grounded"); // the earlier stage keeps its snapshot
  e.evaluate();
  assert.equal(e.stage, before + 1); // no change, no stage

  // A cover registered directly on the boundary system is a constraint that Withdraw can name, and
  // one withdrawn there leaves the constraints.
  b.defineBoundary("D1", { parents: ["C1"] });
  b.defineBoundary("D2", { parents: ["C1"] });
  b.declareDisjoint("D1", "D2");
  const direct = b.registerCover("C1", ["D1", "D2"]);
  assert.equal(e.constraintKind(direct), "cover");
  assert.equal(e.withdraw(direct), true);
  assert.equal(b.registeredCovers().some((c) => c.id === direct), false);
  const other = b.registerCover("C1", ["D1", "D2"]);
  assert.equal(e.constraintKind(other), "cover");
  b.withdrawCover(other);
  assert.equal(e.constraintKind(other), undefined);
}

function test_engine_reads_apply_a_pending_declare(): void {
  // audit-boundary-sync-reads (repro-reads-skip-boundary-sync): every public read of the engine applies a pending Declare first,
  // so its answer never flips with whether another call has synced.
  const a = { id: "a", criterion: "I(a)", kind: "structural" as const };
  const P = atom("P", [{ role: "arg", handle: "a" }]);
  const Q = atom("Q", [{ role: "arg", handle: "a" }]);
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [a] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P, "w");
  const s = e.stage;
  b.defineBoundary("New", { parents: ["X"] }); // a Declare pending, outside a transition
  assert.equal(e.isReflectionWellScopedAtStage(s + 1, "New", P), true);
  assert.equal(e.stage, s + 1);
  assert.match(e.transitionLog.at(-1) ?? "", /Declare/);

  // Under monotoneOnly an edit that revokes a constraint makes every read throw, as constraintKind
  // does, until the boundary system restores the constraint.
  const m = new BoundarySystem();
  m.defineBoundary("X", { handles: [a] });
  m.defineBoundary("C", { parents: ["X"] });
  const me = new InquiryEngine(m, { monotoneOnly: true });
  me.addIncompatibility("X", P, Q, "inc1");
  me.addStructuralCollapse("X", Q, "col1");
  const cover = me.witnessCover("X", ["C"], "cov1");
  m.withdrawCover(cover);
  const refused = /Declare is forbidden when monotoneOnly is enabled/;
  assert.throws(() => me.incompatibilitiesInForce(), refused);
  assert.throws(() => me.collapsesInForce(), refused);
  assert.throws(() => me.mentionedHandles(), refused);
  assert.throws(() => me.handleOutsideEveryDomain(P, []), refused);
  assert.throws(() => me.theoremRefusal("X", "+", P, "t"), refused);
  assert.throws(() => me.isReflectionWellScopedAtStage(0, "X", P), refused);
  assert.throws(() => me.constraintKind("inc1"), refused);
  m.registerCover("X", ["C"], cover);
  assert.deepEqual(me.incompatibilitiesInForce().map((x) => x.id), ["inc1"]);
  assert.deepEqual(me.collapsesInForce().map((x) => x.id), ["col1"]);
  assert.equal(me.mentionedHandles().has("a"), true);
  assert.equal(me.handleOutsideEveryDomain(P, []), undefined);
  assert.equal(me.theoremRefusal("X", "+", P, "t"), undefined);
  assert.equal(me.isReflectionWellScopedAtStage(0, "X", P), true);
}

function test_a_directly_registered_cover_takes_an_unused_identifier(): void {
  // audit-cover-id-reuse (repro-cover-under-constraint-id): a cover registered on the boundary system under an identifier this
  // inquiry has used, for a constraint in force or withdrawn, is refused at the next syncing call,
  // and the earlier constraint keeps its kind.
  const reused = /The cover "c7" registered on the boundary system reuses a constraint identifier of this inquiry/;
  const P = atom("P", [{ role: "arg", handle: "a" }]);
  const Q = atom("Q", [{ role: "arg", handle: "a" }]);
  const setup = () => {
    const b = new BoundarySystem();
    b.defineBoundary("X", { handles: [{ id: "a", criterion: "I(a)", kind: "structural" }] });
    b.defineBoundary("C1", { parents: ["X"] });
    b.defineBoundary("C2", { parents: ["X"] });
    b.declareDisjoint("C1", "C2");
    const e = new InquiryEngine(b);
    e.observePositive("C1", P, "w1");
    e.observePositive("C2", P, "w2");
    return { b, e };
  };
  const earlier = [
    ["incompatibility", (e: InquiryEngine) => e.addIncompatibility("X", Q, atom("Z"), "c7")],
    ["collapse", (e: InquiryEngine) => e.addStructuralCollapse("X", Q, "c7")],
    ["closure", (e: InquiryEngine) => e.closeDomain("X", "c7")],
  ] as const;
  for (const [kind, add] of earlier) {
    const { b, e } = setup();
    add(e);
    b.registerCover("X", ["C1", "C2"], "c7");
    assert.throws(() => e.constraintKind("c7"), reused);
    assert.throws(() => e.evaluate([P]), reused);
    assert.throws(() => e.withdraw("c7"), reused);
    // Withdrawn on the boundary system, the cover leaves the earlier constraint as it was, and no
    // cover glues +P(a) on X.
    b.withdrawCover("c7");
    assert.equal(e.constraintKind("c7"), kind);
    assert.equal(e.evaluate([P]).isLive("X", "+", P), false);
    assert.equal(e.withdraw("c7"), true);
    assert.equal(e.constraintKind("c7"), undefined);
  }
  // A withdrawn identifier is refused as before; a fresh one is recorded as a cover, and only a
  // cover's own identifier passes the check at later syncs.
  const { b, e } = setup();
  e.addIncompatibility("X", Q, atom("Z"), "c7");
  e.withdraw("c7");
  b.registerCover("X", ["C1", "C2"], "c7");
  assert.throws(() => e.stage, reused);
  b.withdrawCover("c7");
  b.registerCover("X", ["C1", "C2"], "c9");
  assert.equal(e.constraintKind("c9"), "cover");
  b.defineBoundary("Later", { parents: ["C1"] });
  assert.equal(e.constraintKind("c9"), "cover");
  assert.equal(e.evaluate([P]).isLive("X", "+", P), true);
  // A refused Declare claims no identifier: a fresh cover registered before one that reuses an
  // identifier is not recorded, so once both are withdrawn its identifier is free for a constraint.
  {
    const { b, e } = setup();
    e.addIncompatibility("X", Q, atom("Z"), "c7");
    const stage = e.stage;
    b.registerCover("X", ["C1", "C2"], "fresh");
    b.registerCover("X", ["C1", "C2"], "c7");
    assert.throws(() => e.evaluate([P]), reused);
    b.withdrawCover("c7");
    b.withdrawCover("fresh");
    assert.equal(e.constraintKind("fresh"), undefined);
    assert.equal(e.addIncompatibility("X", Q, atom("W"), "fresh"), "fresh");
    assert.equal(e.constraintKind("fresh"), "incompatibility");
    assert.equal(e.stage, stage + 2);
  }
}

function test_monotone_declare_refuses_revocation(): void {
  // audit-declare-monotone-revocation (repro-monotone-edits-disable-cover): under monotoneOnly a Declare may only add to Σ. Boundary
  // edits that withdraw or disable a constraint of C_B are refused until the boundary system
  // restores it.
  const P = atom("P");
  const refused = /Declare is forbidden when monotoneOnly is enabled/;
  const covered = (monotoneOnly: boolean) => {
    const b = new BoundarySystem();
    b.defineBoundary("T");
    b.defineBoundary("C1", { parents: ["T"] });
    b.defineBoundary("C2", { parents: ["T"] });
    const e = new InquiryEngine(b, { monotoneOnly });
    const id = e.witnessCover("T", ["C1", "C2"]);
    e.observePositive("C1", P, "w1");
    e.observePositive("C2", P, "w2");
    assert.equal(e.evaluate([P]).localStatus("T", P), "Grounded"); // through the cover
    return { b, e, id };
  };

  // Withdrawing a cover on the boundary system is Withdraw by another route.
  const one = covered(true);
  const stage = one.e.stage;
  one.b.withdrawCover(one.id);
  assert.throws(() => one.e.evaluate([P]), new RegExp(`withdraw the cover "${one.id}"`));
  assert.throws(() => one.e.observePositive("C1", atom("R"), "w3"), refused);
  assert.throws(() => one.e.stage, refused);
  // Registering the same cover again restores it, and the edits form one Declare stage.
  one.b.registerCover("T", ["C1", "C2"], one.id);
  assert.equal(one.e.evaluate([P]).localStatus("T", P), "Grounded");
  assert.equal(one.e.stage, stage + 1);
  assert.match(one.e.transitionLog.at(-1) ?? "", /Declare/);

  // Registering a cover again under its identifier with another target or other cells withdraws it;
  // the same cells in another order are the same cover.
  const moved = covered(true);
  moved.b.withdrawCover(moved.id);
  moved.b.registerCover(TOP_BOUNDARY, ["C1", "C2"], moved.id);
  assert.throws(() => moved.e.evaluate([P]), new RegExp(`withdraw the cover "${moved.id}"`));
  moved.b.withdrawCover(moved.id);
  moved.b.registerCover("T", ["C1", "C2"], moved.id);
  assert.equal(moved.e.evaluate([P]).localStatus("T", P), "Grounded");
  const shrunk = covered(true);
  shrunk.b.withdrawCover(shrunk.id);
  shrunk.b.registerCover("T", ["C1"], shrunk.id);
  assert.throws(() => shrunk.e.evaluate([P]), new RegExp(`withdraw the cover "${shrunk.id}"`));
  shrunk.b.withdrawCover(shrunk.id);
  shrunk.b.registerCover("T", ["C1", "C2"], shrunk.id);
  assert.equal(shrunk.e.evaluate([P]).localStatus("T", P), "Grounded");
  const reordered = covered(true);
  const reorderedStage = reordered.e.stage;
  reordered.b.withdrawCover(reordered.id);
  reordered.b.registerCover("T", ["C2", "C1"], reordered.id);
  assert.equal(reordered.e.evaluate([P]).localStatus("T", P), "Grounded");
  assert.equal(reordered.e.stage, reorderedStage + 1);
  // Cells are compared name by name: {X, YZ} and {XY, Z} are different covers.
  const named = new BoundarySystem();
  named.defineBoundary("W");
  for (const cell of ["X", "YZ", "XY", "Z"]) {
    named.defineBoundary(cell, { parents: ["W"] });
  }
  const ne = new InquiryEngine(named, { monotoneOnly: true });
  const split = ne.witnessCover("W", ["X", "YZ"]);
  named.withdrawCover(split);
  named.registerCover("W", ["XY", "Z"], split);
  assert.throws(() => ne.stage, new RegExp(`withdraw the cover "${split}"`));

  // An edit that makes a meet the judgment of a cover needs ambiguous leaves the covers unjudged,
  // which revokes them; settling the meet restores the witness.
  const unjudged = covered(true);
  unjudged.b.defineBoundary("X", { parents: ["T"] });
  unjudged.b.defineBoundary("Y1", { parents: ["X", "C1"] });
  unjudged.b.defineBoundary("Y2", { parents: ["X", "C1"] });
  assert.throws(() => unjudged.e.evaluate([P]), /leave the covers of "[^"]+" unjudged: Ambiguous meet for "C1" and "X"/);
  unjudged.b.defineMeet("X", "C1", "Y1");
  assert.equal(unjudged.e.evaluate([P]).localStatus("T", P), "Grounded");
  // Covers the current stage could not judge ground nothing, so an edit that leaves them unjudged
  // revokes nothing.
  const unjudgeable = new BoundarySystem();
  unjudgeable.defineBoundary("T");
  unjudgeable.defineBoundary("C1", { parents: ["T"] });
  unjudgeable.defineBoundary("C2", { parents: ["T"] });
  unjudgeable.defineBoundary("X", { parents: ["T"] });
  unjudgeable.defineBoundary("Y1", { parents: ["X", "C1"] });
  unjudgeable.defineBoundary("Y2", { parents: ["X", "C1"] });
  unjudgeable.registerCover("T", ["C1", "C2"]);
  const ue = new InquiryEngine(unjudgeable, { monotoneOnly: true });
  const unjudgeableStage = ue.stage;
  unjudgeable.defineBoundary("Z");
  assert.equal(ue.stage, unjudgeableStage + 1);

  // A new sub-boundary of the target, of unknown overlap with both cells, leaves the cover
  // unwitnessed; a boundary below it and a cell settles the overlap and restores the witness.
  const two = covered(true);
  two.b.defineBoundary("X", { parents: ["T"] });
  assert.throws(() => two.e.evaluate([P]), /leave the cover \{C1, C2\} ▷ T unwitnessed/);
  two.b.defineBoundary("Y", { parents: ["X", "C1"] });
  assert.equal(two.e.evaluate([P]).localStatus("T", P), "Grounded");
  // Without monotoneOnly the same edit is an ordinary Declare.
  const free = covered(false);
  free.b.defineBoundary("X", { parents: ["T"] });
  assert.equal(free.e.evaluate([P]).localStatus("T", P), "Open");

  // A registered meet whose inferred refinements give the cover's target a new sub-boundary.
  const b = new BoundarySystem();
  b.defineBoundary("A");
  b.defineBoundary("Bb");
  b.defineBoundary("M", { parents: ["A", "Bb"] });
  b.defineBoundary("C1", { parents: ["M"] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.witnessCover("M", ["C1"]);
  e.observePositive("C1", P, "w1");
  b.defineBoundary("X", { parents: ["A", "Bb"] }); // admitted: M keeps its sub-boundaries
  assert.equal(e.evaluate([P]).localStatus("M", P), "Grounded");
  b.defineMeet("A", "Bb", "M");
  assert.throws(() => e.evaluate([P]), /leave the cover \{C1\} ▷ M unwitnessed/);

  // Additions are admitted: a disjointness, a boundary outside every cover's target, a new cover.
  const three = covered(true);
  three.b.declareDisjoint("C1", "C2");
  three.b.defineBoundary("Z");
  const extra = three.b.registerCover("C1", ["C1"]);
  assert.equal(three.e.evaluate([P]).localStatus("T", P), "Grounded");
  assert.equal(three.e.constraintKind(extra), "cover");

  // A closure of ⊤_B is invalidated by a Declare that widens Dom(⊤_B) (audit-top-domain-quantifiers).
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const d = new BoundarySystem();
  d.defineBoundary("D", { handles: [h("h1")] });
  const m = new InquiryEngine(d, { monotoneOnly: true });
  const closure = m.closeDomain(TOP_BOUNDARY);
  d.defineBoundary("D_sub", { parents: ["D"] }); // adds no handle
  assert.equal(m.isDomainClosed(TOP_BOUNDARY), true);
  d.defineBoundary("F", { handles: [h("h3")] });
  assert.throws(() => m.isDomainClosed(TOP_BOUNDARY), new RegExp(`invalidates the closure "${closure}"`));
}

function test_top_domain_ranges_over_every_declared_handle(): void {
  // audit-top-domain-quantifiers (repro-top-closure-grounds-universal): Dom(⊤_B) is the union of the declared domains, for
  // quantifiers as for observations, and a closure gates enumeration only over the handle set it
  // witnessed.
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const Q = (x: string) => atom("Q", [{ role: "of", handle: x }]);
  const all = forall("x", TOP_BOUNDARY, Q("x"));
  const b = new BoundarySystem();
  b.defineBoundary("D", { handles: [h("h1")] });
  b.defineBoundary("E", { handles: [h("h2")] });
  assert.deepEqual(b.handlesOf(TOP_BOUNDARY).map((x) => x.id).sort(), ["h1", "h2"]);
  assert.equal(b.isAdmissibleHandle(TOP_BOUNDARY, "h2", "I(h2)"), true);
  assert.equal(b.isAdmissibleHandle(TOP_BOUNDARY, "h2", "I(h1)"), false);
  assert.equal(b.isAdmissibleHandle(TOP_BOUNDARY, "ghost"), false);
  // Only ⊤_B reads the union: a declared boundary admits and returns only its own handles.
  assert.equal(b.isAdmissibleHandle("D", "h2"), false);
  assert.equal(b.getHandle("D", "h2"), undefined);
  assert.equal(b.getHandle(TOP_BOUNDARY, "h2")?.criterion, "I(h2)");
  assert.equal(b.getHandle(TOP_BOUNDARY, "ghost"), undefined);
  assert.throws(() => b.isAdmissibleHandle("Nowhere", "h1"), /Unknown boundary "Nowhere"/);
  // A handle two domains declare under different criteria is listed once in Dom(⊤_B), with the spec
  // of the first boundary that declares it; ⊤_B still admits it under either criterion.
  const twice = new BoundarySystem();
  twice.defineBoundary("G1", { handles: [{ id: "k", criterion: "I1", kind: "structural" }] });
  twice.defineBoundary("G2", { handles: [{ id: "k", criterion: "I2", kind: "structural" }] });
  assert.deepEqual(twice.handlesOf(TOP_BOUNDARY).map((x) => [x.id, x.criterion]), [["k", "I1"]]);
  assert.equal(twice.getHandle(TOP_BOUNDARY, "k")?.criterion, "I1");
  assert.equal(twice.getHandle("G2", "k")?.criterion, "I2");
  assert.equal(twice.isAdmissibleHandle(TOP_BOUNDARY, "k", "I2"), true);
  assert.equal(twice.isAdmissibleHandle(TOP_BOUNDARY, "k", "I3"), false);

  const e = new InquiryEngine(b);
  const closure = e.closeDomain(TOP_BOUNDARY);
  const status = () => e.evaluate([all]).localStatus(TOP_BOUNDARY, all);
  assert.equal(status(), "Open"); // not vacuous: h1 and h2 have no witness
  e.observePositive(TOP_BOUNDARY, Q("h1"), "q1");
  assert.equal(status(), "Open");
  e.observePositive(TOP_BOUNDARY, Q("h2"), "q2");
  assert.equal(status(), "Grounded");
  // A Declare that widens Dom(⊤_B) invalidates the closure, which stays a constraint of C_B.
  b.defineBoundary("F", { handles: [h("h3")] });
  assert.equal(e.isDomainClosed(TOP_BOUNDARY), false);
  assert.equal(e.constraintKind(closure), "closure");
  e.observePositive(TOP_BOUNDARY, Q("h3"), "q3");
  assert.equal(status(), "Open"); // the closure witnessed {h1, h2}, not {h1, h2, h3}
  assert.equal(e.withdraw(closure), true);
  e.closeDomain(TOP_BOUNDARY);
  assert.equal(status(), "Grounded");
  // A boundary that adds no handle leaves Dom(⊤_B), and so the closure, unchanged.
  b.defineBoundary("D_sub", { parents: ["D"] });
  assert.equal(e.isDomainClosed(TOP_BOUNDARY), true);

  // A counterexample on ⊤_B excludes the universal, closed or not.
  const c = new InquiryEngine(b.clone());
  c.observeNegative(TOP_BOUNDARY, Q("h1"), "n1");
  assert.equal(c.evaluate([all]).localStatus(TOP_BOUNDARY, all), "Excluded");
  c.closeDomain(TOP_BOUNDARY);
  assert.equal(c.evaluate([all]).localStatus(TOP_BOUNDARY, all), "Excluded");
}

function test_finitary_grothendieck_covers_meet_stability_and_non_vacuity(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Z");
  b.defineBoundary("Pos", { parents: ["Z"] });
  b.defineBoundary("NonPos", { parents: ["Z"] });
  b.declareDisjoint("Pos", "NonPos");

  b.defineBoundary("Even", { parents: ["Z"] });
  b.defineBoundary("Odd", { parents: ["Z"] });
  b.declareDisjoint("Even", "Odd");

  b.defineBoundary("PosEven", { parents: ["Pos", "Even"] });
  b.defineBoundary("PosOdd", { parents: ["Pos", "Odd"] });
  b.declareDisjoint("PosEven", "PosOdd");
  // NonPos meets both cells too, so the cover is valid (item 5): no sub-boundary of Z leaves it
  // unsettled.
  b.defineBoundary("NonPosEven", { parents: ["NonPos", "Even"] });
  b.defineBoundary("NonPosOdd", { parents: ["NonPos", "Odd"] });

  const zCover = b.registerCover("Z", ["Even", "Odd"]);
  assert.deepEqual(b.coverValidity(zCover), { kind: "valid" });

  // Axiom 1 (Refinement): cell outside target rejected
  assert.throws(() => b.registerCover("Pos", ["Odd"]), /Refinement violation/);

  // Axiom 5 (Non-Vacuity): empty cover on non-empty boundary rejected
  assert.throws(() => b.registerCover("Z", []), /Non-Vacuity violation/);
  assert.equal(b.isWitnessedCover("Z", []), false);
  assert.equal(b.isWitnessedCover(BOT_BOUNDARY, []), true);

  // Axiom 2 (Identity)
  assert.equal(b.isWitnessedCover("Z", ["Z"]), true);

  // Axiom 3 (Meet-Stability): {Even, Odd} ▷ Z pulls back along Pos ⊑ Z to {PosEven, PosOdd} ▷ Pos
  assert.equal(b.isWitnessedCover("Pos", ["PosEven", "PosOdd"]), true);
  assert.equal(b.isWitnessedCover("NonPos", ["NonPosEven", "NonPosOdd"]), true);

  // Axiom 4 (Transitivity): refine Even into [EvenZero, EvenNonZero] and verify composed cover of Z
  const t = new BoundarySystem();
  t.defineBoundary("Z");
  t.defineBoundary("Even", { parents: ["Z"] });
  t.defineBoundary("Odd", { parents: ["Z"] });
  t.declareDisjoint("Even", "Odd");
  t.defineBoundary("EvenZero", { parents: ["Even"] });
  t.defineBoundary("EvenNonZero", { parents: ["Even"] });
  t.declareDisjoint("EvenZero", "EvenNonZero");
  t.registerCover("Z", ["Even", "Odd"]);
  t.registerCover("Even", ["EvenZero", "EvenNonZero"]);
  assert.equal(t.isWitnessedCover("Z", ["EvenZero", "EvenNonZero", "Odd"]), true);

  // Axiom 3 across an unknown overlap: Odd may hold part of X, so {Even, Odd} ▷ Z has no base change to X.
  const u = new BoundarySystem();
  u.defineBoundary("Z");
  u.defineBoundary("Even", { parents: ["Z"] });
  u.defineBoundary("Odd", { parents: ["Z"] });
  u.declareDisjoint("Even", "Odd");
  u.defineBoundary("X", { parents: ["Z"] });
  u.defineBoundary("EvenX", { parents: ["Even", "X"] });
  u.registerCover("Z", ["Even", "Odd"]);
  assert.deepEqual(u.meetStatus("Odd", "X"), { kind: "unknown" });
  assert.equal(u.isWitnessedCover("X", ["EvenX"]), false);
  // Declaring Odd and X disjoint settles the overlap, and the base change {EvenX} ▷ X follows.
  u.declareDisjoint("Odd", "X");
  assert.equal(u.isWitnessedCover("X", ["EvenX"]), true);
}

function test_coreference_multi_granularity_and_anti_equivocation(): void {
  const b = new BoundarySystem();
  b.defineBoundary("B_macro", {
    nativeRelations: ["SameWaterway", "Navigable"],
    handles: [
      { id: "river_t0", criterion: "I_macro(river)", kind: "contingent" },
      { id: "river_t1", criterion: "I_macro(river)", kind: "contingent" },
    ],
  });
  b.defineBoundary("B_micro", {
    parents: ["B_macro"],
    nativeRelations: ["IdenticalMolecules"],
  });

  const engine = new InquiryEngine(b);
  const nav0 = atom("Navigable", [{ role: "entity", handle: "river_t0" }]);
  const nav1 = atom("Navigable", [{ role: "entity", handle: "river_t1" }]);
  const mol0 = atom("IdenticalMolecules", [{ role: "sample", handle: "river_t0" }]);
  const mol1 = atom("IdenticalMolecules", [{ role: "sample", handle: "river_t1" }]);

  engine.observePositive("B_macro", equiv("B_macro", "river_t0", "river_t1"), "w_eq", {
    handle: "river_t0",
    criterion: "I_macro(river)",
  });
  engine.observePositive("B_macro", nav0, "w_nav");
  engine.observePositive("B_micro", mol0, "w_mol0");
  engine.observeNegative("B_micro", mol1, "w_mol1");

  const snap = engine.evaluate([nav1, equiv("B_micro", "river_t0", "river_t1")]);
  // Native relation Navigable transfers via ≈_{B_macro}
  assert.equal(snap.localStatus("B_macro", nav1), "Grounded");
  assert.equal(snap.isLive("B_macro", "+", nav1), true);
  // Multi-granularity isolation: ≈_{B_macro} does not force IdenticalMolecules in B_micro
  assert.equal(snap.localStatus("B_micro", mol0), "Grounded");
  assert.equal(snap.localStatus("B_micro", mol1), "Excluded");
  assert.equal(snap.isCollisionFree(), true);

  // Anti-equivocation guard (worked-examples §2 Case 2C): bird_99 fails I_Swan
  b.defineBoundary("Swan", {
    nativeRelations: ["White", "Habitat"],
    handles: [{ id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" }],
  });
  const whiteBird99 = atom("White", [{ role: "subject", handle: "bird_99" }]);
  assert.throws(
    () =>
      engine.observeNegative("Swan", whiteBird99, "obs_wed", {
        handle: "bird_99",
        criterion: "I_Swan(cygnus)",
      }),
    /Anti-Equivocation violation/,
  );
}

function test_retract_is_pure_cancellation_and_vertically_non_commutative(): void {
  // Part A: Retract adds nothing, and this slot, which rested on the retracted ground alone, becomes Open (MT-6 (1))
  const b0 = new BoundarySystem();
  b0.defineBoundary("B", { handles: [{ id: "planet_x", criterion: "I(planet_x)", kind: "contingent" }] });
  const e0 = new InquiryEngine(b0);
  const planet = atom("Exists", [{ role: "body", handle: "planet_x" }]);
  e0.observeNegative("B", planet, "dust_artifact");
  assert.equal(e0.evaluate().localStatus("B", planet), "Excluded");
  assert.equal(e0.retract("dust_artifact"), true);
  assert.equal(e0.evaluate().localStatus("B", planet), "Open");
  assert.equal(e0.transitionLog.length, 2);
  assert.match(e0.transitionLog[0] ?? "", /Observe-/);
  assert.match(e0.transitionLog[1] ?? "", /Retract/);

  // MT-6 vertical non-commutativity: Observe+ ; Retract !== Retract ; Observe+
  const eSeq1 = new InquiryEngine(b0);
  eSeq1.observePositive("B", planet, "w_p");
  assert.equal(eSeq1.retract("w_p"), true);
  assert.equal(eSeq1.evaluate().localStatus("B", planet), "Open");

  const eSeq2 = new InquiryEngine(b0);
  assert.equal(eSeq2.retract("w_p"), false);
  eSeq2.observePositive("B", planet, "w_p");
  assert.equal(eSeq2.evaluate().localStatus("B", planet), "Grounded");

  // MT-6 Quarantine Reinstatement: retracting one colliding side restores Live to survivor
  const eRein = new InquiryEngine(b0);
  eRein.observePositive("B", planet, "w_pos");
  eRein.observeNegative("B", planet, "w_neg");
  const snapColl = eRein.evaluate();
  assert.equal(snapColl.localStatus("B", planet), "Collision");
  assert.equal(snapColl.isLive("B", "+", planet), false);
  assert.equal(eRein.retract("w_neg"), true);
  const snapRein = eRein.evaluate();
  assert.equal(snapRein.localStatus("B", planet), "Grounded");
  assert.equal(snapRein.isLive("B", "+", planet), true);
}

function test_m1_m2_admit_structural_singularities_and_refuse_contingent_excision(): void {
  // Part B: worked-examples §2 Case 2A — ℝ \ {0} passes M1 + M2
  const bMath = new BoundarySystem();
  bMath.defineBoundary("R", {
    nativeRelations: ["Invertible", "AddId"],
    handles: [
      { id: "0", criterion: "I_R(add_id)", kind: "structural" },
      { id: "2", criterion: "I_R(2)", kind: "structural" },
    ],
  });
  bMath.defineBoundary("R_star", {
    parents: ["R"],
    handleFilter: (h) => h.id !== "0",
  });
  const eMath = new InquiryEngine(bMath);
  const invX = atom("Invertible", [{ role: "el", handle: "x" }]);
  const genR = forall("x", "R", invX);
  eMath.observeNegative(
    "R",
    atom("Invertible", [{ role: "el", handle: "0" }]),
    "zero_no_inv",
  );
  // Separating evidence for M1's domain binding: the excised handle 0 is the additive identity.
  eMath.observePositive("R", atom("AddId", [{ role: "el", handle: "0" }]), "zero_is_add_id");
  const resR = eMath.refineBoundary({
    fromBoundary: "R",
    toBoundary: "R_star",
    originalUniversal: genR,
    targetRelation: "Invertible",
    criterionItem: flip(atom("AddId", [{ role: "el", handle: "x" }])),
  });
  assert.equal(resR.ok, true);
  assert.equal(eMath.evaluate([genR]).localStatus("R", genR), "Excluded");

  // Part C: worked-examples §2 Case 2B — Swan #402 M1 rejections and admissible M1+M2 split
  const bBio = new BoundarySystem();
  bBio.defineBoundary("Swan", {
    nativeRelations: ["White", "Habitat"],
    handles: [
      { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
    ],
  });
  bBio.defineBoundary("Swan_NonAU", {
    parents: ["Swan"],
    handleFilter: (h) => h.id !== "swan_402",
  });
  const eBio = new InquiryEngine(bBio);
  const whiteX = atom("White", [{ role: "subject", handle: "x" }]);
  const genSwan = forall("x", "Swan", whiteX);
  eBio.observePositive("Swan", genSwan, "w_gen_swan");
  eBio.observeNegative(
    "Swan",
    atom("White", [{ role: "subject", handle: "swan_402" }]),
    "obs_tue",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  eBio.observeNegative(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_101" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_eu_habitat",
    { handle: "swan_101", criterion: "I_Swan(cygnus)" },
  );
  assert.equal(eBio.evaluate().localStatus("Swan", genSwan), "Collision");

  // Attempt 1: δ₁(x) := White(x) -> refused M1(i) circular
  const att1 = eBio.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: whiteX,
  });
  assert.equal(att1.ok, false);
  if (!att1.ok) {
    assert.equal(att1.violation, "M1-circular");
  }

  // Attempt 2: δ₂(x) := ~(x ≈_Swan swan_402) -> refused M1(ii) contingent handle excision
  const att2 = eBio.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: flip(equiv("Swan", "x", "swan_402")),
  });
  assert.equal(att2.ok, false);
  if (!att2.ok) {
    assert.equal(att2.violation, "M1-contingent-excision");
  }

  // Attempt 3: δ₃(x) := ~Habitat(x, Australia) -> admitted via independent witness swan_101; M2 preserves (Swan, Gen_Swan) Excluded
  eBio.retract("w_gen_swan");
  // Separating evidence for M1's domain binding: the excised swan_402 lives in Australia.
  eBio.observePositive(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_402" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_402_au_habitat",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  const att3 = eBio.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: flip(
      atom("Habitat", [
        { role: "subject", handle: "x" },
        { role: "region", handle: "Australia" },
      ]),
    ),
  });
  assert.equal(att3.ok, true);
  assert.equal(eBio.evaluate().localStatus("Swan", genSwan), "Excluded");
}

function test_m1_iii_excess_content_blocks_disguised_proxies_and_preserves_structural_singularities(): void {
  const bProxy = new BoundarySystem();
  bProxy.defineBoundary("Swan", {
    nativeRelations: ["White", "Habitat", "FoundInLake7", "TaggedOnTuesday"],
    handles: [
      { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
    ],
  });
  bProxy.defineBoundary("Swan_NonAU", {
    parents: ["Swan"],
    handleFilter: (h) => h.id !== "swan_402",
  });
  bProxy.defineBoundary("Swan_Empty", {
    parents: ["Swan"],
    handleFilter: () => false,
  });

  const eProxy = new InquiryEngine(bProxy);
  const whiteX = atom("White", [{ role: "subject", handle: "x" }]);
  const genSwan = forall("x", "Swan", whiteX);
  eProxy.observeNegative(
    "Swan",
    atom("White", [{ role: "subject", handle: "swan_402" }]),
    "obs_tue",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  eProxy.observePositive(
    "Swan",
    atom("FoundInLake7", [{ role: "subject", handle: "swan_402" }]),
    "obs_lake7",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  eProxy.observePositive(
    "Swan",
    atom("TaggedOnTuesday", [{ role: "subject", handle: "swan_402" }]),
    "obs_tag_tue",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );

  // Attempt 2b: disguised contingent proxy ~(FoundInLake7(x) ∧ TaggedOnTuesday(x)) -> refused M1(iii)
  const proxyCrit = flip(
    and(
      atom("FoundInLake7", [{ role: "subject", handle: "x" }]),
      atom("TaggedOnTuesday", [{ role: "subject", handle: "x" }]),
    ),
  );
  const resProxy = eProxy.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: proxyCrit,
  });
  assert.equal(resProxy.ok, false);
  if (!resProxy.ok) {
    assert.equal(resProxy.violation, "M1-unwitnessed-proxy");
  }

  // Independent negative observation on swan_101 for Habitat(swan_101, Australia)
  const habX = flip(
    atom("Habitat", [
      { role: "subject", handle: "x" },
      { role: "region", handle: "Australia" },
    ]),
  );
  eProxy.observeNegative(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_101" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_eu_habitat",
    { handle: "swan_101", criterion: "I_Swan(cygnus)" },
  );

  // Vacuous excision removing all surviving handles -> refused M1(iii)
  const resEmpty = eProxy.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_Empty",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: habX,
  });
  assert.equal(resEmpty.ok, false);
  if (!resEmpty.ok) {
    assert.equal(resEmpty.violation, "M1-unwitnessed-proxy");
  }

  // Collided/Quarantined witness on swan_101 cannot satisfy M1(iii)
  eProxy.observePositive(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_101" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_au_conflict",
    { handle: "swan_101", criterion: "I_Swan(cygnus)" },
  );
  const resCollided = eProxy.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: habX,
  });
  assert.equal(resCollided.ok, false);
  if (!resCollided.ok) {
    assert.equal(resCollided.violation, "M1-unwitnessed-proxy");
  }

  // Retracting conflicting observation restores Live witness on swan_101 -> M1(iii) admits + M2 preserves Excluded
  assert.equal(eProxy.retract("obs_au_conflict"), true);
  // Separating evidence for M1's domain binding: the excised swan_402 lives in Australia.
  eProxy.observePositive(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_402" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_402_au_habitat",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  const resAdmitted = eProxy.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: habX,
  });
  assert.equal(resAdmitted.ok, true);
  assert.equal(eProxy.evaluate([genSwan]).localStatus("Swan", genSwan), "Excluded");

  // Structural singularity exemption: ℝ \ {0} removes only structural handle "0", needing no extra empirical witness
  const bMath = new BoundarySystem();
  bMath.defineBoundary("R", {
    nativeRelations: ["Invertible", "AddId"],
    handles: [
      { id: "0", criterion: "I_R(add_id)", kind: "structural" },
      { id: "2", criterion: "I_R(2)", kind: "structural" },
    ],
  });
  bMath.defineBoundary("R_star", {
    parents: ["R"],
    handleFilter: (h) => h.id !== "0",
  });
  const eMath = new InquiryEngine(bMath);
  const invX = atom("Invertible", [{ role: "el", handle: "x" }]);
  const genR = forall("x", "R", invX);
  eMath.observeNegative("R", atom("Invertible", [{ role: "el", handle: "0" }]), "zero_no_inv");
  eMath.observePositive("R", atom("AddId", [{ role: "el", handle: "0" }]), "zero_is_add_id");
  const resMath = eMath.refineBoundary({
    fromBoundary: "R",
    toBoundary: "R_star",
    originalUniversal: genR,
    targetRelation: "Invertible",
    criterionItem: flip(atom("AddId", [{ role: "el", handle: "x" }])),
  });
  assert.equal(resMath.ok, true);

  // Reject surviving handle whose sole witness is Live -δ(u) (contradicts B' = B ⊓ [δ])
  const eOnlyNeg = new InquiryEngine(bProxy);
  eOnlyNeg.observeNegative(
    "Swan",
    atom("White", [{ role: "subject", handle: "swan_402" }]),
    "obs_tue",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  eOnlyNeg.observePositive(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_101" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_au_only",
    { handle: "swan_101", criterion: "I_Swan(cygnus)" },
  );
  const resNegWitness = eOnlyNeg.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: habX,
  });
  assert.equal(resNegWitness.ok, false);
  if (!resNegWitness.ok) {
    assert.equal(resNegWitness.violation, "M1-unwitnessed-proxy");
  }

  // Reject keeping a surviving handle with Live -δ(v) even when another handle has Live +δ(u)
  const bTwo = new BoundarySystem();
  bTwo.defineBoundary("Swan", {
    nativeRelations: ["White", "Habitat"],
    handles: [
      { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "swan_102", criterion: "I_Swan(cygnus)", kind: "contingent" },
      { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
    ],
  });
  bTwo.defineBoundary("Swan_NonAU", {
    parents: ["Swan"],
    handleFilter: (h) => h.id !== "swan_402",
  });
  const eTwo = new InquiryEngine(bTwo);
  eTwo.observeNegative(
    "Swan",
    atom("White", [{ role: "subject", handle: "swan_402" }]),
    "obs_tue",
    { handle: "swan_402", criterion: "I_Swan(cygnus)" },
  );
  eTwo.observeNegative(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_101" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_eu_101",
    { handle: "swan_101", criterion: "I_Swan(cygnus)" },
  );
  eTwo.observePositive(
    "Swan",
    atom("Habitat", [
      { role: "subject", handle: "swan_102" },
      { role: "region", handle: "Australia" },
    ]),
    "obs_au_102",
    { handle: "swan_102", criterion: "I_Swan(cygnus)" },
  );
  const resInconsistentSurvivor = eTwo.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_NonAU",
    originalUniversal: genSwan,
    targetRelation: "White",
    criterionItem: habX,
  });
  assert.equal(resInconsistentSurvivor.ok, false);
  if (!resInconsistentSurvivor.ok) {
    assert.equal(resInconsistentSurvivor.violation, "M1-unwitnessed-proxy");
  }
}

function test_semilattice_consistency_of_meets_disjointness_and_definitions(): void {
  // 1. Semilattice consistency checks between defineMeet / declareDisjoint / defineBoundary
  const bSem = new BoundarySystem();
  bSem.defineBoundary("A");
  bSem.defineBoundary("B");
  bSem.declareDisjoint("A", "B");
  assert.throws(() => bSem.defineBoundary("Joint", { parents: ["A", "B"] }), /disjoint/i);
  assert.throws(() => bSem.defineMeet("A", "B", "A"), /refine|disjoint/i);

  const bSem2 = new BoundarySystem();
  bSem2.defineBoundary("P");
  bSem2.defineBoundary("Q");
  bSem2.defineBoundary("PQ", { parents: ["P", "Q"] });
  assert.throws(() => bSem2.declareDisjoint("P", "Q"), /common|meet|disjoint|refine/i);
  assert.throws(() => bSem2.defineMeet("P", "Q", BOT_BOUNDARY), /common|meet|disjoint|refine/i);
  assert.throws(() => bSem2.defineMeet("P", "PQ", BOT_BOUNDARY), /refine|disjoint/i);

  const bSem3 = new BoundarySystem();
  bSem3.defineBoundary("X");
  bSem3.defineBoundary("Y");
  bSem3.defineBoundary("XY", { parents: ["X", "Y"] });
  bSem3.defineMeet("X", "Y", "XY");
  assert.throws(() => bSem3.declareDisjoint("X", "Y"), /meet|common|disjoint/i);

  const bSem4 = new BoundarySystem();
  bSem4.defineBoundary("U");
  bSem4.defineBoundary("V");
  bSem4.defineMeet("U", "V", BOT_BOUNDARY);
  assert.throws(() => bSem4.defineBoundary("UV", { parents: ["U", "V"] }), /disjoint/i);
  bSem4.defineBoundary("U1", { parents: ["U"] });
  bSem4.defineBoundary("V1", { parents: ["V"] });
  assert.throws(() => bSem4.defineBoundary("U1V1", { parents: ["U1", "V1"] }), /disjoint/i);
  assert.equal(bSem4.meet("U1", "V1"), BOT_BOUNDARY);
  assert.equal(bSem4.overlaps("U1", "V1"), false);
}

function test_congruence_laws_on_native_relations(): void {
  const b = new BoundarySystem();
  b.defineBoundary("D", {
    nativeRelations: ["P", "Q", "Delta"],
    handles: [
      { id: "t1", criterion: "I(t1)", kind: "structural" },
      { id: "t2", criterion: "I(t2)", kind: "structural" },
      { id: "t3", criterion: "I(t3)", kind: "structural" },
    ],
  });
  const e = new InquiryEngine(b);

  // ≈_B laws
  e.observePositive("D", equiv("D", "t1", "t2"), "w_12");
  e.observePositive("D", equiv("D", "t2", "t3"), "w_23");
  const snapEq = e.evaluate([equiv("D", "t1", "t1"), equiv("D", "t2", "t1"), equiv("D", "t1", "t3")]);
  assert.equal(snapEq.isLive("D", "+", equiv("D", "t1", "t1")), true);
  assert.equal(snapEq.isLive("D", "+", equiv("D", "t2", "t1")), true);
  assert.equal(snapEq.isLive("D", "+", equiv("D", "t1", "t3")), true);
}

function test_engine_forall_elim_domain_constraint_and_live_exists_intro(): void {
  const b = new BoundarySystem();
  b.defineBoundary("D", {
    nativeRelations: ["P", "Q", "Delta"],
    handles: [
      { id: "t1", criterion: "I(t1)", kind: "structural" },
      { id: "t2", criterion: "I(t2)", kind: "structural" },
      { id: "t3", criterion: "I(t3)", kind: "structural" },
    ],
  });
  const e = new InquiryEngine(b);
  const p = (h: string) => atom("P", [{ role: "arg", handle: h }]);
  const q = (h: string) => atom("Q", [{ role: "arg", handle: h }]);
  const delta = (h: string) => atom("Delta", [{ role: "arg", handle: h }]);

  // Engine-side ∀E
  e.observePositive("D", forall("x", "D", p("x")), "w_all_p");
  const snapForallE = e.evaluate([p("t1"), p("t2"), p("t3")]);
  assert.equal(snapForallE.isLive("D", "+", p("t1")), true);
  assert.equal(snapForallE.isLive("D", "+", p("t2")), true);
  assert.equal(snapForallE.isLive("D", "+", p("t3")), true);

  // domainConstraint on ∀ and ∃
  const eDom = new InquiryEngine(b);
  eDom.observePositive("D", delta("t1"), "w_d1");
  eDom.observeNegative("D", delta("t2"), "w_nd2");
  eDom.observeNegative("D", delta("t3"), "w_nd3");
  eDom.observePositive("D", p("t1"), "w_p1");
  eDom.observeNegative("D", p("t2"), "w_np2");
  eDom.observePositive("D", q("t2"), "w_q2");
  eDom.observeNegative("D", q("t1"), "w_nq1");
  eDom.closeDomain("D");

  const constrainedAll = forall("x", "D", p("x"), delta("x"));
  const constrainedEx = exists("x", "D", q("x"), delta("x"));
  const snapDom = eDom.evaluate([constrainedAll, constrainedEx]);
  assert.equal(snapDom.localStatus("D", constrainedAll), "Grounded");
  assert.equal(snapDom.isLive("D", "+", constrainedAll), true);
  assert.equal(snapDom.allGrounds("D", "+", constrainedEx).length, 0);
  assert.equal(snapDom.localStatus("D", constrainedEx), "Excluded");
  assert.equal(snapDom.isLive("D", "-", constrainedEx), true);

  // Live-gated exists-intro: collided +P(t1) must NOT witness +∃(x : D) P(x)
  const eExLive = new InquiryEngine(b);
  const exP = exists("x", "D", p("x"));
  eExLive.observePositive("D", p("t1"), "w_p1");
  eExLive.observeNegative("D", p("t1"), "w_np1");
  eExLive.observeNegative("D", exP, "w_nex");
  const snapEx = eExLive.evaluate([exP]);
  assert.equal(snapEx.allGrounds("D", "+", exP).length, 0);
  assert.equal(snapEx.localStatus("D", exP), "Excluded");
  assert.equal(snapEx.isLive("D", "-", exP), true);
}

function test_domain_monotonicity_rejects_sub_boundary_handles(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const ids = (bs: BoundarySystem, boundary: string) => bs.handlesOf(boundary).map((x) => x.id).sort();
  const b = new BoundarySystem();
  b.defineBoundary("D", { handles: [h("a"), h("b"), h("c")] });

  // A sub-boundary may narrow its parent's domain but never add an individual the parent lacks.
  b.defineBoundary("D_ab", { parents: ["D"], handles: [h("a"), h("b")] });
  b.defineBoundary("D_bc", { parents: ["D"], handles: [h("b"), h("c")] });
  assert.deepEqual(ids(b, "D_ab"), ["a", "b"]);
  assert.throws(
    () => b.defineBoundary("D_bad", { parents: ["D_ab"], handles: [h("a"), h("c")] }),
    /Domain monotonicity violation: handle "c"/,
  );
  assert.throws(() => b.refines("D_bad", "D"), /Unknown boundary/);

  // With several parents the handles must lie in every parent.
  assert.throws(
    () => b.defineBoundary("D_joint_bad", { parents: ["D_ab", "D_bc"], handles: [h("a"), h("b")] }),
    /Domain monotonicity violation: handle "a" of "D_joint_bad" is not in Dom\("D_bc"\)/,
  );

  // Default handles: those common to every parent, then the handle filter.
  b.defineBoundary("D_joint", { parents: ["D_ab", "D_bc"] });
  assert.deepEqual(ids(b, "D_joint"), ["b"]);
  b.defineBoundary("D_inherit", { parents: ["D_ab"] });
  assert.deepEqual(ids(b, "D_inherit"), ["a", "b"]);
  b.defineBoundary("D_filtered", { parents: ["D_ab", "D_bc"], handleFilter: (x) => x.id !== "b" });
  assert.deepEqual(ids(b, "D_filtered"), []);

  // Contingent status is inherited (audit-m1-guard-bypasses): a sub-boundary may not redeclare a
  // contingent handle as structural, while a structural handle may become contingent below.
  const c = (id: string) => ({ id, criterion: `I(${id})`, kind: "contingent" as const });
  const kinds = (bs: BoundarySystem, boundary: string) => bs.handlesOf(boundary).map((x) => `${x.id}:${x.kind}`).sort();
  assert.deepEqual(kinds(b, "D_joint"), ["b:structural"]);
  const k = new BoundarySystem();
  k.defineBoundary("Swan", { handles: [c("swan_402"), c("swan_101"), h("AU")] });
  assert.throws(
    () => k.defineBoundary("Swan2", { parents: ["Swan"], handles: [h("swan_402"), c("swan_101")] }),
    /Kind monotonicity violation: handle "swan_402" is contingent in "Swan", so it cannot be structural in "Swan2"/,
  );
  assert.throws(() => k.refines("Swan2", "Swan"), /Unknown boundary/);
  k.defineBoundary("Swan3", { parents: ["Swan"], handles: [c("swan_402"), c("AU")] });
  assert.deepEqual(kinds(k, "Swan3"), ["AU:contingent", "swan_402:contingent"]);

  // A meet inferred above a boundary passes its contingent handles on too: the meet is refused
  // when a boundary below its pair declares one of them structural, a boundary declared below the
  // pair afterwards may not, and the default handles, which the handle filter sees, inherit it.
  const meetFirst = (): BoundarySystem => {
    const m = new BoundarySystem();
    m.defineBoundary("P", { handles: [h("t"), c("u")] });
    m.defineBoundary("Q", { handles: [h("t"), c("u")] });
    m.defineBoundary("M", { parents: ["P", "Q"], handles: [c("t"), c("u")] });
    return m;
  };
  const late = meetFirst();
  late.defineBoundary("X", { parents: ["P", "Q"], handles: [h("t"), c("u")] });
  assert.throws(
    () => late.defineMeet("P", "Q", "M"),
    /Cannot register "M" as the meet of "P" and "Q": "X" would refine "M", but its handle "t" is structural in "X" and contingent in "M" \(kind monotonicity\)/,
  );
  const m = meetFirst();
  m.defineMeet("P", "Q", "M");
  assert.throws(
    () => m.defineBoundary("X", { parents: ["P", "Q"], handles: [h("t"), c("u")] }),
    /Kind monotonicity violation: handle "t" is contingent in "M"/,
  );
  m.defineBoundary("X", { parents: ["P", "Q"] });
  assert.deepEqual(kinds(m, "X"), ["t:contingent", "u:contingent"]);
  m.defineBoundary("Y", { parents: ["P", "Q"], handleFilter: (x) => x.kind === "contingent" });
  assert.deepEqual(kinds(m, "Y"), ["t:contingent", "u:contingent"]);

  // ⊤_B carries no handle registry and constrains nothing.
  b.defineBoundary("Free", { handles: [h("z")] });
  assert.deepEqual(ids(b, "Free"), ["z"]);

  // Disjoint parents are rejected before the monotonicity check.
  b.defineBoundary("X", { handles: [h("x")] });
  b.defineBoundary("Y", { handles: [h("y")] });
  b.declareDisjoint("X", "Y");
  assert.throws(() => b.defineBoundary("XY", { parents: ["X", "Y"], handles: [h("x")] }), /disjoint parents/);
}

function test_close_domain_gates_enumerative_quantifiers(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  b.defineBoundary("D", { nativeRelations: ["P", "Q", "R"], handles: [h("t1"), h("t2")] });
  b.defineBoundary("D_sub", { parents: ["D"], handles: [h("t1")] });
  b.defineBoundary("Empty", { handles: [] });
  const p = (x: string) => atom("P", [{ role: "arg", handle: x }]);
  const q = (x: string) => atom("Q", [{ role: "arg", handle: x }]);
  const r = (x: string) => atom("R", [{ role: "arg", handle: x }]);
  const allP = forall("x", "D", p("x"));
  const exP = exists("x", "D", p("x"));

  const e = new InquiryEngine(b);
  e.observePositive("D", p("t1"), "w_p1");
  e.observePositive("D", p("t2"), "w_p2");

  // Unclosed domain: enumeration never grounds +∀; +∃ stays open-world (one witness suffices).
  const stageOpen = e.stage;
  let snap = e.evaluate([allP, exP]);
  assert.equal(snap.localStatus("D", allP), "Open");
  assert.equal(snap.localStatus("D", exP), "Grounded");
  assert.equal(e.isDomainClosed("D"), false);

  // CloseDomain(D) is a stage-archived transition that licenses enumerative +∀.
  e.closeDomain("D");
  assert.equal(e.stage, stageOpen + 1);
  assert.equal(e.transitionLog.at(-1), `Σ${e.stage}:CloseDomain(D)`);
  assert.equal(e.isDomainClosed("D"), true);
  snap = e.evaluate([allP]);
  assert.equal(snap.localStatus("D", allP), "Grounded");
  assert.equal(snap.isLive("D", "+", allP), true);
  assert.ok(
    snap
      .liveGrounds("D", "+", allP)
      .some((g) => g.provenance.kind === "derived" && g.provenance.baseLeaves.includes("@closure:D")),
  );
  assert.equal(e.evaluateAtStage(stageOpen, [allP]).localStatus("D", allP), "Open");

  // The closure belongs to D alone and does not pass to its sub-boundary D_sub.
  const allPSub = forall("x", "D_sub", p("x"));
  assert.equal(e.isDomainClosed("D_sub"), false);
  assert.equal(e.evaluate([allPSub]).localStatus("D_sub", allPSub), "Open");

  // -∃ by enumeration needs the closure as well; an exclusion record per handle suffices.
  e.observeNegative("D", q("t1"), "w_nq1");
  e.observeNegative("D", q("t2"), "w_nq2");
  const exQ = exists("x", "D", q("x"));
  const exQSub = exists("x", "D_sub", q("x"));
  snap = e.evaluate([exQ, exQSub]);
  assert.equal(snap.localStatus("D", exQ), "Excluded");
  assert.equal(snap.isLive("D", "-", exQ), true);
  assert.equal(snap.localStatus("D_sub", exQSub), "Open");

  // An empty D_δ: every handle carries Live -δ, so +∀ holds vacuously on the closed domain.
  e.observeNegative("D", r("t1"), "w_nr1");
  e.observeNegative("D", r("t2"), "w_nr2");
  const allQGivenR = forall("x", "D", q("x"), r("x"));
  snap = e.evaluate([allQGivenR]);
  assert.equal(snap.localStatus("D", allQGivenR), "Grounded");
  assert.equal(snap.isLive("D", "+", allQGivenR), true);

  // An empty Dom(D): Open while unclosed, vacuous +∀ and -∃ once closed (no admissible witness needed).
  const allEmpty = forall("x", "Empty", p("x"));
  const exEmpty = exists("x", "Empty", p("x"));
  snap = e.evaluate([allEmpty, exEmpty]);
  assert.equal(snap.localStatus("D", allEmpty), "Open");
  assert.equal(snap.localStatus("D", exEmpty), "Open");
  e.closeDomain("Empty");
  snap = e.evaluate([allEmpty, exEmpty]);
  assert.equal(snap.localStatus("D", allEmpty), "Grounded");
  assert.equal(snap.isLive("D", "+", allEmpty), true);
  assert.equal(snap.localStatus("D", exEmpty), "Excluded");
  assert.equal(snap.isLive("D", "-", exEmpty), true);

  // D ≠ ⊥_B: ⊥_B can never be closed, so a quantifier over it is never grounded by enumeration.
  assert.throws(() => e.closeDomain(BOT_BOUNDARY), /CloseDomain requires a boundary D ≠/);
  assert.throws(() => e.closeDomain("Nowhere"), /Unknown boundary/);
  const allBot = forall("x", BOT_BOUNDARY, p("x"));
  assert.equal(e.evaluate([allBot]).localStatus("D", allBot), "Open");
}

function test_close_slot_gates_the_enumeration_of_its_universal_alone(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  b.defineBoundary("D", { nativeRelations: ["P", "Q", "R"], handles: [h("t1"), h("t2")] });
  b.defineBoundary("D_sub", { parents: ["D"], handles: [h("t1")] });
  b.defineBoundary("Empty", { handles: [] });
  const p = (x: string) => atom("P", [{ role: "arg", handle: x }]);
  const q = (x: string) => atom("Q", [{ role: "arg", handle: x }]);
  const r = (x: string) => atom("R", [{ role: "arg", handle: x }]);
  const allP = forall("x", "D", p("x"));

  const e = new InquiryEngine(b);
  e.observePositive("D", p("t1"), "w_p1");
  e.observePositive("D", p("t2"), "w_p2");
  e.observeNegative("D", q("t1"), "w_nq1");
  e.observeNegative("D", q("t2"), "w_nq2");
  const tracked = () => e.evaluate().universe().map(itemKey);
  const before = tracked();
  const stageOpen = e.stage;
  assert.equal(e.evaluate([allP]).localStatus("D", allP), "Open");

  // CloseSlot(D, u) is a stage-archived transition of the kind close-slot, a constraint of C_B.
  const slot = e.closeSlot("D", allP);
  assert.equal(e.stage, stageOpen + 1);
  assert.equal(e.transitionLog.at(-1), `Σ${e.stage}:CloseSlot(D, ${itemKey(allP)})`);
  assert.equal(e.constraintKind(slot), "slot-closure");
  assert.equal(e.isDomainClosed("D"), false);
  // Its universal is the key of its gate, not a tracked item (C17).
  assert.deepEqual(tracked(), before);

  // It licenses +∀ generic for its universal, up to the names of bound variables.
  for (const u of [allP, forall("y", "D", p("y"))]) {
    const snap = e.evaluate([u]);
    assert.equal(snap.localStatus("D", u), "Grounded", itemKey(u));
    assert.equal(snap.isLive("D", "+", u), true);
    assert.ok(
      snap
        .liveGrounds("D", "+", u)
        .some((g) => g.provenance.kind === "derived" && g.provenance.baseLeaves.includes(`@slot-closure:${alphaKey(allP)}`)),
      itemKey(u),
    );
  }
  assert.equal(e.evaluateAtStage(stageOpen, [allP]).localStatus("D", allP), "Open");

  // Nothing else: a universal it implies, one that implies it, a domain-constraint variant, the
  // exclusion of an ∃ over D (its dual -∃(x : D) ¬P(x) included), and a universal over a
  // sub-boundary of D.
  for (const other of [
    forall("x", "D", or(p("x"), r("x"))),
    forall("x", "D", and(p("x"), r("x"))),
    forall("x", "D", p("x"), r("x")),
    exists("x", "D", flip(p("x"))),
    exists("x", "D", q("x")),
    forall("x", "D_sub", p("x")),
  ]) {
    assert.equal(e.evaluate([other]).localStatus("D", other), "Open", itemKey(other));
  }

  // An empty Dom(D), D ≠ ⊥_B: the slot's universal holds vacuously, and no other item over D does.
  const allEmpty = forall("x", "Empty", p("x"));
  const othersEmpty = [forall("x", "Empty", q("x")), exists("x", "Empty", p("x"))];
  e.closeSlot("Empty", allEmpty);
  const snap = e.evaluate([allEmpty, ...othersEmpty]);
  assert.equal(snap.localStatus("D", allEmpty), "Grounded");
  assert.equal(snap.isLive("D", "+", allEmpty), true);
  for (const other of othersEmpty) {
    assert.equal(snap.localStatus("D", other), "Open", itemKey(other));
  }
}

function test_close_slot_refuses_ill_formed_input_at_entry(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  b.defineBoundary("D", { handles: [h("t1")] });
  b.defineBoundary("E", { handles: [h("t1")] });
  const p = (x: string) => atom("P", [{ role: "arg", handle: x }]);
  const e = new InquiryEngine(b);
  const stage = e.stage;
  const notDeclared = (d: string) => `CloseSlot requires a declared boundary D ≠ "${BOT_BOUNDARY}"; "${d}" is not one (core.md §2 item 7).`;
  const notAUniversal = (d: string, u: Item) => `CloseSlot(${d}, u) requires u to be a ∀ over "${d}"; ${itemKey(u)} is not (core.md §2 item 7).`;
  const inner = forall("x", "D", and(p("x"), exists("y", "Nowhere", p("y"))));
  const refusals: readonly (readonly [string, string, Item, string])[] = [
    // G67: D is ⊥_B or undeclared.
    ["G67", BOT_BOUNDARY, forall("x", BOT_BOUNDARY, p("x")), notDeclared(BOT_BOUNDARY)],
    ["G67", "Nowhere", forall("x", "Nowhere", p("x")), notDeclared("Nowhere")],
    // G68: u is not a ∀ over D.
    ["G68", "D", exists("x", "D", p("x")), notAUniversal("D", exists("x", "D", p("x")))],
    ["G68", "D", forall("x", "E", p("x")), notAUniversal("D", forall("x", "E", p("x")))],
    ["G68", "D", p("t1"), notAUniversal("D", p("t1"))],
    // G69: u names a boundary 𝔅(Σ) does not declare.
    ["G69", "D", inner, `CloseSlot names the boundary "Nowhere" in ${itemKey(inner)}, which 𝔅(Σ) does not declare (core.md §2 item 7).`],
  ];
  for (const [guard, domain, u, message] of refusals) {
    let thrown: unknown;
    try {
      e.closeSlot(domain, u, "s1");
    } catch (error) {
      thrown = error;
    }
    assert.equal(guardOf(thrown), guard, `${domain}, ${itemKey(u)}`);
    assert.equal((thrown as Error).message, message);
  }
  // Every refusal comes before the identifier is spent and before the stage moves.
  assert.equal(e.stage, stage);
  assert.equal(e.constraintKind("s1"), undefined);
  assert.equal(e.closeSlot("D", forall("x", "D", p("x")), "s1"), "s1");
  assert.equal(e.constraintKind("s1"), "slot-closure");
}

function test_a_slot_closure_is_invalidated_withdrawn_and_revocation_checked(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const Q = (x: string) => atom("Q", [{ role: "of", handle: x }]);
  const all = forall("x", TOP_BOUNDARY, Q("x"));
  const b = new BoundarySystem();
  b.defineBoundary("D", { handles: [h("h1")] });
  b.defineBoundary("E", { handles: [h("h2")] });
  const e = new InquiryEngine(b);
  e.observePositive(TOP_BOUNDARY, Q("h1"), "q1");
  e.observePositive(TOP_BOUNDARY, Q("h2"), "q2");
  const status = () => e.evaluate([all]).localStatus(TOP_BOUNDARY, all);
  assert.equal(status(), "Open");
  const slot = e.closeSlot(TOP_BOUNDARY, all);
  assert.equal(status(), "Grounded");
  // A Declare that widens Dom(⊤_B) invalidates the slot closure, which stays a constraint of C_B.
  b.defineBoundary("F", { handles: [h("h3")] });
  assert.equal(status(), "Open");
  assert.equal(e.constraintKind(slot), "slot-closure");
  e.observePositive(TOP_BOUNDARY, Q("h3"), "q3");
  assert.equal(status(), "Open"); // the slot closure witnessed {h1, h2}, not {h1, h2, h3}
  // T3: Withdraw removes it once; a second Withdraw of the same id names nothing.
  assert.equal(e.withdraw(slot), true);
  assert.equal(e.transitionLog.at(-1), `Σ${e.stage}:Withdraw(${slot})`);
  assert.equal(e.withdraw(slot), false);
  // A slot closure in force stops grounding once withdrawn.
  const again = e.closeSlot(TOP_BOUNDARY, forall("y", TOP_BOUNDARY, Q("y")));
  assert.equal(status(), "Grounded");
  assert.equal(e.withdraw(again), true);
  assert.equal(status(), "Open");
  assert.equal(e.withdraw(again), false);

  // Under monotoneOnly a Declare that would invalidate a slot closure is refused at the next read.
  const d = new BoundarySystem();
  d.defineBoundary("D", { handles: [h("h1")] });
  const m = new InquiryEngine(d, { monotoneOnly: true });
  const kept = m.closeSlot(TOP_BOUNDARY, all);
  d.defineBoundary("D_sub", { parents: ["D"] }); // adds no handle
  assert.equal(m.evaluate([all]).localStatus(TOP_BOUNDARY, all), "Open");
  d.defineBoundary("F", { handles: [h("h3")] });
  let widened: unknown;
  try {
    m.evaluate([all]);
  } catch (error) {
    widened = error;
  }
  assert.equal(guardOf(widened), "G30");
  assert.match((widened as Error).message, new RegExp(`invalidates the slot closure "${kept}"`));

  // UL-Classical (C3) reads CloseDomain(D) alone: a slot closure does not stand in for it.
  const c = new BoundarySystem();
  c.defineBoundary("B_star", { nativeRelations: ["P"], handles: [h("a"), h("b")] });
  const p = (x: string) => atom("P", [{ role: "arg", handle: x }]);
  const allP = forall("x", "B_star", p("x"));
  const ce = new InquiryEngine(c, { monotoneOnly: true });
  ce.observePositive("B_star", p("a"), "pa");
  ce.observePositive("B_star", p("b"), "pb");
  ce.closeSlot("B_star", allP);
  assert.equal(ce.evaluate([allP]).localStatus("B_star", allP), "Grounded");
  const slotOnly = evaluateClassicalSpecialization(ce, "B_star", [p("a"), p("b")], [allP]);
  assert.equal(slotOnly.ok, false);
  assert.equal(guardOf(slotOnly), "G44e");
  assert.match(slotOnly.ok ? "" : slotOnly.reason, /requires a witnessed CloseDomain\("B_star"\)/);
  ce.closeDomain("B_star");
  assert.equal(evaluateClassicalSpecialization(ce, "B_star", [p("a"), p("b")], [allP]).ok, true);
}

function test_m1_binding_rejects_criteria_not_shown_to_exclude_excised_handles(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Swan", {
    nativeRelations: ["White", "Feathered", "Habitat"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  const rel = (name: string, handle: string) => atom(name, [{ role: "subject", handle }]);
  const auth = (handle: string) => ({ handle, criterion: "I_Swan" });
  const gen = forall("x", "Swan", rel("White", "x"));
  const request = (criterionItem: ReturnType<typeof rel>) => ({
    fromBoundary: "Swan",
    toBoundary: "Swan_Rest",
    originalUniversal: gen,
    targetRelation: "White",
    criterionItem,
  });

  // A decorative criterion: the excised counterexample satisfies δ := Feathered(x).
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
  e.observePositive("Swan", rel("Feathered", "swan_101"), "f101", auth("swan_101"));
  e.observePositive("Swan", rel("Feathered", "swan_402"), "f402", auth("swan_402"));
  const decorative = e.refineBoundary(request(rel("Feathered", "x")));
  assert.equal(decorative.ok, false);
  if (!decorative.ok) {
    assert.equal(decorative.violation, "M1-unbound-criterion");
  }

  // A criterion never tested against the excised handle (δ(swan_402) Open) is refused too ...
  const e2 = new InquiryEngine(b);
  e2.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
  e2.observePositive("Swan", rel("Habitat", "swan_101"), "h101", auth("swan_101"));
  const untested = e2.refineBoundary(request(rel("Habitat", "x")));
  assert.equal(untested.ok, false);
  if (!untested.ok) {
    assert.equal(untested.violation, "M1-unbound-criterion");
  }
  // ... and admitted once separating evidence shows that swan_402 fails δ.
  e2.observeNegative("Swan", rel("Habitat", "swan_402"), "h402", auth("swan_402"));
  assert.equal(e2.refineBoundary(request(rel("Habitat", "x"))).ok, true);

  // A kept handle whose δ is Live excluded breaks Dom(B') = {h ∈ Dom(B) : ¬Live -δ(h)}.
  const r = new BoundarySystem();
  r.defineBoundary("R", {
    nativeRelations: ["Invertible", "AddId"],
    handles: [
      { id: "0", criterion: "I_R(0)", kind: "structural" },
      { id: "2", criterion: "I_R(2)", kind: "structural" },
      { id: "3", criterion: "I_R(3)", kind: "structural" },
    ],
  });
  r.defineBoundary("R_star", { parents: ["R"], handleFilter: (h) => h.id !== "0" });
  const el = (name: string, handle: string) => atom(name, [{ role: "el", handle }]);
  const er = new InquiryEngine(r);
  er.observeNegative("R", el("Invertible", "0"), "zero_no_inv");
  er.observePositive("R", el("AddId", "0"), "zero_add_id");
  er.observePositive("R", el("AddId", "3"), "three_add_id");
  const kept = er.refineBoundary({
    fromBoundary: "R",
    toBoundary: "R_star",
    originalUniversal: forall("x", "R", el("Invertible", "x")),
    targetRelation: "Invertible",
    criterionItem: flip(el("AddId", "x")),
  });
  assert.equal(kept.ok, false);
  if (!kept.ok) {
    assert.equal(kept.violation, "M1-unbound-criterion");
  }
}

function test_m1_indirect_reference_through_registered_links(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Swan", {
    nativeRelations: ["White", "Pale", "Alive"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  // A regime unrelated to Swan, whose conditionals are out of the refinement's scope.
  b.defineBoundary("Aviary", {
    nativeRelations: ["White", "Pale"],
    handles: [{ id: "swan_101", criterion: "I_Swan", kind: "contingent" }],
  });
  const rel = (name: string, handle: string) => atom(name, [{ role: "subject", handle }]);
  const auth = (handle: string) => ({ handle, criterion: "I_Swan" });
  const gen = forall("x", "Swan", rel("White", "x"));
  const base = (): InquiryEngine => {
    const e = new InquiryEngine(b);
    e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
    e.observePositive("Swan", rel("Pale", "swan_101"), "pale101", auth("swan_101"));
    e.observeNegative("Swan", rel("Pale", "swan_402"), "pale402", auth("swan_402"));
    return e;
  };
  const request = {
    fromBoundary: "Swan",
    toBoundary: "Swan_Rest",
    originalUniversal: gen,
    targetRelation: "White",
    criterionItem: rel("Pale", "x"),
  };

  // Without a registered link the split is admitted.
  assert.equal(base().refineBoundary(request).ok, true);

  // M1(i) follows the direction of inference (core.md §2 item 7). An incompatibility Pale ⊥ White
  // makes Pale entail the exclusion of White, which is no reference to White: M1(i) passes. The split
  // is still refused, by M1(iii), since the survivor swan_101 now carries -White and is refuted ...
  const viaExclusion = base();
  viaExclusion.addIncompatibility("Swan", rel("Pale", "swan_101"), rel("White", "swan_101"));
  const r0 = viaExclusion.refineBoundary(request);
  assert.equal(r0.ok ? "admitted" : r0.violation, "M1-unwitnessed-proxy");

  // ... while Pale ⊥ ~White makes Pale entail +White, through the exclusion of ~White.
  const viaIncompat = base();
  viaIncompat.addIncompatibility("Swan", rel("Pale", "swan_101"), flip(rel("White", "swan_101")));
  const r1 = viaIncompat.refineBoundary(request);
  assert.equal(r1.ok, false);
  if (!r1.ok) {
    assert.equal(r1.violation, "M1-circular");
  }

  // Shared consequences do not link Pale to White (audit reproduction repro-m1-indirect-overblocking).
  const shared = base();
  shared.observePositive("Swan", implies(rel("Pale", "swan_101"), rel("Alive", "swan_101")), "pale_alive");
  shared.observePositive("Swan", implies(rel("White", "swan_101"), rel("Alive", "swan_101")), "white_alive");
  assert.equal(shared.refineBoundary(request).ok, true);

  // A conditional Live only on a regime that Swan does not refine is out of scope.
  const elsewhere = base();
  elsewhere.observePositive("Aviary", implies(rel("Pale", "swan_101"), rel("White", "swan_101")), "aviary_rule");
  assert.equal(elsewhere.refineBoundary(request).ok, true);

  // A Live conditional on Swan from Pale to White is an indirect reference.
  const viaConditional = base();
  viaConditional.observePositive("Swan", implies(rel("Pale", "swan_101"), rel("White", "swan_101")), "pale_white");
  const r2 = viaConditional.refineBoundary(request);
  assert.equal(r2.ok, false);
  if (!r2.ok) {
    assert.equal(r2.violation, "M1-circular");
  }

  // ≈ literals link too (audit-m1-guard-bypasses, repro-m1-guard-bypasses): in δ, on a conditional and through an
  // incompatibility, each with its polarity, while a relation named ≈_D stays apart from them.
  const outcome = (r: ReturnType<InquiryEngine["refineBoundary"]>): string => (r.ok ? "admitted" : r.violation);
  const args = (name: string, ...hs: string[]) =>
    atom(name, hs.map((h, i) => ({ role: i === 0 ? "subject" : `r${i}`, handle: h })));
  const linked = (target: string): InquiryEngine => {
    const d = new BoundarySystem();
    d.defineBoundary("D", {
      nativeRelations: ["P", "Q", "≈_D"],
      handles: [
        { id: "c", criterion: "I", kind: "structural" },
        { id: "w", criterion: "I", kind: "contingent" },
        { id: "u", criterion: "I", kind: "contingent" },
      ],
    });
    d.defineBoundary("D_Rest", { parents: ["D"], handleFilter: (h) => h.id !== "w" });
    const e = new InquiryEngine(d);
    e.observeNegative("D", args(target, "w"), "cx");
    return e;
  };
  const split = (criterionItem: Item, target = "P") => ({
    fromBoundary: "D",
    toBoundary: "D_Rest",
    originalUniversal: forall("x", "D", args(target, "x")),
    targetRelation: target,
    criterionItem,
  });
  const uc = equiv("D", "u", "c");
  const congruent = linked("P");
  congruent.observePositive("D", uc, "e_u");
  congruent.observeNegative("D", equiv("D", "w", "c"), "e_w");
  congruent.observePositive("D", implies(uc, args("P", "u")), "uc_p");
  assert.equal(congruent.evaluate([args("P", "u")]).isLive("D", "+", args("P", "u")), true);
  assert.equal(outcome(congruent.refineBoundary(split(equiv("D", "x", "c")))), "M1-circular");
  const viaQ = (target = "P"): InquiryEngine => {
    const e = linked(target);
    e.observePositive("D", args("Q", "u"), "q_u");
    e.observeNegative("D", args("Q", "w"), "q_w");
    return e;
  };
  const chain = viaQ();
  chain.observePositive("D", implies(args("Q", "u"), uc), "q_uc");
  chain.observePositive("D", implies(uc, args("P", "u")), "uc_p");
  assert.equal(outcome(chain.refineBoundary(split(args("Q", "x")))), "M1-circular");
  // Q ⊥ (u ≈_D c) makes Q entail the exclusion of the congruence, which ~(u ≈_D c) → P(u) carries
  // on to +P, while (u ≈_D c) → P(u) does not.
  const excluded = (antecedent: Item): string => {
    const e = viaQ();
    e.addIncompatibility("D", args("Q", "u"), uc, "q_inc");
    e.observePositive("D", implies(antecedent, args("P", "u")), "to_p");
    return outcome(e.refineBoundary(split(args("Q", "x"))));
  };
  assert.equal(excluded(flip(uc)), "M1-circular");
  assert.equal(excluded(uc), "admitted");
  // A relation named ≈_D is reached by itself and not by the congruence ≈_D.
  const named = (consequent: Item): string => {
    const e = viaQ("≈_D");
    e.observePositive("D", implies(args("Q", "u"), consequent), "q_named");
    return outcome(e.refineBoundary(split(args("Q", "x"), "≈_D")));
  };
  assert.equal(named(uc), "admitted");
  assert.equal(named(args("≈_D", "u")), "M1-circular");

  // A quantifier's domain constraint is collected with classical polarity, an ∃ keeping it and a
  // ∀ flipping it, so δ = ∃(y : Swan ⊓ [Marked(x)]) ~⊥ links as Marked(x) and the ∃ of the same
  // meaning do. Without the link each criterion is admitted.
  const swanB = new BoundarySystem();
  swanB.defineBoundary("Swan", {
    nativeRelations: ["White", "Marked"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  swanB.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  const swanSplit = (criterionItem: Item) => ({ ...request, criterionItem });
  const marked = (criterion: Item, link: boolean): string => {
    const e = new InquiryEngine(swanB);
    e.observeNegative("Swan", rel("White", "swan_402"), "obs_black");
    e.observePositive("Swan", rel("Marked", "swan_101"), "m101");
    e.observeNegative("Swan", rel("Marked", "swan_402"), "m402");
    if (link) {
      e.observePositive("Swan", implies(rel("Marked", "swan_101"), rel("White", "swan_101")), "marked_white");
    }
    e.closeDomain("Swan");
    return outcome(e.refineBoundary(swanSplit(criterion)));
  };
  const truth = flip(bottom());
  for (const criterion of [
    rel("Marked", "x"),
    exists("y", "Swan", truth, rel("Marked", "x")),
    flip(forall("y", "Swan", bottom(), rel("Marked", "x"))),
    exists("y", "Swan", and(rel("Marked", "x"), truth)),
  ]) {
    assert.equal(marked(criterion, true), "M1-circular", itemKey(criterion));
    assert.equal(marked(criterion, false), "admitted", itemKey(criterion));
  }

  // The start set is δ's signed literals under classical polarity, a deliberate over-approximation
  // of what +δ yields under item 14: (Marked(x) → ⊥) → ⊥ yields no +Marked(x) there, and is refused
  // beside Marked(swan_101) → White(swan_101) all the same.
  const doubled = (link: boolean): string => {
    const e = new InquiryEngine(swanB);
    e.observeNegative("Swan", rel("White", "swan_402"), "obs_black");
    e.addStructuralCollapse("Swan", implies(rel("Marked", "swan_101"), bottom()));
    e.addStructuralCollapse("Swan", rel("Marked", "swan_402"));
    if (link) {
      e.observePositive("Swan", implies(rel("Marked", "swan_101"), rel("White", "swan_101")), "marked_white");
    }
    return outcome(e.refineBoundary(swanSplit(implies(implies(rel("Marked", "x"), bottom()), bottom()))));
  };
  assert.equal(doubled(true), "M1-circular");
  assert.equal(doubled(false), "admitted");
}

function test_m1_ii_names_only_non_contingent_handles_of_the_refined_boundary(): void {
  const c = (id: string) => ({ id, criterion: "I_Swan", kind: "contingent" as const });
  const s = (id: string) => ({ id, criterion: "I_Swan", kind: "structural" as const });
  const rel = (name: string, ...hs: string[]) =>
    atom(name, hs.map((h, i) => ({ role: i === 0 ? "subject" : `r${i}`, handle: h })));
  const outcome = (r: ReturnType<InquiryEngine["refineBoundary"]>): string => (r.ok ? "admitted" : r.violation);
  const swans = (extra: ReturnType<typeof c>[] = []): BoundarySystem => {
    const b = new BoundarySystem();
    b.defineBoundary("Swan", {
      nativeRelations: ["White", "Habitat", "Marked"],
      handles: [c("swan_402"), c("swan_101"), s("AU"), ...extra],
    });
    b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
    return b;
  };
  const request = (criterionItem: Item, rest: Partial<M1RefinementRequest> = {}): M1RefinementRequest => ({
    fromBoundary: "Swan",
    toBoundary: "Swan_Rest",
    originalUniversal: forall("x", "Swan", rel("White", "x")),
    targetRelation: "White",
    criterionItem,
    ...rest,
  });

  // The template variable is no handle (audit-m1-guard-bypasses, repro-m1-guard-bypasses): a contingent handle named x
  // does not block δ, under the universal's variable or one the request names, and the structural
  // constant AU of Swan passes. Under a named variable y, x is a handle again.
  const habitat = (): InquiryEngine => {
    const e = new InquiryEngine(swans([c("x")]));
    e.observeNegative("Swan", rel("White", "swan_402"), "black");
    e.observePositive("Swan", rel("Habitat", "swan_402", "AU"), "h402");
    e.observeNegative("Swan", rel("Habitat", "swan_101", "AU"), "h101");
    return e;
  };
  assert.equal(outcome(habitat().refineBoundary(request(flip(rel("Habitat", "x", "AU"))))), "admitted");
  const underY = request(flip(rel("Habitat", "y", "AU")), { criterionVariable: "y" });
  assert.equal(outcome(habitat().refineBoundary(underY)), "admitted");
  const namesX = request(and(flip(rel("Habitat", "y", "AU")), flip(equiv("Swan", "y", "x"))), { criterionVariable: "y" });
  assert.equal(outcome(habitat().refineBoundary(namesX)), "M1-contingent-excision");

  // A variable that a quantifier of δ binds is no handle either.
  const marked = new InquiryEngine(swans());
  marked.observeNegative("Swan", rel("White", "swan_402"), "black");
  marked.observePositive("Swan", rel("Marked", "swan_101"), "m101");
  marked.observeNegative("Swan", rel("Marked", "swan_402"), "m402");
  marked.closeDomain("Swan");
  assert.equal(outcome(marked.refineBoundary(request(exists("z", "Swan", and(rel("Marked", "x"), flip(bottom())))))), "admitted");

  // δ names only handles of Dom(Swan). The tag of a sibling registry is no alias for swan_402,
  // whether that registry declares it contingent or structural, although the heredity of
  // +(swan_402 ≈_⊤ tag_7) from ⊤_B gives Swan the Live -δ(swan_402) domain binding asks for.
  for (const kind of ["contingent", "structural"] as const) {
    const b = swans();
    b.defineBoundary("Registry", { handles: [{ id: "tag_7", criterion: "I_Reg", kind }] });
    const e = new InquiryEngine(b);
    e.observeNegative("Swan", rel("White", "swan_402"), "black");
    e.observePositive(TOP_BOUNDARY, equiv(TOP_BOUNDARY, "swan_402", "tag_7"), "alias");
    e.observeNegative(TOP_BOUNDARY, equiv(TOP_BOUNDARY, "swan_101", "tag_7"), "not_alias");
    const alias = equiv(TOP_BOUNDARY, "swan_402", "tag_7");
    assert.equal(e.evaluate([alias]).isLive("Swan", "+", alias), true, kind);
    assert.equal(outcome(e.refineBoundary(request(flip(equiv(TOP_BOUNDARY, "x", "swan_402"))))), "M1-contingent-excision", kind);
    const viaTag = e.refineBoundary(request(flip(equiv(TOP_BOUNDARY, "x", "tag_7"))));
    assert.equal(outcome(viaTag), "M1-foreign-handle", kind);
    assert.match(viaTag.ok ? "" : viaTag.reason, /names handle "tag_7", which is not in Dom\("Swan"\)/);
  }

  // The refined boundary's kinds are those it inherits: a sub-boundary of Swan cannot declare
  // swan_402 structural, and the one that inherits it may not excise it by name.
  const b = swans();
  assert.throws(
    () => b.defineBoundary("Swan2", { parents: ["Swan"], handles: [s("swan_402"), c("swan_101"), s("AU")] }),
    /Kind monotonicity violation/,
  );
  b.defineBoundary("Swan2", { parents: ["Swan"] });
  b.defineBoundary("Swan2_Rest", { parents: ["Swan2"], handleFilter: (h) => h.id !== "swan_402" });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "black");
  const relabel = e.refineBoundary({
    fromBoundary: "Swan2",
    toBoundary: "Swan2_Rest",
    originalUniversal: forall("x", "Swan2", rel("White", "x")),
    targetRelation: "White",
    criterionItem: flip(equiv("Swan2", "x", "swan_402")),
  });
  assert.equal(outcome(relabel), "M1-contingent-excision");
}

function test_m1_survivor_exclusion_records_refinement_obligation(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Swan", {
    nativeRelations: ["White", "Lake"],
    handles: [
      { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
      { id: "swan_777", criterion: "I_Swan", kind: "contingent" },
    ],
  });
  b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  const rel = (name: string, handle: string) => atom(name, [{ role: "subject", handle }]);
  const auth = (handle: string) => ({ handle, criterion: "I_Swan" });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
  e.observePositive("Swan", rel("Lake", "swan_101"), "lake101", auth("swan_101"));
  e.observeNegative("Swan", rel("Lake", "swan_402"), "lake402", auth("swan_402"));
  // swan_777's δ is Open, so it stays in Swan_Rest.
  const res = e.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: "Swan_Rest",
    originalUniversal: forall("x", "Swan", rel("White", "x")),
    targetRelation: "White",
    criterionItem: rel("Lake", "x"),
  });
  assert.equal(res.ok, true);
  assert.deepEqual(e.evaluate().refinementObligations(), []);

  // Later evidence excludes δ(swan_777): the refinement now owes a revision.
  e.observeNegative("Swan", rel("Lake", "swan_777"), "lake777", auth("swan_777"));
  const obligations = e.evaluate().refinementObligations();
  assert.deepEqual(
    obligations.map((o) => [o.fromBoundary, o.toBoundary, o.handle]),
    [["Swan", "Swan_Rest", "swan_777"]],
  );
  // The archived stage before that evidence still owes nothing.
  assert.deepEqual(e.evaluateAtStage(e.stage - 1).refinementObligations(), []);
}

function test_a_registered_meet_is_not_replaced(): void {
  const pair = [["a", "b"], ["b", "a"]] as const;
  for (const [first, second] of [["m1", "m2"], ["m2", "m1"]] as const) {
    for (const [p, q] of pair) {
      for (const [r, s] of pair) {
        const b = new BoundarySystem();
        for (const id of ["a", "b"]) b.defineBoundary(id);
        for (const id of ["m1", "m2", "x"]) b.defineBoundary(id, { parents: ["a", "b"] });
        b.defineMeet(p, q, first);
        const held = b.state;
        assert.throws(() => b.defineMeet(r, s, second), (error) => guardOf(error) === "G71" && (error as Error).message === `The meet of "${r}" and "${s}" is already registered as "${first}"; a registered meet is not replaced.`);
        // Refused, it changes nothing: no edit is made, the first meet stands, and x lies below it alone.
        assert.equal(b.state, held);
        assert.deepEqual(b.meetStatus("a", "b"), { kind: "overlap", meet: first });
        assert.equal(b.refines("x", first), true);
        assert.equal(b.refines("x", second), false);
        // The same meet again is an edit that changes no meet and no refinement.
        b.defineMeet(r, s, first);
        assert.deepEqual(b.editsSince(held), ["declare-meet"]);
        assert.deepEqual(b.meetStatus("b", "a"), { kind: "overlap", meet: first });
        assert.equal(b.refines("x", first), true);
        assert.equal(b.refines("x", second), false);
      }
    }
  }
}

function test_meet_status_is_three_valued(): void {
  const b = new BoundarySystem();
  b.defineBoundary("World");
  b.defineBoundary("Lab", { parents: ["World"] });
  b.defineBoundary("Field", { parents: ["World"] });
  b.defineBoundary("Sea");
  b.defineBoundary("Shore", { parents: ["Sea"] });
  b.defineBoundary("Deep", { parents: ["Sea"] });
  b.defineBoundary("Moon");
  b.defineBoundary("Crater", { parents: ["Moon"] });
  b.declareDisjoint("Sea", "Moon");

  // Overlap: refinement, a registered meet, or a unique maximal common sub-boundary.
  assert.deepEqual(b.meetStatus("Lab", "World"), { kind: "overlap", meet: "Lab" });
  b.defineBoundary("Tidal", { parents: ["Shore", "Deep"] });
  assert.deepEqual(b.meetStatus("Shore", "Deep"), { kind: "overlap", meet: "Tidal" });
  // Disjoint: declared, inherited from declared ancestors, or ⊥_B.
  assert.deepEqual(b.meetStatus("Sea", "Moon"), { kind: "disjoint" });
  assert.deepEqual(b.meetStatus("Shore", "Crater"), { kind: "disjoint" });
  assert.deepEqual(b.meetStatus("Lab", BOT_BOUNDARY), { kind: "disjoint" });
  // Unknown: nothing registered settles it, and it is not read as disjointness.
  assert.deepEqual(b.meetStatus("Lab", "Field"), { kind: "unknown" });
  assert.deepEqual(b.meetStatus("World", "Sea"), { kind: "unknown" });
  // Several maximal common sub-boundaries still require defineMeet.
  b.defineBoundary("Bench", { parents: ["Lab", "Field"] });
  b.defineBoundary("Plot", { parents: ["Lab", "Field"] });
  assert.throws(() => b.meetStatus("Lab", "Field"), /Ambiguous meet/);
}

function test_overlap_unknown_records_obligation_without_collision(): void {
  const b = new BoundarySystem();
  b.defineBoundary("Lab");
  b.defineBoundary("Field");
  const e = new InquiryEngine(b);
  const p = atom("P");
  e.observePositive("Lab", p, "lab");
  e.observeNegative("Field", p, "field");

  // An unknown overlap produces no Collision, but the possible conflict is recorded.
  let snap = e.evaluate();
  assert.equal(snap.isCollisionFree(), true);
  assert.deepEqual(snap.overlapObligations(), [{ left: "Lab", right: "Field", itemKey: "P()" }]);

  // Declared disjointness settles it: no obligation remains.
  const bDisjoint = b.clone();
  bDisjoint.declareDisjoint("Lab", "Field");
  const eDisjoint = new InquiryEngine(bDisjoint);
  eDisjoint.observePositive("Lab", p, "lab");
  eDisjoint.observeNegative("Field", p, "field");
  assert.deepEqual(eDisjoint.evaluate().overlapObligations(), []);
  assert.equal(eDisjoint.evaluate().isCollisionFree(), true);

  // A registered common sub-boundary settles the overlap the other way: the conflict collides there.
  b.defineBoundary("LabField", { parents: ["Lab", "Field"] });
  snap = e.evaluate();
  assert.deepEqual(snap.overlapObligations(), []);
  assert.equal(snap.localStatus("LabField", p), "Collision");
}

function test_cover_revalidation_marks_invalid_and_unverified_covers(): void {
  const P = atom("P");
  const Q = atom("Q");
  const PQ = or(P, Q);
  const build = (order: "cover-first" | "boundary-first") => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    b.defineBoundary("C1", { parents: ["B"] });
    b.defineBoundary("C2", { parents: ["B"] });
    b.declareDisjoint("C1", "C2");
    const e = new InquiryEngine(b);
    const addB3 = (): void => {
      b.defineBoundary("B3", { parents: ["B"] });
      b.declareDisjoint("B3", "C1");
      b.declareDisjoint("B3", "C2");
    };
    if (order === "boundary-first") {
      addB3();
    }
    const id = e.witnessCover("B", ["C1", "C2"], "cov");
    if (order === "cover-first") {
      addB3();
    }
    e.observePositive("C1", P, "p1");
    e.observePositive("C2", Q, "q2");
    return { b, e, id };
  };

  // Audit reproduction repro-cover-survives-disjoint-boundary: B3 ⊑ B is disjoint from every cell, so the cover is invalid and
  // witnesses nothing; the disjunction it grounded on B and B3 falls back to Open.
  const { b, e, id } = build("cover-first");
  assert.equal(id, "cov");
  assert.deepEqual(b.coverValidity("cov"), { kind: "invalid", witnesses: ["B3"] });
  assert.equal(b.isWitnessedCover("B", ["C1", "C2"]), false);
  let snap = e.evaluate([PQ]);
  assert.deepEqual(snap.coverObligations(), [
    { coverId: "cov", target: "B", cells: ["C1", "C2"], validity: "invalid", witnesses: ["B3"] },
  ]);
  assert.equal(snap.localStatus("B", PQ), "Open");
  assert.equal(snap.localStatus("B3", PQ), "Open");
  // Excluding both disjuncts on B3 now excludes the disjunction there, and nothing collides.
  e.observeNegative("B3", P, "np3");
  e.observeNegative("B3", Q, "nq3");
  snap = e.evaluate([PQ]);
  assert.equal(snap.localStatus("B3", PQ), "Excluded");
  assert.equal(snap.isCollisionFree(), true);

  // Re-validation does not depend on whether the cover or the refuting boundary came first.
  const other = build("boundary-first");
  other.e.observeNegative("B3", P, "np3");
  other.e.observeNegative("B3", Q, "nq3");
  const otherSnap = other.e.evaluate([PQ]);
  for (const bd of ["B", "C1", "C2", "B3"]) {
    for (const it of [P, Q, PQ]) {
      assert.equal(otherSnap.localStatus(bd, it), snap.localStatus(bd, it));
    }
  }
  assert.deepEqual(otherSnap.coverObligations(), snap.coverObligations());

  // Unverified: B4 ⊑ B has an unknown overlap with both cells. The cover witnesses nothing until that
  // overlap is settled, and owes an obligation naming B4.
  const u = new BoundarySystem();
  u.defineBoundary("B");
  u.defineBoundary("C1", { parents: ["B"] });
  u.defineBoundary("C2", { parents: ["B"] });
  u.declareDisjoint("C1", "C2");
  const eu = new InquiryEngine(u);
  eu.witnessCover("B", ["C1", "C2"], "cov");
  u.defineBoundary("B4", { parents: ["B"] });
  assert.deepEqual(u.coverValidity("cov"), { kind: "unverified", witnesses: ["B4"] });
  assert.equal(u.isWitnessedCover("B", ["C1", "C2"]), false);
  eu.observePositive("C1", P, "p1");
  eu.observePositive("C2", Q, "q2");
  snap = eu.evaluate([PQ]);
  assert.equal(snap.localStatus("B", PQ), "Open");
  assert.deepEqual(
    snap.coverObligations().map((o) => [o.coverId, o.validity, o.witnesses]),
    [["cov", "unverified", ["B4"]]],
  );
  // A registered common sub-boundary of B4 and C2 settles the overlap: the cover is valid and witnesses.
  u.defineBoundary("B4C2", { parents: ["B4", "C2"] });
  assert.deepEqual(u.coverValidity("cov"), { kind: "valid" });
  assert.equal(u.isWitnessedCover("B", ["C1", "C2"]), true);
  snap = eu.evaluate([PQ]);
  assert.deepEqual(snap.coverObligations(), []);
  assert.equal(snap.localStatus("B", PQ), "Grounded");

  // The unverified {C1, C2} ▷ B witnesses nothing, so neither it nor its composite {D1, C2} ▷ B with the
  // valid {D1} ▷ C1 (which X would refute) is witnessed, and no base change to X comes out empty. The
  // unverified cover names X in its obligation.
  const t = new BoundarySystem();
  t.defineBoundary("B");
  t.defineBoundary("C1", { parents: ["B"] });
  t.defineBoundary("C2", { parents: ["B"] });
  t.declareDisjoint("C1", "C2");
  t.defineBoundary("D1", { parents: ["C1"] });
  t.defineBoundary("X", { parents: ["B"] });
  t.declareDisjoint("X", "C2");
  t.declareDisjoint("X", "D1");
  const outer = t.registerCover("B", ["C1", "C2"]);
  const inner = t.registerCover("C1", ["D1"]);
  assert.deepEqual(t.coverValidity(outer), { kind: "unverified", witnesses: ["X"] });
  assert.deepEqual(t.coverValidity(inner), { kind: "valid" });
  assert.equal(t.isWitnessedCover("B", ["C1", "C2"]), false);
  assert.equal(t.isWitnessedCover("C1", ["D1"]), true);
  assert.equal(t.isWitnessedCover("B", ["D1", "C2"]), false);
  assert.deepEqual(t.witnessedCoversOf("X"), [["X"]]);
}

function test_withdraw_cancels_constraints_purely(): void {
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  b.defineBoundary("D", { nativeRelations: ["R"], handles: [h("t1")] });
  const A = atom("A");
  const C = atom("C");
  const X = atom("X");
  const P = atom("P");
  const Q = atom("Q");
  const PQ = or(P, Q);
  const r = (x: string) => atom("R", [{ role: "arg", handle: x }]);
  const allR = forall("x", "D", r("x"));

  const e = new InquiryEngine(b);
  e.observePositive("B", A, "wa");
  e.observePositive("C1", P, "p1");
  e.observePositive("C2", Q, "q2");
  e.observePositive("D", r("t1"), "wr");
  const inc = e.addIncompatibility("B", A, C);
  const col = e.addStructuralCollapse("B", X, "collapse_x");
  const cov = e.witnessCover("B", ["C1", "C2"]);
  const clo = e.closeDomain("D");
  assert.equal(col, "collapse_x");
  assert.equal(new Set([inc, col, cov, clo]).size, 4);
  assert.deepEqual(
    [inc, col, cov, clo].map((id) => e.constraintKind(id)),
    ["incompatibility", "collapse", "cover", "closure"],
  );
  const before = e.stage;
  let snap = e.evaluate([PQ, allR]);
  assert.equal(snap.localStatus("B", C), "Excluded");
  assert.equal(snap.localStatus("B", X), "Excluded");
  assert.equal(snap.localStatus("B", PQ), "Grounded");
  assert.equal(snap.localStatus("D", allR), "Grounded");

  // Each Withdraw removes its constraint from C_B and adds nothing: what it supported is Open.
  for (const id of [inc, col, cov, clo]) {
    assert.equal(e.withdraw(id), true);
    assert.equal(e.transitionLog.at(-1), `Σ${e.stage}:Withdraw(${id})`);
    assert.equal(e.constraintKind(id), undefined);
  }
  assert.equal(e.stage, before + 4);
  snap = e.evaluate([PQ, allR]);
  for (const [bd, it] of [["B", C], ["B", X], ["B", PQ], ["D", allR]] as const) {
    assert.equal(snap.localStatus(bd, it), "Open");
  }
  assert.equal(snap.localStatus("B", A), "Grounded");
  assert.equal(b.isWitnessedCover("B", ["C1", "C2"]), false);
  assert.equal(e.isDomainClosed("D"), false);
  // The items the withdrawn constraints named stay tracked.
  const tracked = new Set(e.evaluate().universe().map(itemKey));
  for (const it of [C, X, implies(X, bottom())]) {
    assert.ok(tracked.has(itemKey(it)), `${itemKey(it)} stays tracked`);
  }
  // The archived stage before the withdrawals keeps every constraint in force.
  const archived = e.evaluateAtStage(before, [PQ, allR]);
  assert.equal(archived.localStatus("B", C), "Excluded");
  assert.equal(archived.localStatus("B", X), "Excluded");
  assert.equal(archived.localStatus("B", PQ), "Grounded");
  assert.equal(archived.localStatus("D", allR), "Grounded");

  // An unknown or already withdrawn identifier changes nothing, and identifiers are not reused.
  assert.equal(e.withdraw(inc), false);
  assert.equal(e.withdraw("nope"), false);
  assert.equal(e.stage, before + 4);
  assert.throws(() => e.addIncompatibility("B", A, C, inc), /already used/);
  // Under monotone growth (item 13), Withdraw is forbidden as Retract is.
  const mono = new InquiryEngine(b.clone(), { monotoneOnly: true });
  const monoId = mono.addIncompatibility("B", A, C);
  assert.throws(() => mono.withdraw(monoId), /Withdraw is forbidden/);
}

function test_the_order_of_registration_decides_only_through_refusals(): void {
  // core.md §2 item 5: a cover is judged against the current boundaries, so its judgment does not depend
  // on when it was registered; the order of requests decides only what is registered.
  const P = atom("P");
  const Q = atom("Q");
  const PQ = or(P, Q);

  // A meet and a disjointness of one pair, requested in either order: the second is refused, and the
  // cover {C1, C2} ▷ B is valid in one order and invalid in the other.
  const pair = (order: "meet-first" | "disjoint-first") => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    b.defineBoundary("C1", { parents: ["B"] });
    b.defineBoundary("C2", { parents: ["B"] });
    b.declareDisjoint("C1", "C2");
    b.defineBoundary("S", { parents: ["B"] });
    b.declareDisjoint("S", "C2");
    const e = new InquiryEngine(b);
    e.witnessCover("B", ["C1", "C2"], "cov");
    e.observePositive("C1", P, "p1");
    e.observePositive("C2", Q, "q2");
    const meet = (): void => {
      b.defineBoundary("M", { parents: ["S", "C1"] });
      b.defineMeet("S", "C1", "M");
    };
    const disjoint = (): void => b.declareDisjoint("S", "C1");
    if (order === "meet-first") {
      meet();
      assert.throws(disjoint, /meet/);
    } else {
      disjoint();
      assert.throws(meet, /disjoint/);
    }
    return { validity: b.coverValidity("cov"), status: e.evaluate([PQ]).localStatus("B", PQ) };
  };
  assert.deepEqual(pair("meet-first"), { validity: { kind: "valid" }, status: "Grounded" });
  assert.deepEqual(pair("disjoint-first"), { validity: { kind: "invalid", witnesses: ["S"] }, status: "Open" });

  // A cell that refines its target only once a meet is registered: the cover is refused before the meet
  // and registered after it.
  const late = (order: "cover-first" | "meet-first"): readonly string[] => {
    const b = new BoundarySystem();
    b.defineBoundary("X");
    b.defineBoundary("Y");
    b.defineBoundary("T", { parents: ["X", "Y"] });
    b.defineBoundary("c", { parents: ["X", "Y"] });
    const e = new InquiryEngine(b);
    if (order === "cover-first") {
      assert.throws(() => e.witnessCover("T", ["c"], "covT"), /does not refine/);
      b.defineMeet("X", "Y", "T");
    } else {
      b.defineMeet("X", "Y", "T");
      e.witnessCover("T", ["c"], "covT");
    }
    assert.equal(b.refines("c", "T"), true);
    return b.registeredCovers().map((c) => c.id);
  };
  assert.deepEqual(late("cover-first"), []);
  assert.deepEqual(late("meet-first"), ["covT"]);

  // The same accepted boundary edits and the same cover, interleaved two ways, give the same judgment.
  const same = (order: "cover-first" | "boundary-first") => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    b.defineBoundary("C1", { parents: ["B"] });
    b.defineBoundary("C2", { parents: ["B"] });
    b.declareDisjoint("C1", "C2");
    const e = new InquiryEngine(b);
    const edits = (): void => {
      b.defineBoundary("S", { parents: ["B"] });
      b.declareDisjoint("S", "C2");
      b.defineBoundary("M", { parents: ["S", "C1"] });
      b.defineMeet("S", "C1", "M");
    };
    if (order === "boundary-first") {
      edits();
    }
    e.witnessCover("B", ["C1", "C2"], "cov");
    if (order === "cover-first") {
      edits();
    }
    e.observePositive("C1", P, "p1");
    e.observePositive("C2", Q, "q2");
    const snap = e.evaluate([PQ]);
    const statuses = ["B", "C1", "C2", "S", "M"].flatMap((bd) => [P, Q, PQ].map((it) => snap.localStatus(bd, it)));
    return { validity: b.coverValidity("cov"), statuses, obligations: snap.coverObligations() };
  };
  const coverFirst = same("cover-first");
  assert.deepEqual(coverFirst.validity, { kind: "valid" });
  assert.deepEqual(same("boundary-first"), coverFirst);
}

function test_evidence_about_a_handle_reaches_another_without_congruence(): void {
  // core.md §2 item 6, Anti-Equivocation: congruence carries a record about t2 to t only through a
  // witnessed ≈, but evidence about t2 still reaches (B, A(t)) through items that link the two handles.
  const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
  const A = (x: string) => atom("A", [{ role: "arg", handle: x }]);
  const X = (x: string) => atom("X", [{ role: "arg", handle: x }]);
  const eq = equiv("B", "t", "t2");
  const fresh = (): InquiryEngine => {
    const b = new BoundarySystem();
    b.defineBoundary("B", { nativeRelations: ["A", "X"], handles: [h("t"), h("t2")] });
    return new InquiryEngine(b);
  };

  // Through a universal: a counterexample about t2 makes the universal collide, and the ∀E ground of
  // A(t) is gone.
  const u = fresh();
  u.observePositive("B", forall("x", "B", A("x")), "all");
  const uBefore = u.evaluate([A("t"), eq]);
  assert.equal(uBefore.localStatus("B", A("t")), "Grounded");
  assert.equal(uBefore.isLive("B", "+", A("t")), true);
  u.observeNegative("B", A("t2"), "neg_t2");
  const uAfter = u.evaluate([A("t"), eq]);
  assert.equal(uAfter.localStatus("B", A("t")), "Open");
  assert.equal(uAfter.localStatus("B", eq), "Open");

  // Through an incompatibility: evidence about t2 puts (B, A(t)) in Collision.
  const i = fresh();
  i.addIncompatibility("B", A("t"), X("t2"), "inc");
  i.observePositive("B", A("t"), "pos_t");
  assert.equal(i.evaluate([A("t"), eq]).localStatus("B", A("t")), "Grounded");
  i.observePositive("B", X("t2"), "pos_x_t2");
  const iAfter = i.evaluate([A("t"), eq]);
  assert.equal(iAfter.localStatus("B", A("t")), "Collision");
  assert.equal(iAfter.authorityOf("B", "+", A("t")), "Undetermined");
  assert.equal(iAfter.localStatus("B", eq), "Open");

  // Congruence carries +A(t2) to A(t) only once t ≈_B t2 is witnessed.
  const c = fresh();
  c.observePositive("B", A("t2"), "pos_t2");
  assert.equal(c.evaluate([A("t"), eq]).localStatus("B", A("t")), "Open");
  c.observePositive("B", eq, "eq");
  const cAfter = c.evaluate([A("t"), eq]);
  assert.equal(cAfter.localStatus("B", A("t")), "Grounded");
  assert.equal(cAfter.isLive("B", "+", A("t")), true);
}

// P admits t and t2, and B ⊑ P admits t alone, with the criterion I(t).
function anOuterHandle(): BoundarySystem {
  const b = new BoundarySystem();
  b.defineBoundary("P", {
    nativeRelations: ["A", "X"],
    handles: [
      { id: "t", criterion: "I(t)", kind: "structural" },
      { id: "t2", criterion: "I(t2)", kind: "structural" },
    ],
  });
  b.defineBoundary("B", { parents: ["P"], handleFilter: (h) => h.id !== "t2" });
  return b;
}

function test_handle_authentication_checks_the_criterion(): void {
  // Anti-Equivocation (core.md §2 item 6): an observation on B that gives a handle authentication
  // is refused unless the handle is admitted by B under the criterion given.
  const X = (h: string): Item => atom("X", [{ role: "arg", handle: h }]);
  const e = new InquiryEngine(anOuterHandle());
  assert.throws(() => e.observePositive("B", X("t"), "o_wrong", { handle: "t", criterion: "I(other)" }), /Anti-Equivocation violation/);
  assert.throws(() => e.observePositive("B", X("t"), "o_outer", { handle: "t2", criterion: "I(t2)" }), /Anti-Equivocation violation/);
  assert.equal(e.evaluate([X("t")]).localStatus("B", X("t")), "Open");
  e.observePositive("B", X("t"), "o_right", { handle: "t", criterion: "I(t)" });
  assert.equal(e.evaluate().localStatus("B", X("t")), "Grounded");
}

function test_a_record_about_an_individual_b_does_not_admit_reaches_b(): void {
  // No observation on B names t2, which B does not admit, yet a record about t2 reaches B by the
  // rules of core.md §5 item 14: by downward heredity from P, which admits t2, and by ∀E from a
  // universal over P observed on B itself. Through such a record, evidence about t2 reaches a
  // ground on B about t.
  const A = (h: string): Item => atom("A", [{ role: "arg", handle: h }]);
  const X = (h: string): Item => atom("X", [{ role: "arg", handle: h }]);
  const sys = anOuterHandle();
  assert.deepEqual(
    sys.handlesOf("B").map((h) => h.id),
    ["t"],
  );
  const refused = new InquiryEngine(sys);
  assert.throws(() => refused.observePositive("B", X("t2"), "o_direct"), /Many-sorted observation/);

  // Downward heredity carries +X(t2) from P to B.
  const h = new InquiryEngine(anOuterHandle());
  h.observePositive("P", X("t2"), "o_p");
  const hs = h.evaluate([X("t2")]);
  assert.equal(hs.localStatus("B", X("t2")), "Grounded");
  assert.equal(hs.isLive("B", "+", X("t2")), true);

  // ∀E gives X(t2) on B from a universal over P observed on B; nothing on P supplies it.
  const u = new InquiryEngine(anOuterHandle());
  u.observePositive("B", forall("x", "P", X("x")), "o_all");
  const us = u.evaluate([X("t2")]);
  assert.equal(us.localStatus("B", X("t2")), "Grounded");
  assert.equal(us.localStatus("P", X("t2")), "Open");

  // Evidence about t2, observed on P, turns the ground on B about t into a collision.
  const i = new InquiryEngine(anOuterHandle());
  i.addIncompatibility("P", A("t"), X("t2"), "inc");
  i.observePositive("P", A("t"), "o_a");
  const before = i.evaluate([A("t"), X("t2")]);
  assert.equal(before.localStatus("B", A("t")), "Grounded");
  assert.equal(before.isLive("B", "+", A("t")), true);
  assert.equal(before.localStatus("B", X("t2")), "Excluded");
  i.observePositive("P", X("t2"), "o_x");
  const after = i.evaluate([A("t"), X("t2")]);
  assert.equal(after.localStatus("B", A("t")), "Collision");
  assert.equal(after.authorityOf("B", "+", A("t")), "Undetermined");
  assert.equal(after.localStatus("B", X("t2")), "Collision");
}

test("boundary meet-semilattice and non-witnessing bottom", test_boundary_meet_semilattice_and_non_witnessing_bottom);
test("finitary Grothendieck covers meet-stability and non-vacuity", test_finitary_grothendieck_covers_meet_stability_and_non_vacuity);
test("co-reference multi-granularity isolation and anti-equivocation", test_coreference_multi_granularity_and_anti_equivocation);
test("Retract is pure cancellation and vertically non-commutative", test_retract_is_pure_cancellation_and_vertically_non_commutative);
test("M1 and M2 admit structural singularities and refuse contingent excision", test_m1_m2_admit_structural_singularities_and_refuse_contingent_excision);
test("M1(iii) excess content blocks disguised proxies and preserves structural singularities", test_m1_iii_excess_content_blocks_disguised_proxies_and_preserves_structural_singularities);
test("semilattice consistency of meets, disjointness and definitions", test_semilattice_consistency_of_meets_disjointness_and_definitions);
test("congruence laws on native relations", test_congruence_laws_on_native_relations);
test("engine forall-elim, domain constraint and Live exists-intro", test_engine_forall_elim_domain_constraint_and_live_exists_intro);
test("domain monotonicity rejects sub-boundary handles", test_domain_monotonicity_rejects_sub_boundary_handles);
test("CloseDomain gates enumerative quantifiers", test_close_domain_gates_enumerative_quantifiers);
test("CloseSlot gates the enumeration of its universal alone", test_close_slot_gates_the_enumeration_of_its_universal_alone);
test("CloseSlot refuses ill-formed input at entry", test_close_slot_refuses_ill_formed_input_at_entry);
test("a slot closure is invalidated, withdrawn and revocation-checked", test_a_slot_closure_is_invalidated_withdrawn_and_revocation_checked);
test("M1 binding rejects criteria not shown to exclude excised handles", test_m1_binding_rejects_criteria_not_shown_to_exclude_excised_handles);
test("M1 indirect reference through registered links", test_m1_indirect_reference_through_registered_links);
test("M1(ii) names only non-contingent handles of the refined boundary", test_m1_ii_names_only_non_contingent_handles_of_the_refined_boundary);
test("M1 survivor exclusion records a refinement obligation", test_m1_survivor_exclusion_records_refinement_obligation);
test("meet status is three-valued", test_meet_status_is_three_valued);
test("overlap unknown records an obligation without collision", test_overlap_unknown_records_obligation_without_collision);
test("cover revalidation marks invalid and unverified covers", test_cover_revalidation_marks_invalid_and_unverified_covers);
test("withdraw cancels constraints purely", test_withdraw_cancels_constraints_purely);
test("registered meet is the greatest lower bound", test_registered_meet_is_the_greatest_lower_bound);
test("identifiers are unique for the life of an inquiry", test_identifiers_are_unique_for_the_life_of_an_inquiry);
test("ambiguous meets are errors only where needed", test_ambiguous_meets_are_errors_only_where_needed);
test("M1 refuses mistargeted and empty refinements", test_m1_refuses_mistargeted_and_empty_refinements);
test("unverified cover keeps No-Gluts query-conservative", test_unverified_cover_keeps_no_gluts_query_conservative);
test("observations are many-sorted", test_observations_are_many_sorted);
test("boundary edits become Declare stages", test_boundary_edits_become_declare_stages);
test("engine reads apply a pending Declare", test_engine_reads_apply_a_pending_declare);
test("a directly registered cover takes an unused identifier", test_a_directly_registered_cover_takes_an_unused_identifier);
test("monotone Declare refuses revocation", test_monotone_declare_refuses_revocation);
test("top domain ranges over every declared handle", test_top_domain_ranges_over_every_declared_handle);
test("the order of registration decides only through refusals", test_the_order_of_registration_decides_only_through_refusals);
test("evidence about a handle reaches another without congruence", test_evidence_about_a_handle_reaches_another_without_congruence);
test("a handle authentication checks the criterion", test_handle_authentication_checks_the_criterion);
test("a record about an individual B does not admit reaches B", test_a_record_about_an_individual_b_does_not_admit_reaches_b);
test("a registered meet is not replaced", test_a_registered_meet_is_not_replaced);
