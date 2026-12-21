import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { BoundarySystem } from "../src/boundary.ts";
import { InquiryEngine } from "../src/engine.ts";
import { atom, flip, forall, type Item } from "../src/syntax.ts";
import {
  MODE_RESTRICTIONS,
  TRANSITION_ALPHABET,
  TRANSITION_KINDS,
  TRANSITION_SOURCES,
  type Mode,
  type TransitionKind,
} from "../src/transitions.ts";

// The transition alphabet (src/transitions.ts) and the kind tag of the transition log: every kind is
// logged by the transition it names, a Declare stage lists every kind it stages, and the kinds that
// split a bold transition of core.md §2 item 7 name exactly the bold transitions there.

const rel = (relation: string, handle: string): Item => atom(relation, [{ role: "subject", handle }]);
const W = (x: string): Item => rel("W", x);
const N = (x: string): Item => rel("N", x);

/** S = {a, b, c} and S_sub without a; C and D unrelated; -W(a) refutes ∀(x : S) W(x). */
function fixture(options: { readonly monotoneOnly?: boolean } = {}): { readonly b: BoundarySystem; readonly e: InquiryEngine } {
  const b = new BoundarySystem();
  b.defineBoundary("S", { handles: ["a", "b", "c"].map((id) => ({ id, criterion: `I(${id})`, kind: "contingent" as const })) });
  b.defineBoundary("S_sub", { parents: ["S"], handleFilter: (h) => h.id !== "a" });
  b.defineBoundary("C");
  b.defineBoundary("D");
  const e = new InquiryEngine(b, options);
  e.observeNegative("S", W("a"), "w-a");
  return { b, e };
}

function lastKinds(e: InquiryEngine): readonly TransitionKind[] {
  const entry = e.transitionEntries.at(-1);
  assert.ok(entry !== undefined);
  return entry.kinds;
}

/**
 * One run of each kind on a fresh fixture. The record is total over TransitionKind, so the
 * typecheck refuses a kind that has no run here.
 */
const RUNS: Readonly<Record<TransitionKind, (f: { readonly b: BoundarySystem; readonly e: InquiryEngine }) => void>> = {
  "observe-positive": ({ e }) => e.observePositive("S", W("b"), "w-b"),
  "observe-negative": ({ e }) => e.observeNegative("S", W("c"), "w-c"),
  retract: ({ e }) => assert.equal(e.retract("w-a"), true),
  "refine-boundary": ({ e }) => {
    e.observePositive("S", N("a"), "n-a");
    e.observeNegative("S", N("b"), "n-b");
    e.observeNegative("S", N("c"), "n-c");
    const r = e.refineBoundary({
      fromBoundary: "S",
      toBoundary: "S_sub",
      originalUniversal: forall("x", "S", W("x")),
      targetRelation: "W",
      criterionItem: flip(N("x")),
      criterionVariable: "x",
    });
    assert.equal(r.ok, true);
  },
  "constrain-incompatibility": ({ e }) => void e.addIncompatibility("S", W("b"), N("b")),
  "constrain-collapse": ({ e }) => void e.addStructuralCollapse("S", N("c")),
  "witness-cover": ({ e }) => void e.witnessCover("S", ["S"]),
  "close-domain": ({ e }) => void e.closeDomain("S"),
  "close-slot": ({ e }) => void e.closeSlot("S", forall("x", "S", W("x"))),
  "withdraw-incompatibility": ({ e }) => assert.equal(e.withdraw(e.addIncompatibility("S", W("b"), N("b"))), true),
  "withdraw-collapse": ({ e }) => assert.equal(e.withdraw(e.addStructuralCollapse("S", N("c"))), true),
  "withdraw-cover": ({ e }) => assert.equal(e.withdraw(e.witnessCover("S", ["S"])), true),
  "withdraw-closure": ({ e }) => assert.equal(e.withdraw(e.closeDomain("S")), true),
  "declare-boundary": ({ b }) => b.defineBoundary("E"),
  "declare-disjointness": ({ b }) => b.declareDisjoint("C", "D"),
  "declare-meet": ({ b }) => {
    b.defineBoundary("M", { parents: ["C", "D"] });
    b.defineMeet("C", "D", "M");
  },
  "declare-meet-replacement": ({ b }) => {
    b.defineBoundary("M", { parents: ["C", "D"] });
    b.defineMeet("C", "D", "M");
    b.defineBoundary("M2", { parents: ["C", "D"] });
    b.defineMeet("C", "D", "M2");
  },
  "declare-cover": ({ b }) => void b.registerCover("S", ["S"]),
  "record-theorem": ({ e }) => e.recordTheorem("S", "+", W("b"), "t-b"),
};

function test_every_kind_is_logged_by_the_transition_it_names(): void {
  for (const kind of TRANSITION_KINDS) {
    const f = fixture();
    RUNS[kind](f);
    assert.ok(lastKinds(f.e).includes(kind), `${kind}: logged ${JSON.stringify(lastKinds(f.e))}`);
    const entry = f.e.transitionEntries.at(-1);
    assert.equal(entry?.text, f.e.transitionLog.at(-1));
    assert.deepEqual(entry?.modes, []);
  }
}

function test_each_logged_stage_is_one_entry(): void {
  const { b, e } = fixture();
  e.observePositive("S", W("b"), "w-b");
  b.defineBoundary("E");
  assert.equal(e.transitionEntries.length, e.stage);
  assert.deepEqual(
    e.transitionEntries.map((x) => x.kinds),
    [["observe-negative"], ["observe-positive"], ["declare-boundary"]],
  );
  assert.deepEqual(
    e.transitionEntries.map((x) => x.text),
    ["Σ1:Observe-(S, W(subject:a), w-a)", "Σ2:Observe+(S, W(subject:b), w-b)", "Σ3:Declare(boundaries)"],
  );
}

function test_a_declare_stage_lists_every_kind_it_stages_once(): void {
  const { b, e } = fixture();
  b.defineBoundary("M", { parents: ["C", "D"] });
  b.defineBoundary("M2", { parents: ["C", "D"] });
  b.defineMeet("C", "D", "M");
  b.defineMeet("C", "D", "M2");
  b.defineBoundary("E");
  b.registerCover("S", ["S"], "k");
  b.declareDisjoint("E", "S");
  assert.deepEqual(lastKinds(e), [
    "declare-boundary",
    "declare-meet",
    "declare-meet-replacement",
    "declare-cover",
    "declare-disjointness",
  ]);
  assert.equal(e.transitionLog.at(-1), `Σ${e.stage}:Declare(boundaries)`);
  // The same meet registered again replaces nothing.
  b.defineMeet("C", "D", "M2");
  assert.deepEqual(lastKinds(e), ["declare-meet"]);
  // A cover withdrawn on the registry is a Withdraw of that cover, staged as a Declare.
  assert.equal(b.withdrawCover("k"), true);
  assert.deepEqual(lastKinds(e), ["withdraw-cover"]);
}

function test_an_engine_over_a_clone_tags_only_the_edits_after_it(): void {
  const b = new BoundarySystem();
  b.defineBoundary("S");
  const copy = b.clone();
  assert.deepEqual(copy.editsSince(0), []);
  assert.deepEqual(b.editsSince(0), ["declare-boundary"]);
  const e = new InquiryEngine(copy);
  copy.defineBoundary("T");
  assert.deepEqual(lastKinds(e), ["declare-boundary"]);
  assert.equal(e.transitionEntries.length, 1);
}

function test_entries_carry_the_engine_mode(): void {
  const { e } = fixture({ monotoneOnly: true });
  e.observePositive("S", W("b"), "w-b");
  assert.ok(e.transitionEntries.length > 0);
  for (const entry of e.transitionEntries) {
    assert.deepEqual(entry.modes, ["monotone-only"]);
  }
  assert.throws(() => e.retract("w-b"), /Retract is forbidden/);
}

function test_the_alphabet_holds_every_kind_and_every_mode_once(): void {
  const modes = Object.keys(MODE_RESTRICTIONS) as Mode[];
  assert.equal(TRANSITION_ALPHABET.length, TRANSITION_KINDS.length + modes.length);
  const keys = TRANSITION_ALPHABET.map((x) => ("kind" in x ? `kind:${x.kind}` : `mode:${x.mode}`));
  assert.equal(new Set(keys).size, keys.length);
  for (const kind of TRANSITION_KINDS) {
    assert.ok(keys.includes(`kind:${kind}`), kind);
  }
  for (const mode of modes) {
    assert.ok(keys.includes(`mode:${mode}`), mode);
    for (const kind of MODE_RESTRICTIONS[mode]) {
      assert.ok(TRANSITION_KINDS.includes(kind), `${mode} restricts ${kind}`);
    }
  }
  // monotoneOnly forbids Retract and Withdraw, and restricts every Declare kind (core.md §2 item 7).
  const restricted = new Set<TransitionKind>(MODE_RESTRICTIONS["monotone-only"]);
  for (const kind of TRANSITION_KINDS) {
    const name = kind.split("-")[0];
    assert.equal(restricted.has(kind), name === "retract" || name === "withdraw" || name === "declare", kind);
  }
  assert.deepEqual([...MODE_RESTRICTIONS.classical], [...TRANSITION_KINDS]);
}

/** The text of a bold transition of item 7, without the parenthetical that follows its code spans. */
function boldTransitions(bold: string): readonly string[] {
  const parts = bold.split("`");
  const kept: string[] = [];
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i] ?? "";
    if (i % 2 === 0 && part.includes("(")) {
      break;
    }
    if (i % 2 === 1) {
      kept.push(part);
    }
  }
  return kept;
}

function test_the_item_7_kinds_name_exactly_the_bold_transitions_of_item_7(): void {
  const core = readFileSync(new URL("../spec/core.md", import.meta.url), "utf8").split(/\r?\n/);
  const start = core.findIndex((line) => /^7\. .*\*\*CORE-7:/.test(line));
  assert.ok(start >= 0, "core.md §2 item 7 not found");
  const next = core.findIndex((line, i) => i > start && /^\d+\. /.test(line));
  assert.ok(next > start, "the item after item 7 not found");
  // Item 7's transitions end at its first sub-claim of its own, such as CORE-17, whose numbered parts are no transitions.
  const claim = core.findIndex((line, i) => i > start && i < next && /^ {3}- `[A-Z][a-z]+` \*\*CORE-\d+:/.test(line));
  const end = claim > start ? claim : next;
  const fromSpec = new Set<string>();
  let numbered = 0;
  for (const line of core.slice(start + 1, end)) {
    const m = /^\s+\d+\. \*\*(.+?)\*\*(?!\*)/.exec(line);
    if (m?.[1] !== undefined) {
      numbered += 1;
      for (const name of boldTransitions(m[1])) {
        fromSpec.add(name);
      }
    }
  }
  assert.equal(numbered, 7, "item 7 numbers seven transitions");
  const fromKinds = new Set<string>();
  for (const source of Object.values(TRANSITION_SOURCES)) {
    if ("item" in source && source.item === 7) {
      fromKinds.add(source.bold);
    }
  }
  assert.deepEqual([...fromKinds].sort(), [...fromSpec].sort());
  // The kinds that come from elsewhere say where.
  const others = TRANSITION_KINDS.filter((kind) => {
    const source: (typeof TRANSITION_SOURCES)[TransitionKind] = TRANSITION_SOURCES[kind];
    return !("item" in source && source.item === 7);
  });
  assert.deepEqual(others, ["declare-meet-replacement", "record-theorem"]);
}

test("every kind is logged by the transition it names", test_every_kind_is_logged_by_the_transition_it_names);
test("each logged stage is one entry, with its kinds", test_each_logged_stage_is_one_entry);
test("a Declare stage lists every kind it stages, once each", test_a_declare_stage_lists_every_kind_it_stages_once);
test("an engine over a clone tags only the edits made after it", test_an_engine_over_a_clone_tags_only_the_edits_after_it);
test("log entries carry the engine's mode", test_entries_carry_the_engine_mode);
test("the alphabet holds every kind and every mode once", test_the_alphabet_holds_every_kind_and_every_mode_once);
test(
  "the item 7 kinds name exactly the bold transitions of item 7",
  test_the_item_7_kinds_name_exactly_the_bold_transitions_of_item_7,
);
