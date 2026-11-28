// Tests of the precise equivalence comments of the mutation pipeline (scripts/mutation/lib.mjs):
// how a comment is read, which line of code it names, which mutants it names, and how it stands
// beside Stryker's own disable comments in the plan's check.

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import {
  codeSpan,
  directiveProblems,
  equivalentDirectives,
  matchEquivalent,
  originalText,
  parseEquivalentComment,
} from "./lib.mjs";

/** A root with `src/a.ts` holding `lines`. */
function rootWith(lines) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-lib-"));
  fs.mkdirSync(path.join(root, "src"));
  fs.writeFileSync(path.join(root, "src", "a.ts"), lines.join("\r\n"));
  return root;
}

test("a precise equivalence comment reads its mutator, original, replacement and reason", () => {
  assert.deepEqual(parseEquivalentComment("    // mutation-equivalent next-line ConditionalExpression `cells.length === 0` -> `false`: isWitnessedCover refuses empty cells."), {
    mutator: "ConditionalExpression",
    original: "cells.length === 0",
    replacement: "false",
    reason: "isWitnessedCover refuses empty cells.",
  });
});

test("an original may hold ': ' and ' -> ', since code spans delimit it", () => {
  const colon = parseEquivalentComment("// mutation-equivalent next-line ConditionalExpression `a ? b : c` -> `true`: the reason.");
  assert.equal(colon.original, "a ? b : c");
  assert.equal(colon.reason, "the reason.");
  const arrow = parseEquivalentComment('// mutation-equivalent next-line StringLiteral `" -> "` -> `""`: the reason: with a colon.');
  assert.equal(arrow.original, '" -> "');
  assert.equal(arrow.replacement, '""');
  assert.equal(arrow.reason, "the reason: with a colon.");
});

test("a replacement may be the empty string literal, and a span may hold backticks", () => {
  assert.equal(parseEquivalentComment('// mutation-equivalent next-line StringLiteral `"assume"` -> `""`: r.').replacement, '""');
  // A run of three backticks holds a run of two; one space is taken from each end.
  assert.equal(parseEquivalentComment("// mutation-equivalent next-line StringLiteral `` `a` `` -> ``` `` ```: r.").replacement, "``");
  assert.equal(parseEquivalentComment("// mutation-equivalent next-line StringLiteral `` `a` `` -> ``` `` ```: r.").original, "`a`");
  assert.deepEqual(codeSpan("``a`b``", 0), { value: "a`b", end: 7 });
  assert.equal(codeSpan("`open", 0), undefined);
});

test("a precise equivalence comment that does not read as one is refused, with what is wrong", () => {
  const problem = (line) => parseEquivalentComment(line).problem;
  assert.match(problem("// mutation-equivalent next-line NoSuchMutator `a` -> `b`: r."), /no Stryker mutator/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` -> ` `: r."), /replacement is empty/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `` -> `b`: r."), /original is no closed code span|original is empty/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` -> `b`:"), /followed by ": " and a reason/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` -> `b` r."), /followed by ": " and a reason/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` => `b`: r."), /followed by " -> "/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a -> `b`: r."), /followed by " -> "|no closed code span/);
  assert.match(problem("/* mutation-equivalent next-line StringLiteral `a` -> `b`: r. */"), /must start/);
  assert.match(problem("// mutation-equivalent StringLiteral `a` -> `b`: r."), /must start/);
});

test("stacked comments name the first line of code below them; a comment above no code is refused", () => {
  const root = rootWith([
    "function f() {",
    "  // mutation-equivalent next-line StringLiteral `\"x\"` -> `\"\"`: one.",
    "",
    "  // an ordinary comment",
    "  // mutation-equivalent next-line ConditionalExpression `a` -> `true`: two.",
    '  return a ? "x" : "y";',
    "}",
    "// mutation-equivalent next-line StringLiteral `\"y\"` -> `\"\"`: three.",
  ]);
  const { directives, problems } = equivalentDirectives(root, ["src/a.ts"]);
  assert.deepEqual(directives.map((d) => [d.line, d.target, d.reason]), [
    [2, 6, "one."],
    [5, 6, "two."],
  ]);
  assert.equal(problems.length, 1);
  assert.match(problems[0], /src\/a\.ts:8: a precise equivalence comment stands above no line of code/);
});

test("the plan's check reads Stryker comments and precise equivalence comments side by side", () => {
  const root = rootWith([
    "// Stryker disable next-line StringLiteral: a well-formed Stryker comment.",
    'const a = "x";',
    "// mutation-equivalent next-line StringLiteral `\"y\"` -> `\"\"`: says Stryker disable next-line all, which is no Stryker comment.",
    'const b = "y";',
    "// Stryker disable all",
    "// mutation-equivalent next-line StringLiteral \"z\" -> \"\": no code spans.",
    'const c = "z";',
  ]);
  const problems = directiveProblems(root, ["src/a.ts"]);
  assert.equal(problems.length, 2);
  assert.match(problems[0], /src\/a\.ts:5: \/\/ Stryker disable all/);
  assert.match(problems[1], /src\/a\.ts:6: the original is no closed code span/);
});

test("a comment names the mutants of its mutator, original and replacement on its line, whitespace aside", () => {
  const root = rootWith([
    "// mutation-equivalent next-line ConditionalExpression `x  ===  0` -> `false`: equivalent.",
    "if (x === 0 || y) {}",
    "// mutation-equivalent next-line ConditionalExpression `z` -> `true`: only a Stryker comment ignores it.",
    "if (z) {}",
  ]);
  const { directives } = equivalentDirectives(root, ["src/a.ts"]);
  const mutant = (sl, sc, el, ec, mutator, replacement, status = "Pending") => ({ file: "src/a.ts", sl, sc, el, ec, mutator, replacement, status });
  const whole = mutant(2, 4, 2, 16, "ConditionalExpression", "false");
  const left = mutant(2, 4, 2, 11, "ConditionalExpression", "false");
  const leftTrue = mutant(2, 4, 2, 11, "ConditionalExpression", "true");
  const ignoredByStryker = mutant(4, 4, 4, 5, "ConditionalExpression", "true", "Ignored");
  assert.equal(originalText(fs.readFileSync(path.join(root, "src/a.ts"), "utf8").split(/\r?\n/), left), "x === 0");
  const { named, unmatched } = matchEquivalent(root, [whole, left, leftTrue, ignoredByStryker], directives);
  assert.deepEqual([...named.values()].map((d) => d.line), [1]);
  assert.equal(named.size, 1);
  assert.deepEqual(unmatched.map((d) => d.line), [3]);
});

test("the original of a mutant that spans lines joins them", () => {
  const lines = ["  return bounds", "    .map((h) => h.id)", "    .sort();"];
  assert.equal(originalText(lines, { sl: 1, sc: 9, el: 3, ec: 11 }), "bounds\n    .map((h) => h.id)\n    .sort()");
});
