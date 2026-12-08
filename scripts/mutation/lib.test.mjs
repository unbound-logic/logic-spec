// Tests of the precise equivalence comments of the mutation pipeline (scripts/mutation/lib.mjs):
// how a comment is read, which line of code it names, which mutants it names by TypeScript's
// tokens, how a "…" shortens its original, and that the plan's check refuses Stryker's own disable
// comments beside them.

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import {
  codeSpan,
  codeTokens,
  directiveProblems,
  equivalentDirectives,
  matchEquivalent,
  mutantKey,
  originalText,
  parseEquivalentComment,
  tokensMatch,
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

test("the plan's check refuses every Stryker directive, a well-formed one included, and reads each precise equivalence comment", () => {
  const root = rootWith([
    "// Stryker disable next-line StringLiteral: a well-formed Stryker comment.",
    'const a = "x";',
    "// mutation-equivalent next-line StringLiteral `\"y\"` -> `\"\"`: says Stryker disable next-line all, which is no Stryker comment.",
    'const b = "y";',
    "// Stryker disable all",
    "// mutation-equivalent next-line StringLiteral \"z\" -> \"\": no code spans.",
    'const c = "z";',
    "/* Stryker restore StringLiteral */",
  ]);
  const problems = directiveProblems(root, ["src/a.ts"]);
  assert.equal(problems.length, 4);
  assert.match(problems[0], /src\/a\.ts:1: a Stryker directive keeps its mutants from running: \/\/ Stryker disable next-line StringLiteral/);
  assert.match(problems[1], /src\/a\.ts:5: a Stryker directive keeps its mutants from running: \/\/ Stryker disable all/);
  assert.match(problems[2], /src\/a\.ts:8: a Stryker directive keeps its mutants from running: \/\* Stryker restore/);
  assert.match(problems[3], /src\/a\.ts:6: the original is no closed code span/);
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

/** The texts of the tokens `text` reads as. */
const texts = (text, options) => codeTokens(text, options).tokens.map((t) => t.text);
/** Whether `text` reads as the comment's original `pattern`, "…" included. */
const reads = (pattern, text) => tokensMatch(codeTokens(pattern, { ellipsis: true }).tokens, codeTokens(text).tokens);

test("code reads as TypeScript's tokens: whitespace between them and comments drop out, and a literal keeps its own", () => {
  assert.ok(reads("a===b", "a  ===\n  b"));
  assert.ok(reads("f(x)", "f( // a reason\n  x /* a note */)"));
  assert.ok(!reads('"a b"', '"a  b"'));
  assert.ok(!reads("'a'", '"a"'));
  // A string that holds "//" stays a string.
  assert.deepEqual(texts('g("http://x") // a comment'), ["g", "(", '"http://x"', ")"]);
  // ">" reads with a ">" or "=" right after it, as the parser reads it, so ">>" and "> >" differ.
  assert.ok(!reads("a > > b", "a >> b"));
  assert.ok(reads("x >= 1", "x>=1"));
});

test("a template's substitutions and a regular expression read as TypeScript's parser reads them", () => {
  assert.deepEqual(texts("`a ${ {b: 1}.b } c ${d}`"), ["`a ${", "{", "b", ":", "1", "}", ".", "b", "} c ${", "d", "}`"]);
  assert.deepEqual(texts('const r = /[\\s"()]/g;'), ["const", "r", "=", '/[\\s"()]/g', ";"]);
  assert.deepEqual(texts("a / b / c"), ["a", "/", "b", "/", "c"]);
  assert.ok(!reads("x = /a b/", "x = /a  b/"));
});

test('text the scanner cannot read is a problem, and "…" is a token only where asked for, outside a literal', () => {
  assert.match(codeTokens('"open').problem, /Unterminated string literal/);
  assert.match(codeTokens("/* open").problem, /at the end$/);
  assert.match(codeTokens("a … b").problem, /Invalid character/);
  assert.deepEqual(codeTokens("a … b", { ellipsis: true }).tokens.map((t) => t.kind === "ellipsis"), [false, true, false]);
  assert.deepEqual(texts('"…"', { ellipsis: true }), ['"…"']);
});

test('a "…" in the original stands for a balanced run of tokens, the empty run included', () => {
  assert.ok(reads("{…}", "{ if (a) { b(); } return `x${c}y`; }"));
  assert.ok(reads("f(…)", "f()"));
  assert.ok(reads("f(…, z)", "f(g(x, [y]), z)"));
  assert.ok(reads("`a${…}b`", "`a${x + y}b`"));
  assert.ok(reads('case "ref": throw new Error(…);', 'case "ref":\n  // a reason\n  throw new Error(`no ${x}`);'));
  // A run closes nothing it did not open.
  assert.ok(!reads("f(…)", "f(a))"));
  assert.ok(!reads("{…}", "{ a; } b; }"));
  assert.ok(!reads("{…}", "{ a; } { b; }"));
});

test('a "…" shortens only the original, never stands alone or beside another, and each span reads as TypeScript', () => {
  const problem = (line) => parseEquivalentComment(line).problem;
  assert.match(problem("// mutation-equivalent next-line BlockStatement `{…}` -> `{…}`: r."), /may shorten only the original/);
  assert.match(problem("// mutation-equivalent next-line BlockStatement `…` -> `{}`: r."), /alone, which shortens nothing/);
  assert.match(problem("// mutation-equivalent next-line CallExpression `f(……)` -> `f()`: r."), /side by side/);
  assert.match(problem('// mutation-equivalent next-line StringLiteral `"open` -> `""`: r.'), /the original does not read as TypeScript: Unterminated string literal/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` -> `/* only a comment */`: r."), /replacement is empty/);
  assert.equal(problem("// mutation-equivalent next-line CallExpression `f(…, …)` -> `f()`: r."), undefined);
  assert.equal(problem("// mutation-equivalent next-line BlockStatement `{ f(…); }` -> `{}`: r."), undefined);
});

test("a comment names a mutant that spans lines by its tokens, with the comments inside it and in its replacement dropped", () => {
  const root = rootWith([
    "function f(kind) {",
    "  switch (kind) {",
    '    // mutation-equivalent next-line StringLiteral `"ref"` -> `""`: a kind no case matches does the same.',
    '    // mutation-equivalent next-line ConditionalExpression `case "ref": break;` -> `case "ref":`: this is the last case.',
    '    case "ref":',
    "      break;",
    "  }",
    "  // mutation-equivalent next-line BlockStatement `{…}` -> `{}`: this branch is never taken.",
    '  if (kind === "x") {',
    "    // a comment inside",
    '    throw new Error("x");',
    "  }",
    "}",
  ]);
  const { directives, problems } = equivalentDirectives(root, ["src/a.ts"]);
  assert.deepEqual(problems, []);
  const lines = fs.readFileSync(path.join(root, "src/a.ts"), "utf8").split(/\r?\n/);
  const mutant = (sl, sc, el, ec, mutator, replacement) => ({ file: "src/a.ts", sl, sc, el, ec, mutator, replacement, status: "Pending" });
  // Stryker prints an emptied case with the comments above it, the comment that names it among them.
  const emptied = mutant(5, 4, 6, 12, "ConditionalExpression", `${lines[2].trim()}\n${lines[3].trim()}\ncase "ref":`);
  const literal = mutant(5, 9, 5, 14, "StringLiteral", '""');
  const block = mutant(9, 20, 12, 3, "BlockStatement", "{}");
  assert.equal(originalText(lines, emptied), 'case "ref":\n      break;');
  assert.equal(originalText(lines, block), '{\n    // a comment inside\n    throw new Error("x");\n  }');
  const { named, unmatched, ambiguous, twice } = matchEquivalent(root, [emptied, literal, block], directives);
  assert.deepEqual([...named.values()].map((d) => d.line).sort((a, b) => a - b), [3, 4, 8]);
  assert.deepEqual([unmatched.length, ambiguous.length, twice.length], [0, 0, 0]);
});

test('a comment whose "…" names mutants with different originals is ambiguous, and a mutant two comments name is named twice', () => {
  const root = rootWith([
    "// mutation-equivalent next-line BlockStatement `{…}` -> `{}`: too short to tell the two blocks apart.",
    "if (a) { b(); } else { c(); }",
    '// mutation-equivalent next-line StringLiteral `"x"` -> `""`: one reason.',
    '// mutation-equivalent next-line StringLiteral `"x"` -> `""`: another reason.',
    'f("x", "x");',
    '// mutation-equivalent next-line StringLiteral `"y"` -> `""`: one reason for two equal literals.',
    'g("y", "y");',
  ]);
  const { directives } = equivalentDirectives(root, ["src/a.ts"]);
  const mutant = (sl, sc, el, ec, mutator, replacement) => ({ file: "src/a.ts", sl, sc, el, ec, mutator, replacement, status: "Pending" });
  const mutants = [
    mutant(2, 7, 2, 15, "BlockStatement", "{}"),
    mutant(2, 21, 2, 29, "BlockStatement", "{}"),
    mutant(5, 2, 5, 5, "StringLiteral", '""'),
    mutant(5, 7, 5, 10, "StringLiteral", '""'),
    mutant(7, 2, 7, 5, "StringLiteral", '""'),
    mutant(7, 7, 7, 10, "StringLiteral", '""'),
  ];
  const { named, unmatched, ambiguous, twice } = matchEquivalent(root, mutants, directives);
  assert.deepEqual(ambiguous.map((a) => [a.directive.line, a.mutants.map((m) => m.sc)]), [[1, [7, 21]]]);
  assert.deepEqual(twice.map((t) => [t.mutant.sl, t.mutant.sc, t.directives.map((d) => d.line)]), [
    [5, 2, [3, 4]],
    [5, 7, [3, 4]],
  ]);
  // One comment may name two mutants that its text cannot tell apart.
  assert.deepEqual(mutants.slice(4).map((m) => named.get(mutantKey(m))?.line), [6, 6]);
  assert.equal(unmatched.length, 0);
});

test("a comment that quotes another comment in its original names nothing, since a comment is no token; its code alone names the mutant", () => {
  const root = rootWith([
    '// mutation-equivalent next-line BlockStatement `` { throw new Error( // mutation-equivalent next-line StringLiteral `"x"` -> `""`: r. "x" ); } `` -> `{}`: quotes a comment.',
    "// mutation-equivalent next-line BlockStatement `{…}` -> `{}`: quotes the code alone.",
    "if (a) {",
    "  throw new Error(",
    '    // mutation-equivalent next-line StringLiteral `"x"` -> `""`: r.',
    '    "x"',
    "  );",
    "}",
  ]);
  const { directives, problems } = equivalentDirectives(root, ["src/a.ts"]);
  assert.deepEqual(problems, []);
  const mutant = (sl, sc, el, ec, mutator, replacement) => ({ file: "src/a.ts", sl, sc, el, ec, mutator, replacement, status: "Pending" });
  const { named, unmatched } = matchEquivalent(root, [mutant(3, 7, 8, 1, "BlockStatement", "{}"), mutant(6, 4, 6, 7, "StringLiteral", '""')], directives);
  assert.deepEqual([...named.values()].map((d) => d.line), [2, 5]);
  assert.deepEqual(unmatched.map((d) => d.line), [1]);
});
