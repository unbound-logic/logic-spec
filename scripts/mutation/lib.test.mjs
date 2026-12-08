// Tests of the precise equivalence comments of the mutation pipeline (scripts/mutation/lib.mjs):
// how a comment is read, which line of code it names, which mutants it names by TypeScript's
// tokens, how a "…" shortens its original, and that the plan refuses Stryker's own disable comments
// beside them and every mutant one ignores.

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
  ignoredProblems,
  instrument,
  matchEquivalent,
  mutantKey,
  mutantTokens,
  originalText,
  parseEquivalentComment,
  parsedTokens,
  readConfig,
  tokensMatch,
} from "./lib.mjs";

/** The repository, whose stryker.config.json the plan reads. */
const repoRoot = path.resolve(import.meta.dirname, "..", "..");

/** A root with `src/a.ts` holding `lines`. */
function rootWith(lines) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-lib-"));
  fs.mkdirSync(path.join(root, "src"));
  fs.writeFileSync(path.join(root, "src", "a.ts"), lines.join("\r\n"));
  return root;
}

/** A listed mutant of `src/a.ts` that no Stryker comment ignores. */
const pending = (sl, sc, el, ec, mutator, replacement, file = "src/a.ts") => ({ file, sl, sc, el, ec, mutator, replacement, status: "Pending" });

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

test("the line check refuses a Stryker directive in any case, with any whitespace, and on a later line of a block comment", () => {
  const root = rootWith([
    "// stryker DISABLE next-line all",
    "//  Stryker  disable all",
    "//\tStryker\tdisable all",
    "/*",
    "Stryker disable all",
    "*/",
    "const a = 1;",
  ]);
  const problems = directiveProblems(root, ["src/a.ts"]);
  assert.deepEqual(problems.map((p) => /^src\/a\.ts:(\d+): a Stryker directive keeps its mutants from running/.exec(p)?.[1]), ["1", "2", "3", "5"]);
});

test("a mutant that a Stryker directive ignores fails the plan's listing, even where the line check cannot see the directive", async () => {
  // The block comment opened on line 2 closes inside the record's reason, so Stryker reads the
  // directive after it, while the line check reads that line as a precise equivalence comment.
  const hidden = [
    "export function f(a: number): number {",
    "  /*",
    "  // mutation-equivalent next-line ArithmeticOperator `a + 1` -> `a - 1`: r. */ /* Stryker disable next-line all */",
    "  return a + 1;",
    "}",
  ];
  const plain = ["export function f(a: number): number {", "  return a + 1;", "}"];
  const config = readConfig(repoRoot);
  for (const [lines, line] of [
    [hidden, 4],
    [plain, 2],
  ]) {
    const root = rootWith(lines);
    assert.deepEqual(directiveProblems(root, ["src/a.ts"]), []);
    const listing = await instrument(root, config, new Map([["src/a.ts", true]]));
    const problems = ignoredProblems(listing);
    if (lines === plain) {
      assert.deepEqual(problems, []);
      continue;
    }
    assert.ok(problems.length > 0);
    for (const p of problems) assert.match(p, new RegExp(`^src/a\\.ts:${line}:\\d+-${line}:\\d+ \\w+ .*: ignored by a Stryker directive, which keeps it from running: `));
  }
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

test("a comment names nothing in another file, on another line, or of another mutator, whatever its text", () => {
  const root = rootWith(["// mutation-equivalent next-line StringLiteral `\"x\"` -> `\"\"`: r.", 'f("x");', 'g("x");']);
  const { directives } = equivalentDirectives(root, ["src/a.ts"]);
  const mutants = [pending(2, 2, 2, 5, "StringLiteral", '""', "src/b.ts"), pending(3, 2, 3, 5, "StringLiteral", '""'), pending(2, 2, 2, 5, "ConditionalExpression", '""')];
  const { named, unmatched } = matchEquivalent(root, mutants, directives);
  assert.equal(named.size, 0);
  assert.deepEqual(unmatched.map((d) => d.line), [1]);
  assert.equal(matchEquivalent(root, [pending(2, 2, 2, 5, "StringLiteral", '""')], directives).named.size, 1);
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
  // A ">" is a token of its own, as the scanner gives it, so a ">>" reads as two (N1).
  assert.deepEqual(texts("a >>>= b >= c >> d"), ["a", ">", ">", ">", "=", "b", ">", "=", "c", ">", ">", "d"]);
  assert.ok(reads("x >= 1", "x>=1"));
});

test("a template's substitutions and a regular expression read as TypeScript's parser reads them", () => {
  assert.deepEqual(texts("`a ${ {b: 1}.b } c ${d}`"), ["`a ${", "{", "b", ":", "1", "}", ".", "b", "} c ${", "d", "}`"]);
  assert.deepEqual(texts("`a${`b${c}`}e`"), ["`a${", "`b${", "c", "}`", "}e`"]);
  assert.deepEqual(texts('const r = /[\\s"()]/g;'), ["const", "r", "=", '/[\\s"()]/g', ";"]);
  assert.deepEqual(texts("a / b / c"), ["a", "/", "b", "/", "c"]);
  assert.ok(!reads("x = /a b/", "x = /a  b/"));
});

test("a / after the end of an expression divides, and after any other token starts a regular expression", () => {
  for (const [code, operand] of [
    ["f(a)", ["f", "(", "a", ")"]],
    ["x[0]", ["x", "[", "0", "]"]],
    ["{}", ["{", "}"]],
    ["this", ["this"]],
    ["i++", ["i", "++"]],
    ["x!", ["x", "!"]],
    ["obj.type", ["obj", ".", "type"]],
    ["undefined", ["undefined"]],
  ]) {
    assert.deepEqual(texts(`${code} / 2 / 3`), [...operand, "/", "2", "/", "3"], code);
  }
  assert.deepEqual(texts("a + … / 2 / 3", { ellipsis: true }), ["a", "+", "…", "/", "2", "/", "3"]);
  assert.deepEqual(texts("return /a b/g"), ["return", "/a b/g"]);
  assert.deepEqual(texts("typeof /a b/"), ["typeof", "/a b/"]);
  assert.deepEqual(texts("await /a b/"), ["await", "/a b/"]);
  assert.deepEqual(texts("f(/a b/)"), ["f", "(", "/a b/", ")"]);
  assert.deepEqual(texts("!/a b/.test(s)"), ["!", "/a b/", ".", "test", "(", "s", ")"]);
});

test("a mutant's original is read from its parsed file, as TypeScript's parser reads it", () => {
  /** The texts of the tokens of the one-line file `line` between columns `sc` and `ec`. */
  const parsed = (line, sc = 0, ec = line.length) => mutantTokens(parsedTokens(line), { sl: 1, sc, el: 1, ec }).tokens.map((t) => t.text);
  assert.deepEqual(parsed("const z = x! / y / w;", 10, 20), ["x", "!", "/", "y", "/", "w"]);
  assert.deepEqual(parsed("const z = obj.type / 2;", 10, 22), ["obj", ".", "type", "/", "2"]);
  assert.deepEqual(parsed("const z = undefined / 2;", 10, 23), ["undefined", "/", "2"]);
  // A regular expression after ")" is one token, so a "//" in it starts no comment.
  assert.deepEqual(parsed("if (x) /[//]/.test(s); y();"), ["if", "(", "x", ")", "/[//]/", ".", "test", "(", "s", ")", ";", "y", "(", ")", ";"]);
  // A ">" or "=" that the parser joins is split, so two type arguments that close at once and a shift read alike.
  assert.deepEqual(parsed("type T = Set<Set<number>>;", 9, 25), ["Set", "<", "Set", "<", "number", ">", ">"]);
  assert.deepEqual(parsed("a >>> b; t >>= 1; u >>>= 2; v >= w;"), ["a", ">", ">", ">", "b", ";", "t", ">", ">", "=", "1", ";", "u", ">", ">", ">", "=", "2", ";", "v", ">", "=", "w", ";"]);
  // A comment's spans read the same, with or without the space a type's closing brackets may take.
  const pattern = codeTokens("Set<Set<number>>", { ellipsis: true }).tokens;
  assert.ok(tokensMatch(pattern, mutantTokens(parsedTokens("type T = Set<Set<number>>;"), { sl: 1, sc: 9, el: 1, ec: 25 }).tokens));
  assert.ok(tokensMatch(pattern, mutantTokens(parsedTokens("type T = Set<Set<number> >;"), { sl: 1, sc: 9, el: 1, ec: 26 }).tokens));
  assert.ok(tokensMatch(codeTokens("x! / y", { ellipsis: true }).tokens, mutantTokens(parsedTokens("const z = x! / y;"), { sl: 1, sc: 10, el: 1, ec: 16 }).tokens));
});

test("a mutant a comment points at whose text cannot be read is unreadable, which fails the plan, not merely unmatched", () => {
  const root = rootWith(["// mutation-equivalent next-line StringLiteral `\"x\"` -> `\"\"`: r.", 'f("x");']);
  const { directives } = equivalentDirectives(root, ["src/a.ts"]);
  const cut = pending(2, 3, 2, 5, "StringLiteral", '""');
  const open = pending(2, 2, 2, 5, "StringLiteral", '"open');
  const { unreadable } = matchEquivalent(root, [cut, open], directives);
  assert.deepEqual(
    unreadable.map((u) => [u.directive.line, u.mutant, u.problem.replace(/:.*/, "")]),
    [
      [1, cut, 'its location cuts the token "\\"x\\""'],
      [1, open, "its replacement does not read as TypeScript"],
    ],
  );
  const broken = rootWith(["// mutation-equivalent next-line StringLiteral `\"x\"` -> `\"\"`: r.", 'f("x";']);
  const read = matchEquivalent(broken, [pending(2, 2, 2, 5, "StringLiteral", '""')], equivalentDirectives(broken, ["src/a.ts"]).directives);
  assert.match(read.unreadable[0]?.problem ?? "", /^its file does not parse as TypeScript: '\)' expected/);
  // A mutant of another mutator or line is not judged, so it is not unreadable.
  assert.deepEqual(matchEquivalent(root, [pending(2, 3, 2, 5, "ConditionalExpression", '""')], directives).unreadable, []);
});

test('text the scanner cannot read is a problem, and "…" is a token only where asked for, outside a literal', () => {
  assert.match(codeTokens('"open').problem, /Unterminated string literal/);
  assert.match(codeTokens("/* open").problem, /'\*\/' expected/);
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
  // Nor does it cross a template's middle or tail.
  assert.ok(!reads("`a${…}e`", "`a${b}c${d}e`"));
  assert.ok(reads("`a${…}c${…}e`", "`a${b}c${d}e`"));
});

test('a "…" shortens only the original, never stands alone or beside another, and each span reads as TypeScript', () => {
  const problem = (line) => parseEquivalentComment(line).problem;
  assert.match(problem("// mutation-equivalent next-line BlockStatement `{…}` -> `{…}`: r."), /may shorten only the original/);
  assert.match(problem("// mutation-equivalent next-line BlockStatement `…` -> `{}`: r."), /alone, which shortens nothing/);
  assert.match(problem("// mutation-equivalent next-line CallExpression `f(……)` -> `f()`: r."), /side by side/);
  assert.match(problem('// mutation-equivalent next-line StringLiteral `"open` -> `""`: r.'), /the original does not read as TypeScript: Unterminated string literal/);
  assert.match(problem("// mutation-equivalent next-line StringLiteral `a` -> `/* only a comment */`: r."), /replacement is empty/);
  // A span holds no comment, which would show text that is not compared.
  assert.match(problem("// mutation-equivalent next-line BlockStatement `{ a(); } // + b();` -> `{}`: r."), /the original holds a comment, which is not compared/);
  assert.match(problem("// mutation-equivalent next-line BlockStatement `{ a(); /* b(); */ }` -> `{}`: r."), /the original holds a comment/);
  assert.match(problem("// mutation-equivalent next-line BlockStatement `{…}` -> `{ /* … */ }`: r."), /the replacement holds a comment/);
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

test("a comment that quotes another comment in its original is refused, since a comment is not compared; its code alone names the mutant", () => {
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
  assert.equal(problems.length, 1);
  assert.match(problems[0], /^src\/a\.ts:1: the original holds a comment, which is not compared/);
  const { named, unmatched } = matchEquivalent(root, [pending(3, 7, 8, 1, "BlockStatement", "{}"), pending(6, 4, 6, 7, "StringLiteral", '""')], directives);
  assert.deepEqual([...named.values()].map((d) => d.line), [2, 5]);
  assert.deepEqual(unmatched, []);
});

test("a file's parse problems are read through a program of that one file, TypeScript's public API", () => {
  assert.equal(parsedTokens("const x = f(1);\n", "src/a.ts").problem, undefined);
  assert.match(parsedTokens('f("x";\n', "src/a.ts").problem, /^'\)' expected at position 5$/);
  assert.match(parsedTokens("import { a } from './missing';\nconst x: Missing = a;\n", "src/b.ts").problem ?? "none", /^none$/, "no import is resolved and no type is checked");
});

test("a mutant whose location lies outside its file is unreadable, whatever TypeScript's conversion of it would give", () => {
  const parsed = parsedTokens("const a = 1;\r\nconst bb = 22;\n");
  const at = (sl, sc, el, ec) => mutantTokens(parsed, { sl, sc, el, ec });
  assert.deepEqual(at(2, 11, 2, 13).tokens.map((t) => t.text), ["22"]);
  assert.deepEqual(at(1, 0, 1, 12).tokens.map((t) => t.text), ["const", "a", "=", "1", ";"], "a column at its line's end, before the line break");
  assert.deepEqual(at(3, 0, 3, 0).tokens, [], "the empty last line after the final line break");
  assert.deepEqual(at(1, 5, 1, 5).tokens, [], "an empty location between tokens");
  for (const [sl, sc, el, ec, why] of [
    [4, 0, 4, 1, "a line past the end"],
    [0, 0, 1, 1, "line 0"],
    [1, 13, 1, 13, "a column past its line's end, onto its line break"],
    [2, 0, 2, 15, "a column past its line's end"],
    [1, -1, 1, 3, "a negative column"],
    [1, 1.5, 1, 3, "a fractional column"],
    [1.5, 0, 2, 0, "a fractional line"],
    [2, 3, 1, 4, "an end on an earlier line"],
    [1, 5, 1, 4, "an end before the start on its line"],
    [undefined, 0, 1, 1, "no line"],
  ]) {
    assert.deepEqual(at(sl, sc, el, ec), { problem: `its location ${sl}:${sc}-${el}:${ec} lies outside the file` }, why);
  }
  // In the plan, such a mutant that a comment points at is unreadable, which fails the plan, rather than a crash.
  const root = rootWith(["// mutation-equivalent next-line StringLiteral `\"x\"` -> `\"\"`: r.", 'f("x");']);
  const past = pending(2, 2, 2, 40, "StringLiteral", '""');
  const { unreadable } = matchEquivalent(root, [past], equivalentDirectives(root, ["src/a.ts"]).directives);
  assert.deepEqual(unreadable.map((u) => u.problem), ["its location 2:2-2:40 lies outside the file"]);
});
