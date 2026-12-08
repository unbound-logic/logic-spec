// Shared parts of the kernel mutation pipeline (.github/workflows/mutation.yml): the identity of a
// Stryker mutant across a listing and a report, the listing itself, the plan's shards, the ignorer
// that keeps each shard to its share, and the verdict that says why the test command stopped at a
// test file. The report needs none of Stryker's packages, so this module imports them only when a
// listing is asked for, and TypeScript only when a precise equivalence comment is read. Rules:
// `mutation-triage-and-sharding` in docs/design-review.md.

import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";

/** The reason the shard ignorer gives a mutant that the plan dealt to another shard. */
export const SHARD_IGNORE_REASON = "mutation-shard: dealt to another shard";
/** The ignorer's name, as stryker.config.json lists it. */
export const SHARD_IGNORER = "mutation-shard";
/** The environment variable that names a shard's share for the ignorer. */
export const SHARD_FILE_ENV = "MUTATION_SHARD_FILE";
/** The most shards a run takes: GitHub's free plan runs 20 jobs at once, and other runs may need some. */
export const MAX_SHARDS = 16;
/** The time the plan gives one shard's mutants, in minutes. */
export const SHARD_MINUTES = 30;
/**
 * The most mutants a piece dealt whole may hold. Small pieces dealt in source order spread every
 * region of the kernel over the shards: the mutants of some functions cost far more than others,
 * and run 46172125302 dealt evaluatePi's 1,180 mutants whole to one shard, which ran longest.
 * Pieces of 16 keep the nodes too large to deal whole to about 200 mutants of the full run.
 */
export const PIECE_LIMIT = 16;
/** The files Stryker mutates, as stryker.config.json must list them. */
export const MUTATE_PATTERNS = ["src/**/*.ts"];
/** Stryker 10's mutator names, which a precise equivalence comment may name. */
export const MUTATOR_NAMES = [
  "ArithmeticOperator",
  "ArrayDeclaration",
  "ArrowFunction",
  "AssignmentOperator",
  "BlockStatement",
  "BooleanLiteral",
  "CallExpression",
  "ConditionalExpression",
  "EqualityOperator",
  "LogicalOperator",
  "MethodExpression",
  "ObjectLiteral",
  "OptionalChaining",
  "Regex",
  "StringLiteral",
  "UnaryOperator",
  "UpdateOperator",
];

// ---------------------------------------------------------------------------------- locations

// A location is { file, sl, sc, el, ec }: lines from 1 and columns from 0, as Babel's node.loc and
// Stryker's --mutate ranges read them. Stryker's API counts lines from 0; its JSON report counts
// columns from 1.

/** A path relative to `root`, with forward slashes. */
export function relative(root, file) {
  return path.relative(root, path.resolve(root, file)).split(path.sep).join("/");
}

/** The location and identity of a mutant from Stryker's instrumenter API. */
export function fromApi(root, m) {
  return {
    file: relative(root, m.fileName),
    sl: m.location.start.line + 1,
    sc: m.location.start.column,
    el: m.location.end.line + 1,
    ec: m.location.end.column,
    mutator: m.mutatorName,
    replacement: m.replacement,
    status: m.status,
    reason: m.statusReason,
  };
}

/** The location and identity of a mutant from Stryker's JSON report, with its id in that report. */
export function fromReport(file, m) {
  return {
    id: m.id,
    file,
    sl: m.location.start.line,
    sc: m.location.start.column - 1,
    el: m.location.end.line,
    ec: m.location.end.column - 1,
    mutator: m.mutatorName,
    replacement: m.replacement,
    status: m.status,
    reason: m.statusReason,
  };
}

/** A location as a --mutate range, and as the key of its group. */
export const locKey = (l) => `${l.file}:${l.sl}:${l.sc}-${l.el}:${l.ec}`;
/** A mutant's identity: its location, mutator and replacement. */
export const mutantKey = (m) => `${locKey(m)} ${m.mutator} ${JSON.stringify(m.replacement)}`;

const notAfter = (al, ac, bl, bc) => al < bl || (al === bl && ac <= bc);
/** Whether location `inner` lies within `outer`, as Stryker decides it for a --mutate range. */
export function within(inner, outer) {
  return notAfter(outer.sl, outer.sc, inner.sl, inner.sc) && notAfter(inner.el, inner.ec, outer.el, outer.ec);
}
/** Whether two locations share any position. */
export function overlaps(a, b) {
  return notAfter(a.sl, a.sc, b.el, b.ec) && notAfter(b.sl, b.sc, a.el, a.ec);
}

// ----------------------------------------------------------------------------- configuration

/** stryker.config.json, checked against the rules: no exclusion, no global ignore. */
export function readConfig(root) {
  const config = JSON.parse(fs.readFileSync(path.join(root, "stryker.config.json"), "utf8"));
  const problems = [];
  if (JSON.stringify(config.mutate) !== JSON.stringify(MUTATE_PATTERNS)) problems.push(`mutate must be ${JSON.stringify(MUTATE_PATTERNS)}`);
  if ((config.mutator?.excludedMutations ?? []).length > 0) problems.push("mutator.excludedMutations must be empty");
  if (JSON.stringify(config.ignorers ?? []) !== JSON.stringify([SHARD_IGNORER])) problems.push(`ignorers must be ["${SHARD_IGNORER}"] alone`);
  if (config.ignoreStatic) problems.push("ignoreStatic must be off");
  if (problems.length > 0) throw new Error(`stryker.config.json breaks the mutation rules: ${problems.join("; ")}`);
  return config;
}

/** The files Stryker mutates: every .ts file under src/, relative to `root`, sorted. */
export function mutatedFiles(root) {
  const out = [];
  const walk = (dir) => {
    for (const entry of fs.readdirSync(path.join(root, dir), { withFileTypes: true })) {
      const rel = `${dir}/${entry.name}`;
      if (entry.isDirectory()) walk(rel);
      else if (entry.isFile() && entry.name.endsWith(".ts")) out.push(rel);
    }
  };
  walk("src");
  return out.sort();
}

/**
 * Every comment directive in the mutated files that breaks the rule. No Stryker directive may stand:
 * a Stryker disable comment keeps its mutants from running, and dev-method's mutation-testing module
 * allows one only for a mutant that cannot run, which src/ does not hold, so every equivalent mutant
 * takes a precise equivalence comment, which must read as parseEquivalentComment says and stand
 * above a line of code. One message a directive. This line check is the second guard: the plan's
 * listing refuses every mutant a Stryker directive ignores, in whatever form Stryker reads it
 * (ignoredProblems), and this also refuses a directive that ignores no mutant yet.
 */
export function directiveProblems(root, files) {
  const problems = [];
  for (const file of files) {
    const lines = fs.readFileSync(path.join(root, file), "utf8").split(/\r?\n/);
    lines.forEach((line, i) => {
      // A precise equivalence comment is checked below, whatever its reason says.
      if (EQUIVALENT_MENTION.test(line)) return;
      if (/Stryker\s+(disable|restore)/i.test(line)) problems.push(`${file}:${i + 1}: a Stryker directive keeps its mutants from running: ${line.trim()}`);
    });
  }
  problems.push(...equivalentDirectives(root, files).problems);
  return problems;
}

// ------------------------------------------------------------------ precise equivalence comments

// A Stryker disable comment ignores every mutant of its mutator on the line its comment leads, so it
// cannot single out one equivalent mutant beside a killed one of the same mutator, it reaches only
// a line that starts a node of its own, and the mutant it ignores never runs, so the plan refuses it
// (directiveProblems, ignoredProblems). A precise equivalence comment, a record of dev-method's
// mutation-testing module, names one mutant and leaves it to run:
//
//   // mutation-equivalent next-line <Mutator> `<original>` -> `<replacement>`: <reason>
//
// It names the mutants of <Mutator> that start on the first line of code below it (the next line
// that is neither blank nor a // comment, so such comments stack), whose source text reads as
// <original> and whose replacement reads as <replacement>, compared as tokens with whitespace and
// comments dropped. The mutant's source text is read as TypeScript's parser reads its whole file
// (parsedTokens), so a string that holds `//` stays a string, a `/` divides or starts a regular
// expression as the parser decides, and a comment inside the mutant's lines is not quoted. The
// comment's spans and Stryker's printed replacement are fragments, read by TypeScript's scanner
// (codeTokens): a span may hold no comment, and the comments Stryker prints into the replacement
// of an emptied `case`, the comment itself among them, are not quoted. A mutant that spans lines
// takes a comment above the line it starts on, as any other, and its <original> may shorten a
// balanced run of tokens as `…` (tokensMatch), as `{…}` for a block; the replacement is given in
// full. The plan fails on a comment that does not read so, on one that names no mutant, on one
// whose `…` names mutants with different originals, so that it stands for more than one run of
// tokens, on a mutant it points at whose text cannot be read, and on a mutant that two comments
// name. The shards run the mutants a comment names; the report counts each as Ignored with the
// reason "mutation-equivalent: <reason>", and fails when one of them is Killed or times out, since
// the comment's reason then does not hold.
//
// <original> and <replacement> are code spans, as in Markdown: a run of N backticks opens one and
// the next run of exactly N backticks closes it, so a span holds a shorter run of backticks; when
// a span's text starts and ends with a space and is not all spaces, one space is taken from each
// end, so a span can start or end with a backtick. Neither may read as no token, and the reason
// follows the closing backticks of <replacement> after ": ", so ": " and " -> " may stand in either
// span.

/** The word that marks a precise equivalence comment. */
export const EQUIVALENT_DIRECTIVE = "mutation-equivalent";
/** How the report's Ignored reason starts for a mutant a precise equivalence comment names. */
export const EQUIVALENT_REASON_PREFIX = "mutation-equivalent: ";
const EQUIVALENT_MENTION = /mutation-equivalent/i;
/** What a comment's original may write for a balanced run of tokens: U+2026, which starts no TypeScript token. */
export const ELLIPSIS = "…";

let typescript;
/** TypeScript's compiler API, loaded only when a comment is read, since the report needs no package. */
function ts() {
  typescript ??= createRequire(import.meta.url)("typescript");
  return typescript;
}

let expressionEnds;
/**
 * Whether a token of `kind` ends an expression, so that a `/` after it divides, where after any
 * other it starts a regular expression; `before` says whether the token before it ended one. A `!`
 * after an expression's end is TypeScript's non-null `!`, which ends it again; a contextual keyword,
 * such as `type`, `of` or `undefined`, is a name as often as not; and a `…` stands for a run that
 * ends one.
 */
function endsExpression(kind, before) {
  const K = ts().SyntaxKind;
  expressionEnds ??= new Set([
    K.Identifier,
    K.PrivateIdentifier,
    K.NumericLiteral,
    K.BigIntLiteral,
    K.StringLiteral,
    K.NoSubstitutionTemplateLiteral,
    K.TemplateTail,
    K.RegularExpressionLiteral,
    K.CloseParenToken,
    K.CloseBracketToken,
    K.CloseBraceToken,
    K.ThisKeyword,
    K.SuperKeyword,
    K.TrueKeyword,
    K.FalseKeyword,
    K.NullKeyword,
    K.PlusPlusToken,
    K.MinusMinusToken,
  ]);
  if (kind === "ellipsis") return true;
  if (kind === K.ExclamationToken) return before;
  if (kind >= K.FirstContextualKeyword && kind <= K.LastContextualKeyword && kind !== K.AwaitKeyword) return true;
  return expressionEnds.has(kind);
}

/**
 * The tokens of a fragment of code, `text`, as TypeScript's scanner reads them, whitespace dropped:
 * { tokens, comments }, each token { kind, text } with its exact text, so whitespace inside a
 * literal counts, and `comments` the number of comments dropped; or { problem } where the scanner
 * reports an error, such as an unterminated string. A fragment has no parser around it, so where
 * the scanner leaves a token to the parser this decides as the parser mostly would: a `}` that
 * closes a template's substitution is the template's middle or tail, and a `/` or `/=` starts a
 * regular expression unless the token before it ends an expression (endsExpression). A `>` stays a
 * token of its own, as the scanner gives it, so `>>` and `>=` read as `>` `>` and `>` `=`;
 * parsedTokens splits them so. With `ellipsis`, each `…` outside a literal is the token
 * { kind: "ellipsis" }. This reads a comment's own spans and Stryker's printed replacements; a
 * mutant's original is read from its parsed file instead (parsedTokens), where every such choice
 * is the parser's own.
 */
export function codeTokens(text, { ellipsis = false } = {}) {
  const { createScanner, ScriptTarget, LanguageVariant, SyntaxKind: K } = ts();
  let error;
  const scanner = createScanner(ScriptTarget.Latest, false, LanguageVariant.Standard, String(text), (message) => {
    error ??= message.message;
  });
  const tokens = [];
  let comments = 0;
  // The brace depth at which each open template substitution started.
  const templates = [];
  let depth = 0;
  let ends = false;
  for (;;) {
    error = undefined;
    let kind = scanner.scan();
    const problem = (at) => ({ problem: `${String(error).replace(/\.$/, "")} at ${at}` });
    if (kind === K.EndOfFileToken) return error === undefined ? { tokens, comments } : problem("the end");
    if (error === undefined && (kind === K.WhitespaceTrivia || kind === K.NewLineTrivia)) continue;
    if (error === undefined && (kind === K.SingleLineCommentTrivia || kind === K.MultiLineCommentTrivia || kind === K.ShebangTrivia || kind === K.ConflictMarkerTrivia)) {
      comments += 1;
      continue;
    }
    if (kind === K.CloseBraceToken && templates.at(-1) === depth) {
      kind = scanner.reScanTemplateToken(false);
      if (kind === K.TemplateTail) templates.pop();
    } else if (kind === K.OpenBraceToken) depth += 1;
    else if (kind === K.CloseBraceToken) depth -= 1;
    else if (kind === K.TemplateHead) templates.push(depth);
    else if ((kind === K.SlashToken || kind === K.SlashEqualsToken) && !ends) kind = scanner.reScanSlashToken();
    const tokenText = scanner.getTokenText();
    if (ellipsis && kind === K.Unknown && tokenText === ELLIPSIS) kind = "ellipsis";
    else if (error !== undefined) return problem(JSON.stringify(tokenText));
    tokens.push({ kind, text: tokenText });
    ends = endsExpression(kind, ends);
  }
}

/**
 * The tokens of a whole file, `text`, as TypeScript's parser reads it: { tokens, problem }, each
 * token a leaf of its syntax tree, JSDoc aside, as { kind, text, start, end } in source order, and
 * `problem` the parser's first error, if any, read through a program of that one file, TypeScript's
 * public API for a file's syntactic diagnostics. The parser has decided every token whose reading
 * depends on context, such as a regular expression after `)` or a `/` after a non-null `!`. A token
 * made of `>` and `=` is split into its characters, as codeTokens reads a fragment, so a `>>` that
 * shifts and the `> >` that closes two type arguments read alike, and so do `Set<T>>` and
 * `Set<T> >`.
 */
export function parsedTokens(text, fileName = "file.ts") {
  const t = ts();
  const K = t.SyntaxKind;
  const sf = t.createSourceFile(fileName, text, t.ScriptTarget.Latest, true, t.ScriptKind.TS);
  const tokens = [];
  const walk = (node) => {
    if (node.kind >= K.FirstJSDocNode && node.kind <= K.LastJSDocNode) return;
    const children = node.getChildren(sf);
    if (children.length > 0) return void children.forEach(walk);
    if (node.kind === K.EndOfFileToken || node.kind === K.SyntaxList) return;
    const start = node.getStart(sf);
    const tokenText = text.slice(start, node.end);
    if (/^>[>=]+$/.test(tokenText)) {
      [...tokenText].forEach((c, i) => tokens.push({ kind: c === ">" ? K.GreaterThanToken : K.EqualsToken, text: c, start: start + i, end: start + i + 1 }));
    } else tokens.push({ kind: node.kind, text: tokenText, start, end: node.end });
  };
  walk(sf);
  // A program of this one file, which resolves no import and loads no library or type package, so
  // that its host reads nothing from disk; the guard makes sure the program holds this very source
  // file.
  const options = { noResolve: true, noLib: true, types: [], target: t.ScriptTarget.Latest };
  const host = t.createCompilerHost(options);
  host.getSourceFile = (name) => (name === fileName ? sf : undefined);
  const program = t.createProgram({ rootNames: [fileName], options, host });
  if (program.getSourceFile(fileName) !== sf) throw new Error(`the program of ${fileName} does not hold its parsed source file`);
  const first = program.getSyntacticDiagnostics(sf)[0];
  return { sf, tokens, problem: first ? `${t.flattenDiagnosticMessageText(first.messageText, " ").replace(/\.$/, "")} at position ${first.start}` : undefined };
}

/**
 * The tokens of a parsed file (parsedTokens) that lie within the mutant `m`'s location: { tokens },
 * or { problem } where the location lies outside the file, or cuts a token, so that its text is not
 * a run of whole tokens. A location lies within the file when its lines are whole numbers from 1 to
 * the file's last line, its columns whole numbers from 0 to the length of their line, its line break
 * aside, and its end comes no earlier than its start; TypeScript's conversion of a line and column
 * to a position checks none of this.
 */
export function mutantTokens(parsed, m) {
  const text = parsed.sf.text;
  const starts = parsed.sf.getLineStarts();
  const lineLength = (line) => {
    const from = starts[line - 1];
    const to = line < starts.length ? starts[line] : text.length;
    return text.slice(from, to).replace(/(?:\r\n|[\r\n\u2028\u2029])$/, "").length;
  };
  const lineOk = (line) => Number.isInteger(line) && line >= 1 && line <= starts.length;
  const columnOk = (line, column) => Number.isInteger(column) && column >= 0 && column <= lineLength(line);
  const inside = lineOk(m.sl) && lineOk(m.el) && columnOk(m.sl, m.sc) && columnOk(m.el, m.ec) && (m.sl < m.el || (m.sl === m.el && m.sc <= m.ec));
  if (!inside) return { problem: `its location ${m.sl}:${m.sc}-${m.el}:${m.ec} lies outside the file` };
  const start = parsed.sf.getPositionOfLineAndCharacter(m.sl - 1, m.sc);
  const end = parsed.sf.getPositionOfLineAndCharacter(m.el - 1, m.ec);
  const cut = parsed.tokens.find((t) => t.start < end && t.end > start && (t.start < start || t.end > end));
  if (cut) return { problem: `its location cuts the token ${JSON.stringify(cut.text)}` };
  return { tokens: parsed.tokens.filter((t) => t.start >= start && t.end <= end) };
}

const isEllipsis = (t) => t?.kind === "ellipsis";
// Tokens compare by their text: the parser gives a contextual keyword used as a name, such as
// `type` in `x.type`, the kind of an identifier where the scanner gives a keyword's kind, and a
// token's text already tells a literal, a template part or a regular expression from any other.
const sameToken = (a, b) => a.text === b.text;

/**
 * Each end `k` at which `tokens[j..k)` is a balanced run, shortest first: brackets and template
 * parts nest and close, and none closes what the run did not open. Angle brackets are not tracked,
 * since `<` and `>` compare as often as they enclose type arguments, so `f<…>(x)` also reads
 * `f<A<B>(x)`; a `…` that so names two mutants with different originals is `ambiguous`.
 */
function* balancedEnds(tokens, j) {
  const K = ts().SyntaxKind;
  const closer = new Map([
    [K.OpenParenToken, K.CloseParenToken],
    [K.OpenBracketToken, K.CloseBracketToken],
    [K.OpenBraceToken, K.CloseBraceToken],
    [K.TemplateHead, "template"],
  ]);
  const closers = new Set([K.CloseParenToken, K.CloseBracketToken, K.CloseBraceToken]);
  const open = [];
  yield j;
  for (let k = j; k < tokens.length; k += 1) {
    const { kind } = tokens[k];
    if (closer.has(kind)) open.push(closer.get(kind));
    else if (kind === K.TemplateMiddle || kind === K.TemplateTail) {
      if (open.at(-1) !== "template") return;
      if (kind === K.TemplateTail) open.pop();
    } else if (closers.has(kind)) {
      if (open.at(-1) !== kind) return;
      open.pop();
    }
    if (open.length === 0) yield k + 1;
  }
}

/** Whether `tokens` read as `pattern` whole, each `…` of `pattern` standing for a balanced run of them, the empty run included. */
export function tokensMatch(pattern, tokens) {
  const known = new Map();
  const from = (i, j) => {
    if (i === pattern.length) return j === tokens.length;
    const key = i * (tokens.length + 1) + j;
    if (known.has(key)) return known.get(key);
    let result = false;
    if (isEllipsis(pattern[i])) {
      for (const k of balancedEnds(tokens, j)) {
        if (from(i + 1, k)) {
          result = true;
          break;
        }
      }
    } else result = j < tokens.length && sameToken(pattern[i], tokens[j]) && from(i + 1, j + 1);
    known.set(key, result);
    return result;
  };
  return from(0, 0);
}

/** The code span that starts at `text[i]`, or undefined: { value, end } with `end` after it. */
export function codeSpan(text, i) {
  const open = /^`+/.exec(text.slice(i));
  if (!open) return undefined;
  const n = open[0].length;
  const body = i + n;
  const close = new RegExp(`(?<!\`)\`{${n}}(?!\`)`, "g");
  close.lastIndex = body;
  const m = close.exec(text);
  if (!m) return undefined;
  let value = text.slice(body, m.index);
  if (value.length >= 2 && value.startsWith(" ") && value.endsWith(" ") && value.trim() !== "") value = value.slice(1, -1);
  return { value, end: m.index + n };
}

/**
 * A precise equivalence comment, `// mutation-equivalent next-line <Mutator> \`<original>\` ->
 * \`<replacement>\`: <reason>`, read from one line: { mutator, original, replacement, reason }, or
 * { problem } saying what is wrong.
 */
export function parseEquivalentComment(line) {
  const head = /^(\s*)\/\/ mutation-equivalent next-line ([A-Za-z]+) /.exec(line);
  if (!head) return { problem: 'a precise equivalence comment must start "// mutation-equivalent next-line <Mutator> "' };
  const mutator = head[2];
  if (!MUTATOR_NAMES.includes(mutator)) return { problem: `"${mutator}" is no Stryker mutator` };
  const original = codeSpan(line, head[0].length);
  if (!original) return { problem: "the original is no closed code span" };
  if (line.slice(original.end, original.end + 4) !== " -> ") return { problem: 'the original must be followed by " -> "' };
  const replacement = codeSpan(line, original.end + 4);
  if (!replacement) return { problem: "the replacement is no closed code span" };
  const rest = /^: (\S.*)$/.exec(line.slice(replacement.end));
  if (!rest) return { problem: 'the replacement must be followed by ": " and a reason' };
  const originalTokens = codeTokens(original.value, { ellipsis: true });
  if (originalTokens.problem) return { problem: `the original does not read as TypeScript: ${originalTokens.problem}` };
  const replacementTokens = codeTokens(replacement.value, { ellipsis: true });
  if (replacementTokens.problem) return { problem: `the replacement does not read as TypeScript: ${replacementTokens.problem}` };
  if (originalTokens.tokens.length === 0) return { problem: "the original is empty" };
  if (replacementTokens.tokens.length === 0) return { problem: "the replacement is empty" };
  // A comment inside a span would show text that is not compared.
  if (originalTokens.comments > 0) return { problem: "the original holds a comment, which is not compared" };
  if (replacementTokens.comments > 0) return { problem: "the replacement holds a comment, which is not compared" };
  if (replacementTokens.tokens.some(isEllipsis)) return { problem: `"${ELLIPSIS}" may shorten only the original` };
  if (originalTokens.tokens.every(isEllipsis)) return { problem: `the original is "${ELLIPSIS}" alone, which shortens nothing` };
  if (originalTokens.tokens.some((t, k) => isEllipsis(t) && isEllipsis(originalTokens.tokens[k + 1]))) return { problem: `two "${ELLIPSIS}" stand side by side` };
  return { mutator, original: original.value, replacement: replacement.value, reason: rest[1].trim() };
}

/**
 * The precise equivalence comments of the mutated files: each with its file, its own line, the line
 * of code it names (`target`), and what it names, and one problem a comment that does not read as
 * one or stands above no line of code.
 */
export function equivalentDirectives(root, files) {
  const directives = [];
  const problems = [];
  for (const file of files) {
    const lines = fs.readFileSync(path.join(root, file), "utf8").split(/\r?\n/);
    lines.forEach((line, i) => {
      if (!EQUIVALENT_MENTION.test(line)) return;
      const parsed = parseEquivalentComment(line);
      if (parsed.problem) {
        problems.push(`${file}:${i + 1}: ${parsed.problem}: ${line.trim()}`);
        return;
      }
      let target = i + 1;
      while (target < lines.length && (lines[target].trim() === "" || lines[target].trim().startsWith("//"))) target += 1;
      if (target >= lines.length) {
        problems.push(`${file}:${i + 1}: a precise equivalence comment stands above no line of code`);
        return;
      }
      directives.push({ file, line: i + 1, target: target + 1, ...parsed });
    });
  }
  return { directives, problems };
}

/** The source text a mutant replaces, read from its file's `lines`. */
export function originalText(lines, m) {
  if (m.sl === m.el) return (lines[m.sl - 1] ?? "").slice(m.sc, m.ec);
  return [(lines[m.sl - 1] ?? "").slice(m.sc), ...lines.slice(m.sl, m.el - 1), (lines[m.el - 1] ?? "").slice(0, m.ec)].join("\n");
}

/**
 * The mutants each precise equivalence comment names, among the listed mutants that are not Ignored:
 * `named` maps a mutant's key to its comment; `unmatched` lists the comments that name none;
 * `ambiguous` lists each comment that names mutants whose originals differ as tokens, which only a
 * `…` can do, as { directive, mutants }; `twice` lists each mutant that more than one comment
 * names, as { mutant, directives }; and `unreadable` lists each mutant that a comment's file, line
 * and mutator point at but whose text cannot be read, as { directive, mutant, problem }, since a
 * comment cannot be judged against it. A comment may name several mutants only where its text
 * cannot tell them apart, as two equal string literals on one line. A mutant's original is read
 * from its file as TypeScript's parser reads it (parsedTokens), its printed replacement and the
 * comment's spans by codeTokens.
 */
export function matchEquivalent(root, mutants, directives) {
  const parsed = new Map();
  const parsedOf = (file) => {
    if (!parsed.has(file)) parsed.set(file, parsedTokens(fs.readFileSync(path.join(root, file), "utf8"), file));
    return parsed.get(file);
  };
  const patterns = directives.map((d) => ({ original: codeTokens(d.original, { ellipsis: true }).tokens, replacement: codeTokens(d.replacement).tokens }));
  const hits = directives.map(() => []);
  const namers = new Map();
  const unreadable = [];
  for (const m of mutants) {
    if (m.status === "Ignored") continue;
    let read;
    directives.forEach((d, k) => {
      if (d.file !== m.file || d.target !== m.sl || d.mutator !== m.mutator) return;
      const pattern = patterns[k];
      if (!pattern.original || !pattern.replacement) return;
      if (read === undefined) {
        const file = parsedOf(m.file);
        const original = file.problem ? undefined : mutantTokens(file, m);
        const replacement = codeTokens(String(m.replacement));
        if (file.problem) read = { problem: `its file does not parse as TypeScript: ${file.problem}` };
        else if (original.problem) read = { problem: original.problem };
        else if (replacement.problem) read = { problem: `its replacement does not read as TypeScript: ${replacement.problem}` };
        else read = { original: original.tokens, replacement: replacement.tokens };
      }
      if (read.problem) return void unreadable.push({ directive: d, mutant: m, problem: read.problem });
      if (!tokensMatch(pattern.replacement, read.replacement) || !tokensMatch(pattern.original, read.original)) return;
      hits[k].push({ m, original: JSON.stringify(read.original.map((t) => t.text)) });
      const key = mutantKey(m);
      if (!namers.has(key)) namers.set(key, { mutant: m, directives: [] });
      namers.get(key).directives.push(d);
    });
  }
  const named = new Map([...namers].map(([key, { directives: ds }]) => [key, ds[0]]));
  return {
    named,
    unmatched: directives.filter((_, k) => hits[k].length === 0),
    ambiguous: directives.flatMap((d, k) => (new Set(hits[k].map((h) => h.original)).size > 1 ? [{ directive: d, mutants: hits[k].map((h) => h.m) }] : [])),
    twice: [...namers.values()].filter((n) => n.directives.length > 1),
    unreadable,
  };
}

/**
 * The problems of a listing made as the plan makes it, with no ignorer and a configuration that
 * readConfig accepts: there a mutant is Ignored only by a Stryker directive, as Stryker's own parser
 * reads one, whatever form it takes, even one that directiveProblems' line check cannot see, such
 * as a directive opened inside a precise equivalence comment's reason that closes a block comment.
 * One message a mutant.
 */
export function ignoredProblems(listing) {
  return listing.filter((m) => m.status === "Ignored").map((m) => `${mutantKey(m)}: ignored by a Stryker directive, which keeps it from running: ${m.reason}`);
}

// ---------------------------------------------------------------------------------- listing

const silent = () => {};
const logger = {
  trace: silent,
  debug: silent,
  info: silent,
  warn: silent,
  error: silent,
  fatal: silent,
  isTraceEnabled: () => false,
  isDebugEnabled: () => false,
  isInfoEnabled: () => false,
  isWarnEnabled: () => false,
  isErrorEnabled: () => false,
  isFatalEnabled: () => false,
};

/**
 * The mutants Stryker's own instrumenter makes, as `stryker run` would: `files` maps each file to
 * mutate to `true` or to its ranges (locations), and `ignorers` are Stryker ignorer objects. Each
 * mutant comes back with `status` "Ignored" and its `reason` when a directive or an ignorer
 * ignored it.
 */
export async function instrument(root, config, files, ignorers = []) {
  const { Instrumenter } = await import("@stryker-mutator/instrumenter");
  const input = [...files].map(([file, mutate]) => ({
    name: path.resolve(root, file),
    content: fs.readFileSync(path.join(root, file), "utf8"),
    // Stryker's own form of a range: lines from 0, columns from 0.
    mutate: mutate === true ? true : mutate.map((l) => ({ start: { line: l.sl - 1, column: l.sc }, end: { line: l.el - 1, column: l.ec } })),
  }));
  const options = { plugins: null, excludedMutations: [], ...config.mutator, ignorers };
  const result = await new Instrumenter(logger).instrument(input, options);
  return result.mutants.map((m) => fromApi(root, m));
}

// ------------------------------------------------------------------------------------ scopes

/**
 * The changed lines of each mutated file between `base` and HEAD, from `git diff -U0`. A deletion
 * marks the lines on both sides of it, so the mutants that span it are in the diff.
 */
export function changedLines(diffText) {
  const lines = new Map();
  let file;
  for (const line of diffText.split("\n")) {
    if (line.startsWith("+++ ")) {
      file = line === "+++ /dev/null" ? undefined : line.slice(4).replace(/^b\//, "");
      continue;
    }
    const hunk = /^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@/.exec(line);
    if (!hunk || file === undefined) continue;
    const start = Number(hunk[1]);
    const count = hunk[2] === undefined ? 1 : Number(hunk[2]);
    const set = lines.get(file) ?? new Set();
    if (count > 0) for (let n = start; n < start + count; n += 1) set.add(n);
    else for (const n of [start, start + 1]) if (n >= 1) set.add(n);
    lines.set(file, set);
  }
  return lines;
}

/** Whether a mutant spans a changed line. */
export function inDiff(lines, m) {
  const set = lines.get(m.file);
  if (!set) return false;
  for (let n = m.sl; n <= m.el; n += 1) if (set.has(n)) return true;
  return false;
}

/**
 * Stryker --mutate patterns, comma-separated: a file, or a file with a range
 * `startLine[:startColumn]-endLine[:endColumn]` (lines from 1, columns from 0). Returns a map from
 * each file to `true` or its ranges.
 */
export function parsePatterns(text, files) {
  const out = new Map();
  for (const raw of text.split(",").map((p) => p.trim()).filter((p) => p !== "")) {
    const m = /^(.*?):((\d+)(?::(\d+))?-(\d+)(?::(\d+))?)$/.exec(raw);
    const file = m ? m[1] : raw;
    if (!files.includes(file)) throw new Error(`the pattern ${raw} names no file Stryker mutates (${files.join(", ")})`);
    if (!m) {
      out.set(file, true);
      continue;
    }
    const loc = { file, sl: Number(m[3]), sc: Number(m[4] ?? 0), el: Number(m[5]), ec: m[6] === undefined ? Number.MAX_SAFE_INTEGER : Number(m[6]) };
    const prev = out.get(file);
    if (prev !== true) out.set(file, [...(prev ?? []), loc]);
  }
  return out;
}

// ----------------------------------------------------------------------------------- dealing

/**
 * Pieces of the run's mutants that a shard can run alone. A --mutate range selects every mutant
 * whose location lies within it, so the mutants of one syntax node cannot be split by ranges: a
 * piece is either a "unit", every mutant within one location (all in scope, at most `limit`), or
 * a "tree", the own mutants of locations too large or not wholly in scope, which a shard runs by
 * the range of the tree's root while the shard ignorer leaves out what lies within them and was
 * dealt elsewhere. `all` is every mutant not ignored by a directive; `inScope(m)` says which the
 * run takes.
 */
export function pieces(all, inScope, limit) {
  const byFile = new Map();
  for (const m of all) {
    const groups = byFile.get(m.file) ?? new Map();
    const key = locKey(m);
    const group = groups.get(key) ?? { loc: { file: m.file, sl: m.sl, sc: m.sc, el: m.el, ec: m.ec }, own: [], children: [], scope: inScope(m) };
    if (group.scope !== inScope(m)) throw new Error(`the mutants at ${key} are partly in scope`);
    group.own.push(m);
    groups.set(key, group);
    byFile.set(m.file, groups);
  }
  const out = [];
  for (const groups of byFile.values()) {
    // The containment forest of the file's locations, outer first.
    const sorted = [...groups.values()].sort((a, b) => a.loc.sl - b.loc.sl || a.loc.sc - b.loc.sc || b.loc.el - a.loc.el || b.loc.ec - a.loc.ec);
    const roots = [];
    const stack = [];
    for (const g of sorted) {
      while (stack.length > 0 && !within(g.loc, stack.at(-1).loc)) {
        if (overlaps(g.loc, stack.at(-1).loc) && !within(stack.at(-1).loc, g.loc) && !touching(g.loc, stack.at(-1).loc)) {
          throw new Error(`the locations ${locKey(g.loc)} and ${locKey(stack.at(-1).loc)} overlap without one holding the other`);
        }
        stack.pop();
      }
      (stack.length > 0 ? stack.at(-1).children : roots).push(g);
      stack.push(g);
    }
    const measure = (g) => {
      g.size = g.own.length;
      g.whole = g.scope;
      for (const c of g.children) {
        measure(c);
        g.size += c.size;
        g.whole &&= c.whole;
      }
    };
    roots.forEach(measure);
    const collect = (g, acc) => {
      acc.push(...g.own);
      g.children.forEach((c) => collect(c, acc));
      return acc;
    };
    const deal = (g, tree) => {
      if (g.scope && g.whole && g.size <= limit) {
        out.push({ kind: "unit", root: g.loc, locations: [g.loc], mutants: collect(g, []) });
        return;
      }
      let next = tree;
      if (g.scope) {
        if (!next) {
          next = { kind: "tree", root: g.loc, locations: [], mutants: [] };
          out.push(next);
        }
        next.locations.push(g.loc);
        next.mutants.push(...g.own);
      }
      g.children.forEach((c) => deal(c, next));
    };
    roots.forEach((g) => deal(g, undefined));
  }
  return out;
}

// Two locations that only meet at one position, the end of one being the start of the other.
function touching(a, b) {
  return (a.el === b.sl && a.ec === b.sc) || (b.el === a.sl && b.ec === a.sc);
}

/**
 * The run's pieces dealt to `count` shards in source order, each to the shard with the fewest
 * mutants so far: each shard's count stays within a piece of the mean, and neighbouring pieces, and
 * so each region of the kernel, go to different shards.
 */
export function dealPieces(list, count) {
  const shards = Array.from({ length: count }, () => ({ pieces: [], size: 0 }));
  const order = [...list].sort((a, b) => a.root.file.localeCompare(b.root.file) || a.root.sl - b.root.sl || a.root.sc - b.root.sc || b.root.el - a.root.el || b.root.ec - a.root.ec);
  for (const piece of order) {
    let target = shards[0];
    for (const s of shards) if (s.size < target.size) target = s;
    target.pieces.push(piece);
    target.size += piece.mutants.length;
  }
  return shards;
}

/**
 * A shard's share as the shard reads it: the --mutate ranges (each piece's root) and, for the
 * ignorer, every location the shard runs the own mutants of and every unit root.
 */
export function share(index, shard) {
  const mutate = [...new Map(shard.pieces.map((p) => [locKey(p.root), p.root])).values()];
  const keep = shard.pieces.flatMap((p) => p.locations);
  const units = shard.pieces.filter((p) => p.kind === "unit").map((p) => p.root);
  return {
    shard: index,
    mutate: mutate.map(locKey),
    keep: keep.map(locKey),
    units: units.map(locKey),
  };
}

const parseLoc = (key) => {
  const m = /^(.*):(\d+):(\d+)-(\d+):(\d+)$/.exec(key);
  if (!m) throw new Error(`no location: ${key}`);
  return { file: m[1], sl: Number(m[2]), sc: Number(m[3]), el: Number(m[4]), ec: Number(m[5]) };
};
/** A shard's --mutate ranges as locations. */
export const shareRanges = (s) => s.mutate.map(parseLoc);

/**
 * The Stryker ignorer of a shard. Within its ranges, it ignores a node, with all that lies within
 * it, when the node holds no location the shard keeps and lies within no unit of the shard: what
 * the node holds was dealt to other shards. With no share, it ignores nothing.
 */
export function shardIgnorer(root, s) {
  if (!s) return { shouldIgnore: () => undefined };
  const byFile = (keys) => {
    const map = new Map();
    for (const l of keys.map(parseLoc)) map.set(l.file, [...(map.get(l.file) ?? []), l]);
    return map;
  };
  const keep = byFile(s.keep);
  const units = byFile(s.units);
  return {
    shouldIgnore(nodePath) {
      const loc = nodePath.node?.loc;
      const name = nodePath.hub?.file?.opts?.filename;
      if (!loc || typeof name !== "string") return undefined;
      const file = relative(root, name);
      const here = { file, sl: loc.start.line, sc: loc.start.column, el: loc.end.line, ec: loc.end.column };
      if ((keep.get(file) ?? []).some((l) => within(l, here))) return undefined;
      if ((units.get(file) ?? []).some((u) => within(here, u))) return undefined;
      return SHARD_IGNORE_REASON;
    },
  };
}

// ------------------------------------------------------------------------------------- tallies

/** Counts of a list of mutants by status. */
export function tally(list) {
  const t = { Killed: 0, Unconfirmed: 0, Timeout: 0, Survived: 0, NoCoverage: 0, Ignored: 0, CompileError: 0, RuntimeError: 0, Pending: 0 };
  for (const m of list) t[m.status] = (t[m.status] ?? 0) + 1;
  return t;
}

/** Each name counted as often as it stands: one message a name whose counts differ. */
export function countProblems(expected, actual) {
  const count = new Map();
  for (const n of expected) count.set(n, (count.get(n) ?? 0) + 1);
  for (const n of actual) count.set(n, (count.get(n) ?? 0) - 1);
  return [...count]
    .filter(([, c]) => c !== 0)
    .map(([n, c]) => (c > 0 ? `${n}: expected ${c} more time(s)` : `${n}: found ${-c} more time(s) than expected`))
    .sort();
}

// ------------------------------------------------------------------------------- stop verdicts

// Stryker's command runner reports any non-zero exit of the test command as Killed, with the
// command's whole output as the mutant's statusReason. A test file stopped by a time bound of
// scripts/mutation/run-tests.mjs fails as surely as one whose assertion fails, so a Killed status
// alone does not say whether a test told the mutant apart or a runner was slow. run-tests therefore
// records each failure of the file it stops at (scripts/mutation/stop-reporter.mjs), classifies
// them here, and prints one verdict, the last line it writes to stdout:
//
//   mutation-stop: <kind> <file> <test>
//
// <kind> is `assertion` when a failure that counts as evidence came before any failure of the test
// bound; `file-time` when the file bound killed the file without such evidence; `test-time` when
// the test bound failed a test without such evidence; `heap` when, without either, the file's
// process exhausted its capped heap (`heapExhausted` below); `unclassified` when the file failed
// with none of these; `budget` when the mutant run started nothing, since its own deadline plus the
// margin would end after its shard's deadline ("shard deadline" below), with `-` for both <file> and <test>. <file> is the
// stopping test file, and <test> the test named, as a JSON string with each `:` escaped, or `-`.
// An `assertion` or `heap` verdict counts a mutant as caught at once; `test-time`, `file-time` and
// `unclassified` rest on elapsed time or on nothing, and are rerun; `budget` ran no test, so its
// mutant stays Unconfirmed (scripts/mutation/report.mjs). Stryker joins the pieces of stdout and stderr in the order it read
// them, so the report takes the one line of the output that starts as a verdict, wherever it lies,
// and requires exactly one. The grammar is closed: the last field is required and every `:` in it
// is escaped, so a verdict cut by a line break, which Stryker inserts wherever its output was read
// in two pieces, never reads as another verdict. Rules: `mutation-triage-and-sharding` in
// docs/design-review.md.

/** How the verdict line of the mutation test command starts. */
export const STOP_PREFIX = "mutation-stop:";
/** The kinds of stop a verdict states. */
export const STOP_KINDS = ["assertion", "heap", "test-time", "file-time", "unclassified", "budget"];
/** A test file a verdict can name: no whitespace and no double quote. */
export const STOP_FILE = /^[^\s"]+$/;
/**
 * The Node majors the failure records were measured on, which the mutation workflow pins: the test
 * command refuses any other, so a new major joins only with a measurement and a `verify` job on it.
 */
export const MEASURED_NODE_MAJORS = [24];
/**
 * The largest MUTATION_BOUND_SCALE: 100 gives 25 minutes a test and 50 a file, past any timeout of
 * Stryker's, and keeps --test-timeout far below the 2^31 ms Node accepts.
 */
export const MAX_BOUND_SCALE = 100;
/** The most characters of a test's name a verdict carries, so that its line is written whole. */
export const STOP_NAME_LIMIT = 200;

// Every failure type of Node 24's test runner, with what it shows of a mutant. Evidence is a failure
// the test's own code raised: an assertion, an error thrown by the kernel, or an error that escaped
// it. Time is the test bound. The rest show nothing of the mutant: a hook's failure may be its
// timeout, which Node reports as hookFailed; the next four follow from another test or from the
// runner; the last three are errors in how a test is written. A type not listed counts as none.
const FAILURE_CLASSES = new Map([
  ["testCodeFailure", "evidence"],
  ["uncaughtException", "evidence"],
  ["unhandledRejection", "evidence"],
  ["testTimeoutFailure", "time"],
  ["hookFailed", "none"],
  ["subtestsFailed", "none"],
  ["cancelledByParent", "none"],
  ["parentAlreadyFinished", "none"],
  ["testAborted", "none"],
  ["callbackAndPromisePresent", "none"],
  ["multipleCallbackInvocations", "none"],
  ["expectedFailure", "none"],
]);

/**
 * What one failure record of stop-reporter.mjs shows of the mutant: "evidence", "time" or "none".
 * `file` is the test file the record comes from, as run-tests passed it. Besides the failure types
 * Node wraps in ERR_TEST_FAILURE, a module that throws while it loads, before it adds any test,
 * fails one record named after the file, at nesting 0, with the raw error and no failure type; that
 * record is evidence, and only it.
 */
export function failureClass(record, file) {
  if (record === null || typeof record !== "object" || record.todo !== false) return "none";
  if (record.code === "ERR_TEST_FAILURE") return FAILURE_CLASSES.get(record.failureType) ?? "none";
  const placeholder =
    record.hasError === true && record.failureType === null && record.nesting === 0 && typeof record.name === "string" && path.resolve(record.name) === path.resolve(file);
  return placeholder ? "evidence" : "none";
}

/**
 * The stop a test file's failure records show: { kind, file, test }, with `test` a name or null.
 * `killed` says whether the file bound killed the file, and `heap` whether its process exhausted
 * its heap (`heapExhausted`). Evidence counts only before the first failure of the test bound: a
 * test that ran past it goes on running beside the tests after it, so their failures may be its
 * doing. An exhausted heap counts only when no bound failed or killed anything, for the same reason;
 * the abort leaves no record of the test it stopped, so it names none.
 */
export function classifyStop(records, { killed, heap = false, file }) {
  const classes = records.map((r) => failureClass(r, file));
  const time = classes.indexOf("time");
  const evidence = classes.slice(0, time === -1 ? classes.length : time).indexOf("evidence");
  const name = (i) => (i >= 0 && typeof records[i]?.name === "string" ? records[i].name : null);
  if (evidence >= 0) return { kind: "assertion", file, test: name(evidence) };
  if (killed) return { kind: "file-time", file, test: name(time) };
  if (time >= 0) return { kind: "test-time", file, test: name(time) };
  if (heap) return { kind: "heap", file, test: null };
  return { kind: "unclassified", file, test: name(records.length > 0 ? 0 : -1) };
}

/**
 * The line Node writes to stderr when V8 cannot allocate in a full heap, before it aborts:
 * `FATAL ERROR: <where> Allocation failed - JavaScript heap out of memory`, <where> being V8's own
 * words, such as `Reached heap limit` or `Ineffective mark-compacts near heap limit`. An allocation
 * that fails outside the heap ends `- process out of memory` instead, which this does not match.
 */
const HEAP_LINE = /^FATAL ERROR: (?:[^\r\n]* )?Allocation failed - JavaScript heap out of memory\r?$/m;
/** How much of the end of a file's stderr the heap's line is looked for in, in bytes (`wholeLines`). */
export const HEAP_TAIL_BYTES = 64 * 1024;

/**
 * The whole lines at the end of a stream, as text: `bytes` are its last bytes, of `total` in all.
 * When the stream was longer, the first line of `bytes` may have begun before them, so it is
 * dropped up to its line break, and a cut line never reads as a whole one, such as V8's line for a
 * full heap. Given one byte more than the tail it keeps, a first byte that is a line break keeps
 * the line after it.
 */
export function wholeLines(bytes, total) {
  if (total <= bytes.length) return bytes.toString("utf8");
  const end = bytes.indexOf(0x0a);
  return end === -1 ? "" : bytes.subarray(end + 1).toString("utf8");
}

/**
 * Whether a test file's process stopped by exhausting its heap, the cap run-tests gives it (lib.mjs,
 * "heap cap"): it ended by SIGABRT, which run-tests never sends, rather than by run-tests' kill, and
 * `stderrTail`, the whole lines at the end of its stderr (`wholeLines`), holds V8's line for a full
 * heap as a whole line. Both parts
 * are required. A process that aborts for another reason, or exits with any status, or one that
 * prints the line and goes on, is no heap stop. On Windows, where Node aborts by exiting with
 * status 134, no process ends by signal, so none stops on its heap there; the mutation runs are on
 * Linux.
 */
export function heapExhausted({ signal, killed, stderrTail }) {
  return !killed && signal === "SIGABRT" && HEAP_LINE.test(String(stderrTail ?? ""));
}

/**
 * The failure records in the text of a records file, one JSON object a line, up to the first line
 * that is not one. A file the kill cut short still holds the records written before it, in order,
 * so what is read is a prefix of what was recorded: a lost record can hide evidence, never add it.
 */
export function parseRecords(text) {
  const records = [];
  for (const line of String(text).split("\n")) {
    let record;
    try {
      record = JSON.parse(line);
    } catch {
      break;
    }
    if (record === null || typeof record !== "object" || Array.isArray(record)) break;
    records.push(record);
  }
  return records;
}

/** The verdict line of a stop. */
export function formatStopVerdict({ kind, file, test }) {
  if (!STOP_KINDS.includes(kind)) throw new Error(`no kind of stop: ${kind}`);
  if (!STOP_FILE.test(file)) throw new Error(`a verdict cannot name the test file ${JSON.stringify(file)}`);
  const name = test === null || test === undefined ? "-" : JSON.stringify(Array.from(String(test)).slice(0, STOP_NAME_LIMIT).join("")).replace(/:/g, "\\u003a");
  return `${STOP_PREFIX} ${kind} ${file} ${name}`;
}

// Built from STOP_KINDS, whose names hold no character a pattern reads otherwise, so that a kind
// added there is read here.
const VERDICT = new RegExp(`^mutation-stop: (${STOP_KINDS.join("|")}) ([^\\s"]+) (-|"(?:[^"\\\\]|\\\\.)*")$`);

/**
 * The verdict in the output of the test command, as Stryker's statusReason holds it: { kind, file,
 * test }, or { problem } when the output holds no line that starts as a verdict, more than one, or
 * one that does not read as one.
 */
export function parseStopVerdict(text) {
  const candidates = typeof text === "string" ? text.split(/\r?\n/).filter((line) => line.startsWith(STOP_PREFIX)) : [];
  if (candidates.length === 0) return { problem: "no stop verdict" };
  if (candidates.length > 1) return { problem: `${candidates.length} stop verdicts` };
  const malformed = { problem: `a malformed stop verdict: ${JSON.stringify(candidates[0].slice(0, 200))}` };
  const m = VERDICT.exec(candidates[0]);
  if (!m) return malformed;
  if (m[3] === "-") return { kind: m[1], file: m[2], test: null };
  let test;
  try {
    test = JSON.parse(m[3]);
  } catch {
    return malformed;
  }
  return typeof test === "string" ? { kind: m[1], file: m[2], test } : malformed;
}

// The verdict record. Stryker's command runner settles a mutant run on its process's `exit` event
// and stops listening to its output then, so a verdict line the command wrote last may be missing
// from the statusReason (Stryker's command-test-runner.js). So when MUTATION_VERDICT_FILE names a
// file, each mutant run also appends its verdict there with the id of its active mutant, before it
// writes the verdict to stdout, and the report and the rerun's selection read a Killed mutant's stop
// from that record first, and from its output only when the record holds no line for it. Stryker
// may run a mutant again, as after a worker crash, so the same line twice is one verdict; two
// distinct lines for one mutant are none.

/** The environment variable that names the verdict record of a Stryker run. */
export const VERDICT_FILE_ENV = "MUTATION_VERDICT_FILE";

/** The line a mutant run appends to the verdict record: its active mutant's id and its verdict. */
export function formatVerdictRecord(mutant, verdict) {
  if (typeof mutant !== "string" || mutant === "") throw new Error(`a verdict record needs a mutant id, not ${JSON.stringify(mutant)}`);
  if (parseStopVerdict(verdict).problem !== undefined || verdict.includes("\n")) throw new Error(`no verdict line: ${JSON.stringify(verdict)}`);
  return `${JSON.stringify({ mutant, verdict })}\n`;
}

/**
 * A verdict record's lines: { verdicts, problems }, `verdicts` mapping each mutant id to its
 * distinct verdict lines in the order first seen, `problems` naming each line that does not read as
 * { mutant, verdict } with a non-empty id and one verdict line, such as one a killed run left torn.
 * Every line ends with a line break; an empty record has none. Never throws.
 */
export function readVerdictRecord(text) {
  const verdicts = new Map();
  const problems = [];
  const lines = String(text).split("\n");
  if (lines.at(-1) !== "") problems.push(`its last line has no line break: ${JSON.stringify(lines.at(-1).slice(0, 200))}`);
  for (const [n, line] of lines.slice(0, -1).entries()) {
    let record;
    try {
      record = JSON.parse(line);
    } catch {
      record = undefined;
    }
    const keys = record !== null && typeof record === "object" && !Array.isArray(record) ? Object.keys(record).sort() : [];
    const valid =
      keys.length === 2 &&
      keys[0] === "mutant" &&
      keys[1] === "verdict" &&
      typeof record.mutant === "string" &&
      record.mutant !== "" &&
      typeof record.verdict === "string" &&
      !record.verdict.includes("\n") &&
      parseStopVerdict(record.verdict).problem === undefined;
    if (!valid) {
      problems.push(`line ${n + 1} does not read as a verdict: ${JSON.stringify(line.slice(0, 200))}`);
      continue;
    }
    const seen = verdicts.get(record.mutant) ?? [];
    if (!seen.includes(record.verdict)) verdicts.set(record.mutant, [...seen, record.verdict]);
  }
  return { verdicts, problems };
}

/**
 * The stop of a Killed mutant's result ({ id, reason }), read from `verdicts`, a verdict record's
 * map (readVerdictRecord), when it holds the mutant's id, and from its output otherwise: { kind,
 * file, test }, or { problem }, as parseStopVerdict gives it.
 */
export function stopOf(result, verdicts) {
  const lines = typeof result?.id === "string" ? verdicts?.get(result.id) : undefined;
  if (lines === undefined) return parseStopVerdict(result?.reason);
  if (lines.length > 1) return { problem: `${lines.length} distinct stop verdicts in its verdict record` };
  return parseStopVerdict(lines[0]);
}

/**
 * MUTATION_BOUND_SCALE as the factor of run-tests' time bounds: 1 when it is unset or empty, else a
 * number above 0 and at most MAX_BOUND_SCALE. Undefined for any other value.
 */
export function parseBoundScale(value) {
  if (value === undefined || value === "") return 1;
  const scale = Number(value);
  return scale > 0 && scale <= MAX_BOUND_SCALE && /^\s*[0-9.eE+-]+\s*$/.test(value) ? scale : undefined;
}

/**
 * Removes a directory of failure records, warning on stderr when it cannot: a record left behind
 * costs nothing, and a failed removal must neither hide a verdict nor fail a run that passed.
 */
export function removeQuietly(dir, { rm = fs.rmSync, warn = (message) => process.stderr.write(`${message}\n`) } = {}) {
  try {
    rm(dir, { recursive: true, force: true, maxRetries: 3 });
  } catch (error) {
    warn(`warning: could not remove the failure records in ${dir}: ${error?.message ?? error}`);
  }
}

// ------------------------------------------------------------------------------- time bounds
//
// The test command (scripts/mutation/run-tests.mjs) bounds each test file it runs for a mutant, so
// that a mutant that loops stops with its file named rather than at Stryker's own timeout. Stryker's
// timeout is relative, `timeoutFactor` times its dry run, which runs no mutant on the shard's own
// instrumented code and runner, plus `timeoutMS`; the bounds are relative the same way, per file:
// in Stryker's dry run the command records each file's time and its own, and in a mutant run file f
// may take scale × max(floor, timeoutFactor × its dry-run time). A runner, or a share of placed
// mutants, that slows the tests so slows their bounds. A command deadline, scale × (timeoutFactor ×
// the dry run's time + timeoutMS) less a margin, caps every file, and it falls before Stryker's
// timeout, whose net time is at least the command's own and whose timer starts first: a mutant that
// loops therefore always stops as the command's verdict, never as a Stryker Timeout. Without a
// record, as in a run by hand, the floors alone bound each file. Rules: `mutation-triage-and-sharding`
// in docs/design-review.md.

/** The least time a test may take before --test-timeout fails it, at scale 1. */
export const TEST_FLOOR_MS = 15000;
/** The least time a test file may take before its process is killed, at scale 1. */
export const FILE_FLOOR_MS = 30000;
/** How long before Stryker's timeout the command's deadline falls. */
export const DEADLINE_MARGIN_MS = 5000;
/** A file is not started with less than this left before the deadline: the command stops instead. */
export const MIN_START_MS = 1000;
/** The environment variable through which Stryker's command runner names the active mutant. */
export const ACTIVE_MUTANT_ENV = "__STRYKER_ACTIVE_MUTANT__";
/** The environment variable that names the dry-run record of a Stryker run. */
export const DRY_RUN_FILE_ENV = "MUTATION_DRY_RUN_FILE";

/**
 * Stryker's timeout settings from the text of stryker.config.json: { factor, ms }. They must leave a
 * file at the floor its full bound before the deadline at scale 1: timeoutMS at least the file
 * floor plus the margin, and timeoutFactor at least 1. Throws on anything else.
 */
export function readTimeouts(text) {
  const config = JSON.parse(text);
  const factor = config?.timeoutFactor;
  const ms = config?.timeoutMS;
  if (typeof factor !== "number" || !Number.isFinite(factor) || factor < 1) throw new Error(`timeoutFactor must be a number of at least 1, not ${JSON.stringify(factor)}`);
  if (!Number.isInteger(ms) || ms < FILE_FLOOR_MS + DEADLINE_MARGIN_MS) throw new Error(`timeoutMS must be a whole number of at least ${FILE_FLOOR_MS + DEADLINE_MARGIN_MS}, not ${JSON.stringify(ms)}`);
  return { factor, ms };
}

/**
 * The timeout settings Stryker is given for a run at `scale`, which the deadline is computed from:
 * { factor, ms }, with ms rounded up, so that Stryker's timeout is never below what the deadline
 * assumes.
 */
export function strykerTimeouts(timeouts, scale) {
  return { factor: timeouts.factor * scale, ms: Math.ceil(timeouts.ms * scale) };
}

/**
 * The bounds of a file at `scale`: { testMs, fileMs }. With its dry-run time `dryMs`, each is
 * scale × max(floor, factor × dryMs); without one, the floor times the scale.
 */
export function fileBounds({ scale, factor, dryMs }) {
  const relative = dryMs === undefined ? 0 : factor * dryMs;
  return { testMs: Math.ceil(scale * Math.max(TEST_FLOOR_MS, relative)), fileMs: Math.ceil(scale * Math.max(FILE_FLOOR_MS, relative)) };
}

/** The least scale of the bounds of the dry run that records each file's time (`dryRunScale`). */
export const DRY_RUN_SCALE = 4;

/**
 * The scale of the bounds of the dry run that records each file's time, for mutant runs at `scale`:
 * at least DRY_RUN_SCALE. That dry run measures the original code, which passes whatever room the
 * mutant runs get, so its bounds only catch a hang, which fails the shard either way; a wide bound
 * lets it measure a slow runner, where the floors alone would stop a file the instrumented code
 * slows past them.
 */
export function dryRunScale(scale) {
  return Math.max(DRY_RUN_SCALE, scale);
}

/**
 * The command's deadline in a mutant run, in milliseconds from its start: Stryker's timeout for the
 * dry run's time `totalMs`, as `strykerTimeouts` gives it, less the margin.
 */
export function commandDeadline(stryker, totalMs) {
  return stryker.factor * totalMs + stryker.ms - DEADLINE_MARGIN_MS;
}

// The shard deadline. A shard job ends at its time limit, which counts from the job's start, and
// nothing else bounded its mutant runs as a whole: sixty-four reruns at four times the room, four
// at once, could pass it, and the job then died without naming why. So the job records when it
// started, as its first step, and each Stryker step gives its test command MUTATION_RUN_DEADLINE,
// the job's start plus its limit less a reserve for GitHub's job setup, which comes before the
// stamp, and for what follows the last mutant run (.github/workflows/mutation.yml). A mutant run
// starts its test files only when its own deadline, counted from now, plus the margin ends by that
// deadline: `fitsDeadline`. The command stops its files by its own deadline, which so falls at
// least the margin before the shard's, at any concurrency. That sum is a lower bound of Stryker's
// timeout for the run, not its hard cap: Stryker counts from its spawn, before `now`, and adds its
// own overhead, so its kill, a backstop, can come later by the timeout factor times the command's
// start-up and that overhead, tens of milliseconds times the factor on GitHub's runners, which the
// reserve covers. One that cannot fit runs nothing and stops with the verdict `budget`. Rules:
// `mutation-triage-and-sharding` in docs/design-review.md.

/** The environment variable that gives a mutant run its shard's deadline, in ms since the epoch. */
export const RUN_DEADLINE_ENV = "MUTATION_RUN_DEADLINE";
/** How far ahead a deadline may lie: GitHub's longest job, so that a unit error is refused. */
export const MAX_DEADLINE_AHEAD_MS = 360 * 60000;
/** The stop of a mutant run that its shard's deadline left unstarted. */
export const BUDGET_STOP = Object.freeze({ kind: "budget", file: "-", test: null });

/**
 * MUTATION_RUN_DEADLINE as a deadline, at `now` (ms since the epoch): null when it is unset or empty,
 * which sets none, as in a run by hand; else a whole number of milliseconds no more than
 * MAX_DEADLINE_AHEAD_MS after `now`. Undefined for any other value, which the test command refuses.
 * A deadline already past is a deadline, which no mutant run fits.
 */
export function parseRunDeadline(value, now) {
  if (value === undefined || value === "") return null;
  if (typeof value !== "string" || !/^(0|[1-9][0-9]*)$/.test(value)) return undefined;
  const deadline = Number(value);
  return Number.isSafeInteger(deadline) && deadline <= now + MAX_DEADLINE_AHEAD_MS ? deadline : undefined;
}

/**
 * Whether a mutant run that starts at `now` fits `deadline`: whether its own deadline for the dry
 * run's time `totalMs` plus the margin, a lower bound of Stryker's timeout for it, ends by then.
 */
export function fitsDeadline(now, stryker, totalMs, deadline) {
  return now + commandDeadline(stryker, totalMs) + DEADLINE_MARGIN_MS <= deadline;
}

/**
 * The time a shard had left at the end of its mutant runs, from the text of time-left.json that
 * its keep step writes: { left, reserve }, the seconds left before the job's time limit and the
 * reserve, in seconds, the deadline kept back from it; null when it cannot be read. Never throws.
 */
export function parseTimeLeft(text) {
  let record;
  try {
    record = JSON.parse(text);
  } catch {
    return null;
  }
  if (record === null || typeof record !== "object" || Array.isArray(record)) return null;
  const { left, reserve } = record;
  return Number.isSafeInteger(left) && Number.isSafeInteger(reserve) && reserve > 0 ? { left, reserve } : null;
}

/**
 * The text of a dry-run record: each test file's time and the command's own, in milliseconds, the
 * factor and scale the mutant runs bound the files with, for the report's margins, and each file's
 * heap peak in bytes, which the dry run that records measures (lib.mjs, "heap cap").
 */
export function formatDryRun(files, totalMs, { factor = null, scale = null, heap = new Map() } = {}) {
  return `${JSON.stringify({ format: 2, total: totalMs, factor, scale, files: Object.fromEntries(files), heap: Object.fromEntries(heap) }, null, 1)}\n`;
}

/**
 * The dry-run record in `text`, for a command that runs `order`: { total, files: Map }. Throws when
 * it is not one, or names other files than `order`, since bounds for other files would be guesses.
 */
export function parseDryRun(text, order) {
  const record = JSON.parse(text);
  const time = (v) => typeof v === "number" && Number.isFinite(v) && v >= 0;
  if (record === null || typeof record !== "object" || record.format !== 2) throw new Error("it is no dry-run record of format 2");
  if (!time(record.total)) throw new Error("its total is no time");
  if (record.files === null || typeof record.files !== "object" || Array.isArray(record.files)) throw new Error("its files are no object");
  const files = new Map(Object.entries(record.files));
  for (const [file, ms] of files) if (!time(ms)) throw new Error(`the time of ${JSON.stringify(file)} is no time`);
  const missing = order.filter((f) => !files.has(f));
  const extra = [...files.keys()].filter((f) => !order.includes(f));
  if (missing.length > 0 || extra.length > 0) throw new Error(`it names other test files than the command runs (missing ${JSON.stringify(missing)}, extra ${JSON.stringify(extra)})`);
  const number = (v) => (typeof v === "number" && Number.isFinite(v) && v > 0 ? v : null);
  return { total: record.total, files, factor: number(record.factor), scale: number(record.scale) };
}

// --------------------------------------------------------------------------------- heap cap
//
// Each test file's process runs with its old generation, the part of V8's heap that holds what
// outlives a few collections, capped at HEAP_CAP_MB (--max-old-space-size), whatever the bound
// scale: how much a file holds does not depend on the runner's speed. Without the cap, V8 sizes the
// heap by the machine's memory, about 4 GB on a 16 GB runner, so four files at once could exhaust
// the runner, and the system's OOM killer would end one of them by SIGKILL, a stop no verdict can
// tell from another. With it, a mutant that allocates without end exhausts its own process's heap
// first, within seconds, and V8 aborts the process with a line of its own, a `heap` stop (`heapExhausted`
// above), which needs no rerun: no runner's speed brings it about. The dry run that records
// measures each file's peak (scripts/mutation/heap-reporter.mjs), and refuses a file whose peak
// passes HEAP_CAP_MB / HEAP_ROOM, or whose peak it cannot read: so every mutant run has room for
// HEAP_ROOM times what the original code held at most, as the time floors leave room for four times
// the slowest file seen. The cap is tied to the runner's memory: the mutation workflow's
// concurrency times the cap and HEAP_OVERHEAD_MB stays within half of RUNNER_MEMORY_MB, which
// scripts/mutation/bounds.test.mjs checks against the workflow. Rules: `mutation-triage-and-sharding`
// in docs/design-review.md.

/** The size of each test file's old generation, in MiB: run-tests' --max-old-space-size. */
export const HEAP_CAP_MB = 1024;
/** How many times a file's dry-run peak its old generation has room for under the cap. */
export const HEAP_ROOM = 4;
/** The most bytes a file's old generation may hold at its peak in the dry run that records. */
export const HEAP_PEAK_LIMIT = (HEAP_CAP_MB / HEAP_ROOM) * 2 ** 20;
/**
 * What a test file's process holds beside its old generation, in MiB: the young generation, which
 * V8 sizes from the cap (192 MiB at 1024 on Node 24), code outside the heap, and Node itself.
 */
export const HEAP_OVERHEAD_MB = 512;
/** The memory of a standard GitHub-hosted Linux runner of a public repository, in MiB. */
export const RUNNER_MEMORY_MB = 16384;

/** The peak in the line a heap reporter wrote, in bytes: a whole number of at least 0, or undefined. */
export function parseHeapPeak(text) {
  let record;
  try {
    record = JSON.parse(String(text ?? "").trim());
  } catch {
    return undefined;
  }
  const peak = record?.peak;
  return Number.isSafeInteger(peak) && peak >= 0 ? peak : undefined;
}

/** Bytes as MiB, with one decimal. */
export const mib = (bytes) => (bytes / 2 ** 20).toFixed(1);

// ----------------------------------------------------------------------------------- margins
//
// How close each mutant run came to its bounds, which no up-front measurement can show: a runner's
// speed drifts after the dry run that set them. When MUTATION_RATIO_FILE names a file, each mutant
// run that has a dry-run record appends one line on every exit: the files that passed, the largest
// ratio of a passed file's time to its dry-run time among the files whose bound is relative, that
// file, and the ratio of the command's time to the dry run's. A file's bound is relative when the
// factor times its dry-run time passes the test floor: a file at both floors has a room of the floor
// over its dry-run time, far more than the factor, so its ratio says nothing of the margin, while
// the command's deadline is always relative. A run that no test stops, a survivor's, is the slowest
// a mutant that ends can be, so the largest ratios measure four mutants at once and the drift on the
// shard's own code. The report tabulates them by shard and warns when either passes half the room,
// a margin below 2; the record feeds only that warning, so a line it cannot read is skipped and
// counted, never fatal.

/** The environment variable that names the ratio record of a Stryker run. */
export const RATIO_FILE_ENV = "MUTATION_RATIO_FILE";

/** A ratio rounded to three decimals, or null. */
const ratio = (n, d) => (d > 0 && Number.isFinite(n) ? Math.round((1000 * n) / d) / 1000 : null);

/**
 * The line a mutant run appends to the ratio record: `passed` maps each file that passed to its
 * time, `dry` is the dry-run record, `elapsedMs` the command's time, and `factor` the timeout
 * factor its files are bound with; the largest ratio is taken over the files whose bound is relative.
 */
export function formatRatio(passed, dry, elapsedMs, factor) {
  let max = null;
  let file = null;
  for (const [f, ms] of passed) {
    const dryMs = dry.files.get(f);
    if (!(factor * dryMs > TEST_FLOOR_MS)) continue;
    const r = ratio(ms, dryMs);
    if (r !== null && (max === null || r > max)) [max, file] = [r, f];
  }
  return `${JSON.stringify({ passed: passed.size, max, file, elapsed: ratio(elapsedMs, dry.total) })}\n`;
}

/**
 * The lines of a ratio record: { runs, skipped }, `skipped` counting the lines that do not read as
 * one, such as a line a killed run left torn. Never throws.
 */
export function parseRatios(text) {
  const runs = [];
  let skipped = 0;
  const ratioOrNull = (v) => v === null || (typeof v === "number" && Number.isFinite(v) && v >= 0);
  for (const line of String(text ?? "").split(/\r?\n/)) {
    if (line.trim() === "") continue;
    let run;
    try {
      run = JSON.parse(line);
    } catch {
      skipped += 1;
      continue;
    }
    const ok =
      run !== null &&
      typeof run === "object" &&
      Number.isInteger(run.passed) &&
      run.passed >= 0 &&
      ratioOrNull(run.max) &&
      (run.file === null || typeof run.file === "string") &&
      ratioOrNull(run.elapsed);
    if (ok) runs.push(run);
    else skipped += 1;
  }
  return { runs, skipped };
}

/**
 * The margins of one Stryker run of a shard, from its dry-run record (or undefined) and its ratio
 * record's text (or undefined): the dry run's time, its slowest file with that file's bound, the
 * largest ratios with the file of the first, the count of runs and of skipped lines, the room of its
 * bounds, the factor times the scale (1 when the record names none), which a file above its floor
 * gets over its dry-run time, whether a ratio passed half that room, and the largest heap peak of a
 * file in the dry run with that file. Never throws: a record it cannot read leaves its fields null.
 */
export function margins(dryText, ratioText) {
  let dry;
  try {
    dry = dryText === undefined ? undefined : JSON.parse(dryText);
  } catch {
    dry = undefined;
  }
  const valid = dry !== null && typeof dry === "object" && typeof dry?.total === "number" && dry.files !== null && typeof dry.files === "object";
  const factor = valid && typeof dry.factor === "number" && dry.factor > 0 ? dry.factor : null;
  const scale = valid && typeof dry.scale === "number" && dry.scale > 0 ? dry.scale : null;
  let slowest = null;
  if (valid) {
    for (const [file, ms] of Object.entries(dry.files)) {
      if (typeof ms === "number" && (slowest === null || ms > slowest.dryMs)) slowest = { file, dryMs: ms };
    }
    if (slowest && factor !== null && scale !== null) slowest.fileMs = fileBounds({ scale, factor, dryMs: slowest.dryMs }).fileMs;
  }
  let heap = null;
  if (valid && dry.heap !== null && typeof dry.heap === "object") {
    for (const [file, peak] of Object.entries(dry.heap)) {
      if (typeof peak === "number" && Number.isFinite(peak) && (heap === null || peak > heap.peak)) heap = { peak, file };
    }
  }
  const { runs, skipped } = parseRatios(ratioText);
  let max = null;
  let maxElapsed = null;
  for (const run of runs) {
    if (run.max !== null && (max === null || run.max > max.ratio)) max = { ratio: run.max, file: run.file };
    if (run.elapsed !== null && (maxElapsed === null || run.elapsed > maxElapsed)) maxElapsed = run.elapsed;
  }
  const room = factor === null ? null : factor * (scale ?? 1);
  const tight = room !== null && ((max !== null && max.ratio > room / 2) || (maxElapsed !== null && maxElapsed > room / 2));
  return { totalMs: valid ? dry.total : null, factor, scale, room, slowest, max, maxElapsed, heap, runs: runs.length, skipped, tight };
}

/** One line of the margins of a Stryker run, as the report's log and summary print it. */
export function formatMargins(label, m) {
  const s = (ms) => `${(ms / 1000).toFixed(1)} s`;
  if (m.totalMs === null) return `${label}: no dry-run record`;
  const slowest = m.slowest === null ? "no file" : `slowest ${m.slowest.file} ${s(m.slowest.dryMs)} -> bound ${m.slowest.fileMs === undefined ? "?" : s(m.slowest.fileMs)}`;
  const max = m.max === null ? "max t/d -" : `max t/d ${m.max.ratio} (${m.max.file})`;
  const skipped = m.skipped > 0 ? `, ${m.skipped} line(s) skipped` : "";
  const heap = m.heap === null || m.heap === undefined ? "heap -" : `heap ${mib(m.heap.peak)}/${mib(HEAP_PEAK_LIMIT)} MiB (${m.heap.file})`;
  return `${label}: D ${s(m.totalMs)}, ${slowest}, ${max}, max elapsed/D ${m.maxElapsed ?? "-"}, factor ${m.factor ?? "?"}, scale ${m.scale ?? "?"}, ${heap}, ${m.runs} run(s)${skipped}`;
}

// ------------------------------------------------------------------------------ confirmation
//
// A kill whose only evidence is elapsed time is rerun before it counts (mutation-triage-and-sharding
// in docs/design-review.md): right after a shard's own Stryker run, the shard runs Stryker again on
// the mutants Stryker reported Killed whose stop verdict is `test-time`, `file-time` or
// `unclassified`, with run-tests' bounds and Stryker's timeout CONFIRM_FACTOR times wider than the
// first pass had, in a run that places only them, so that what slowed the first pass, a share of
// placed mutants or a slow stretch of the runner, is gone. Named mutants go first: a precise
// equivalence comment is a claim on record. The rerun places every mutant at the location of each
// selected one, and at the locations between two selected ones where one lies within the other; the
// report takes the selected mutants' outcomes from it and checks that it holds exactly those and
// the extras, and recomputes the selection itself rather than reading the shard's.

/** How much wider the rerun's bounds and timeout are than the first pass's. */
export const CONFIRM_FACTOR = 4;
/** The most mutants a shard reruns; the rest stay unconfirmed, which fails the run. */
export const CONFIRM_LIMIT = 64;
/** The largest first-pass scale, at which the rerun's scale reaches MAX_BOUND_SCALE. */
export const MAX_FIRST_SCALE = MAX_BOUND_SCALE / CONFIRM_FACTOR;
/** The stop verdicts of a Killed mutant that a rerun confirms. */
export const RERUN_KINDS = ["test-time", "file-time", "unclassified"];
/**
 * The stop verdicts that count a Killed mutant as caught in either pass: a failure that counts as
 * evidence, and an exhausted heap. Together with RERUN_KINDS and UNRUN_KINDS they are STOP_KINDS,
 * each once.
 */
export const CAUGHT_KINDS = ["assertion", "heap"];
/** The stop verdicts of a mutant run that ran no test: neither caught nor rerun, so Unconfirmed. */
export const UNRUN_KINDS = ["budget"];

/**
 * The first pass's scale from a test dispatch's input: 1 when empty, else a number above 0 and at
 * most MAX_FIRST_SCALE, so that the rerun's scale stays one run-tests takes. Undefined otherwise.
 */
export function parseFirstScale(value) {
  const scale = parseBoundScale(value);
  return scale !== undefined && scale <= MAX_FIRST_SCALE ? scale : undefined;
}

/** The rerun's scale for a first pass at `scale`: four times the larger of it and 1. */
export function confirmScale(scale) {
  return CONFIRM_FACTOR * Math.max(1, scale);
}

/**
 * Why the dry-run record a shard's rerun left, `text` (undefined: none), does not show the room the
 * rerun was to have, or null when it does: it must read as a record and name `scale`, the plan's
 * rerun scale, and `factor`, the configured timeout factor, which run-tests took the rerun's bounds
 * from. A second stop on time counts as caught only at that room: a rerun at less could stop a
 * slow survivor on time again. Default-deny: a record without a scale or a factor shows no room.
 */
export function rerunRoomProblem(text, { scale, factor }) {
  if (text === undefined) return "left no dry-run record";
  const m = margins(text, undefined);
  if (m.totalMs === null) return "left a dry-run record that cannot be read";
  if (m.scale !== scale) return `ran at scale ${m.scale}, not the plan's rerun scale ${scale}`;
  if (m.factor !== factor) return `ran with factor ${m.factor}, not the configured factor ${factor}`;
  return null;
}

/**
 * The first-pass stop of a Stryker result ({ status, stop }, `stop` read by stopOf) that a rerun is
 * to confirm, or null.
 */
export function rerunStop(result) {
  if (result?.status !== "Killed") return null;
  const stop = result.stop;
  return stop && RERUN_KINDS.includes(stop.kind) ? stop : null;
}

const bySource = (a, b) => a.file.localeCompare(b.file) || a.sl - b.sl || a.sc - b.sc || a.el - b.el || a.ec - b.ec;
const byIdentity = (a, b) => bySource(a, b) || a.mutator.localeCompare(b.mutator) || String(a.replacement).localeCompare(String(b.replacement));

/**
 * The rerun of shard `shard` of `plan` (plan.json), from `results`, a Map from each mutant's key to
 * its first-pass result ({ status, stop }, `stop` read by stopOf): { selected, over, extras, share }.
 * - selected: the planned mutants of the shard that a rerun confirms, grouped by location, the
 *   groups that hold a named mutant first, then in source order, as many whole groups as `limit`
 *   holds;
 * - over: the rest of them, past the limit, which stay unconfirmed;
 * - extras: every other planned mutant the rerun places, of any shard: those whose location lies
 *   within a selected location and holds one;
 * - share: the rerun's share for the shard ignorer, whose ranges and kept locations are the selected
 *   locations, with no unit, so that it places exactly the selected mutants and the extras.
 */
export function confirmationShare(plan, shard, results, limit = CONFIRM_LIMIT) {
  const named = new Set((plan.equivalent ?? []).map(mutantKey));
  const groups = new Map();
  for (const m of plan.mutants) {
    if (m.shard !== shard || rerunStop(results.get(mutantKey(m))) === null) continue;
    groups.set(locKey(m), [...(groups.get(locKey(m)) ?? []), m]);
  }
  const ordered = [...groups.values()]
    .map((list) => ({ list: [...list].sort(byIdentity), named: list.some((m) => named.has(mutantKey(m))) }))
    .sort((a, b) => Number(b.named) - Number(a.named) || bySource(a.list[0], b.list[0]));
  const selected = [];
  const over = [];
  for (const g of ordered) {
    if (over.length === 0 && selected.length + g.list.length <= limit) selected.push(...g.list);
    else over.push(...g.list);
  }
  const locations = [...new Map(selected.map((m) => [locKey(m), { file: m.file, sl: m.sl, sc: m.sc, el: m.el, ec: m.ec }])).values()].sort(bySource);
  const chosen = new Set(selected.map(mutantKey));
  const extras = plan.mutants
    .filter((m) => !chosen.has(mutantKey(m)))
    .filter((m) => locations.some((l) => l.file === m.file && within(m, l)) && locations.some((l) => l.file === m.file && within(l, m)))
    .sort(byIdentity);
  const keys = locations.map(locKey);
  return { selected, over, extras, share: { shard, mutate: keys, keep: keys, units: [] } };
}
