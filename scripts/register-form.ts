// The register's form, spec-graph's configuration, and the agreement of the two readers of the register
// ([[release-blockers-defined]], [[release-blockers-strict]]).
//
// spec-graph decides which register rows block a release: scripts/release-gate.ts runs
// `spec-graph check --release V` with the rules unmet-release-target and malformed-release-target forced
// to error. This script holds what that decision rests on, in three checks.
//
// - The configuration. .spec-graph.json must equal SPEC_GRAPH_CONFIG as JSON: the same type at every
//   node, the same keys, arrays in order. It is read as UTF-8 with no byte order mark. So no key can
//   change what spec-graph decides: its severities, the statuses that close a row, `untargeted`, or a
//   key not yet invented.
// - The form. Each register file of the literal is read only in a canonical form of GitHub Flavored
//   Markdown, in which this script reads what GitHub renders. A line outside it, a key cell that names
//   nothing, a status cell outside the grammar `<word>` or `<word> (before vX.Y.Z)` of an open row, and
//   a `(before` that is no row's target and is not quoted in a code span of another cell or in a fence,
//   is a warning naming its line.
// - The agreement. spec-graph's JSON report must hold the contract it was written against, and its
//   reading of each register (the count of its rows and of each status, the open rows with their targets,
//   the rows by target and the untargeted rows) must equal this script's reading, row for row and field
//   for field. Its account of the registers must leave no register unread and no line of a table uncounted.
//
//   node scripts/register-form.ts   runs `spec-graph check --format json` itself and checks all three
//
// It exits 0 when all three hold; 1 on a warning of the form or a value the two readers read apart;
// 2 on a configuration other than the literal, a register file that is missing, not valid UTF-8 or
// with no register row, a report outside the contract, a run of spec-graph that did not finish with
// 0 or 1, or any argument. The gate runs the same checks in process, on its own run of spec-graph.

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export interface Version {
  readonly major: number;
  readonly minor: number;
  readonly patch: number;
}

export interface RegisterRow {
  readonly file: string;
  readonly line: number;
  readonly key: string;
  /** The status cell as spec-graph reads it: link labels, no code or emphasis marks, one line. */
  readonly rawStatus: string;
  /** The word the status opens with, in lower case, as spec-graph's `statusWord` reads it. */
  readonly status: string;
  readonly target: Version | undefined;
  /** The cell writes a target that does not follow the pattern, not directly after the status word, or after another. */
  readonly malformedTarget: boolean;
  /** The key cell names nothing, after its anchor or without one, so the row cannot be named. */
  readonly malformedKey: boolean;
}

export interface Warning {
  readonly file: string;
  readonly line: number;
  readonly key: string;
  readonly message: string;
}

export interface Ledger {
  readonly rows: readonly RegisterRow[];
  readonly warnings: readonly Warning[];
}

export interface RegisterConfig {
  readonly files: readonly string[];
  /** Every status word of the registers. */
  readonly words: ReadonlySet<string>;
  readonly closing: ReadonlySet<string>;
}

/** spec-graph's numbers of a version: no leading zero. */
const NUMBER = "(0|[1-9][0-9]*)";
/** A target written directly after the status word, in the agreed form, as spec-graph reads one. */
const TARGET = new RegExp(`^\\s*\\(\\s*before\\s+v${NUMBER}\\.${NUMBER}\\.${NUMBER}\\s*\\)`, "i");
/** A target written directly after the status word, in any form: spec-graph's trigger, with \s. */
const TARGET_ATTEMPT = /^\s*\(\s*before(?!\p{L})[^)]*\)?/iu;
/** A target anywhere in a text, by the same trigger. */
const TARGET_ANYWHERE = /\(\s*before(?!\p{L})/iu;
/** Every target-like text of a line, by the same trigger. */
const TRIGGER = /\(\s*before(?!\p{L})/giu;
/** The status cell of an open row, exactly: its word, or its word and one target. */
const OPEN_STATUS = new RegExp(`^([a-z]+)(?: \\(before v${NUMBER}\\.${NUMBER}\\.${NUMBER}\\))?$`);
const EMPTY_CELL = /^(?:-+|—|–|n\/?a|none|nil|tbd|\.)$/i;
const NAMES = /[\p{L}\p{N}]/u;
const LINK = /!?\[([^\]]*)\]\(([^)]*)\)/g;
const GLOB = /[*?[\]{}]/;

// The canonical form of a register file ([[release-blockers-defined]]): the only lines it reads.
/** The one header row of a register table. */
const HEADER_ROW = "| Key | Problem | Resolution | Status |";
/** Its delimiter row: four cells of hyphens, each with an optional colon at either end. */
const DELIMITER_ROW = /^\|(?: *:?-+:? *\|){4}$/;
/**
 * A fence opener at the start of a line: three backticks or tildes, alone or followed by `ts`. Other info strings, such as
 * `math` or `mermaid`, GitHub renders as math or diagrams, not as code.
 */
const FENCE_OPENER = /^(```|~~~)(ts)?$/;
/** A blank line, as CommonMark reads one: spaces and tabs only. */
const BLANK = /^[ \t]*$/;
/**
 * The grammar of a GFM table's delimiter row, by cmark-gfm's `table_start`: cells of dashes, each with an optional colon at either
 * end, split by pipes, with or without a pipe at either end, in its table spaces (space, tab, vertical tab, form feed), at any
 * indentation. It holds every line GFM reads as a delimiter row and more: GFM reads one only under a paragraph line of as many
 * cells, and not where a setext underline or an indentation of four spaces or more takes the line first. GFM opens a table only at
 * a line of it, so no line of a register file outside fences, after any block-quote markers, is of it, but a register table's own
 * and the `---` lines of front matter.
 */
const GFM_DELIMITER_ROW = /^[ \t\v\f]*\|?(?:[ \t\v\f]*:?-+:?[ \t\v\f]*\|)*[ \t\v\f]*:?-+:?[ \t\v\f]*\|?[ \t\v\f]*$/;
/**
 * A plain link, the only link form a register file holds: `[text](destination)`, its text plain or code spans, its destination
 * free of spaces, parentheses, angle brackets, quotes, backslashes and backticks. In it the parser and GitHub read the same code
 * spans; in any other link form, a title, a reference or a definition, they may not.
 */
const PLAIN_LINK = /\[(?:[^[\]\\`]|`[^`]*`)*\]\([^\s()<>`\\"']*\)/g;
/**
 * What remains of a link once the plain links are taken out: an inline link of another form, or a full or collapsed reference.
 * A shortcut reference resolves only to a definition, and no line holds one (`]:`), so none is left to find.
 */
const OTHER_LINK = /\]\(|\]\[/;
/**
 * An autolink: a web address or an email address that GitHub links bare, or one in angle brackets. Each is a link of another
 * form than `[text](destination)`, and binds tighter than a code span, so the parser and GitHub may read its backticks apart.
 */
const AUTOLINK = /[A-Za-z][A-Za-z0-9+.-]*:\/\/|www\.|[A-Za-z0-9._+-]@[A-Za-z0-9-]|<[A-Za-z0-9.!#$%&'*+\/=?^_`{|}~-]+@|<[A-Za-z][A-Za-z0-9+.-]{1,31}:/i;
/** The block-quote markers a line opens with, which GitHub reads as the container of what follows them. */
const QUOTE_MARKERS = /^(?:[ \t]*>[ \t]?)+/;
/** A control character but the tab, C0 or C1: a form feed or vertical tab is a space to GitHub's tables, and the rest render as nothing. */
const CONTROL = /[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]/;
/** A link destination, and the marks of emphasis, code, escapes and link labels, which GitHub does not show as text. */
const UNSHOWN = /\]\([^)]*\)|[*_~`\\[\]]/g;
/** An ATX heading at the start of a line. */
const HEADING = /^#{1,6} \S/;
/** A line of front matter: one of the three keys GitHub shows, and a plain value of letters, digits, spaces and `.,'-`. */
const FRONT_MATTER_LINE = /^(title|status|date): [\p{L}\p{N}][\p{L}\p{N} .,'-]*$/u;
/** The start of an HTML tag, comment or declaration. */
const HTML = /<[A-Za-z/!?]/;
/** A character reference, which GitHub renders as the character it names. */
const CHARACTER_REFERENCE = /&#?[A-Za-z0-9]+;/;
/** A format or default-ignorable character, which renders as nothing. */
export const IGNORABLE = /[\p{Cf}\p{Default_Ignorable_Code_Point}]/u;
/** The one HTML a register file holds: the anchor that opens a row's key cell, before the same key in backticks. */
const KEY_ANCHOR = /^\| <a id="([^"<>]*)"><\/a>`([^`]*)` \|/;
/** Default status words and closing statuses, those of .spec-graph.json today, for a parse given none. */
const STATUS_WORDS: ReadonlySet<string> = new Set(["open", "proposed", "decided", "done", "superseded"]);
const CLOSING_WORDS: ReadonlySet<string> = new Set(["done", "superseded"]);

/** spec-graph's `statusWord`: the word a status opens with, cut at whitespace, `:`, `;`, `,` or `(`. */
export function statusWord(rawStatus: string): string {
  return (rawStatus.trim().split(/[\s:;,(]/)[0] ?? "").toLowerCase();
}

/**
 * A key cell's text without the anchor it may open with, as spec-graph 0.28.0's `leadingAnchor`
 * reads it: an empty element closed by its own end tag at the start of the cell, carrying an `id`,
 * or a `name` on an `<a>`, as in `<a id="k"></a>` before `k` in backticks. GitHub and Forgejo give
 * a table row no anchor, so the ledger writes one into each row's key cell, and the key is what the
 * cell shows. Any other cell is its text as it was.
 */
export function keyText(cell: string): string {
  const element = LEADING_EMPTY_ELEMENT.exec(cell);
  if (element === null) return cell;
  const tag = element[1]!.toLowerCase();
  for (const attribute of (element[2] ?? "").matchAll(ANCHOR_ATTRIBUTE)) {
    if (attribute[1]!.toLowerCase() === "name" && tag !== "a") continue;
    return cell.slice(element[0].length).trim();
  }
  return cell;
}

/** An empty element at the start of a cell, its end tag named as its start tag is. */
const LEADING_EMPTY_ELEMENT = /^<([A-Za-z][\w-]*)(\s[^<>]*)><\/\1>/i;
/** An `id` or `name` attribute of a tag, quoted either way or not at all. */
const ANCHOR_ATTRIBUTE = /\s(id|name)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/gi;

/** A cell's text as spec-graph reads it: link labels rather than links, no `*_~` or code marks. */
export function flatCell(text: string): string {
  return text.replace(LINK, "$1").replace(/[`*_~]/g, "").replace(/\s+/g, " ").trim();
}

/** A line's pipes that split it as spec-graph splits it, and its code spans: one scan, so the two agree. */
function scan(line: string): { bounds: number[]; code: [number, number][] } {
  const bounds: number[] = [];
  const code: [number, number][] = [];
  let i = 0;
  while (i < line.length) {
    const ch = line[i];
    if (ch === "\\") {
      i += 2;
    } else if (ch === "`") {
      const n = runOf(line, i);
      const close = closingRun(line, i + n, n);
      if (close !== -1) code.push([i, close + n]);
      i = close === -1 ? i + n : close + n;
    } else {
      if (ch === "|") bounds.push(i);
      i += 1;
    }
  }
  return { bounds, code };
}

/** The cells of a line between the given pipes, each with its span; a pipe opening or closing the line is a border. */
function cellsAt(line: string, pipes: readonly number[]): { text: string; start: number; end: number }[] {
  if (pipes.length === 0) return [];
  const bounds = [...pipes];
  const cells: { text: string; start: number; end: number }[] = [];
  let cursor = line.slice(0, bounds[0]).trim() === "" ? (bounds.shift() as number) + 1 : 0;
  for (const bound of bounds) {
    cells.push({ text: line.slice(cursor, bound).trim(), start: cursor, end: bound });
    cursor = bound + 1;
  }
  const rest = line.slice(cursor).trim();
  if (rest.length > 0) cells.push({ text: rest, start: cursor, end: line.length });
  return cells;
}

/**
 * Splits a table line into cells at its unescaped pipes, as spec-graph does: a pipe inside a code
 * span or after a backslash is content, and a pipe opening or closing the line is a border. A line
 * with no such pipe has no cells.
 */
export function splitRow(line: string): string[] {
  return cellsAt(line, scan(line).bounds).map((cell) => cell.text);
}

/**
 * The pipes of a line not escaped by a backslash, inside code spans too: a superset of the pipes GitHub splits a table row at,
 * since GitHub takes a pipe after any backslash as escaped and this takes one after an even run as not.
 */
function unescapedPipes(line: string): number[] {
  const pipes: number[] = [];
  for (let i = 0; i < line.length; i += 1) {
    if (line[i] !== "|") continue;
    let backslashes = 0;
    while (line[i - 1 - backslashes] === "\\") backslashes += 1;
    if (backslashes % 2 === 0) pipes.push(i);
  }
  return pipes;
}

function runOf(line: string, at: number): number {
  let end = at;
  while (line[end] === "`") end += 1;
  return end - at;
}

/** The start of the next run of exactly `n` backticks from `from`, or -1. */
function closingRun(line: string, from: number, n: number): number {
  let j = from;
  while (j < line.length) {
    if (line[j] === "`") {
      const m = runOf(line, j);
      if (m === n) return j;
      j += m;
    } else {
      j += 1;
    }
  }
  return -1;
}

/** The target written directly after the status word in the agreed form, and the text after it; undefined where there is none. */
function targetMatch(rawStatus: string): { match: RegExpExecArray; rest: string } | undefined {
  const word = rawStatus.trim().split(/[\s:;,(]/)[0] ?? "";
  const rest = rawStatus.trim().slice(word.length);
  const match = TARGET.exec(rest);
  return match === null ? undefined : { match, rest };
}

/** Reads the release target that the status word may carry; a warning where it is malformed. */
function readTarget(rawStatus: string): { target: Version | undefined; problem: string | undefined } {
  const word = rawStatus.trim().split(/[\s:;,(]/)[0] ?? "";
  const rest = rawStatus.trim().slice(word.length);
  const found = targetMatch(rawStatus);
  if (found !== undefined) {
    const m = found.match;
    // spec-graph reads a second target as malformed-release-target; so does this, and fails closed on it.
    if (TARGET_ANYWHERE.test(rest.slice(m[0].length))) {
      return {
        target: undefined,
        problem: `a second release target follows "${m[0].trim()}": a row names one release; register-form refuses it, so verify and the release gate fail`,
      };
    }
    return { target: { major: Number(m[1]), minor: Number(m[2]), patch: Number(m[3]) }, problem: undefined };
  }
  const attempt = TARGET_ATTEMPT.exec(rest);
  if (attempt !== null) {
    return {
      target: undefined,
      problem: `malformed release target "${attempt[0].trim()}": write "(before vX.Y.Z)" with the leading v and all three numbers; register-form refuses it, so verify and the release gate fail`,
    };
  }
  if (TARGET_ANYWHERE.test(rest)) {
    return {
      target: undefined,
      problem: `a release target must follow the status word directly, as in "decided (before vX.Y.Z)"; register-form refuses it, so verify and the release gate fail`,
    };
  }
  return { target: undefined, problem: undefined };
}

/** A row's target as this script read it: the three numbers between `v` and `)`, as written; undefined where it has none. */
export function targetText(row: RegisterRow): string | undefined {
  if (row.target === undefined) return undefined;
  const found = targetMatch(row.rawStatus);
  return found === undefined ? undefined : `${found.match[1]}.${found.match[2]}.${found.match[3]}`;
}

/**
 * The rows of the register tables of one Markdown file, read in the canonical form only
 * ([[release-blockers-defined]]): front matter of the three keys at its top; blank lines; ATX
 * headings; fences opened and closed by three backticks or tildes at the start of a line; register
 * tables of the one header row, each row split at the same pipes by spec-graph and by GitHub, the
 * table ending at a blank line; and any other line, with no pipe and no fence-like run. Every line
 * outside that form, every key cell that names nothing, every status cell outside the grammar and
 * every target-like `(before` that is no row's target and not quoted is a warning naming its line.
 * `words` are the status words of .spec-graph.json, `closing` those that close a row.
 */
export function parseRegister(
  text: string,
  file: string,
  words: ReadonlySet<string> = STATUS_WORDS,
  closing: ReadonlySet<string> = CLOSING_WORDS,
): Ledger {
  const rows: RegisterRow[] = [];
  const warnings: Warning[] = [];
  const finding = (index: number, message: string, key = `(line ${index + 1})`): void => {
    warnings.push({ file, line: index + 1, key, message });
  };
  // Lines end at LF or CRLF; a CR left in a line is a lone CR, which GitHub reads as a line end.
  const lines = text.split("\n").map((line) => (line.endsWith("\r") ? line.slice(0, -1) : line));
  const fenced = new Set<number>();
  // The only lines of the delimiter-row grammar a register file may hold outside fences: each register table's own, under its
  // header, and the --- lines of front matter.
  const delimiters = new Set<number>();
  // Bans on every line outside fences: HTML but the key anchor, character references, and target-like text outside a row.
  const banned = (index: number, line: string): void => {
    if (HTML.test(line)) finding(index, "holds HTML; a register file holds none but the anchor that opens a row's key cell");
    if (CHARACTER_REFERENCE.test(line)) finding(index, "holds a character reference, which GitHub renders as the character it names; write the character");
    if (line.includes("$")) finding(index, "holds a $, which GitHub may render as math");
    // Every link and footnote definition holds ]: right after its label, wherever the label starts; refused even in code spans.
    if (line.includes("]:")) finding(index, "holds ]:, which closes the label of a link or footnote definition; a register file holds none");
    if (line.includes("![")) finding(index, "holds ![, which GitHub renders as an image; a register file holds none");
    const others = line.replace(PLAIN_LINK, "");
    if (OTHER_LINK.test(others) || AUTOLINK.test(others)) {
      finding(index, "holds a link that is not [text](destination) with a plain destination, which GitHub may read apart from the parser");
    }
  };
  const unquoted = (index: number, line: string): void => {
    if (TRIGGER.test(line)) finding(index, 'holds a "(before" outside a row: a release target is written in a row\'s status cell, and quoted elsewhere only in a fence');
    TRIGGER.lastIndex = 0;
  };
  const prose = (index: number, line: string, why: string): void => {
    finding(index, why);
    banned(index, line);
    unquoted(index, line);
  };

  let i = 0;
  if (lines[0] !== "---" && /^(?:---|\+\+\+)/.test(lines[0] ?? "")) finding(0, "may open front matter where GitHub reads it; open front matter with --- alone");
  if (lines[0] === "---") {
    const seen = new Set<string>();
    let j = 1;
    for (; j < lines.length && lines[j] !== "---"; j += 1) {
      const line = lines[j]!;
      const m = FRONT_MATTER_LINE.exec(line);
      if (m === null || seen.has(m[1]!)) finding(j, "is no line of front matter: one each of title, status and date, as `key: value` with a plain value");
      else seen.add(m[1]!);
      if (unescapedPipes(line).length > 0) finding(j, "holds a pipe outside a register table");
      if (/```|~~~/.test(line)) finding(j, "holds a run of three backticks or tildes that opens no fence of the canonical form");
      banned(j, line);
      unquoted(j, line);
    }
    if (j === lines.length) finding(0, "opens front matter that no --- line closes");
    delimiters.add(0).add(j);
    i = j + 1;
  }

  while (i < lines.length) {
    const line = lines[i]!;
    if (BLANK.test(line)) {
      i += 1;
      continue;
    }
    const fence = FENCE_OPENER.exec(line);
    if (fence !== null) {
      const marker = fence[1]!;
      const closer = new RegExp(`^ {0,3}\\${marker[0]}{3,}\\s*$`);
      let j = i + 1;
      for (; j < lines.length && lines[j] !== marker; j += 1) {
        fenced.add(j);
        if (closer.test(lines[j]!)) finding(j, `may close the fence of line ${i + 1} where GitHub reads it; close a fence with ${marker} alone`);
      }
      if (j === lines.length) finding(i, "opens a fence that no line closes");
      i = j + 1;
      continue;
    }
    if (line === HEADER_ROW) {
      if (!DELIMITER_ROW.test(lines[i + 1] ?? "")) {
        finding(i, "opens a register table that no delimiter row of four cells follows");
        i += 1;
        continue;
      }
      delimiters.add(i + 1);
      let j = i + 2;
      for (; j < lines.length && !BLANK.test(lines[j]!); j += 1) readRow(j, i);
      i = j;
      continue;
    }
    if (HEADING.test(line)) {
      banned(i, line);
      unquoted(i, line);
      i += 1;
      continue;
    }
    if (unescapedPipes(line).length > 0) prose(i, line, "holds a pipe outside a register table: a table here has the one header row of the ledger");
    else if (/```|~~~/.test(line)) prose(i, line, "holds a run of three backticks or tildes that opens no fence of the canonical form");
    else {
      banned(i, line);
      unquoted(i, line);
    }
    i += 1;
  }

  // Every line, fences included: lone CRs and characters that render as nothing. Outside fences, a target-like text that only
  // the line as GitHub may show it holds: its compatibility form (NFKC), without combining marks, emphasis, code marks, escapes
  // and links. A look-alike letter from another script is not read so; a row's status cell is held by its exact grammar instead.
  lines.forEach((line, index) => {
    if (line.includes("\r")) finding(index, "holds a lone CR, which GitHub reads as a line end");
    if (IGNORABLE.test(line)) finding(index, "holds a format or default-ignorable character, which renders as nothing");
    if (CONTROL.test(line)) finding(index, "holds a control character other than the tab");
    if (fenced.has(index)) return;
    // A delimiter row inside a block quote opens a table there too.
    if (GFM_DELIMITER_ROW.test(line.replace(QUOTE_MARKERS, "")) && !delimiters.has(index)) {
      finding(index, "follows, after any block-quote markers, the grammar of a GFM table's delimiter row; outside fences, a register file holds no such line but the one under a register table's header and the --- lines of front matter");
    }
    const raw = [...line.matchAll(TRIGGER)].length;
    const shown = line.replace(UNSHOWN, "").normalize("NFKD").replace(/\p{Mn}/gu, "").normalize("NFKC");
    if ([...shown.matchAll(TRIGGER)].length > raw) {
      finding(index, 'the line as GitHub may show it, in compatibility form or without its marks, holds a "(before" its text does not; write it plainly');
    }
  });

  return { rows, warnings };

  /** A line of the body of the table whose header is at `header`: a row, or a finding. */
  function readRow(j: number, header: number): void {
    const line = lines[j]!;
    if (!line.startsWith("| ") || !line.endsWith(" |")) {
      prose(j, line, `continues the table of line ${header + 1} but is no row of it; GitHub renders it as one: end a table with a blank line`);
      return;
    }
    const { bounds, code } = scan(line);
    const cells = cellsAt(line, bounds);
    const gitHub = cellsAt(line, unescapedPipes(line)).map((cell) => cell.text);
    if (line.includes("\\\\|") || gitHub.join("\u0000") !== cells.map((cell) => cell.text).join("\u0000")) {
      finding(j, "GitHub splits this row at other pipes than spec-graph does; escape each pipe of a cell, in a code span too, as \\|");
    }
    const anchor = KEY_ANCHOR.exec(line);
    // The anchor that opens the key cell before the same key is the one HTML a row holds.
    banned(j, anchor !== null && anchor[1] === anchor[2] ? line.replace(`<a id="${anchor[1]}"></a>`, "") : line);
    if (cells.length !== 4) {
      finding(j, `holds ${cells.length} cells; a row of a register table holds the four of its header`);
      unquoted(j, line);
      return;
    }
    const keyCell = cells[0]!.text;
    const shown = flatCell(keyText(keyCell));
    const named = NAMES.test(shown) && !EMPTY_CELL.test(shown);
    const whole = flatCell(keyCell);
    const key = named ? shown : whole === "" ? `(line ${j + 1})` : whole;
    const status = cells[3]!;
    const said = flatCell(status.text);
    const rawStatus = EMPTY_CELL.test(said) ? "" : said;
    const { target, problem } = readTarget(rawStatus);
    const word = /^[^\s:;,(]*/.exec(status.text)![0];
    rows.push({ file, line: j + 1, key, rawStatus, status: statusWord(rawStatus), target, malformedTarget: problem !== undefined, malformedKey: !named });
    if (!named) finding(j, "the key cell names nothing; register-form refuses it, so verify and the release gate fail", key);
    if (problem !== undefined) finding(j, problem, key);
    if (!words.has(word)) {
      finding(j, `the status cell opens with "${word}", not with a status word of .spec-graph.json written plainly`, key);
    } else if (!closing.has(word)) {
      const m = OPEN_STATUS.exec(status.text);
      if (m === null || m[1] !== word) finding(j, `the status cell of an open row is its word alone or "${word} (before vX.Y.Z)", not "${status.text}"`, key);
    }
    // Each target-like text is this row's target, read in its status cell, or quoted in a code span of another cell.
    for (const m of line.matchAll(TRIGGER)) {
      const at = m.index;
      if (at >= status.start && at < status.end) {
        if (target === undefined && problem === undefined) finding(j, 'holds a "(before" in its status cell that is not read as its target', key);
        continue;
      }
      if (code.some(([start, end]) => at >= start && at < end)) continue;
      finding(j, 'holds a "(before" outside its status cell and outside a code span; a target is written in the status cell', key);
    }
  }
}

/** The register files and closing statuses of `.spec-graph.json`. */
export function readRegisterConfig(configText: string): RegisterConfig {
  const config: unknown = JSON.parse(configText);
  const registers = isRecord(config) ? config["registers"] : undefined;
  if (!isRecord(registers)) throw new Error(".spec-graph.json names no registers");
  const files = registers["files"];
  if (!Array.isArray(files) || files.length === 0 || !files.every((f) => typeof f === "string")) {
    throw new Error(".spec-graph.json: registers.files must list the register files");
  }
  const glob = files.find((f) => GLOB.test(f));
  if (glob !== undefined) throw new Error(`.spec-graph.json: registers.files entry "${glob}" is a pattern; this script reads file paths only`);
  const statuses = registers["statuses"];
  if (!isRecord(statuses)) throw new Error(".spec-graph.json: registers.statuses is missing");
  const closing = new Set<string>();
  const words = new Set<string>();
  for (const [word, status] of Object.entries(statuses)) {
    if (word !== word.toLowerCase()) throw new Error(`.spec-graph.json: registers.statuses key "${word}" is not lower case`);
    words.add(word);
    if (isRecord(status) && status["closes"] === true) closing.add(word.toLowerCase());
  }
  if (closing.size === 0) throw new Error(".spec-graph.json: no register status closes a row");
  return { files: files as string[], words, closing };
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

/** .spec-graph.json as it must be, key for key; a change to it changes this literal in the same commit, with its reason. */
export const SPEC_GRAPH_CONFIG = {
  patterns: ["AGENTS.md", "README.md", "docs/**/*.md", "spec/**/*.md"],
  strict: true,
  claims: {
    files: ["spec/**/*.md"],
    labels: { Exploratory: "open", Decided: "open", Tested: "done", Proved: "done" },
  },
  registers: {
    files: ["docs/design-review.md"],
    resolution: "Resolution",
    statuses: {
      open: {},
      proposed: { needs: ["resolution"] },
      decided: { needs: ["resolution"] },
      done: { closes: true, needs: ["citation", "commit"] },
      superseded: { closes: true, needs: ["citation"] },
    },
    // An open row with no target blocks the next major release in spec-graph's reading, by rule (3) of milestone-v1-evidence.
    untargeted: "major",
  },
  orientation: { files: ["README.md"], extensions: [".md"] },
};

/** The register files, status words and closing statuses of the literal: the only ones this script reads by. */
export const LITERAL: RegisterConfig = readRegisterConfig(JSON.stringify(SPEC_GRAPH_CONFIG));

export interface Output {
  out(line: string): void;
  err(line: string): void;
}

function message(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}

function kind(value: unknown): string {
  return value === null ? "null" : Array.isArray(value) ? "array" : typeof value;
}

function member(at: string, key: string): string {
  return /^[A-Za-z_$][\w$]*$/.test(key) ? `${at}.${key}` : `${at}[${JSON.stringify(key)}]`;
}

/**
 * The first place where the JSON value `actual` is not `expected`, as a path and what differs there: another type, another
 * key set, another length or another value. Undefined when the two are equal: the same type at every node, objects with the
 * same keys, arrays in the same order.
 */
export function jsonDifference(actual: unknown, expected: unknown, at = "$"): string | undefined {
  if (kind(actual) !== kind(expected)) return `${at}: a ${kind(actual)}, not a ${kind(expected)}`;
  if (Array.isArray(expected)) {
    const list = actual as readonly unknown[];
    if (list.length !== expected.length) return `${at}: ${list.length} entries, not ${expected.length}`;
    for (let i = 0; i < expected.length; i += 1) {
      const difference = jsonDifference(list[i], expected[i], `${at}[${i}]`);
      if (difference !== undefined) return difference;
    }
    return undefined;
  }
  if (isRecord(expected)) {
    const object = actual as Record<string, unknown>;
    const extra = Object.keys(object).find((key) => !Object.hasOwn(expected, key));
    if (extra !== undefined) return `${member(at, extra)}: a key the literal does not hold`;
    for (const key of Object.keys(expected)) {
      if (!Object.hasOwn(object, key)) return `${member(at, key)}: missing`;
      const difference = jsonDifference(object[key], expected[key], member(at, key));
      if (difference !== undefined) return difference;
    }
    return undefined;
  }
  return Object.is(actual, expected) ? undefined : `${at}: ${JSON.stringify(actual)}, not ${JSON.stringify(expected)}`;
}

/** Holds `root`/.spec-graph.json to the literal: UTF-8 with no byte order mark, and as JSON equal to it. Returns 0 or 2. */
export function checkConfig(root: string, io: Output): number {
  let bytes: Buffer;
  try {
    bytes = fs.readFileSync(path.join(root, ".spec-graph.json"));
  } catch (error) {
    io.err(`register-form: .spec-graph.json cannot be read: ${message(error)}`);
    return 2;
  }
  let text: string;
  try {
    text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  } catch {
    io.err("register-form: .spec-graph.json is not valid UTF-8");
    return 2;
  }
  if (text.startsWith("\uFEFF")) {
    io.err("register-form: .spec-graph.json opens with a byte order mark");
    return 2;
  }
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    io.err(`register-form: .spec-graph.json is not JSON: ${message(error)}`);
    return 2;
  }
  const difference = jsonDifference(value, SPEC_GRAPH_CONFIG);
  if (difference !== undefined) {
    io.err(`register-form: .spec-graph.json is not the configuration this repository holds (SPEC_GRAPH_CONFIG of scripts/register-form.ts), at ${difference}`);
    return 2;
  }
  return 0;
}

/** Reads every register file of `config` under `root`; throws on one that is missing, not valid UTF-8 or holds no register row. */
export function readRegisters(root: string, config: RegisterConfig): Ledger {
  const rows: RegisterRow[] = [];
  const warnings: Warning[] = [];
  for (const file of config.files) {
    let text: string;
    try {
      text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(fs.readFileSync(path.join(root, file)));
    } catch (error) {
      // ignoreBOM keeps a leading U+FEFF in the text, a format character that parseRegister refuses.
      if (error instanceof TypeError) throw new Error(`${file} is not valid UTF-8`);
      throw error;
    }
    const parsed = parseRegister(text, file, config.words, config.closing);
    if (parsed.rows.length === 0) throw new Error(`${file} holds no register row; a register that cannot be read passes no release`);
    rows.push(...parsed.rows);
    warnings.push(...parsed.warnings);
  }
  return { rows, warnings };
}

/**
 * The form check: each register file of the literal, read in the canonical form. 0 when every file is read with no warning,
 * 1 on a warning, 2 when a register file cannot be read; the ledger it read, when it read one.
 */
export function checkForm(root: string, io: Output): { code: number; ledger: Ledger | undefined } {
  let ledger: Ledger;
  try {
    ledger = readRegisters(root, LITERAL);
  } catch (error) {
    io.err(`register-form: ${message(error)}`);
    return { code: 2, ledger: undefined };
  }
  for (const w of ledger.warnings) io.err(`register-form: warning: ${w.file}:${w.line} ${w.key}: ${w.message}`);
  if (ledger.warnings.length === 0) return { code: 0, ledger };
  const n = ledger.warnings.length;
  io.err(`register-form: ${n === 1 ? "1 warning" : `${n} warnings`}: a register file is read only in its canonical form, and every warning fails`);
  return { code: 1, ledger };
}

/** The environment of every child process: this one's, without the variables git reads (GIT_*), which could point it elsewhere. */
export function childEnv(): NodeJS.ProcessEnv {
  return Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name)));
}

/** The certified spec-graph: the absolute path of its bin, and the version CERTIFIED_SPEC_GRAPH certifies, which package-lock.json pins. */
export interface SpecGraph {
  readonly bin: string;
  readonly pin: string;
}

/**
 * The spec-graph the release gate's contract was last re-certified against ([[spec-graph-certified]]):
 * its version, the digest of its installed files, and the record of docs/records/ that re-certified it.
 * A bump of spec-graph changes this only together with a new record that certifies the same bytes
 * and whose name carries the new version.
 */
export const CERTIFIED_SPEC_GRAPH = {
  version: "0.32.0",
  files: "18b70410f519243b5255a66af63475cdf635ac1abbca022d906d538198a2f5fe",
  record: "2026-12-23-spec-graph-0-32-0-re-certified.md",
} as const;

/** A spec-graph as certificationFindings holds the tree to it: CERTIFIED_SPEC_GRAPH, or a test's own. */
export interface CertifiedSpecGraph {
  readonly version: string;
  readonly files: string;
  readonly record: string;
}

/**
 * The keys the entry of spec-graph in package-lock.json may hold, those of 0.30.0's entry ([[spec-graph-certified]]). Any other
 * key is refused: a dependency of any kind, an install script, and a key npm comes to write. A re-certification may admit a key
 * that is neither, deciding it in its record; test/register-form.test.ts holds that no dependency or install-script key is here.
 */
export const SPEC_GRAPH_LOCK_KEYS: readonly string[] = ["version", "resolved", "integrity", "dev", "license", "bin", "engines"];

const LOCKFILE = "package-lock.json";
const SPEC_GRAPH_PACKAGE = "node_modules/@spec-family/spec-graph";
const SPEC_GRAPH_KEY_LINE = `"${SPEC_GRAPH_PACKAGE}":`;

/** One finding of spec-graph-certified, at a fixed POSIX path, so that every system prints the same line. */
function certification(at: string, line: number, check: string, text: string): string {
  return `${at}:${line}: spec-graph-certified/${check}: ${text}`;
}

/** Whether a path of the package is refused: it holds a character outside printable ASCII (U+0020 to U+007E), or a `\`. */
export function refusedPath(relative: string): boolean {
  return /[^\x20-\x7e]|\\/.test(relative);
}

/** `text` with each character refusedPath refuses written as `\u` and four hex digits, so that a finding stays one printable line. */
function escaped(text: string): string {
  return text.replace(/[^\x20-\x7e]|\\/g, (c) => `\\u${c.charCodeAt(0).toString(16).padStart(4, "0")}`);
}

function sha256(bytes: string | Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

/**
 * The manifest the digest of a package is taken over: one line `<sha256> *<path>` for each file, in the default order of
 * `Array.prototype.sort` over the paths, which for the paths refusedPath admits is the order of `LC_ALL=C sort`, and so what
 * `sha256sum -b --` prints over them.
 */
export function manifest(files: readonly { readonly path: string; readonly sha256: string }[]): string {
  const paths = files.map((file) => file.path).sort();
  const byPath = new Map(files.map((file) => [file.path, file.sha256]));
  return paths.map((relative) => `${byPath.get(relative) ?? ""} *${relative}\n`).join("");
}

/** The files of the package at `dir`, each with its sha256, and the `entry` findings of every entry that is refused. */
function packageFiles(dir: string): { files: { path: string; sha256: string }[]; refused: string[] } {
  const files: { path: string; sha256: string }[] = [];
  const refused: string[] = [];
  const at = (relative: string): string => (relative === "" ? SPEC_GRAPH_PACKAGE : `${SPEC_GRAPH_PACKAGE}/${escaped(relative)}`);
  const refuse = (relative: string, text: string): void => {
    refused.push(certification(at(relative), 1, "entry", text));
  };
  const walk = (relative: string): void => {
    let entries: fs.Dirent[];
    try {
      entries = fs.readdirSync(relative === "" ? dir : path.join(dir, relative), { withFileTypes: true });
    } catch {
      refuse(relative, "cannot be read");
      return;
    }
    if (entries.length === 0) refuse(relative, "is a folder that holds no entry");
    for (const entry of entries) {
      const child = relative === "" ? entry.name : `${relative}/${entry.name}`;
      if (refusedPath(child)) refuse(child, "is a path outside printable ASCII or holding \\");
      else if (entry.isDirectory()) walk(child);
      else if (!entry.isFile()) refuse(child, "is neither a file nor a folder");
      else {
        try {
          files.push({ path: child, sha256: sha256(fs.readFileSync(path.join(dir, child))) });
        } catch {
          refuse(child, "cannot be read");
        }
      }
    }
  };
  let folder: fs.Stats;
  try {
    folder = fs.lstatSync(dir);
  } catch {
    refuse("", "cannot be read");
    return { files, refused };
  }
  if (!folder.isDirectory()) refuse("", "is not a folder: a link, a junction or a file stands there");
  else walk("");
  return { files, refused };
}

/**
 * The digest of the package at `dir` ([[spec-graph-certified]]): the sha256, in lower-case hex, of its manifest as UTF-8.
 * Throws the `entry` findings, one per line, when an entry is refused.
 */
export function packageDigest(dir: string): string {
  const { files, refused } = packageFiles(dir);
  if (refused.length > 0) throw new Error(refused.join("\n"));
  return sha256(manifest(files));
}

/**
 * Whether the tree at `root` runs the certified spec-graph ([[spec-graph-certified]]): its findings, one line each, in the order
 * pin, lock-entry, installed, entry, files, record; none when the lockfile pins `certified.version` under an entry of
 * SPEC_GRAPH_LOCK_KEYS only, the installed package holds that version and its files hash to `certified.files`, and the record
 * `certified.record`, whose name carries the version, holds exactly one certifies line, the one built from `certified`.
 * No message holds a system path or the text of an fs or JSON error.
 */
export function certificationFindings(root: string, certified: CertifiedSpecGraph = CERTIFIED_SPEC_GRAPH): string[] {
  const findings: string[] = [];

  // pin and lock-entry: package-lock.json, at the line of the key.
  let keyLine = 1;
  let lockText: string | undefined;
  try {
    lockText = fs.readFileSync(path.join(root, LOCKFILE), "utf8");
  } catch {
    findings.push(certification(LOCKFILE, 1, "pin", "cannot be read"));
  }
  if (lockText !== undefined) {
    const keyLines = lockText
      .split(/\r?\n/)
      .flatMap((line, index) => (line.trimStart().startsWith(SPEC_GRAPH_KEY_LINE) ? [index + 1] : []));
    keyLine = keyLines[0] ?? 1;
    const second = keyLines[1];
    if (second !== undefined) findings.push(certification(LOCKFILE, second, "pin", `holds the key ${JSON.stringify(SPEC_GRAPH_PACKAGE)} on more than one line`));
    let lock: unknown;
    let parsed = true;
    try {
      lock = JSON.parse(lockText);
    } catch {
      parsed = false;
      findings.push(certification(LOCKFILE, 1, "pin", "is not JSON"));
    }
    if (parsed) {
      const packages = isRecord(lock) ? lock["packages"] : undefined;
      const entry = isRecord(packages) ? packages[SPEC_GRAPH_PACKAGE] : undefined;
      const pin = isRecord(entry) ? entry["version"] : undefined;
      if (typeof pin !== "string" || pin === "") findings.push(certification(LOCKFILE, keyLine, "pin", "pins no version of @spec-family/spec-graph"));
      else if (pin !== certified.version) {
        findings.push(
          certification(
            LOCKFILE,
            keyLine,
            "pin",
            `pins ${escaped(pin)}, not ${escaped(certified.version)}, the spec-graph whose contract a record re-certified; re-certify it (docs/rules/release-process.md#spec-graph-certified)`,
          ),
        );
      }
      if (isRecord(entry)) {
        for (const key of Object.keys(entry)) {
          if (!SPEC_GRAPH_LOCK_KEYS.includes(key)) {
            findings.push(certification(LOCKFILE, keyLine, "lock-entry", `the entry of spec-graph holds "${escaped(key)}", which spec-graph-certified does not admit`));
          }
        }
      }
    }
  }

  // installed: the version of the installed package.json.
  const dir = path.join(root, "node_modules", "@spec-family", "spec-graph");
  const installedAt = `${SPEC_GRAPH_PACKAGE}/package.json`;
  let installedText: string | undefined;
  try {
    installedText = fs.readFileSync(path.join(dir, "package.json"), "utf8");
  } catch {
    findings.push(certification(installedAt, 1, "installed", "cannot be read; run npm ci"));
  }
  if (installedText !== undefined) {
    let installed: unknown;
    let parsed = true;
    try {
      installed = JSON.parse(installedText);
    } catch {
      parsed = false;
      findings.push(certification(installedAt, 1, "installed", "is not JSON; run npm ci"));
    }
    const version = isRecord(installed) ? installed["version"] : undefined;
    if (parsed && version !== certified.version) {
      // A string is quoted and escaped once; any other value is named by its JSON, or as undefined.
      const named = typeof version === "string" ? `"${escaped(version)}"` : escaped(String(JSON.stringify(version)));
      findings.push(certification(installedAt, 1, "installed", `the installed spec-graph is ${named}, not ${escaped(certified.version)}; run npm ci`));
    }
  }

  // entry and files: the installed files and their digest.
  const { files, refused } = packageFiles(dir);
  findings.push(...refused);
  if (refused.length === 0) {
    const found = sha256(manifest(files));
    if (found !== certified.files) {
      findings.push(certification(LOCKFILE, keyLine, "files", `the installed files of spec-graph hash to ${found}, not the certified ${escaped(certified.files)}; run npm ci, or re-certify`));
    }
  }

  // record: the record certified.record names, and its one certifies line.
  findings.push(...recordFindings(root, certified));
  return findings;
}

/** The `record` findings: at most one, at the record's path, since each step reads what the one before it admitted. */
function recordFindings(root: string, certified: CertifiedSpecGraph): string[] {
  const at = `docs/records/${escaped(certified.record)}`;
  const finding = (line: number, text: string): string[] => [certification(at, line, "record", text)];
  if (!/^\d+\.\d+\.\d+$/.test(certified.version)) {
    return finding(1, `the certified version ${escaped(certified.version)} is not three numbers X.Y.Z; a prerelease or a build is never certified`);
  }
  if (!/^\d{4}-\d{2}-\d{2}-[a-z0-9-]+\.md$/.test(certified.record)) return finding(1, "is not the name of a record of docs/records/, <YYYY-MM-DD>-<slug>.md");
  const dashed = certified.version.replaceAll(".", "-");
  if (!certified.record.includes(`-spec-graph-${dashed}-`) && !certified.record.endsWith(`-spec-graph-${dashed}.md`)) {
    return finding(1, `does not carry the certified version in its name, as -spec-graph-${dashed}- or a final -spec-graph-${dashed}.md`);
  }
  let text: string;
  try {
    text = fs.readFileSync(path.join(root, "docs", "records", certified.record), "utf8");
  } catch {
    return finding(1, "cannot be read");
  }
  const expected = `**Certifies:** \`@spec-family/spec-graph\` \`${certified.version}\` \`${certified.files}\``;
  const lines = text.split(/\r?\n/);
  const certifying = lines.flatMap((line, index) => (/(?:\*\*|__)certifies/i.test(line) ? [index + 1] : []));
  const [first, second] = certifying;
  if (first === undefined) return finding(1, `holds no line that certifies spec-graph; it must hold the one line ${expected}`);
  if (second !== undefined) return finding(second, `holds a second line that certifies spec-graph; it must hold only the one line ${expected}`);
  if (lines[first - 1] !== expected) return finding(first, `is not the line that certifies spec-graph ${certified.version}, ${expected}`);
  return [];
}

/**
 * The spec-graph installed under `root`, once certificationFindings finds nothing against `certified`: the bin its package.json
 * names, made absolute, and the certified version. Throws on anything else, the findings one per line, so that no other spec-graph
 * decides ([[spec-graph-certified]]).
 */
export function resolveSpecGraph(root: string, certified: CertifiedSpecGraph = CERTIFIED_SPEC_GRAPH): SpecGraph {
  const findings = certificationFindings(root, certified);
  if (findings.length > 0) throw new Error(findings.join("\n"));
  const dir = path.join(root, "node_modules", "@spec-family", "spec-graph");
  const installed: unknown = JSON.parse(fs.readFileSync(path.join(dir, "package.json"), "utf8"));
  const bins = isRecord(installed) ? installed["bin"] : undefined;
  const bin = isRecord(bins) ? bins["spec-graph"] : undefined;
  if (typeof bin !== "string" || bin === "") throw new Error("the installed spec-graph's package.json names no spec-graph bin");
  const absolute = path.resolve(dir, bin);
  const inside = path.relative(dir, absolute);
  if (inside === "" || inside.startsWith("..") || path.isAbsolute(inside)) throw new Error(`the spec-graph bin ${bin} lies outside its package`);
  return { bin: absolute, pin: certified.version };
}

/** A finished child process, as spawnSync gives it. */
export interface Run {
  readonly status: number | null;
  readonly signal: string | null;
  readonly stdout: string;
  readonly stderr: string;
  readonly error: Error | undefined;
}

/** Runs a script of Node with arguments in a directory. */
export type Runner = (bin: string, args: readonly string[], cwd: string) => Run;

/** The most output a run of spec-graph may write; a run past it fails. */
export const MAX_BUFFER = 64 * 1024 * 1024;

/** The longest a git or spec-graph process of register-form and the release gate may run; one that runs longer is stopped. */
export const TIMEOUT_MS = 900_000;

/**
 * Why a process did not finish by itself: it ran past TIMEOUT_MS (spawnSync then gives ETIMEDOUT, and the signal that stopped
 * it), it did not start, or a signal stopped it. Undefined when it finished by itself, whatever its exit status.
 */
export function stoppedBy(run: { readonly error?: Error | undefined; readonly signal: string | null }): string | undefined {
  if (run.error !== undefined) {
    return (run.error as NodeJS.ErrnoException).code === "ETIMEDOUT" ? `did not finish within ${TIMEOUT_MS / 1000} s` : `did not run: ${run.error.message}`;
  }
  if (run.signal !== null) return `was stopped by ${run.signal}`;
  return undefined;
}

/** Runs `bin` in this Node, with no shell and without the GIT_* variables, as the gate and verify run spec-graph. */
export const runNode: Runner = (bin, args, cwd) => {
  const result = spawnSync(process.execPath, [bin, ...args], { cwd, shell: false, encoding: "utf8", maxBuffer: MAX_BUFFER, env: childEnv(), timeout: TIMEOUT_MS });
  return { status: result.status, signal: result.signal, stdout: result.stdout ?? "", stderr: result.stderr ?? "", error: result.error };
};

/** Where the pinned spec-graph comes from, and how it runs. Tests give stubs here; the command line gives the real ones. */
export interface Deps {
  readonly specGraph: () => SpecGraph;
  readonly runner: Runner;
}

/** An open row of a register, as spec-graph's report lists it. */
export interface OpenRow {
  readonly key: string;
  readonly status: string;
  readonly line: number;
  readonly target?: string;
}

/** A register file, as spec-graph's report summarises it. */
export interface ReportRegister {
  readonly file: string;
  readonly rows: number;
  readonly statuses: Readonly<Record<string, number>>;
  readonly open: readonly OpenRow[];
  readonly targets: readonly { readonly version: string; readonly open: readonly string[] }[];
  readonly untargeted: readonly string[];
}

/** A finding of spec-graph's report: its rule, severity and message are checked; its place is only printed. */
export interface Finding {
  readonly rule: string;
  readonly severity: string;
  readonly message: string;
  readonly file?: unknown;
  readonly line?: unknown;
}

/** The parts of spec-graph's JSON report that the gate and the agreement read, once the contract holds. */
export interface Report {
  readonly ok: boolean;
  readonly findings: readonly Finding[];
  readonly registers: readonly ReportRegister[];
}

/** The keys of the report of a plain run; a release run adds `release`. */
const ENVELOPE = ["tool", "toolVersion", "schemaVersion", "command", "ok", "strict", "summary", "files", "skipped", "registers", "account", "suppressed", "findings", "problems"];
/** The keys of the account of the registers; `unformed`, which spec-graph adds under registers.form "strict", is none of them. */
const ACCOUNT = ["unread", "uncounted", "malformed", "blocking", "waived", "passed"];
const REGISTER_ENTRY = ["file", "rows", "statuses", "open", "targets", "untargeted"];
/** A version as spec-graph writes one in its report: three numbers with no leading zero, no `v`. */
const VERSION_TEXT = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
const SEVERITY_WORDS: ReadonlySet<string> = new Set(["error", "warning", "note"]);

/** Each key that `object` lacks of `keys`, and each it holds beyond them, as a breach at `at`. */
function exactKeys(object: Record<string, unknown>, keys: readonly string[], at: string, breach: (at: string, what: string) => void): void {
  for (const key of keys) if (!Object.hasOwn(object, key)) breach(member(at, key), "missing");
  for (const key of Object.keys(object)) if (!keys.includes(key)) breach(member(at, key), "a key the contract does not hold");
}

function isStringArray(value: unknown): value is string[] {
  return Array.isArray(value) && value.every((entry) => typeof entry === "string");
}

/** The breaches of one entry of the report's `registers`, which must summarise the register `file`. */
function registerBreaches(entry: unknown, file: string, at: string, breach: (at: string, what: string) => void): void {
  if (!isRecord(entry)) {
    breach(at, `a ${kind(entry)}, not an object`);
    return;
  }
  exactKeys(entry, REGISTER_ENTRY, at, breach);
  if (entry["file"] !== file) breach(`${at}.file`, `${JSON.stringify(entry["file"])}, not the configured ${JSON.stringify(file)}`);
  const rows = entry["rows"];
  if (typeof rows !== "number" || !Number.isSafeInteger(rows) || rows < 0) breach(`${at}.rows`, `${JSON.stringify(rows)}, not a count`);
  const statuses = entry["statuses"];
  if (!isRecord(statuses)) breach(`${at}.statuses`, `a ${kind(statuses)}, not an object`);
  else {
    exactKeys(statuses, [...LITERAL.words], `${at}.statuses`, breach);
    for (const [word, count] of Object.entries(statuses)) {
      if (typeof count !== "number" || !Number.isSafeInteger(count) || count < 0) breach(member(`${at}.statuses`, word), `${JSON.stringify(count)}, not a count`);
    }
  }
  const openWords = [...LITERAL.words].filter((word) => !LITERAL.closing.has(word));
  const open = entry["open"];
  if (!Array.isArray(open)) breach(`${at}.open`, `a ${kind(open)}, not an array`);
  else {
    open.forEach((row: unknown, i) => {
      const where = `${at}.open[${i}]`;
      if (!isRecord(row)) {
        breach(where, `a ${kind(row)}, not an object`);
        return;
      }
      exactKeys(row, Object.hasOwn(row, "target") ? ["key", "status", "line", "target"] : ["key", "status", "line"], where, breach);
      const key = row["key"];
      if (typeof key !== "string" || key === "") breach(`${where}.key`, `${JSON.stringify(key)}, not a key`);
      if (typeof row["status"] !== "string" || !openWords.includes(row["status"])) {
        breach(`${where}.status`, `${JSON.stringify(row["status"])}, not one of ${openWords.join(", ")}`);
      }
      const line = row["line"];
      if (typeof line !== "number" || !Number.isSafeInteger(line) || line < 1) breach(`${where}.line`, `${JSON.stringify(line)}, not a line`);
      if (Object.hasOwn(row, "target") && (typeof row["target"] !== "string" || !VERSION_TEXT.test(row["target"]))) {
        breach(`${where}.target`, `${JSON.stringify(row["target"])}, not a version X.Y.Z`);
      }
    });
  }
  const targets = entry["targets"];
  if (!Array.isArray(targets)) breach(`${at}.targets`, `a ${kind(targets)}, not an array`);
  else {
    targets.forEach((listed: unknown, i) => {
      const where = `${at}.targets[${i}]`;
      if (!isRecord(listed)) {
        breach(where, `a ${kind(listed)}, not an object`);
        return;
      }
      exactKeys(listed, ["version", "open"], where, breach);
      if (typeof listed["version"] !== "string" || !VERSION_TEXT.test(listed["version"])) {
        breach(`${where}.version`, `${JSON.stringify(listed["version"])}, not a version X.Y.Z`);
      }
      if (!isStringArray(listed["open"])) breach(`${where}.open`, "not an array of keys");
    });
  }
  if (!isStringArray(entry["untargeted"])) breach(`${at}.untargeted`, "not an array of keys");
}

/** An entry of a list of the account that must be empty, as a breach names it. */
function accountEntry(entry: unknown): string {
  return isRecord(entry) && typeof entry["file"] === "string" ? `${entry["file"]}:${String(entry["line"])} (${String(entry["role"])}, ${String(entry["cause"])})` : JSON.stringify(entry);
}

/**
 * The breaches of the report's `account`, what spec-graph read of the registers: every register read, every table line counted
 * and no rule waived, so `unread`, `uncounted` and `waived` are empty; `malformed` and `blocking` hold rows of the register
 * files, `blocking` none in a plain run; and `passed` is true exactly when `unread`, `uncounted`, `malformed` and
 * `blocking` are all empty, whatever `waived` holds.
 */
function accountBreaches(account: unknown, release: string | undefined, breach: (at: string, what: string) => void): void {
  if (!isRecord(account)) {
    breach("$.account", `a ${kind(account)}, not an object`);
    return;
  }
  exactKeys(account, ACCOUNT, "$.account", breach);
  const empty = (key: string, what: string): void => {
    const list = account[key];
    if (!Array.isArray(list)) breach(`$.account.${key}`, `a ${kind(list)}, not an array`);
    else if (list.length > 0) breach(`$.account.${key}`, `not empty: ${what} ${list.map(accountEntry).join(", ")}`);
  };
  empty("unread", "spec-graph did not read");
  empty("uncounted", "spec-graph counted no row for");
  empty("waived", "a rule that decides the release is waived:");
  const listed = (key: string, keys: readonly string[]): void => {
    const list = account[key];
    if (!Array.isArray(list)) {
      breach(`$.account.${key}`, `a ${kind(list)}, not an array`);
      return;
    }
    list.forEach((row: unknown, i) => {
      const where = `$.account.${key}[${i}]`;
      if (!isRecord(row)) {
        breach(where, `a ${kind(row)}, not an object`);
        return;
      }
      exactKeys(row, keys, where, breach);
      if (!LITERAL.files.some((file) => file === row["file"])) breach(`${where}.file`, `${JSON.stringify(row["file"])}, not a register file`);
      const line = row["line"];
      if (typeof line !== "number" || !Number.isSafeInteger(line) || line < 1) breach(`${where}.line`, `${JSON.stringify(line)}, not a line`);
      if (typeof row["key"] !== "string" || row["key"] === "") breach(`${where}.key`, `${JSON.stringify(row["key"])}, not a key`);
      const target = row["target"];
      if (keys.includes("target") && target !== null && (typeof target !== "string" || !VERSION_TEXT.test(target))) breach(`${where}.target`, `${JSON.stringify(target)}, not a version X.Y.Z or null`);
    });
  };
  listed("malformed", ["file", "line", "key"]);
  listed("blocking", ["file", "line", "key", "target"]);
  if (release === undefined && Array.isArray(account["blocking"]) && account["blocking"].length > 0) breach("$.account.blocking", "not empty in a run that asks for no release");
  const lists = ["unread", "uncounted", "malformed", "blocking"].map((key) => account[key]);
  const nothing = lists.every((list) => Array.isArray(list) && list.length === 0);
  if (account["passed"] !== nothing) breach("$.account.passed", `${JSON.stringify(account["passed"])}, with ${nothing ? "no entry" : "an entry"} in its lists`);
}

/**
 * Reads spec-graph's JSON report under its contract: the envelope's keys exactly, `ok` equal to `status === 0` and true
 * exactly when no finding is of severity error, and never true with an account that does not pass, the pinned version,
 * `release` in a release run only, no parse problem, no suppressed finding, no skipped file, the account of the registers as
 * `accountBreaches` holds it, and one register summary of the contract's shape for each register file of the literal, in its
 * order. The report, or every breach, each naming its path.
 */
export function validateReport(
  stdout: string,
  expect: { readonly pin: string; readonly release: string | undefined; readonly status: number },
): { report: Report | undefined; breaches: readonly string[] } {
  const breaches: string[] = [];
  const breach = (at: string, what: string): void => {
    breaches.push(`${at}: ${what}`);
  };
  let value: unknown;
  try {
    value = JSON.parse(stdout);
  } catch {
    return { report: undefined, breaches: [`$: the output is not one JSON value (${stdout.length === 0 ? "it is empty" : `${stdout.length} characters`})`] };
  }
  if (!isRecord(value)) return { report: undefined, breaches: [`$: a ${kind(value)}, not an object`] };
  exactKeys(value, expect.release === undefined ? ENVELOPE : [...ENVELOPE, "release"], "$", breach);
  if (value["tool"] !== "spec-graph") breach("$.tool", `${JSON.stringify(value["tool"])}, not "spec-graph"`);
  if (value["toolVersion"] !== expect.pin) breach("$.toolVersion", `${JSON.stringify(value["toolVersion"])}, not the pinned ${expect.pin}`);
  if (value["schemaVersion"] !== 2) breach("$.schemaVersion", `${JSON.stringify(value["schemaVersion"])}, not 2`);
  if (value["command"] !== "check") breach("$.command", `${JSON.stringify(value["command"])}, not "check"`);
  if (value["ok"] !== (expect.status === 0)) breach("$.ok", `${JSON.stringify(value["ok"])}, with exit status ${expect.status}`);
  if (value["strict"] !== true) breach("$.strict", `${JSON.stringify(value["strict"])}, not true as the configuration holds`);
  if (expect.release !== undefined && value["release"] !== expect.release) breach("$.release", `${JSON.stringify(value["release"])}, not ${expect.release}`);
  if (!isRecord(value["summary"])) breach("$.summary", `a ${kind(value["summary"])}, not an object`);
  if (!isStringArray(value["files"])) breach("$.files", "not an array of paths");
  // the certified spec-graph (`CERTIFIED_SPEC_GRAPH`) reads no file over 20 MiB and lists it in skipped; a skipped file of the corpus could hide a blocker.
  const skipped = value["skipped"];
  if (!Array.isArray(skipped)) breach("$.skipped", `a ${kind(skipped)}, not an array`);
  else if (skipped.length > 0) breach("$.skipped", `not empty: spec-graph read no file of ${skipped.map((file: unknown) => JSON.stringify(file)).join(", ")}`);
  const suppressed = value["suppressed"];
  if (!Array.isArray(suppressed) || suppressed.length > 0) breach("$.suppressed", "not empty: no finding may be suppressed");
  const problems = value["problems"];
  if (!Array.isArray(problems)) breach("$.problems", `a ${kind(problems)}, not an array`);
  else if (problems.length > 0) {
    const listed = problems.map((problem: unknown) =>
      isRecord(problem) ? `${String(problem["file"])}:${String(problem["line"])}: ${String(problem["message"])}` : JSON.stringify(problem),
    );
    breach("$.problems", `spec-graph met ${problems.length === 1 ? "a Markdown problem" : `${problems.length} Markdown problems`}, which may hide what follows it: ${listed.join("; ")}`);
  }
  const findings = value["findings"];
  if (!Array.isArray(findings)) breach("$.findings", `a ${kind(findings)}, not an array`);
  else {
    findings.forEach((finding: unknown, i) => {
      const where = `$.findings[${i}]`;
      if (!isRecord(finding)) breach(where, `a ${kind(finding)}, not an object`);
      else {
        if (typeof finding["rule"] !== "string") breach(`${where}.rule`, "not a string");
        if (typeof finding["severity"] !== "string" || !SEVERITY_WORDS.has(finding["severity"])) breach(`${where}.severity`, `${JSON.stringify(finding["severity"])}, not a severity`);
        if (typeof finding["message"] !== "string") breach(`${where}.message`, "not a string");
      }
    });
    // the certified spec-graph (`CERTIFIED_SPEC_GRAPH`) writes ok as true exactly when nothing at error severity was found (the gate gives no baseline) and, in a release run, the account passes. A plain run it decides by its findings alone.
    const errors = findings.filter((finding: unknown) => isRecord(finding) && finding["severity"] === "error").length;
    if (typeof value["ok"] === "boolean" && value["ok"] !== (errors === 0)) {
      breach("$.ok", `${JSON.stringify(value["ok"])}, with ${errors === 0 ? "no finding" : errors === 1 ? "1 finding" : `${errors} findings`} of severity error`);
    }
  }
  const account = value["account"];
  accountBreaches(account, expect.release, breach);
  // ok is no more than the account allows; with ok held to the findings above, an account that does not pass has a finding that says why.
  if (value["ok"] === true && isRecord(account) && account["passed"] !== true) breach("$.ok", "true, with an account of the registers that does not pass");
  const registers = value["registers"];
  if (!Array.isArray(registers)) breach("$.registers", `a ${kind(registers)}, not an array`);
  else {
    if (registers.length !== LITERAL.files.length) breach("$.registers", `${registers.length} entries, not one for each of the ${LITERAL.files.length} register files`);
    LITERAL.files.forEach((file, i) => {
      if (i < registers.length) registerBreaches(registers[i], file, `$.registers[${i}]`, breach);
    });
  }
  if (breaches.length > 0) return { report: undefined, breaches };
  return { report: value as unknown as Report, breaches: [] };
}

/** A typed value of a field: absent is a value of its own, and a number never equals a string. */
const ABSENT = Symbol("absent");
type Field = string | number | typeof ABSENT;

function shown(value: Field): string {
  return value === ABSENT ? "none" : JSON.stringify(value);
}

/** The entries of `list` by key, and each key listed more than once. */
function byKey<T>(list: readonly T[], keyOf: (entry: T) => string): { map: Map<string, T>; twice: string[] } {
  const map = new Map<string, T>();
  const twice: string[] = [];
  for (const entry of list) {
    const key = keyOf(entry);
    if (map.has(key)) twice.push(key);
    else map.set(key, entry);
  }
  return { map, twice };
}

/** The keys of `a` that `b` lacks. */
function lacking(a: ReadonlySet<string>, b: ReadonlySet<string>): string[] {
  return [...a].filter((key) => !b.has(key));
}

/**
 * Where spec-graph's summary of one register file and this script's reading of its rows differ: each difference names the file,
 * the row or the release, and the field. `rows` are this script's rows of that file.
 */
export function agree(rows: readonly RegisterRow[], register: ReportRegister, config: RegisterConfig = LITERAL): string[] {
  const file = register.file;
  const differences: string[] = [];
  const differ = (what: string): void => {
    differences.push(`${file}: ${what}`);
  };
  // rows: the count of the rows spec-graph counted.
  if (register.rows !== rows.length) differ(`rows: spec-graph counts ${register.rows}, register-form counts ${rows.length}`);
  // statuses: the count of each word, over the words of both sides; this script starts from the configured words, as spec-graph does.
  const counts = new Map<string, number>([...config.words].map((word) => [word, 0]));
  for (const row of rows) counts.set(row.status, (counts.get(row.status) ?? 0) + 1);
  for (const word of new Set([...counts.keys(), ...Object.keys(register.statuses)])) {
    const ours: Field = counts.get(word) ?? ABSENT;
    const theirs: Field = Object.hasOwn(register.statuses, word) ? register.statuses[word]! : ABSENT;
    if (ours !== theirs) differ(`statuses ${JSON.stringify(word)}: spec-graph counts ${shown(theirs)}, register-form counts ${shown(ours)}`);
  }
  // open: the typed tuple (key, status, line, target or none) of each open row, in both directions, each key once.
  const ourOpen = rows.filter((row) => !config.closing.has(row.status));
  const ours = byKey(ourOpen, (row) => row.key);
  const theirs = byKey(register.open, (row) => row.key);
  for (const key of ours.twice) differ(`row ${JSON.stringify(key)}: register-form reads it open more than once`);
  for (const key of theirs.twice) differ(`row ${JSON.stringify(key)}: spec-graph lists it open more than once`);
  for (const [key, row] of ours.map) {
    const other = theirs.map.get(key);
    if (other === undefined) {
      differ(`row ${JSON.stringify(key)}: open to register-form (line ${row.line}), not to spec-graph`);
      continue;
    }
    const fields: readonly [string, Field, Field][] = [
      ["status", row.status, other.status],
      ["line", row.line, other.line],
      ["target", targetText(row) ?? ABSENT, Object.hasOwn(other, "target") ? other.target! : ABSENT],
    ];
    for (const [field, mine, its] of fields) {
      if (mine !== its) differ(`row ${JSON.stringify(key)}: ${field}: spec-graph reads ${shown(its)}, register-form reads ${shown(mine)}`);
    }
  }
  for (const [key, row] of theirs.map) {
    if (!ours.map.has(key)) differ(`row ${JSON.stringify(key)}: open to spec-graph (line ${row.line}), not to register-form`);
  }
  // targets: the open rows grouped by target, as a set of (version, set of keys).
  const ourTargets = new Map<string, Set<string>>();
  for (const row of ourOpen) {
    const target = targetText(row);
    if (target === undefined) continue;
    const keys = ourTargets.get(target) ?? new Set<string>();
    keys.add(row.key);
    ourTargets.set(target, keys);
  }
  const listed = byKey(register.targets, (entry) => entry.version);
  for (const version of listed.twice) differ(`targets ${version}: spec-graph lists the release more than once`);
  for (const version of new Set([...ourTargets.keys(), ...listed.map.keys()])) {
    const mine = ourTargets.get(version);
    const its = listed.map.get(version);
    if (its === undefined) {
      differ(`targets ${version}: register-form reads open rows before it (${[...mine!].join(", ")}), spec-graph lists none`);
      continue;
    }
    const keys = new Set(its.open);
    if (keys.size !== its.open.length) differ(`targets ${version}: spec-graph lists a key more than once`);
    if (mine === undefined) {
      differ(`targets ${version}: spec-graph lists open rows before it (${its.open.join(", ")}), register-form reads none`);
      continue;
    }
    for (const key of lacking(mine, keys)) differ(`targets ${version}: row ${JSON.stringify(key)}: register-form reads it, spec-graph does not list it`);
    for (const key of lacking(keys, mine)) differ(`targets ${version}: row ${JSON.stringify(key)}: spec-graph lists it, register-form does not read it`);
  }
  // untargeted: the keys of the open rows with no target.
  const ourUntargeted = new Set(ourOpen.filter((row) => targetText(row) === undefined).map((row) => row.key));
  const theirUntargeted = new Set(register.untargeted);
  if (theirUntargeted.size !== register.untargeted.length) differ("untargeted: spec-graph lists a key more than once");
  for (const key of lacking(ourUntargeted, theirUntargeted)) differ(`untargeted: row ${JSON.stringify(key)}: register-form reads it untargeted, spec-graph does not list it`);
  for (const key of lacking(theirUntargeted, ourUntargeted)) differ(`untargeted: row ${JSON.stringify(key)}: spec-graph lists it untargeted, register-form does not read it so`);
  return differences;
}

/** The agreement of every register file: this script's ledger against each summary of a report that holds the contract. */
export function agreeAll(ledger: Ledger, report: Report, io: Output): number {
  const differences = report.registers.flatMap((register) => agree(ledger.rows.filter((row) => row.file === register.file), register));
  for (const difference of differences) io.err(`register-form: the readers differ: ${difference}`);
  return differences.length === 0 ? 0 : 1;
}

/**
 * Runs the pinned spec-graph with `args` in `root` and reads its report under the contract. The report, or undefined, with the
 * reason printed, unless spec-graph finished by itself with 0 or 1 and wrote a report the contract accepts.
 */
export function runSpecGraph(root: string, args: readonly string[], release: string | undefined, deps: Deps, io: Output, name: string): Report | undefined {
  let specGraph: SpecGraph;
  try {
    specGraph = deps.specGraph();
  } catch (error) {
    for (const line of message(error).split("\n")) io.err(`${name}: ${line}`);
    return undefined;
  }
  const run = deps.runner(specGraph.bin, args, root);
  const stderr = run.stderr.trim();
  const failed = (what: string): undefined => {
    io.err(`${name}: spec-graph ${args.join(" ")} ${what}`);
    if (stderr !== "") io.err(stderr);
    return undefined;
  };
  const stopped = stoppedBy(run);
  if (stopped !== undefined) return failed(stopped);
  if (run.status === 2) return failed("exited 2: a usage or configuration error, or git failed");
  if (run.status !== 0 && run.status !== 1) return failed(`exited ${String(run.status)}`);
  const checked = validateReport(run.stdout, { pin: specGraph.pin, release, status: run.status });
  if (checked.report === undefined) {
    io.err(`${name}: spec-graph's report breaks the contract register-form reads it by:`);
    for (const breach of checked.breaches) io.err(`  ${breach}`);
    return undefined;
  }
  return checked.report;
}

/** Verify's check: the configuration, the form, and the agreement with a plain run of spec-graph, whose `ok` it does not judge. */
export function verify(root: string, io: Output, deps: Deps): number {
  const config = checkConfig(root, io);
  const form = checkForm(root, io);
  const report = runSpecGraph(root, ["check", "--format", "json"], undefined, deps, io, "register-form");
  const agreement = form.ledger === undefined || report === undefined ? 2 : agreeAll(form.ledger, report, io);
  const code = Math.max(config, form.code, agreement);
  if (code === 0) io.out(`register-form: .spec-graph.json is the literal; ${LITERAL.files.join(", ")} ${LITERAL.files.length === 1 ? "is" : "are"} canonical, and spec-graph reads ${LITERAL.files.length === 1 ? "it" : "them"} as register-form does`);
  return code;
}

const USAGE = "usage: node scripts/register-form.ts   (no arguments)";

/** The command line: no arguments. Returns the exit code. */
export function main(argv: readonly string[], root: string, io: Output, deps: Deps): number {
  if (argv.length > 0) {
    io.err(`register-form: unexpected argument "${argv[0]}"`);
    io.err(USAGE);
    return 2;
  }
  return verify(root, io, deps);
}

/**
 * Whether the module at `url` is the script node was asked to run. Node runs the real path of its entry, through every
 * symlink and junction, so the entry is compared by its real path: compared as given, it would never match through a link,
 * and the script would exit 0 having done nothing.
 */
export function isMain(url: string): boolean {
  const entry = process.argv[1];
  return entry !== undefined && fs.realpathSync(entry) === fileURLToPath(url);
}

if (isMain(import.meta.url)) {
  const fail = (error: unknown): void => {
    console.error(`register-form: unexpected error: ${error instanceof Error ? (error.stack ?? error.message) : String(error)}`);
    process.exit(2);
  };
  process.on("uncaughtException", fail);
  process.on("unhandledRejection", fail);
  const root = fileURLToPath(new URL("..", import.meta.url));
  try {
    process.exitCode = main(process.argv.slice(2), root, { out: (line) => console.log(line), err: (line) => console.error(line) }, {
      specGraph: () => resolveSpecGraph(root),
      runner: runNode,
    });
  } catch (error) {
    fail(error);
  }
}
