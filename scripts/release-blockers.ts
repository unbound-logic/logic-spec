// Release blockers of the design review ledger ([[release-blockers-strict]]).
//
// A row of a register that .spec-graph.json names may write its status cell as
// `<status> (before vX.Y.Z)`, such as `decided (before v0.7.0)`: the row must close before release
// vX.Y.Z. spec-graph reads the status word alone, since its `statusWord` cuts at whitespace and `(`,
// so the target changes nothing it checks. This script reads the targets.
//
// The blockers of a release V are the rows whose status does not close them (the statuses that
// .spec-graph.json marks `closes: true`) and whose target is at or below V; for a major release
// (X ≥ 1, Y = 0, Z = 0) also the rows with no target, by rule (3) of milestone-v1-evidence.
//
//   node scripts/release-blockers.ts                    report mode: prints the warnings, lists the
//                                                       open targeted rows by target and the
//                                                       untargeted ones; exits 0
//   node scripts/release-blockers.ts --release vX.Y.Z   strict mode: exits 1 and lists the warnings
//                                                       and the blockers of vX.Y.Z if any remain
//
// Either mode exits 2 on a configuration or register it cannot read: missing, not valid UTF-8, or
// with no register row.
//
// Strict mode also holds the documents of spec/ to the release: each Markdown file directly under
// spec/ opens with a frontmatter whose `version` is X.Y.Z and whose `date` (YYYY-MM-DD) is no earlier
// than the committer date of the last commit that changed the file, so the release commit sets both
// ([[release-frontmatter-set]]). A document whose frontmatter lacks either, or whose last change git
// cannot give, blocks the release.
//
// A register file is read only in a canonical form of GitHub Flavored Markdown, in which this
// script reads what GitHub renders ([[release-blockers-defined]]): a line outside it, a key cell that
// names nothing, a status cell outside the grammar `<word>` or `<word> (before vX.Y.Z)` of an open
// row, and a `(before` that is no row's target and is not quoted in a code span of another cell or
// in a fence, is a warning naming its line. A row whose target is malformed counts as untargeted in
// report mode. Strict mode fails on every warning, whatever the release and the row's status, so a
// line, a key or a target that cannot be read never lets a tag pass. A configuration or register
// that cannot be read, a register file that is not valid UTF-8 and one with no register row exit 2.
// spec-graph reads the same targets and refuses fewer: this script refuses a superset of what it
// refuses.

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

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

const VERSION = /^v?(\d+)\.(\d+)\.(\d+)$/i;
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
 * A line that GFM reads as the delimiter row of a table, by cmark-gfm's `table_start`: cells of dashes, each with an optional colon
 * at either end, split by pipes, with or without a pipe at either end, in its table spaces (space, tab, vertical tab, form feed),
 * at any indentation. GFM opens a table only at such a line, so a register file holds none but a register table's own.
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
const IGNORABLE = /[\p{Cf}\p{Default_Ignorable_Code_Point}]/u;
/** The one HTML a register file holds: the anchor that opens a row's key cell, before the same key in backticks. */
const KEY_ANCHOR = /^\| <a id="([^"<>]*)"><\/a>`([^`]*)` \|/;
/** Default status words and closing statuses, those of .spec-graph.json today, for a parse given none. */
const STATUS_WORDS: ReadonlySet<string> = new Set(["open", "proposed", "decided", "done", "superseded"]);
const CLOSING_WORDS: ReadonlySet<string> = new Set(["done", "superseded"]);

/** Reads `vX.Y.Z` or `X.Y.Z`; anything else is no version. */
export function parseVersion(text: string): Version | undefined {
  const m = VERSION.exec(text.trim());
  if (m === null) return undefined;
  return { major: Number(m[1]), minor: Number(m[2]), patch: Number(m[3]) };
}

export function formatVersion(v: Version): string {
  return `v${v.major}.${v.minor}.${v.patch}`;
}

/** Negative, zero or positive as `a` is below, equal to or above `b`, by number at each place. */
export function compareVersions(a: Version, b: Version): number {
  return a.major - b.major || a.minor - b.minor || a.patch - b.patch;
}

/** A major release: X ≥ 1, Y = 0, Z = 0. */
export function isMajorRelease(v: Version): boolean {
  return v.major >= 1 && v.minor === 0 && v.patch === 0;
}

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

/** Reads the release target that the status word may carry; a warning where it is malformed. */
function readTarget(rawStatus: string): { target: Version | undefined; problem: string | undefined } {
  const word = rawStatus.trim().split(/[\s:;,(]/)[0] ?? "";
  const rest = rawStatus.trim().slice(word.length);
  const m = TARGET.exec(rest);
  if (m !== null) {
    // spec-graph reads a second target as malformed-release-target; so does this, and fails closed on it.
    if (TARGET_ANYWHERE.test(rest.slice(m[0].length))) {
      return {
        target: undefined,
        problem: `a second release target follows "${m[0].trim()}": a row names one release; it blocks every strict check, and report mode counts the row as untargeted`,
      };
    }
    return { target: { major: Number(m[1]), minor: Number(m[2]), patch: Number(m[3]) }, problem: undefined };
  }
  const attempt = TARGET_ATTEMPT.exec(rest);
  if (attempt !== null) {
    return {
      target: undefined,
      problem: `malformed release target "${attempt[0].trim()}": write "(before vX.Y.Z)" with the leading v and all three numbers; it blocks every strict check, and report mode counts the row as untargeted`,
    };
  }
  if (TARGET_ANYWHERE.test(rest)) {
    return {
      target: undefined,
      problem: `a release target must follow the status word directly, as in "decided (before vX.Y.Z)"; it blocks every strict check, and report mode counts the row as untargeted`,
    };
  }
  return { target: undefined, problem: undefined };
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
  // The only lines GFM may read as a delimiter row: each register table's own, under its header, and the --- lines of front matter.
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
      finding(index, "is a line GFM reads as the delimiter row of a table; a register file holds none but the one under a register table's header");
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
    if (!named) finding(j, "the key cell names nothing; it blocks every strict check", key);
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

/** The rows that block release `v`: open rows targeted at or below it, and for a major release the untargeted open rows too. */
export function blockersOf(rows: readonly RegisterRow[], closing: ReadonlySet<string>, v: Version): RegisterRow[] {
  return rows.filter(
    (row) => !closing.has(row.status) && (row.target === undefined ? isMajorRelease(v) : compareVersions(row.target, v) <= 0),
  );
}

/**
 * The rows that fail the strict check of release `v`: its blockers, and every row whose target is
 * malformed or whose key names nothing, whatever `v` and the row's status, since the release that row
 * meant or the row it is cannot be read. The strict check also fails on every warning (`check`).
 */
export function strictBlockersOf(rows: readonly RegisterRow[], closing: ReadonlySet<string>, v: Version): RegisterRow[] {
  const blockers = new Set(blockersOf(rows, closing, v));
  return rows.filter((row) => row.malformedTarget || row.malformedKey || blockers.has(row));
}

export interface Output {
  out(line: string): void;
  err(line: string): void;
}

function describe(row: RegisterRow): string {
  const target = row.malformedKey ? "malformed key" : row.malformedTarget ? "malformed target" : row.target === undefined ? "no target" : `before ${formatVersion(row.target)}`;
  return `${row.file}:${row.line} ${row.key} (${row.status || "no status"}, ${target})`;
}

/** Report mode: the open rows by target, and the untargeted ones that block the next major release. Never fails. */
export function report(ledger: Ledger, closing: ReadonlySet<string>, io: Output): number {
  for (const w of ledger.warnings) io.err(`warning: ${w.file}:${w.line} ${w.key}: ${w.message}`);
  const open = ledger.rows.filter((row) => !closing.has(row.status));
  const byTarget = new Map<string, { version: Version; keys: string[] }>();
  for (const row of open) {
    if (row.target === undefined) continue;
    const name = formatVersion(row.target);
    const entry = byTarget.get(name) ?? { version: row.target, keys: [] };
    entry.keys.push(row.key);
    byTarget.set(name, entry);
  }
  const untargeted = open.filter((row) => row.target === undefined).map((row) => row.key);
  io.out(`release-blockers: ${ledger.rows.length === 1 ? "1 register row" : `${ledger.rows.length} register rows`}, ${open.length} open`);
  const targets = [...byTarget.values()].sort((a, b) => compareVersions(a.version, b.version));
  if (targets.length === 0) io.out("  no open row names a release target");
  for (const { version, keys } of targets) {
    io.out(`  before ${formatVersion(version)}: ${blocks(keys.length)} it: ${keys.join(", ")}`);
  }
  io.out(`  untargeted: ${blocks(untargeted.length)} the next major release${untargeted.length > 0 ? `: ${untargeted.join(", ")}` : ""}`);
  return 0;
}

/** Strict mode: exits 1 while any warning remains or a row blocks `v`, malformed rows included, and lists them. */
export function check(ledger: Ledger, closing: ReadonlySet<string>, v: Version, io: Output): number {
  for (const w of ledger.warnings) io.err(`warning: ${w.file}:${w.line} ${w.key}: ${w.message}`);
  const blockers = strictBlockersOf(ledger.rows, closing, v);
  const major = isMajorRelease(v);
  const warned = ledger.warnings.length;
  if (blockers.length === 0 && warned === 0) {
    const clear = major ? "no open row remains" : "no open row targets it or an earlier release";
    io.out(`release-blockers: ${formatVersion(v)} is clear: ${clear}`);
    return 0;
  }
  if (warned > 0) io.err(`release-blockers: ${warned === 1 ? "1 warning blocks" : `${warned} warnings block`} ${formatVersion(v)}: every warning of report mode fails strict mode`);
  if (blockers.length > 0) {
    const scope = major ? "a major release waits for every open row" : "open rows targeted at or below it";
    const kinds = [blockers.some((row) => row.malformedTarget) ? "target" : "", blockers.some((row) => row.malformedKey) ? "key" : ""].filter(Boolean);
    const malformed = kinds.length === 0 ? "" : `; a malformed ${kinds.join(" or ")} blocks every release`;
    io.err(`release-blockers: ${blocks(blockers.length)} ${formatVersion(v)} (${scope}${malformed}):`);
    for (const row of blockers) io.err(`  ${describe(row)}`);
  }
  return 1;
}

function blocks(n: number): string {
  return n === 1 ? "1 row blocks" : `${n} rows block`;
}

/** Reads every register file that `.spec-graph.json` under `root` names. */
export function readLedger(root: string): { ledger: Ledger; closing: ReadonlySet<string> } {
  const config = readRegisterConfig(fs.readFileSync(path.join(root, ".spec-graph.json"), "utf8"));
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
  return { ledger: { rows, warnings }, closing: config.closing };
}

/** The `version` and `date` of a document's frontmatter, the block between its first two `---` lines. */
export function readFrontmatter(text: string): { version?: string; date?: string } {
  const lines = text.split(/\r?\n/);
  const found: { version?: string; date?: string } = {};
  if (lines[0] !== "---") return found;
  for (let i = 1; i < lines.length && lines[i] !== "---"; i += 1) {
    const m = /^(version|date):\s*(\S+)\s*$/.exec(lines[i]!);
    if (m !== null) found[m[1] as "version" | "date"] = m[2]!;
  }
  return found;
}

/** The committer date, YYYY-MM-DD, of the last commit that changed `file` under `root`, by git. */
export function gitLastChange(root: string, file: string): string | undefined {
  try {
    const date = execFileSync("git", ["-C", root, "log", "-1", "--format=%cs", "--", file], { encoding: "utf8" }).trim();
    return date === "" ? undefined : date;
  } catch {
    return undefined;
  }
}

/**
 * Why each document of spec/ blocks release `v`: a frontmatter whose `version` is not `v`, whose
 * `date` is missing, malformed or earlier than the document's last change, or a last change that
 * cannot be read. Empty when spec/ holds no Markdown file.
 */
export function frontmatterBlockersOf(root: string, v: Version, lastChange: (file: string) => string | undefined): string[] {
  const dir = path.join(root, "spec");
  const files = fs.existsSync(dir) ? fs.readdirSync(dir).filter((name) => name.endsWith(".md")).sort() : [];
  const blockers: string[] = [];
  for (const name of files) {
    const file = `spec/${name}`;
    const { version, date } = readFrontmatter(fs.readFileSync(path.join(dir, name), "utf8"));
    const parsed = version === undefined ? undefined : parseVersion(version);
    if (parsed === undefined || compareVersions(parsed, v) !== 0) {
      blockers.push(`${file}: version ${version ?? "missing"}, not ${formatVersion(v).slice(1)}`);
    }
    const changed = lastChange(file);
    if (date === undefined || !/^\d{4}-\d{2}-\d{2}$/.test(date)) {
      blockers.push(`${file}: date ${date ?? "missing"}, not a YYYY-MM-DD date`);
    } else if (changed === undefined) {
      blockers.push(`${file}: git gives no last change of it`);
    } else if (date < changed) {
      blockers.push(`${file}: date ${date} is earlier than its last change, ${changed}`);
    }
  }
  return blockers;
}

/** The frontmatter part of strict mode: exits 1 and lists each document of spec/ that blocks `v`. */
export function checkFrontmatter(root: string, v: Version, io: Output, lastChange: (file: string) => string | undefined): number {
  const blockers = frontmatterBlockersOf(root, v, lastChange);
  if (blockers.length === 0) return 0;
  io.err(`release-blockers: the frontmatter of spec/ blocks ${formatVersion(v)} (the release commit sets each version and date):`);
  for (const line of blockers) io.err(`  ${line}`);
  return 1;
}

const USAGE = "usage: node scripts/release-blockers.ts [--release vX.Y.Z]";

/** The command line: report mode with no arguments, strict mode with `--release <V>`. Returns the exit code. */
export function main(
  argv: readonly string[],
  root: string,
  io: Output,
  lastChange: (file: string) => string | undefined = (file) => gitLastChange(root, file),
): number {
  let release: string | undefined;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i]!;
    if (arg === "--release" && i + 1 < argv.length && release === undefined) {
      release = argv[i + 1];
      i += 1;
    } else if (arg.startsWith("--release=") && release === undefined) {
      release = arg.slice("--release=".length);
    } else {
      io.err(`release-blockers: unexpected argument "${arg}"`);
      io.err(USAGE);
      return 2;
    }
  }
  let version: Version | undefined;
  if (release !== undefined) {
    version = parseVersion(release);
    if (version === undefined) {
      io.err(`release-blockers: "${release}" is not a release version: write vX.Y.Z or X.Y.Z`);
      return 2;
    }
  }
  let read: ReturnType<typeof readLedger>;
  try {
    read = readLedger(root);
  } catch (error) {
    io.err(`release-blockers: ${error instanceof Error ? error.message : String(error)}`);
    return 2;
  }
  if (version === undefined) return report(read.ledger, read.closing, io);
  const rows = check(read.ledger, read.closing, version, io);
  return Math.max(rows, checkFrontmatter(root, version, io, lastChange));
}

if (process.argv[1] !== undefined && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  process.exitCode = main(process.argv.slice(2), process.cwd(), {
    out: (line) => console.log(line),
    err: (line) => console.error(line),
  });
}
