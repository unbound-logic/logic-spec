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
//   node scripts/release-blockers.ts                    report mode: lists the open targeted rows
//                                                       by target and the untargeted ones; exits 0
//   node scripts/release-blockers.ts --release vX.Y.Z   strict mode: exits 1 and lists the blockers
//                                                       of vX.Y.Z if any remain
//
// Strict mode also holds the documents of spec/ to the release: each Markdown file directly under
// spec/ opens with a frontmatter whose `version` is X.Y.Z and whose `date` (YYYY-MM-DD) is no earlier
// than the committer date of the last commit that changed the file, so the release commit sets both
// ([[release-frontmatter-set]]). A document whose frontmatter lacks either, or whose last change git
// cannot give, blocks the release.
//
// A target that does not follow the pattern is a warning naming its row, and in report mode the row
// counts as untargeted. Strict mode fails closed: every malformed target also blocks the release,
// whatever its version and the row's status, since the intended target cannot be read, so a typo
// never lets a tag pass. A configuration or register that cannot be read exits 2. The pattern is
// fixed by agreement with spec-graph, which plans to read the same targets; it is not configurable.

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
  /** The key cell opens with an anchor and holds no key after it, so the row cannot be named. */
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
  readonly closing: ReadonlySet<string>;
}

const VERSION = /^v?(\d+)\.(\d+)\.(\d+)$/i;
/** A target written directly after the status word, in the agreed form. */
const TARGET = /^\s*\(\s*before\s+v(\d+)\.(\d+)\.(\d+)\s*\)/i;
/** A target written directly after the status word, in any form. */
const TARGET_ATTEMPT = /^\s*\(\s*before\b[^)]*\)?/i;
/** A target anywhere in the status cell. */
const TARGET_ANYWHERE = /\(\s*before\b/i;
/** spec-graph's register columns: the first header naming a key, and the first naming a status. */
const KEY_COLUMNS = /^(?:id|ids|ref|reference|key|no|number|#|adr|rfc|kep|oi|decision|spec|specification)$/;
const STATUS_COLUMNS = /^(?:status|state|stage|lifecycle|phase)$/;
const EMPTY_CELL = /^(?:-+|—|–|n\/?a|none|nil|tbd|\.)$/i;
const NAMES = /[\p{L}\p{N}]/u;
const DELIMITER_CELL = /^:?-+:?$/;
const LINK = /!?\[([^\]]*)\]\(([^)]*)\)/g;
const GLOB = /[*?[\]{}]/;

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

/**
 * Splits a table line into cells at its unescaped pipes, as spec-graph does: a pipe inside a code
 * span or after a backslash is content, and a pipe opening or closing the line is a border. A line
 * with no such pipe has no cells.
 */
export function splitRow(line: string): string[] {
  const bounds: number[] = [];
  let i = 0;
  while (i < line.length) {
    const ch = line[i];
    if (ch === "\\") {
      i += 2;
    } else if (ch === "`") {
      const n = runOf(line, i);
      const close = closingRun(line, i + n, n);
      i = close === -1 ? i + n : close + n;
    } else {
      if (ch === "|") bounds.push(i);
      i += 1;
    }
  }
  if (bounds.length === 0) return [];
  const cells: string[] = [];
  let cursor = line.slice(0, bounds[0]).trim() === "" ? (bounds.shift() as number) + 1 : 0;
  for (const bound of bounds) {
    cells.push(line.slice(cursor, bound).trim());
    cursor = bound + 1;
  }
  const rest = line.slice(cursor).trim();
  if (rest.length > 0) cells.push(rest);
  return cells;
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

function headerName(text: string): string {
  return flatCell(text)
    .toLowerCase()
    .replace(/[^a-z0-9/#\s-]/g, "")
    .trim();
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
 * The rows of the register tables of one Markdown file: tables whose header names a key column
 * and a status column, as spec-graph finds them. Fenced code blocks and HTML comments hold no
 * table. Each row's status word and release target are read from its status cell.
 */
export function parseRegister(text: string, file: string): Ledger {
  const lines = text.split(/\r?\n/);
  const rows: RegisterRow[] = [];
  const warnings: Warning[] = [];
  // Lines that can hold a table row: not in a fence or comment, not a heading, not blank.
  const usable: boolean[] = [];
  let fence: { char: string; length: number } | undefined;
  let comment = false;
  for (const line of lines) {
    if (fence !== undefined) {
      const close = /^ {0,3}(`{3,}|~{3,})\s*$/.exec(line);
      if (close !== null && close[1]![0] === fence.char && close[1]!.length >= fence.length) fence = undefined;
      usable.push(false);
      continue;
    }
    if (comment) {
      if (line.includes("-->")) comment = false;
      usable.push(false);
      continue;
    }
    const open = /^ {0,3}(`{3,}|~{3,})/.exec(line);
    if (open !== null) {
      fence = { char: open[1]![0]!, length: open[1]!.length };
      usable.push(false);
      continue;
    }
    if (/^\s*<!--/.test(line)) {
      comment = !line.includes("-->", line.indexOf("<!--") + 4);
      usable.push(false);
      continue;
    }
    usable.push(line.trim() !== "" && !/^ {0,3}#/.test(line));
  }

  for (let i = 0; i + 1 < lines.length; i += 1) {
    if (!usable[i] || !usable[i + 1]) continue;
    const headers = splitRow(lines[i]!);
    if (headers.length === 0) continue;
    const marks = splitRow(lines[i + 1]!);
    if (marks.length !== headers.length || !marks.every((cell) => DELIMITER_CELL.test(cell))) continue;
    let keyColumn = -1;
    let statusColumn = -1;
    headers.forEach((header, column) => {
      const name = headerName(header);
      if (keyColumn === -1 && KEY_COLUMNS.test(name)) keyColumn = column;
      else if (statusColumn === -1 && STATUS_COLUMNS.test(name)) statusColumn = column;
    });
    let j = i + 2;
    for (; j < lines.length && usable[j]; j += 1) {
      const cells = splitRow(lines[j]!);
      if (cells.length === 0) break;
      if (keyColumn === -1 || statusColumn === -1) continue;
      const keyCell = cells[keyColumn];
      if (keyCell === undefined) continue;
      const shown = flatCell(keyText(keyCell));
      const named = NAMES.test(shown) && !EMPTY_CELL.test(shown);
      // A cell that names nothing is no row, as spec-graph reads it. A cell that names nothing only once its anchor is
      // taken off is still a row, named by its whole cell, and fails closed: an open target there must not slip.
      const whole = flatCell(keyCell);
      const malformedKey = !named && shown !== whole && NAMES.test(whole);
      if (!named && !malformedKey) continue;
      const key = named ? shown : whole;
      const said = flatCell(cells[statusColumn] ?? "");
      const rawStatus = EMPTY_CELL.test(said) ? "" : said;
      const { target, problem } = readTarget(rawStatus);
      const line = j + 1;
      rows.push({ file, line, key, rawStatus, status: statusWord(rawStatus), target, malformedTarget: problem !== undefined, malformedKey });
      if (problem !== undefined) warnings.push({ file, line, key, message: problem });
      if (malformedKey) warnings.push({ file, line, key, message: "the key cell holds an anchor and no key after it; it blocks every strict check" });
    }
    i = j - 1;
  }
  return { rows, warnings };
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
  for (const [word, status] of Object.entries(statuses)) {
    if (isRecord(status) && status["closes"] === true) closing.add(word.toLowerCase());
  }
  if (closing.size === 0) throw new Error(".spec-graph.json: no register status closes a row");
  return { files: files as string[], closing };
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
 * malformed, whatever `v` and the row's status, since the release that row meant cannot be read.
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

/** Strict mode: exits 1 and lists the rows that block `v`, malformed targets included, if any remain. */
export function check(ledger: Ledger, closing: ReadonlySet<string>, v: Version, io: Output): number {
  for (const w of ledger.warnings) io.err(`warning: ${w.file}:${w.line} ${w.key}: ${w.message}`);
  const blockers = strictBlockersOf(ledger.rows, closing, v);
  const major = isMajorRelease(v);
  if (blockers.length === 0) {
    const clear = major ? "no open row remains" : "no open row targets it or an earlier release";
    io.out(`release-blockers: ${formatVersion(v)} is clear: ${clear}`);
    return 0;
  }
  const scope = major ? "a major release waits for every open row" : "open rows targeted at or below it";
  const kinds = [blockers.some((row) => row.malformedTarget) ? "target" : "", blockers.some((row) => row.malformedKey) ? "key" : ""].filter(Boolean);
  const malformed = kinds.length === 0 ? "" : `; a malformed ${kinds.join(" or ")} blocks every release`;
  io.err(`release-blockers: ${blocks(blockers.length)} ${formatVersion(v)} (${scope}${malformed}):`);
  for (const row of blockers) io.err(`  ${describe(row)}`);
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
    const parsed = parseRegister(fs.readFileSync(path.join(root, file), "utf8"), file);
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
