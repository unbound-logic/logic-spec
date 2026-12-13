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

import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { readRegisterConfig, readRegisters, type Ledger, type Output, type RegisterRow, type Version } from "./register-form.ts";
import { frontmatterBlockersOf, gitLastChange } from "./release-frontmatter.ts";

// The reading half moved to scripts/register-form.ts and the frontmatter half to scripts/release-frontmatter.ts; this script
// imports both, so no code is duplicated, until the release gate replaces it.
export {
  keyText,
  parseRegister,
  readRegisterConfig,
  splitRow,
  statusWord,
  type Ledger,
  type Output,
  type RegisterConfig,
  type RegisterRow,
  type Version,
  type Warning,
} from "./register-form.ts";
export { gitLastChange, readFrontmatter } from "./release-frontmatter.ts";

const VERSION = /^v?(\d+)\.(\d+)\.(\d+)$/i;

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
  return { ledger: readRegisters(root, config), closing: config.closing };
}

/** The frontmatter part of strict mode: exits 1 and lists each document of spec/ that blocks `v`. */
export function checkFrontmatter(root: string, v: Version, io: Output, lastChange: (file: string) => string | undefined): number {
  const blockers = frontmatterBlockersOf(root, formatVersion(v).slice(1), lastChange);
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
