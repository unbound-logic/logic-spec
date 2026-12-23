// Tests of scripts/register-form.ts ([[release-blockers-defined]], [[release-target-syntax]]): .spec-graph.json held to
// the literal, the canonical form a register file is read in, how a status cell names the release its row must close
// before, the contract of spec-graph's JSON report, the agreement of the two readers, and verify's run of spec-graph.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import {
  agree,
  CERTIFIED_SPEC_GRAPH,
  certificationFindings,
  checkConfig,
  checkForm,
  childEnv,
  jsonDifference,
  keyText,
  LITERAL,
  main,
  manifest,
  packageDigest,
  parseRegister,
  refusedPath,
  resolveSpecGraph,
  runNode,
  SPEC_GRAPH_CONFIG,
  SPEC_GRAPH_LOCK_KEYS,
  splitRow,
  statusWord,
  stoppedBy,
  validateReport,
  verify,
  type CertifiedSpecGraph,
  type Deps,
  type Output,
  type RegisterRow,
  type ReportRegister,
  type Run,
} from "../scripts/register-form.ts";
import { runGate } from "../scripts/release-gate.ts";
import { certifiedRoot, certifiesLine, FAKE_VERSION, fakeFiles, lockEntry, lockText, oracleDigest, PACKAGE, recordText, type Fake } from "./spec-graph-fake.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));
const REGISTER = "docs/design-review.md";
/** The certified spec-graph of this checkout, run as the gate and verify run it. */
const REAL: Deps = { specGraph: () => resolveSpecGraph(REPO), runner: runNode };
const PIN = CERTIFIED_SPEC_GRAPH.version;

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

function temporary(prefix: string): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), prefix));
  roots.push(root);
  return root;
}

function write(root: string, file: string, text: string | Uint8Array): void {
  fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
  fs.writeFileSync(path.join(root, file), text);
}

function git(cwd: string, ...args: string[]): string {
  const result = spawnSync("git", ["-C", cwd, ...args], { env: childEnv(), shell: false, encoding: "utf8" });
  assert.equal(result.status, 0, `git ${args.join(" ")}: ${result.stderr}`);
  return result.stdout.trim();
}

/** An Output that keeps what it is told. */
function capture(): { io: Output; out: string[]; err: string[] } {
  const out: string[] = [];
  const err: string[] = [];
  return { io: { out: (line) => out.push(line), err: (line) => err.push(line) }, out, err };
}

/** A root holding the register file only, as the form check reads it. */
function formRoot(ledger: string | Uint8Array): string {
  const root = temporary("register-form-");
  write(root, REGISTER, ledger);
  return root;
}

/**
 * A git root of its own, holding the literal configuration, a README and a spec/ document whose frontmatter names v0.7.0,
 * with its HEAD on this repository's HEAD and this repository's objects reachable through git's alternates, so that the
 * commits today's ledger cites resolve. `commit` adds its register and commits it, so that the gate reads a clean tree.
 */
function scratchRoot(): string {
  const root = temporary("register-form-git-");
  git(root, "init", "--quiet");
  const objects = path.resolve(REPO, git(REPO, "rev-parse", "--git-common-dir"), "objects");
  write(root, ".git/objects/info/alternates", `${objects}\n`);
  git(root, "update-ref", "HEAD", git(REPO, "rev-parse", "HEAD"));
  write(root, ".spec-graph.json", `${JSON.stringify(SPEC_GRAPH_CONFIG, null, 2)}\n`);
  write(root, "README.md", "# Fixture\n\nNothing.\n");
  write(root, "spec/fixture.md", "---\nversion: 0.7.0\ndate: 2999-12-31\n---\n\n# Fixture\n\nNothing.\n");
  return root;
}

function commit(root: string, ledger: string): void {
  write(root, REGISTER, ledger);
  git(root, "add", "-A");
  git(root, "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false", "commit", "--quiet", "--no-verify", "--allow-empty", "-m", "chore: the fixture");
}

function table(...rows: string[]): string {
  return ["| Key | Problem | Resolution | Status |", "| :--- | :--- | :--- | :--- |", ...rows].join("\r\n");
}

function row(key: string, status: string): string {
  return `| \`${key}\` | A problem. | **Decided (Norman, 2026-11-30).** A rule. | ${status} |`;
}

function keysOf(rows: readonly RegisterRow[]): string[] {
  return rows.map((r) => r.key);
}

test("the parser reads the rows of the register tables of the canonical form, and every other table is a warning", () => {
  const text = [
    "# Ledger",
    "",
    "| Key | Problem | Resolution | Status |",
    "| --- | --- | --- | :---: |",
    "| `k1` | p | r | decided |",
    "| [`k2`](#k2) | p | r | done: [a link](x.md) |",
    "",
    "```",
    "| Key | Problem | Resolution | Status |",
    "| --- | --- | --- | --- |",
    "| `fenced` | p | r | open (before v0.1.0) |",
    "```",
    "",
    "| Key | Problem | Resolution | Status |",
    "|---|---|---|---|",
    "| `k3` | p | r | superseded |",
  ].join("\r\n");
  const { rows, warnings } = parseRegister(text, "docs/x.md");
  assert.deepEqual(keysOf(rows), ["k1", "k2", "k3"]);
  assert.deepEqual(
    rows.map((r) => [r.line, r.status, r.rawStatus]),
    [
      [5, "decided", "decided"],
      [6, "done", "done: a link"],
      [16, "superseded", "superseded"],
    ],
  );
  assert.equal(rows[0]!.file, "docs/x.md");
  assert.deepEqual(warnings, []);
  // A table of any other header, and a pipe in prose, are lines outside the canonical form: no rows, and a warning each.
  const other = parseRegister(
    ["Intro | with a pipe.", "", "| Key | Status |", "| --- | --- |", "| `n1` | decided |", "", "| Status | Note | ID |", "| --- | --- | --- |", "| open | x | `k3` |"].join("\n"),
    "docs/x.md",
  );
  assert.deepEqual(other.rows, []);
  assert.deepEqual(
    other.warnings.map((w) => w.line),
    // Each line of a pipe, and the delimiter rows (4 and 8) once more, as lines GFM reads as a delimiter row.
    [1, 3, 4, 5, 7, 8, 9, 4, 8],
  );
});

test("a key cell that opens with an explicit anchor is named by the key it shows, as spec-graph names it", () => {
  const { rows } = parseRegister(
    table(
      '| <a id="k-anchored"></a>`k-anchored` | x | y | decided (before v0.7.0) |',
      "| <span id='k-span'></span>`k-span` | x | y | open |",
      '| <a name="k-name"></a>`k-name` | x | y | open |',
      '| <b name="b-name"></b>`k-bold` | x | y | open |',
      '| <a href="#x"></a>`k-href` | x | y | open |',
    ),
    "f.md",
  );
  // A `name` on any element but `<a>`, or no anchor at all, is no row anchor: the cell is read whole.
  assert.deepEqual(keysOf(rows), ["k-anchored", "k-span", "k-name", '<b name="b-name"></b>k-bold', '<a href="#x"></a>k-href']);
  assert.deepEqual(rows[0]!.target, { major: 0, minor: 7, patch: 0 });
  assert.equal(keyText('<a id="k"></a> `k`'), "`k`");
  assert.equal(keyText("`k`"), "`k`");
});

test("a key cell that names nothing is a row named by its whole cell and a warning, which fails the form check", () => {
  const { rows, warnings } = parseRegister(
    table(
      '| <a id="x-alone"></a> | x | y | open (before v0.7.0) |',
      '| <a id="x-tbd"></a>`TBD` | x | y | decided |',
      "| - | a placeholder with no anchor is a row too | y | open |",
      "|  | an empty key cell is a row too | y | open |",
      '| <a id="k-ok"></a>`k-ok` | x | y | open (before v0.9.0) |',
    ),
    REGISTER,
  );
  assert.deepEqual(
    rows.map((r) => [r.key, r.malformedKey, r.target === undefined]),
    [
      ['<a id="x-alone"></a>', true, false],
      ['<a id="x-tbd"></a>TBD', true, true],
      ["-", true, true],
      ["(line 6)", true, true],
      ["k-ok", false, false],
    ],
  );
  const named = warnings.filter((w) => /the key cell names nothing/.test(w.message));
  assert.deepEqual(named.map((w) => [w.key, w.line]), [['<a id="x-alone"></a>', 3], ['<a id="x-tbd"></a>TBD', 4], ["-", 5], ["(line 6)", 6]]);
  // An anchor that opens no key of its own id is HTML outside the canonical form, a warning of its own.
  assert.deepEqual(
    warnings.filter((w) => /holds HTML/.test(w.message)).map((w) => w.line),
    [3, 4],
  );
  // A closed row whose key names nothing fails the form check all the same.
  const { io, err } = capture();
  assert.equal(checkForm(formRoot(table('| <a id="x-alone"></a> | x | y | done: `x` (commit "feat: y") |')), io).code, 1);
  assert.match(err.join("\n"), /^register-form: warning: docs\/design-review\.md:3 <a id="x-alone"><\/a>: the key cell names nothing/m);
});

test("where the two readers would read a status cell apart, register-form refuses it", () => {
  const text = table(
    row("see-then-target", "open; see (before v0.8.0)"),
    row("second-target", "open (before v0.8.0) (before v0.9.0)"),
    row("off-pattern", "open (before v0.8)"),
    '| <a id="x-alone"></a> | x | y | open (before v0.8.0) |',
    row("no-space", "open (before0.7.0)"),
    row("leading-zero", "open (before v0.07.0)"),
  );
  // spec-graph reads a target after other words and blocks v0.8.0 with it, reads no row for an anchor with no key, and
  // refuses the rest as malformed-release-target; register-form refuses each as a malformed target or key, a warning.
  const ours = parseRegister(text, "f.md").rows;
  assert.deepEqual(
    ours.map((r) => [r.key, r.malformedTarget || r.malformedKey]),
    [
      ["see-then-target", true],
      ["second-target", true],
      ["off-pattern", true],
      ['<a id="x-alone"></a>', true],
      ["no-space", true],
      ["leading-zero", true],
    ],
  );
  const { io } = capture();
  assert.equal(checkForm(formRoot(text), io).code, 1);
});

test(".spec-graph.json is the literal: today's file passes, as do its CRLF and LF forms", () => {
  const { io, err } = capture();
  assert.equal(checkConfig(REPO, io), 0, err.join("\n"));
  const text = `${JSON.stringify(SPEC_GRAPH_CONFIG, null, 2)}\n`;
  for (const form of [text, text.replace(/\n/g, "\r\n")]) {
    const root = temporary("register-form-config-");
    write(root, ".spec-graph.json", form);
    assert.equal(checkConfig(root, io), 0, JSON.stringify(form.slice(0, 20)));
  }
  assert.deepEqual(err, []);
  // The literal is the configuration the reading uses: its register files, status words and closing statuses.
  assert.deepEqual(LITERAL.files, [REGISTER]);
  assert.deepEqual([...LITERAL.words], ["open", "proposed", "decided", "done", "superseded"]);
  assert.deepEqual([...LITERAL.closing], ["done", "superseded"]);
});

test("any other .spec-graph.json exits 2 and names the path of the first difference", () => {
  const literal = (): Record<string, unknown> => structuredClone(SPEC_GRAPH_CONFIG) as unknown as Record<string, unknown>;
  const registers = (config: Record<string, unknown>): Record<string, unknown> => config["registers"] as Record<string, unknown>;
  const cases: [string, Record<string, unknown>, RegExp][] = [];
  for (const rule of ["unmet-release-target", "malformed-release-target"]) {
    for (const level of ["off", "warn", "info"]) {
      cases.push([`${rule} ${level}`, { ...literal(), severities: { [rule]: level } }, /at \$\.severities: a key the literal does not hold/]);
    }
  }
  const closes = literal();
  (registers(closes)["statuses"] as Record<string, unknown>)["open"] = { closes: true };
  cases.push(["closes: true on open", closes, /at \$\.registers\.statuses\.open\.closes: a key the literal does not hold/]);
  cases.push(["an added baseline", { ...literal(), baseline: "baseline.json" }, /at \$\.baseline: a key the literal does not hold/]);
  cases.push(["an added ignore", { ...literal(), ignore: ["docs/x.md"] }, /at \$\.ignore: a key the literal does not hold/]);
  cases.push(["an empty severities", { ...literal(), severities: {} }, /at \$\.severities: a key the literal does not hold/]);
  const untargeted = literal();
  delete registers(untargeted)["untargeted"];
  cases.push(["no untargeted", untargeted, /at \$\.registers\.untargeted: missing/]);
  cases.push(["strict as a string", { ...literal(), strict: "true" }, /at \$\.strict: a string, not a boolean/]);
  const files = literal();
  registers(files)["files"] = ["docs/design-review.md", "docs/other.md"];
  cases.push(["a second register file", files, /at \$\.registers\.files: 2 entries, not 1/]);
  for (const [name, config, message] of cases) {
    const root = temporary("register-form-config-");
    write(root, ".spec-graph.json", JSON.stringify(config));
    const { io, err } = capture();
    assert.equal(checkConfig(root, io), 2, name);
    assert.match(err.join("\n"), message, name);
  }
  const bytes: [string, Uint8Array | undefined, RegExp][] = [
    ["a byte order mark", Buffer.from(`\uFEFF${JSON.stringify(SPEC_GRAPH_CONFIG)}`), /opens with a byte order mark/],
    ["bytes that are not UTF-8", Buffer.concat([Buffer.from(JSON.stringify(SPEC_GRAPH_CONFIG)), Buffer.from([0xff])]), /is not valid UTF-8/],
    ["text that is not JSON", Buffer.from("{"), /is not JSON/],
    ["no file", undefined, /cannot be read/],
  ];
  for (const [name, content, message] of bytes) {
    const root = temporary("register-form-config-");
    if (content !== undefined) write(root, ".spec-graph.json", content);
    const { io, err } = capture();
    assert.equal(checkConfig(root, io), 2, name);
    assert.match(err.join("\n"), message, name);
  }
});

test("jsonDifference compares type, key set and order at every node", () => {
  assert.equal(jsonDifference({ a: [1, { b: null }] }, { a: [1, { b: null }] }), undefined);
  assert.equal(jsonDifference({ a: [1, 2] }, { a: [2, 1] }), "$.a[0]: 1, not 2");
  assert.equal(jsonDifference({ a: 1 }, { a: "1" }), "$.a: a number, not a string");
  assert.equal(jsonDifference({ a: null }, { a: {} }), "$.a: a null, not a object");
  assert.equal(jsonDifference({ a: [] }, { a: {} }), "$.a: a array, not a object");
  assert.equal(jsonDifference({}, { "a b": 1 }), '$["a b"]: missing');
  assert.equal(jsonDifference({ a: 1, b: 2 }, { a: 1 }), "$.b: a key the literal does not hold");
  assert.equal(jsonDifference(-0, 0), "$: 0, not 0");
});

/** The fixture file written for each glob of .spec-graph.json that reads documents; every such glob must be here. */
const FIXTURE_FOR_GLOB: Readonly<Record<string, string>> = { "spec/**/*.md": "spec/fixture.md", "README.md": "README.md" };

/**
 * Runs package.json's own spec-graph script, as npm runs it, in a root of its own holding the real .spec-graph.json, with
 * `--format json` after it, and returns its exit code and the findings of its JSON report, which no platform's output style
 * changes.
 */
function specGraphRun(ledger: string): { code: number | null; findings: { rule: string; file: string; line: number }[]; output: string } {
  const script = (JSON.parse(fs.readFileSync(path.join(REPO, "package.json"), "utf8")) as { scripts: Record<string, string> }).scripts["spec-graph"];
  assert.ok(script, "package.json has a spec-graph script");
  const config = JSON.parse(fs.readFileSync(path.join(REPO, ".spec-graph.json"), "utf8")) as typeof SPEC_GRAPH_CONFIG;
  const root = temporary("register-form-sg-");
  fs.copyFileSync(path.join(REPO, ".spec-graph.json"), path.join(root, ".spec-graph.json"));
  // One file for each place the configuration reads: the register files hold the ledger, the others a line of text.
  for (const glob of [...config.claims.files, ...config.orientation.files]) {
    const file = FIXTURE_FOR_GLOB[glob];
    assert.ok(file !== undefined, `a fixture file is named for the glob ${glob}`);
    write(root, file, "# Fixture\n\nNothing.\n");
  }
  for (const file of config.registers.files) write(root, file, ledger);
  const bin = path.join(REPO, "node_modules", ".bin");
  const env = { ...process.env, PATH: `${bin}${path.delimiter}${process.env.PATH ?? ""}` };
  const result = spawnSync(`${script} --format json`, { cwd: root, env, shell: true, encoding: "utf8" });
  const output = `${result.stdout}\n${result.stderr}`;
  const report = JSON.parse(result.stdout) as { tool?: string; schemaVersion?: number; findings?: { rule: string; file: string; line: number }[] };
  assert.equal(report.tool, "spec-graph", output);
  assert.equal(report.schemaVersion, 2, output);
  assert.ok(Array.isArray(report.findings), output);
  return { code: result.status, findings: report.findings, output };
}

test("npm run spec-graph, with the real configuration and script, fails on a malformed target", () => {
  // release-target-syntax says so of `npm run spec-graph`; this holds the outcome, whatever the configuration, the
  // script or the pinned spec-graph would make of it.
  const ledger = (...statuses: string[]): string =>
    `# Ledger\n\n${table(...statuses.map((status, i) => row(`fixture-row-${"abcd"[i]}`, status)))}\n`;
  const good = specGraphRun(ledger("open (before v0.7.0)", "open (before v0.8.0)", "open (before v0.9.0)", "open"));
  assert.equal(good.code, 0, `the control run passes: ${good.output}`);
  assert.deepEqual(good.findings.filter((f) => f.rule === "malformed-release-target"), [], good.output);
  const bad = specGraphRun(ledger("open (before v0.7)", "open (before v0.8.0) (before v0.9.0)", "open (before0.7.0)", "open (before v0.07.0)"));
  assert.notEqual(bad.code, 0, "the run fails");
  // The four rows are lines 5 to 8 of the register file, under its heading, a blank line, the header and the delimiter row.
  assert.deepEqual(
    bad.findings.filter((f) => f.rule === "malformed-release-target").map((f) => [f.file, f.line]),
    [5, 6, 7, 8].map((line) => [REGISTER, line]),
    bad.output,
  );
});

test("a pipe inside a code span or escaped by a backslash does not split a cell", () => {
  assert.deepEqual(splitRow("| `k` | `a | b` and \\| c | decided |"), ["`k`", "`a | b` and \\| c", "decided"]);
  assert.deepEqual(splitRow("| ``a ` | b`` | x"), ["``a ` | b``", "x"]);
  // An unclosed backtick is literal, so the pipe after it splits.
  assert.deepEqual(splitRow("| `a | b |"), ["`a", "b"]);
  assert.deepEqual(splitRow("no pipe here"), []);
  const { rows } = parseRegister(table("| `k` | `|Dom(B)|` is empty | x | decided (before v0.7.0) |"), "f.md");
  assert.deepEqual(rows.map((r) => [r.key, r.status, r.target]), [["k", "decided", { major: 0, minor: 7, patch: 0 }]]);
});

test("a status cell may name the release its row must close before, and spec-graph still reads the status word", () => {
  const { rows, warnings } = parseRegister(
    table(
      row("plain", "decided (before v0.7.0)"),
      row("ten", "proposed (before v0.10.0)"),
      row("cited", 'done (before v0.6.0): `x` (commit "feat: y")'),
      row("bare", "decided"),
      row("spaced", "Decided (  BEFORE   V1.2.3 )"),
      row("tight", "open(before v0.7.0)"),
    ),
    "f.md",
  );
  assert.deepEqual(
    rows.map((r) => [r.key, r.status, r.target]),
    [
      ["plain", "decided", { major: 0, minor: 7, patch: 0 }],
      ["ten", "proposed", { major: 0, minor: 10, patch: 0 }],
      ["cited", "done", { major: 0, minor: 6, patch: 0 }],
      ["bare", "decided", undefined],
      ["spaced", "decided", { major: 1, minor: 2, patch: 3 }],
      ["tight", "open", { major: 0, minor: 7, patch: 0 }],
    ],
  );
  // The target is read as spec-graph reads it, but an open row's status cell is written exactly: its word in the
  // case .spec-graph.json writes it, then one space and the target, and nothing else.
  assert.deepEqual(
    warnings.map((w) => [w.key, w.message]),
    [
      ["spaced", 'the status cell opens with "Decided", not with a status word of .spec-graph.json written plainly'],
      ["tight", 'the status cell of an open row is its word alone or "open (before vX.Y.Z)", not "open(before v0.7.0)"'],
    ],
  );
  // spec-graph's statusWord cuts at whitespace and "(", so the target leaves the status as it was.
  assert.equal(statusWord("decided (before v0.7.0)"), "decided");
  assert.equal(statusWord("Done: x"), "done");
  assert.equal(statusWord(""), "");
});

test("a malformed or misplaced target is a warning naming its row, and the row is read as untargeted", () => {
  const { rows, warnings } = parseRegister(
    table(
      row("no-v", "decided (before 0.7.0)"),
      row("two-numbers", "decided (before v0.7)"),
      row("bare-v", "decided (before 0.7)"),
      row("pre-release", "decided (before v0.7.0-rc.1)"),
      row("unclosed", "decided (before v0.7.0"),
      row("misplaced", "decided: wait (before v0.7.0)"),
      row("second", "decided (before v0.7.0) (before v0.8.0)"),
      row("prose", "decided (beforehand)"),
    ),
    REGISTER,
  );
  assert.ok(rows.every((r) => r.target === undefined && r.status === "decided"));
  // Each open row's status cell is outside the exact grammar as well, "(beforehand)" included: a warning of its own.
  const grammar = (w: { message: string }): boolean => /the status cell of an open row/.test(w.message);
  assert.deepEqual(warnings.filter(grammar).map((w) => w.key), ["no-v", "two-numbers", "bare-v", "pre-release", "unclosed", "misplaced", "second", "prose"]);
  const targets = warnings.filter((w) => !grammar(w));
  assert.deepEqual(
    targets.map((w) => [w.key, w.line, w.file]),
    [
      ["no-v", 3, REGISTER],
      ["two-numbers", 4, REGISTER],
      ["bare-v", 5, REGISTER],
      ["pre-release", 6, REGISTER],
      ["unclosed", 7, REGISTER],
      ["misplaced", 8, REGISTER],
      ["second", 9, REGISTER],
    ],
  );
  assert.match(targets[1]!.message, /malformed release target "\(before v0\.7\)"/);
  assert.match(targets[5]!.message, /must follow the status word directly/);
  assert.match(targets[6]!.message, /a second release target follows "\(before v0\.7\.0\)"/);
  assert.deepEqual(
    rows.map((r) => [r.key, r.malformedTarget]),
    [
      ["no-v", true],
      ["two-numbers", true],
      ["bare-v", true],
      ["pre-release", true],
      ["unclosed", true],
      ["misplaced", true],
      ["second", true],
      ["prose", false],
    ],
  );
});

/** Today's register file, read as a checkout gives it. */
const TODAY = fs.readFileSync(path.join(REPO, REGISTER), "utf8");
/** A key cell as the ledger writes it: the anchor, then the same key in backticks. */
const A = (id: string): string => `<a id="${id}"></a>\`${id}\``;
const H = "| Key | Problem | Resolution | Status |\n|---|---|---|---|";

/** Today's ledger with \`block\` after a new \`## 11. Notes\` heading, which the history guard allows. */
function appended(block: string): string {
  return `${TODAY.replace(/\s*$/, "")}\n\n## 11. Notes\n\n${block}`;
}

/** Today's ledger with \`line\` directly after the last row of §7's table. */
function afterSection7Table(line: string): string {
  const lines = TODAY.split("\n");
  const end = lines.findIndex((l) => l.startsWith("## 8. "));
  let last = end - 1;
  while (last > 0 && !lines[last]!.startsWith("| ")) last -= 1;
  assert.ok(last > 0 && lines.slice(0, last).some((l) => l.startsWith("## 7. ")), "§7 ends with a table");
  lines.splice(last + 1, 0, lines[last]!.endsWith("\r") ? `${line}\r` : line);
  return lines.join("\n");
}

const MUST_FAIL: Readonly<Record<string, string>> = {
  "M1 input 1, a pipe-less line after §7's table": afterSection7Table("TBD | a problem not yet named | - | open (before v0.7.0) |"),
  "a pipe-less line with no target after §7's table": afterSection7Table("TBD | x | - | open |"),
  "M1 input 2, a table headed ID": appended("| ID | Problem | Resolution | Status |\n|---|---|---|---|\n| TBD | a problem | - | open (before v0.7.0) |\n"),
  "a key TBD": appended(`${H}\n| TBD | x | y | open (before v0.7.0) |\n`),
  "an empty key cell": appended(`${H}\n|  | x | y | open |\n`),
  ...Object.fromEntries(
    [
      "open (before0.7.0)",
      "open (before v0.07.0)",
      "open; see (before v0.8.0)",
      "open (before v0.8.0) (before v0.9.0)",
      "open (until v0.7.0)",
      "open, blocks v0.7.0",
      "\u043epen (before v0.7.0)",
      "open\u00a0(before v0.7.0)",
      "open (before [v0.7.0](https://github.com/o/r/releases/tag/v0.7.0))",
    ].map((status) => [`the status cell ${JSON.stringify(status)}`, appended(`${H}\n| ${A("k")} | x | y | ${status} |\n`)]),
  ),
  "a target in a Problem cell": appended(`${H}\n| ${A("k")} | (before v0.7.0) | y | open |\n`),
  "a target in a paragraph between two tables": appended(`${H}\n| ${A("k")} | x | y | open |\n\nNot yet (before v0.7.0).\n\n${H}\n| ${A("m")} | x | y | open |\n`),
  "a target in a code span of a paragraph between two tables": appended(`${H}\n| ${A("k")} | x | y | open |\n\nNot yet \`(before v0.7.0)\`.\n\n${H}\n| ${A("m")} | x | y | open |\n`),
  "a table headed Problem and Status": appended("| Problem | Status |\n|---|---|\n| x | open |\n"),
  "a row of too few cells": appended(`${H}\n| \`k\` |\n`),
  "a header with no delimiter row": appended(`| Key | Problem | Resolution | Status |\n| ${A("k")} | x | y | open |\n`),
  "a table that a heading follows with no blank line": appended(`${H}\n| ${A("k")} | x | y | done: x |\n## 12. More\n`),
  "a table that a fence follows with no blank line": appended(`${H}\n| ${A("k")} | x | y | done: x |\n\`\`\`\nx\n\`\`\`\n`),
  "line 97 as it stood, its pipes unescaped in a code span": appended(`${H}\n| ${A("k")} | \`2·|𝔅| + 3\` | y | done: x |\n`),
  "a doubled backslash before a pipe in a row": appended(`${H}\n| ${A("k")} | a \\\\| b | y | done: x |\n`),
  "a doubled backslash before a pipe in prose": appended("a \\\\| b\n"),
  // The reviewer's E1–E11, as written in the review of design r2.
  "E1 <!--> opens no comment in GFM": appended(`<!-->\n${H}\n| ${A("hide-alpha")} | p | r | open (before v0.7.0) |\n<!-- -->\n`),
  "E2 indented <!-- is code in GFM": appended(`    <!--\n${H}\n| ${A("hide-bravo")} | p | r | open (before v0.7.0) |\n-->\n`),
  "E3 backtick in a fence's info: no fence in GFM": appended("```a`b\n\n" + `${H}\n| ${A("hide-charlie")} | p | r | open (before v0.7.0) |\n\n` + "````\n```\n````\n"),
  "E4 fence in a list item closes with the item": appended("- item\n  ```\n\n" + `${H}\n| ${A("hide-delta")} | p | r | open (before v0.7.0) |\n\n` + "````\n```\n````\n"),
  "E5 unescaped pipe in a code span": appended(`${H}\n| ${A("hide-echo")} | \`p | r | open (before v0.7.0)\` | q | decided |\n`),
  "E6 '#|' header: no heading in GFM": appended(`#| Key | Problem | Resolution | Status |\n|---|---|---|---|---|\n| 1 | ${A("hide-foxtrot")} | p | r | open |\n`),
  "E7 lone CR splits a row in GFM": appended(`${H}\n| ${A("seen-golf")} | p | r | decided |\r| ${A("hide-golf")} | p | r | open |\n`),
  "E8 full-width parentheses": appended(`${H}\n| ${A("hide-hotel")} | p | r | open （before v0.7.0） |\n`),
  "E9 character references render as (before": appended(`${H}\n| ${A("hide-india")} | p | r | open &#40;before v0.7.0&#41; |\n`),
  "E10 <div> HTML block hides a fence opener": appended("<div>\n```\n\n" + `${H}\n| ${A("hide-juliett")} | p | r | open (before v0.7.0) |\n\n` + "```\n"),
  "E11 HTML table": appended(`<table><tr><th>Key</th><th>Status</th></tr><tr><td>hide-kilo</td><td>open</td></tr></table>\n`),
  "a lone CR in prose": appended("one\rtwo\n"),
  "a zero-width space": appended("zero\u200bwidth\n"),
  "a soft hyphen, a format character": appended("soft\u00adhyphen\n"),
  "a Hangul filler, default-ignorable but no format character": appended("a \u115f filler\n"),
  "a character reference in prose": appended("A &#40; in prose.\n"),
  "front matter with a key GitHub shows that the three are not": TODAY.replace("\nstatus: ", "\nauthor: x\nstatus: "),
  "front matter with a pipe": TODAY.replace("\nstatus: ", "\ntitle: a | b\nstatus: "),
  "a fence never closed": appended("```\ncode\n"),
  "a line inside a fence that GitHub may read as its closer": appended("```\n  ```\n```\n"),
};

/**
 * The inputs of MUST_FAIL that the gate also runs on, with the real spec-graph: a line after §7's table, an opener of a
 * comment that GFM does not read as one, and the front matter. The gate's form part is the same checkForm on the same
 * file, and the gate exits with the larger code of its parts, so an input that fails the form check fails the gate too.
 * These three show that the gate runs the check on the committed register and prints its warnings. Running the gate on
 * every input, with a spawn of spec-graph each, kept this file past the mutation runner's bounds.
 */
const GATE_ON: readonly string[] = ["M1 input 1, a pipe-less line after §7's table", "E1 <!--> opens no comment in GFM", "front matter with a pipe"];

test("each input outside the canonical form, or a target outside the grammar, fails the form check", () => {
  assert.deepEqual(parseRegister(TODAY, REGISTER).warnings, [], "today's ledger warns of nothing");
  const { io: quiet } = capture();
  assert.equal(checkForm(formRoot(TODAY), quiet).code, 0, "today's ledger passes the form check");
  for (const [name, text] of Object.entries(MUST_FAIL)) {
    assert.notEqual(text, TODAY, name);
    const form = capture();
    assert.equal(checkForm(formRoot(text), form.io).code, 1, name);
    assert.ok(form.err.some((line) => line.startsWith("register-form: warning: ")), name);
  }
});

test("the gate at v0.7.0 runs the form check on the committed register and refuses an input outside the form", () => {
  const root = scratchRoot();
  for (const name of GATE_ON) {
    const text = MUST_FAIL[name];
    assert.ok(text !== undefined, name);
    const form = capture();
    checkForm(formRoot(text), form.io);
    commit(root, text);
    const gate = capture();
    assert.notEqual(runGate(["v0.7.0"], { root, io: gate.io, ...REAL }), 0, name);
    const warnings = form.err.filter((line) => line.startsWith("register-form: warning: "));
    assert.ok(warnings.length > 0, name);
    for (const warning of warnings) assert.ok(gate.err.includes(warning), `${name}: the gate prints the form's warning ${warning}`);
  }
});

test("each rule of the canonical form is a warning of its own", () => {
  // One input per rule, each outside the form for that rule's reason, with the message only that rule gives.
  const cases: [string, string, RegExp][] = [
    ["a lone CR", appended("one\rtwo\n"), /holds a lone CR/],
    ["a default-ignorable character", appended("a \u115f filler\n"), /format or default-ignorable character/],
    ["a character reference", appended("A &#40; in prose.\n"), /holds a character reference/],
    ["HTML", appended("<div>x</div>\n"), /holds HTML/],
    ["a key that names nothing", appended(`${H}\n| TBD | x | y | done: x |\n`), /the key cell names nothing/],
    ["a status word not written plainly", appended(`${H}\n| ${A("k")} | x | y | **done**: x |\n`), /not with a status word of \.spec-graph\.json written plainly/],
    ["an open status outside the grammar", appended(`${H}\n| ${A("k")} | x | y | open, later |\n`), /the status cell of an open row is its word alone/],
    ["a target-like text that only the NFKC form holds", appended("Wait \uff08before v0.7.0\uff09 here.\n"), /as GitHub may show it, in compatibility form or without its marks, holds a "\(before"/],
    ["a target-like text in prose", appended("Wait (before v0.7.0) here.\n"), /holds a "\(before" outside a row/],
    ["a target-like text in a non-status cell", appended(`${H}\n| ${A("k")} | (before v0.7.0) | y | done: x |\n`), /outside its status cell and outside a code span/],
    ["a doubled backslash before a pipe in a row", appended(`${H}\n| ${A("k")} | a \\\\| y | done: x |\n`), /GitHub splits this row at other pipes/],
    ["a pipe in a code span of a row", appended(`${H}\n| ${A("k")} | \`a | b\` | y | done: x |\n`), /GitHub splits this row at other pipes/],
    ["a pipe outside a register table", appended("a | b\n"), /holds a pipe outside a register table/],
    ["a doubled backslash before a pipe in prose", appended("a \\\\| b\n"), /holds a pipe outside a register table/],
    ["a fence-like run in prose", appended("a ``` b\n"), /run of three backticks or tildes/],
    ["a fence never closed", appended("```\ncode\n"), /opens a fence that no line closes/],
    ["a closer-like line inside a fence", appended("```\n  ```\n```\n"), /may close the fence of line/],
    ["a non-blank line after a table", appended(`${H}\n| ${A("k")} | x | y | done: x |\n## 12. More\n`), /end a table with a blank line/],
    ["too few cells", appended(`${H}\n| ${A("k")} | x | done: x |\n`), /holds 3 cells/],
    ["a header with no delimiter row", appended(`| Key | Problem | Resolution | Status |\n| ${A("k")} | x | y | done: x |\n`), /no delimiter row of four cells/],
    ["front matter with another key", TODAY.replace("\nstatus: ", "\nauthor: x\nstatus: "), /is no line of front matter/],
    ["front matter with a pipe", TODAY.replace("\nstatus: ", "\ntitle: a | b\nstatus: "), /holds a pipe outside a register table/],
    ["front matter never closed", "---\ntitle: x\n", /opens front matter that no --- line closes/],
    ["a key written twice in front matter", TODAY.replace("\nstatus: ", "\ntitle: Again\nstatus: "), /is no line of front matter/],
    ["a front matter value as a YAML mapping", TODAY.replace(/\ntitle: [^\n]*/, '\ntitle: {Key: hide-x, Problem: p, Resolution: r, Status: "open \\x28before v0.7.0)"}'), /is no line of front matter/],
    ["a front matter value quoted", TODAY.replace(/\nstatus: [^\n]*/, '\nstatus: "open \\x28before v0.7.0)"'), /is no line of front matter/],
    ["a fence-like run in front matter", TODAY.replace(/\ntitle: [^\n]*/, "\ntitle: ```x"), /run of three backticks or tildes/],
    ["front matter opened with --- and a space", TODAY.replace(/^---/, "--- "), /open front matter with --- alone/],
    ["a math fence", appended("```math\nx\n```\n"), /run of three backticks or tildes/],
    ["a mermaid fence", appended("```mermaid\nx\n```\n"), /run of three backticks or tildes/],
    ["a $$ block", appended("$$\nx\n$$\n"), /holds a \$/],
    ["inline math in a row", appended(`${H}\n| ${A("k")} | $x$ | y | done: x |\n`), /holds a \$/],
    ["a pipe-less delimiter row", appended("Status\n:-\nopen\n"), /the grammar of a GFM table's delimiter row/],
    ["a no-break space that would continue a table", appended(`${H}\n| ${A("k")} | x | y | done: x |\n\u00a0\nhide-x open\n`), /end a table with a blank line/],
    ["a backtick in a link destination", appended(`${H}\n| ${A("k")} | [a](x\`) (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a backtick in a reference label", appended("See [a][x`y].\n"), /link that is not \[text\]\(destination\)/],
    ["`-:` under a line", appended("Status\n-:\nopen\n"), /the grammar of a GFM table's delimiter row/],
    ["`|-|` under a line", appended("Status\n|-|\nopen\n"), /the grammar of a GFM table's delimiter row/],
    ["`---|---` under a line", appended("Key | Status\n---|---\nk | open\n"), /the grammar of a GFM table's delimiter row/],
    ["an indented `| --- |`", appended("| Status |\n   | --- |\n| open |\n"), /the grammar of a GFM table's delimiter row/],
    ["a `---` outside front matter", appended("Some text.\n---\n"), /the grammar of a GFM table's delimiter row/],
    ["a thematic break `---` after a blank line", appended("---\n"), /the grammar of a GFM table's delimiter row/],
    ["a two-cell `| :--- | :--- |`", appended("| Key | Status |\n| :--- | :--- |\n| k | open |\n"), /the grammar of a GFM table's delimiter row/],
    ["a register delimiter row with no header above it", appended("| :--- | :--- | :--- | :--- |\n"), /the grammar of a GFM table's delimiter row/],
    ["a delimiter row as a row of a register table", appended(`${H}\n| :--- | :--- | :--- | :--- |\n`), /the grammar of a GFM table's delimiter row/],
    ["a form feed after a pipe-less delimiter", appended("Status\n:-\f\nopen\n"), /control character other than the tab/],
    ["a vertical tab before a pipe-less delimiter", appended("Status\n\v-:\nopen\n"), /control character other than the tab/],
    ["balanced parentheses in a link destination", appended(`${H}\n| ${A("k")} | [a](x(y)\`) (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a parenthesis in a link title", appended(`${H}\n| ${A("k")} | [a](x ")\`") (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["an angle-bracket destination", appended(`${H}\n| ${A("k")} | [a](<)\`>) (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["an escaped parenthesis in a destination", appended(`${H}\n| ${A("k")} | [a](x\\)\`) (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a full reference and its definition", appended(`[x\\]\`]: /u\n\n${H}\n| ${A("k")} | [a][x\\]\`] (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a bare web address with a backtick", appended(`${H}\n| ${A("k")} | https://e.org/\`a (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["an email autolink in angle brackets", appended(`${H}\n| ${A("k")} | <\`b@x.org> (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["an email autolink opening with a digit", appended(`${H}\n| ${A("k")} | <1\`b@x.org> (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a bare ftp address", appended(`${H}\n| ${A("k")} | ftp://e.org/\`a (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a bare web address with a no-break space", appended(`${H}\n| ${A("k")} | https://e.org/\u00a0\`a (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a bare email address", appended("Write to a@b.org.\n"), /link that is not \[text\]\(destination\)/],
    ["a delimiter row in a block quote", appended("> Status\n> :-\n> open\n"), /the grammar of a GFM table's delimiter row/],
    ["a delimiter row in a nested block quote", appended("> > Key | Status\n> > --- | ---\n> > k | open\n"), /the grammar of a GFM table's delimiter row/],
    ["a link definition whose label holds an escaped bracket", appended("[x\\]y]: /u\n\nSee [x\\]y].\n"), /holds \]:, which closes the label/],
    ["a link definition in a block quote", appended("> [rx]: /u\n\nSee [rx].\n"), /holds \]:, which closes the label/],
    ["a link definition in a list item", appended("- [ry]: /u\n\nSee [ry].\n"), /holds \]:, which closes the label/],
    ["a link definition whose label spans two lines", appended("[\nrz]: /u\n\nSee [rz].\n"), /holds \]:, which closes the label/],
    ["a footnote definition", appended("See [^n].\n\n[^n]: a note\n"), /holds \]:, which closes the label/],
    ["]: in a code span", appended("Write `[a]: b` plainly.\n"), /holds \]:, which closes the label/],
    ["an image", appended("![register](t.svg)\n"), /GitHub renders as an image/],
    ["an image in a row cell", appended(`${H}\n| ${A("k")} | ![p](t.svg) | y | done: x |\n`), /GitHub renders as an image/],
    ["a first line +++", TODAY.replace(/^---/, "+++"), /open front matter with --- alone/],
    ["a front matter value that opens with a hyphen", TODAY.replace(/\ntitle: /, "\ntitle: -"), /is no line of front matter/],
    ["a backslash in a link's text", appended("See [a\\b](x).\n"), /link that is not \[text\]\(destination\)/],
    ["a quote in a link's destination", appended('See [a](x"y).\n'), /link that is not \[text\]\(destination\)/],
    ["a single quote in a link's destination", appended("See [a](x'y).\n"), /link that is not \[text\]\(destination\)/],
    ["a space in a link's destination", appended("See [a](x y).\n"), /link that is not \[text\]\(destination\)/],
    ["a closing angle bracket in a link's destination", appended("See [a](x>y).\n"), /link that is not \[text\]\(destination\)/],
    ["a web address and a parenthesis after a link", appended("See [a](x)www.e.org/).\n"), /link that is not \[text\]\(destination\)/],
    ["a web address and an opening bracket before a link", appended("See [www.e.org [a](x).\n"), /link that is not \[text\]\(destination\)/],
    ["a closing bracket in a link's text", appended("See [a](b c)](x).\n"), /link that is not \[text\]\(destination\)/],
    ["a backtick in a link's text", appended("See [a`b](x).\n"), /link that is not \[text\]\(destination\)/],
    ["a hexadecimal character reference", appended("A &#x28; in prose.\n"), /holds a character reference/],
    ["a www. autolink", appended("Not yet www.x.org/`a (before v0.7.0) `z.\n"), /link that is not \[text\]\(destination\)/],
    ["a C1 control character", appended("next\u0085line\n"), /control character other than the tab/],
    ["a target split by code marks", appended("Not yet (b`e`fore v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target split by emphasis", appended("Not yet (*before* v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target split by a combining mark", appended("Not yet (\u0301before v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target in a heading", appended("### Wait (before v0.7.0)\n"), /holds a "\(before" outside a row/],
  ];
  for (const [name, text, message] of cases) {
    const { warnings } = parseRegister(text, REGISTER);
    assert.ok(warnings.some((w) => message.test(w.message)), `${name}: ${JSON.stringify(warnings.map((w) => w.message))}`);
  }
});

test("the warning for a line of the delimiter-row grammar states the exceptions of release-blockers-defined", () => {
  // The whole message, so that its block-quote markers, its fences and its exceptions stay as the rule words them.
  const { warnings } = parseRegister(appended("Some text.\n---\n"), REGISTER);
  const message =
    "follows, after any block-quote markers, the grammar of a GFM table's delimiter row; outside fences, a register file holds " +
    "no such line but the one under a register table's header and the --- lines of front matter";
  assert.ok(warnings.some((w) => w.message === message), JSON.stringify(warnings.map((w) => w.message)));
});

test("the canonical form passes today's ledger, a well-formed target, and a target quoted in a code span of a row or in a fence", () => {
  const MUST_PASS: Readonly<Record<string, string>> = {
    "today's ledger": TODAY,
    "today's ledger, CRLF": TODAY.replace(/\r?\n/g, "\r\n"),
    "today's ledger, LF": TODAY.replace(/\r\n/g, "\n"),
    "a well-formed target": appended(`${H}\n| ${A("ctl")} | p | r | open (before v0.7.0) |\n`),
    "a target quoted in a code span of a Problem cell": appended(`${H}\n| ${A("k")} | \`(before vX.Y.Z)\` | y | done: x |\n`),
    "a malformed target inside a fence": appended("```\n(before v0.7)\n```\n"),
    "code inside a fence with an info string": appended("```ts\nassert.equal(before.x, 1);\n```\n"),
    "a tilde fence": appended("~~~\n| a | b |\n~~~\n"),
    "an escaped pipe in a row and in prose": appended(`${H}\n| ${A("k")} | \`a \\| b\` | y | done: x |\n\nOne \\| two.\n`),
  };
  for (const [name, text] of Object.entries(MUST_PASS)) {
    assert.deepEqual(parseRegister(text, REGISTER).warnings, [], name);
    const { io, err } = capture();
    assert.equal(checkForm(formRoot(text), io).code, 0, name);
    assert.deepEqual(err, [], name);
  }
});

test("a register file that is missing, not UTF-8 or holds no row exits 2; a leading byte order mark is a warning", () => {
  const cases: [string, string | Uint8Array | undefined, number, RegExp][] = [
    ["no register", undefined, 2, /ENOENT/],
    ["bytes that are not UTF-8", Uint8Array.from([...Buffer.from(TODAY), 0xff, 0xfe]), 2, /docs\/design-review\.md is not valid UTF-8/],
    ["an empty register", "", 2, /docs\/design-review\.md holds no register row/],
    ["a register with no table", "# Ledger\n\nNo table yet.\n", 2, /docs\/design-review\.md holds no register row/],
    ["a header with no row", `# R\n\n${H}\n`, 2, /docs\/design-review\.md holds no register row/],
    ["a byte order mark", `\uFEFF# Ledger\n\n${table(row("a", 'done: x (commit "y")'))}`, 1, /^register-form: warning: docs\/design-review\.md:1 .*format or default-ignorable character/],
  ];
  for (const [name, ledger, code, message] of cases) {
    const root = temporary("register-form-");
    if (ledger !== undefined) write(root, REGISTER, ledger);
    const { io, err } = capture();
    const form = checkForm(root, io);
    assert.equal(form.code, code, name);
    assert.equal(form.ledger === undefined, code === 2, name);
    assert.match(err[0]!, message, name);
  }
});

/** A register of three open rows: one untargeted, one targeted at v0.7.0 and one at v0.8.0. */
const OPEN_LEDGER = `# R\n\n${H}\n| ${A("k-open")} | p | r | open |\n| ${A("k-seven")} | p | r | proposed (before v0.7.0) |\n| ${A("k-eight")} | p | r | decided (before v0.8.0) |\n`;

/** The stdout of a real plain run of spec-graph on a committed root holding OPEN_LEDGER. */
const BASE = ((): string => {
  const root = scratchRoot();
  commit(root, OPEN_LEDGER);
  const { bin } = resolveSpecGraph(REPO);
  const run = runNode(bin, ["check", "--format", "json"], root);
  assert.ok(run.status === 0 || run.status === 1, run.stderr);
  return run.stdout;
})();

type Json = Record<string, unknown>;

/** A copy of the base report, changed by `change`. */
function changed(change: (report: Json, register: Json) => void): string {
  const report = JSON.parse(BASE) as Json;
  change(report, (report["registers"] as Json[])[0]!);
  return JSON.stringify(report);
}

/** The account of a report: what spec-graph read of the registers. */
const accountOf = (report: Json): Json => report["account"] as Json;
/** A row of the account, on the register's first row. */
const ACCOUNTED = { file: REGISTER, line: 5, key: "k-open" };

/** A runner that runs nothing and gives `run`. */
function stub(run: Partial<Run>): Deps {
  return {
    specGraph: () => ({ bin: "stub", pin: PIN }),
    runner: () => ({ status: 0, signal: null, stdout: "", stderr: "", error: undefined, ...run }),
  };
}

/** The root verify runs in for a stub report: the literal and OPEN_LEDGER, so that only the report differs. */
const VERIFY_ROOT = ((): string => {
  const root = temporary("register-form-verify-");
  write(root, ".spec-graph.json", JSON.stringify(SPEC_GRAPH_CONFIG));
  write(root, REGISTER, OPEN_LEDGER);
  return root;
})();

test("verify passes a report under the contract that agrees, whatever its ok, and refuses any argument", () => {
  const passed = capture();
  assert.equal(verify(VERIFY_ROOT, passed.io, stub({ stdout: BASE })), 0, passed.err.join("\n"));
  assert.match(passed.out.join("\n"), /spec-graph reads it as register-form does/);
  // verify does not judge ok: npm run spec-graph judges it in the same verify.
  const failing = changed((report) => {
    report["ok"] = false;
    report["findings"] = [{ rule: "x", severity: "error", message: "m" }];
  });
  assert.equal(verify(VERIFY_ROOT, capture().io, stub({ status: 1, stdout: failing })), 0);
  const argued = capture();
  assert.equal(main(["--release", "v1.0.0"], VERIFY_ROOT, argued.io, stub({ stdout: BASE })), 2);
  assert.match(argued.err.join("\n"), /unexpected argument "--release"/);
  assert.equal(main([], VERIFY_ROOT, capture().io, stub({ stdout: BASE })), 0);
});

test("the command line refuses an argument, run as written or through a link to the repository", () => {
  // node runs the real path of its entry; a script that did not know itself there would exit 0 having checked nothing.
  // A junction needs no privilege on Windows and is a symbolic link elsewhere.
  const link = path.join(temporary("register-form-link-"), "repo");
  fs.symlinkSync(path.resolve(REPO), link, "junction");
  try {
    for (const base of [REPO, link]) {
      const cli = spawnSync(process.execPath, [path.join(base, "scripts", "register-form.ts"), "--x"], { cwd: REPO, env: childEnv(), shell: false, encoding: "utf8" });
      assert.equal(cli.status, 2, `${base}: ${cli.stderr}`);
      assert.equal(cli.stdout, "", base);
      assert.deepEqual(cli.stderr.split(/\r?\n/).slice(0, 2), ['register-form: unexpected argument "--x"', "usage: node scripts/register-form.ts   (no arguments)"], base);
    }
  } finally {
    fs.unlinkSync(link);
  }
});

test("a process that runs past its timeout, as spawnSync stops it, did not finish by itself", () => {
  // spawnSync gives a process stopped at its timeout an ETIMEDOUT error and the signal that stopped it; every git and
  // spec-graph of register-form and the gate runs with TIMEOUT_MS, and a process that did not finish by itself exits 2.
  const late = spawnSync(process.execPath, ["-e", "setTimeout(() => {}, 30000)"], { encoding: "utf8", timeout: 200 });
  assert.equal(stoppedBy(late), "did not finish within 900 s");
  assert.equal(stoppedBy({ signal: "SIGKILL" }), "was stopped by SIGKILL");
  assert.equal(stoppedBy({ error: new Error("spawn ENOENT"), signal: null }), "did not run: spawn ENOENT");
  assert.equal(stoppedBy(spawnSync(process.execPath, ["-e", "process.exit(3)"], { encoding: "utf8", timeout: 30000 })), undefined);
});

test("verify, with the real spec-graph in a git root, reads today's ledger as spec-graph does", () => {
  const root = scratchRoot();
  commit(root, TODAY);
  const { io, err } = capture();
  assert.equal(verify(root, io, REAL), 0, err.join("\n"));
});

test("each breach of the contract of spec-graph's report exits 2 and names its path", () => {
  const breaches: [string, string, RegExp][] = [
    ["an extra envelope key", changed((r) => (r["extra"] = 1)), /\$\.extra: a key the contract does not hold/],
    ["a missing envelope key", changed((r) => delete r["summary"]), /\$\.summary: missing/],
    ["release in a plain run", changed((r) => (r["release"] = "0.7.0")), /\$\.release: a key the contract does not hold/],
    ["another tool", changed((r) => (r["tool"] = "spec-graf")), /\$\.tool: "spec-graf", not "spec-graph"/],
    ["another command", changed((r) => (r["command"] = "list")), /\$\.command: "list", not "check"/],
    ["another schema", changed((r) => (r["schemaVersion"] = 3)), /\$\.schemaVersion: 3, not 2/],
    ["another version", changed((r) => (r["toolVersion"] = "0.28.0")), /\$\.toolVersion: "0\.28\.0", not the pinned/],
    ["strict false", changed((r) => (r["strict"] = false)), /\$\.strict: false/],
    ["a suppressed finding", changed((r) => (r["suppressed"] = [{ rule: "x" }])), /\$\.suppressed: not empty/],
    ["ok false at status 0", changed((r) => (r["ok"] = false)), /\$\.ok: false, with exit status 0/],
    ["ok true with an error", changed((r) => (r["findings"] = [{ rule: "x", severity: "error", message: "m" }])), /\$\.ok: true, with 1 finding of severity error/],
    ["a skipped file", changed((r) => (r["skipped"] = ["spec/huge.md"])), /\$\.skipped: not empty: spec-graph read no file of "spec\/huge\.md"/],
    ["a problem", changed((r) => (r["problems"] = [{ message: "an unclosed comment", file: "docs/other.md", line: 3 }])), /\$\.problems: .*docs\/other\.md:3: an unclosed comment/],
    ["a second register", changed((r, g) => (r["registers"] = [g, g])), /\$\.registers: 2 entries, not one for each of the 1 register files/],
    ["another register file", changed((_, g) => (g["file"] = "docs/other.md")), /\$\.registers\[0\]\.file: "docs\/other\.md", not the configured/],
    ["an extra key on an entry", changed((_, g) => (g["extra"] = 1)), /\$\.registers\[0\]\.extra: a key the contract does not hold/],
    ["an extra key on an open row", changed((_, g) => ((g["open"] as Json[])[0]!["extra"] = 1)), /\$\.registers\[0\]\.open\[0\]\.extra: a key the contract does not hold/],
    ["an empty target", changed((_, g) => ((g["open"] as Json[])[1]!["target"] = "")), /\$\.registers\[0\]\.open\[1\]\.target: "", not a version/],
    ["a null target", changed((_, g) => ((g["open"] as Json[])[1]!["target"] = null)), /\$\.registers\[0\]\.open\[1\]\.target: null, not a version/],
    ["a numeric target", changed((_, g) => ((g["open"] as Json[])[1]!["target"] = 5)), /\$\.registers\[0\]\.open\[1\]\.target: 5, not a version/],
    ["a leading zero", changed((_, g) => ((g["open"] as Json[])[1]!["target"] = "01.0.0")), /\$\.registers\[0\]\.open\[1\]\.target: "01\.0\.0", not a version/],
    ["line 0", changed((_, g) => ((g["open"] as Json[])[0]!["line"] = 0)), /\$\.registers\[0\]\.open\[0\]\.line: 0, not a line/],
    ["a closed status in open", changed((_, g) => ((g["open"] as Json[])[0]!["status"] = "done")), /\$\.registers\[0\]\.open\[0\]\.status: "done", not one of/],
    ["a status word missing", changed((_, g) => delete (g["statuses"] as Json)["superseded"]), /\$\.registers\[0\]\.statuses\.superseded: missing/],
    ["a count that is no count", changed((_, g) => ((g["statuses"] as Json)["open"] = -1)), /\$\.registers\[0\]\.statuses\.open: -1, not a count/],
    ["a target entry with no keys", changed((_, g) => ((g["targets"] as Json[])[0] = {})), /\$\.registers\[0\]\.targets\[0\]\.version: missing/],
    ["untargeted not a list", changed((_, g) => (g["untargeted"] = "k-open")), /\$\.registers\[0\]\.untargeted: not an array of keys/],
    ["a finding of no severity", changed((r) => (r["findings"] = [{ rule: "x", severity: "fatal", message: "m" }])), /\$\.findings\[0\]\.severity: "fatal", not a severity/],
    ["a summary that is no object", changed((r) => (r["summary"] = "23 files")), /\$\.summary: a string, not an object/],
    ["files that are no paths", changed((r) => (r["files"] = ["spec/a.md", 1])), /\$\.files: not an array of paths/],
    ["skipped not a list", changed((r) => (r["skipped"] = {})), /\$\.skipped: a object, not an array/],
    ["problems not a list", changed((r) => (r["problems"] = null)), /\$\.problems: a null, not an array/],
    ["findings not a list", changed((r) => (r["findings"] = {})), /\$\.findings: a object, not an array/],
    ["a finding that is no object", changed((r) => (r["findings"] = ["x"])), /\$\.findings\[0\]: a string, not an object/],
    ["a finding's rule not a string", changed((r) => (r["findings"] = [{ rule: 1, severity: "note", message: "m" }])), /\$\.findings\[0\]\.rule: not a string/],
    ["a finding's message not a string", changed((r) => (r["findings"] = [{ rule: "x", severity: "note", message: null }])), /\$\.findings\[0\]\.message: not a string/],
    ["registers not a list", changed((r) => (r["registers"] = {})), /\$\.registers: a object, not an array/],
    ["a missing count of rows", changed((_, g) => delete g["rows"]), /\$\.registers\[0\]\.rows: missing/],
    ["a negative count of rows", changed((_, g) => (g["rows"] = -1)), /\$\.registers\[0\]\.rows: -1, not a count/],
    ["a count of rows that is no integer", changed((_, g) => (g["rows"] = 2.5)), /\$\.registers\[0\]\.rows: 2\.5, not a count/],
    ["a count of rows that is a string", changed((_, g) => (g["rows"] = "3")), /\$\.registers\[0\]\.rows: "3", not a count/],
    ["a missing account", changed((r) => delete r["account"]), /\$\.account: missing/],
    ["an account that is no object", changed((r) => (r["account"] = null)), /\$\.account: a null, not an object/],
    ["an extra key on the account", changed((r) => (accountOf(r)["unformed"] = [])), /\$\.account\.unformed: a key the contract does not hold/],
    ["a missing key of the account", changed((r) => delete accountOf(r)["waived"]), /\$\.account\.waived: missing/],
    ["an unread register", changed((r) => (accountOf(r)["unread"] = [{ reason: "no-table", path: REGISTER }])), /\$\.account\.unread: not empty: spec-graph did not read \{"reason":"no-table","path":"docs\/design-review\.md"\}/],
    ["an uncounted line", changed((r) => (accountOf(r)["uncounted"] = [{ file: REGISTER, line: 9, role: "body", cause: "not-counted" }])), /\$\.account\.uncounted: not empty: spec-graph counted no row for docs\/design-review\.md:9 \(body, not-counted\)/],
    ["a waived rule", changed((r) => (accountOf(r)["waived"] = ["unread-register"])), /\$\.account\.waived: not empty: .*"unread-register"/],
    ...["unread", "uncounted", "malformed", "blocking", "waived"].map((key): [string, string, RegExp] => [`${key} not a list`, changed((r) => (accountOf(r)[key] = {})), new RegExp(`\\$\\.account\\.${key}: a object, not an array`)]),
    ["a malformed row that is no object", changed((r) => (accountOf(r)["malformed"] = ["k-open"])), /\$\.account\.malformed\[0\]: a string, not an object/],
    ["an extra key on a malformed row", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, target: null }])), /\$\.account\.malformed\[0\]\.target: a key the contract does not hold/],
    ["a malformed row of another file", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, file: "docs/other.md" }])), /\$\.account\.malformed\[0\]\.file: "docs\/other\.md", not a register file/],
    ["a malformed row on line 0", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, line: 0 }])), /\$\.account\.malformed\[0\]\.line: 0, not a line/],
    ["a malformed row with no key", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, key: "" }])), /\$\.account\.malformed\[0\]\.key: "", not a key/],
    ["a blocking row with no target", changed((r) => (accountOf(r)["blocking"] = [ACCOUNTED])), /\$\.account\.blocking\[0\]\.target: missing/],
    ["a blocking row with a target that is no version", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: "v0.7.0" }])), /\$\.account\.blocking\[0\]\.target: "v0\.7\.0", not a version X\.Y\.Z or null/],
    ["a blocking row in a plain run", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: null }])), /\$\.account\.blocking: not empty in a run that asks for no release/],
    ["an account that is an array", changed((r) => (r["account"] = [])), /\$\.account: a array, not an object/],
    ["a malformed row on a line that is no integer", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, line: 1.5 }])), /\$\.account\.malformed\[0\]\.line: 1\.5, not a line/],
    ["a malformed row on a line that is a string", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, line: "5" }])), /\$\.account\.malformed\[0\]\.line: "5", not a line/],
    ["a malformed row whose key is a number", changed((r) => (accountOf(r)["malformed"] = [{ ...ACCOUNTED, key: 5 }])), /\$\.account\.malformed\[0\]\.key: 5, not a key/],
    ["a second malformed row that is broken", changed((r) => (accountOf(r)["malformed"] = [ACCOUNTED, { ...ACCOUNTED, line: 0 }])), /\$\.account\.malformed\[1\]\.line: 0, not a line/],
    ["a blocking row of another file", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: null, file: "docs/other.md" }])), /\$\.account\.blocking\[0\]\.file: "docs\/other\.md", not a register file/],
    ["a blocking row on line 0", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: null, line: 0 }])), /\$\.account\.blocking\[0\]\.line: 0, not a line/],
    ["a blocking row with no key", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: null, key: "" }])), /\$\.account\.blocking\[0\]\.key: "", not a key/],
    ["a blocking row with a target that is a number", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: 7 }])), /\$\.account\.blocking\[0\]\.target: 7, not a version X\.Y\.Z or null/],
    ["a blocking row with a leading zero in its target", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: "0.07.0" }])), /\$\.account\.blocking\[0\]\.target: "0\.07\.0", not a version X\.Y\.Z or null/],
    ["a blocking row with more than a version in its target", changed((r) => (accountOf(r)["blocking"] = [{ ...ACCOUNTED, target: "0.7.0-rc.1" }])), /\$\.account\.blocking\[0\]\.target: "0\.7\.0-rc\.1", not a version X\.Y\.Z or null/],
    ["passed false with nothing listed", changed((r) => (accountOf(r)["passed"] = false)), /\$\.account\.passed: false, with no entry in its lists/],
    ["passed true with a row listed", changed((r) => (accountOf(r)["malformed"] = [ACCOUNTED])), /\$\.account\.passed: true, with an entry in its lists/],
    ["passed that is a string", changed((r) => (accountOf(r)["passed"] = "true")), /\$\.account\.passed: "true", with no entry in its lists/],
    ["no JSON", "not json", /\$: the output is not one JSON value/],
    ["empty output", "", /\$: the output is not one JSON value \(it is empty\)/],
    ["foreign JSON", "[1]", /\$: a array, not an object/],
  ];
  for (const [name, stdout, message] of breaches) {
    const { io, err } = capture();
    assert.equal(verify(VERIFY_ROOT, io, stub({ stdout })), 2, name);
    assert.match(err.join("\n"), message, name);
    // The run that decides a release is a release run: the account and rows are held there too.
    if (!/account|rows/.test(message.source) || name === "a blocking row in a plain run") continue;
    const asked = JSON.stringify({ ...(JSON.parse(stdout) as Json), release: "0.7.0" });
    assert.match(validateReport(asked, { pin: PIN, release: "0.7.0", status: 0 }).breaches.join("\n"), message, `${name}, in a release run`);
  }
  // ok false at status 1 with no finding of severity error: the exit status agrees, the findings do not.
  const silent = changed((r) => {
    r["ok"] = false;
    r["findings"] = [{ rule: "x", severity: "warning", message: "m" }];
  });
  const quiet = capture();
  assert.equal(verify(VERIFY_ROOT, quiet.io, stub({ status: 1, stdout: silent })), 2);
  assert.match(quiet.err.join("\n"), /\$\.ok: false, with no finding of severity error/);
  // An account that does not pass: with an error finding that says why, the contract holds; with ok true, it does not.
  const failing = (list: string, entry: unknown, release?: string): string =>
    changed((r) => {
      Object.assign(accountOf(r), { [list]: [entry], passed: false });
      r["ok"] = false;
      r["findings"] = [{ rule: "x", severity: "error", message: "m" }];
      if (release !== undefined) r["release"] = release;
    });
  const claimed = (report: string): string => JSON.stringify({ ...(JSON.parse(report) as Json), ok: true, findings: [] });
  const cases: [string, string, string | undefined][] = [
    ["a malformed row in a plain run", failing("malformed", ACCOUNTED), undefined],
    ["a malformed row in a release run", failing("malformed", ACCOUNTED, "0.7.0"), "0.7.0"],
    ["a blocking row with a target", failing("blocking", { ...ACCOUNTED, target: "0.7.0" }, "0.7.0"), "0.7.0"],
    ["a blocking row with none", failing("blocking", { ...ACCOUNTED, target: null }, "1.0.0"), "1.0.0"],
  ];
  for (const [name, report, asked] of cases) {
    assert.deepEqual(validateReport(report, { pin: PIN, release: asked, status: 1 }).breaches, [], name);
    assert.deepEqual(validateReport(claimed(report), { pin: PIN, release: asked, status: 0 }).breaches, ["$.ok: true, with an account of the registers that does not pass"], name);
  }
  // A register left unread and a line left uncounted, for every reason, role and cause that the certified spec-graph writes, in a
  // plain run and in a release run: one breach each, for the list alone.
  const unread = [
    { reason: "no-file", pattern: REGISTER, config: ".spec-graph.json" },
    { reason: "left-out", path: REGISTER, directories: ["docs"] },
    { reason: "size", path: REGISTER, limit: 1 },
    { reason: "unreadable", path: REGISTER },
    { reason: "unreadable", path: "docs", listing: true },
    { reason: "no-document", path: REGISTER },
    { reason: "no-table", path: REGISTER },
  ];
  const causes = ["empty", "anchor-only", "placeholder", "punctuation", "left-out", "not-a-register-table", "after-unclosed-comment", "heading-or-fence", "looks-blank", "not-counted"];
  const uncounted = ["header", "delimiter", "body"].flatMap((role) => causes.map((cause) => ({ file: REGISTER, line: 9, role, cause })));
  const entries: [string, unknown][] = [...unread.map((entry): [string, unknown] => ["unread", entry]), ...uncounted.map((entry): [string, unknown] => ["uncounted", entry])];
  for (const [list, entry] of entries) {
    for (const asked of [undefined, "0.7.0"]) {
      const { breaches: found } = validateReport(failing(list, entry, asked), { pin: PIN, release: asked, status: 1 });
      assert.equal(found.length, 1, found.join("\n"));
      assert.ok(found[0]!.startsWith("$.account." + list + ": not empty"), found[0]);
    }
  }
  // A waived rule, in either run: one breach, since passed is tied to the four other lists.
  for (const asked of [undefined, "0.7.0"]) {
    const waived = changed((r) => {
      accountOf(r)["waived"] = ["unread-register"];
      if (asked !== undefined) r["release"] = asked;
    });
    const { breaches: found } = validateReport(waived, { pin: PIN, release: asked, status: 0 });
    assert.equal(found.length, 1, found.join("\n"));
    assert.ok(found[0]!.startsWith("$.account.waived: not empty"), found[0]);
  }
  // A run with a release holds release, as X.Y.Z, and only then.
  const release = changed((r) => (r["release"] = "0.7.0"));
  assert.deepEqual(validateReport(release, { pin: PIN, release: "0.7.0", status: 0 }).breaches, []);
  assert.match(validateReport(release, { pin: PIN, release: "0.8.0", status: 0 }).breaches.join("\n"), /\$\.release: "0\.7\.0", not 0\.8\.0/);
  assert.match(validateReport(BASE, { pin: PIN, release: "0.7.0", status: 0 }).breaches.join("\n"), /\$\.release: missing/);
});

test("a Markdown problem spec-graph meets in a file that is no register fails verify and names its place", () => {
  const root = scratchRoot();
  write(root, "docs/other.md", "# Other\n\n<!-- a comment never closed\n");
  commit(root, OPEN_LEDGER);
  const { io, err } = capture();
  assert.equal(verify(root, io, REAL), 2, err.join("\n"));
  assert.match(err.join("\n"), /\$\.problems: .*docs\/other\.md:\d+: /);
});

test("a line in a fence of a register that spec-graph reads as a delimiter row fails verify, which names each line left uncounted, and a row alone in one passes", () => {
  const root = scratchRoot();
  commit(root, `${OPEN_LEDGER}\n\`\`\`\n| a | b |\n|---|---|\n| c | d |\n\`\`\`\n`);
  const whole = capture();
  assert.equal(verify(root, whole.io, REAL), 2, whole.err.join("\n"));
  assert.match(whole.err.join("\n"), /\$\.account\.uncounted: not empty: spec-graph counted no row for docs\/design-review\.md:10 \(header, [a-z-]+\), docs\/design-review\.md:11 \(delimiter, /);
  commit(root, `${OPEN_LEDGER}\n\`\`\`\n| c | d |\n\`\`\`\n`);
  const alone = capture();
  assert.equal(verify(root, alone.io, REAL), 0, alone.err.join("\n"));
  // With no row at all, the line that opens the fence is the header of the delimiter row.
  commit(root, OPEN_LEDGER + ["", "```", "|---|---|", "```", ""].join("\n"));
  const delimiter = capture();
  assert.equal(verify(root, delimiter.io, REAL), 2, delimiter.err.join("\n"));
  assert.match(delimiter.err.join("\n"), /\$\.account\.uncounted: not empty: spec-graph counted no row for docs\/design-review\.md:9 \(header, [a-z-]+\), docs\/design-review\.md:10 \(delimiter, /);
});

test("a malformed target that @spec-history keeps out of a plain run's findings still breaks the contract of the report", () => {
  const root = scratchRoot();
  commit(root, "<!-- @spec-history -->\n\n" + OPEN_LEDGER.replace("(before v0.7.0)", "(before v0.7)"));
  const { io, err } = capture();
  assert.equal(verify(root, io, REAL), 2, err.join("\n"));
  assert.match(err.join("\n"), /\$\.ok: true, with an account of the registers that does not pass/);
});

test("each field on which the readers differ, in either direction, is a difference that names the file, the row and the field", () => {
  const rows = parseRegister(OPEN_LEDGER, REGISTER).rows;
  const report = JSON.parse(BASE) as { registers: ReportRegister[] };
  const base = report.registers[0]!;
  assert.deepEqual(agree(rows, base), [], "the base agrees");
  const theirs = (change: (register: Json) => void): ReportRegister => {
    const copy = structuredClone(base) as unknown as Json;
    change(copy);
    return copy as unknown as ReportRegister;
  };
  const open = (register: Json): Json[] => register["open"] as Json[];
  const cases: [string, readonly RegisterRow[], ReportRegister, RegExp][] = [
    ["a row only register-form counts", rows, theirs((g) => (g["rows"] = 2)), /rows: spec-graph counts 2, register-form counts 3/],
    ["a row only spec-graph counts", rows, theirs((g) => (g["rows"] = 4)), /rows: spec-graph counts 4, register-form counts 3/],
    ["a count spec-graph gives", rows, theirs((g) => ((g["statuses"] as Json)["open"] = 2)), /statuses "open": spec-graph counts 2, register-form counts 1/],
    ["a word only spec-graph counts", rows, theirs((g) => ((g["statuses"] as Json)["pending"] = 0)), /statuses "pending": spec-graph counts 0, register-form counts none/],
    ["a word only register-form counts", rows.map((r, i) => (i === 0 ? { ...r, status: "pending" } : r)), base, /statuses "pending": spec-graph counts none, register-form counts 1/],
    ["a row open only to register-form", rows, theirs((g) => (g["open"] = open(g).slice(1))), /row "k-open": open to register-form \(line 5\), not to spec-graph/],
    ["a row open only to spec-graph", rows, theirs((g) => open(g).push({ key: "k-ghost", status: "open", line: 9 })), /row "k-ghost": open to spec-graph \(line 9\), not to register-form/],
    ["a status", rows, theirs((g) => (open(g)[0]!["status"] = "decided")), /row "k-open": status: spec-graph reads "decided", register-form reads "open"/],
    ["a line", rows, theirs((g) => (open(g)[0]!["line"] = 6)), /row "k-open": line: spec-graph reads 6, register-form reads 5/],
    ["a target only spec-graph reads", rows, theirs((g) => (open(g)[0]!["target"] = "1.0.0")), /row "k-open": target: spec-graph reads "1\.0\.0", register-form reads none/],
    ["a target only register-form reads", rows, theirs((g) => delete open(g)[1]!["target"]), /row "k-seven": target: spec-graph reads none, register-form reads "0\.7\.0"/],
    ["another target", rows, theirs((g) => (open(g)[1]!["target"] = "0.7.1")), /row "k-seven": target: spec-graph reads "0\.7\.1", register-form reads "0\.7\.0"/],
    ["a row listed twice", rows, theirs((g) => open(g).push({ ...open(g)[0]! })), /row "k-open": spec-graph lists it open more than once/],
    ["a release only spec-graph lists", rows, theirs((g) => (g["targets"] as Json[]).push({ version: "9.0.0", open: ["k-open"] })), /targets 9\.0\.0: spec-graph lists open rows before it \(k-open\), register-form reads none/],
    ["a release only register-form reads", rows, theirs((g) => (g["targets"] = (g["targets"] as Json[]).slice(1))), /targets 0\.7\.0: register-form reads open rows before it \(k-seven\), spec-graph lists none/],
    ["a key only spec-graph lists before a release", rows, theirs((g) => ((g["targets"] as Json[])[0]!["open"] = ["k-seven", "k-open"])), /targets 0\.7\.0: row "k-open": spec-graph lists it, register-form does not read it/],
    ["a key only register-form reads before a release", rows, theirs((g) => ((g["targets"] as Json[])[0]!["open"] = [])), /targets 0\.7\.0: row "k-seven": register-form reads it, spec-graph does not list it/],
    ["a key only spec-graph lists untargeted", rows, theirs((g) => (g["untargeted"] = ["k-open", "k-eight"])), /untargeted: row "k-eight": spec-graph lists it untargeted, register-form does not read it so/],
    ["a key only register-form reads untargeted", rows, theirs((g) => (g["untargeted"] = [])), /untargeted: row "k-open": register-form reads it untargeted, spec-graph does not list it/],
  ];
  for (const [name, ours, register, message] of cases) {
    const differences = agree(ours, register);
    assert.ok(differences.length > 0, name);
    assert.ok(differences.every((d) => d.startsWith(`${REGISTER}: `)), name);
    assert.match(differences.join("\n"), message, name);
    // Through verify, a report that holds the contract and differs exits 1. A status word the literal does not hold breaks
    // the contract first, and the rows of this script are the register's own, so those two cases end here.
    if (ours !== rows || Object.keys(register.statuses).length !== LITERAL.words.size) continue;
    const { io, err } = capture();
    assert.equal(verify(VERIFY_ROOT, io, stub({ stdout: changed((report) => (report["registers"] = [register])) })), 1, name);
    assert.match(err.join("\n"), new RegExp(`^register-form: the readers differ: docs/design-review\\.md: ${message.source}`, "m"), name);
  }
});

test("verify's run of spec-graph exits 2 unless spec-graph finishes by itself with 0 or 1 and a report", () => {
  const dir = temporary("register-form-bin-");
  const bins: [string, string | undefined, RegExp][] = [
    ["exits 2", "process.stderr.write('a usage error\\n'); process.exit(2);", /exited 2[^]*a usage error/],
    ["exits 3", "process.exit(3);", /exited 3/],
    ["is killed", "process.kill(process.pid, 'SIGKILL');", process.platform === "win32" ? /./ : /was stopped by SIGKILL/],
    ["is missing", undefined, /./],
    ["writes nothing", "process.exit(0);", /the output is not one JSON value \(it is empty\)/],
    ["writes past the buffer", "process.stdout.write(Buffer.alloc(65 * 1024 * 1024, 0x20), () => process.exit(0));", /did not run: .*ENOBUFS/],
  ];
  for (const [name, body, message] of bins) {
    const bin = path.join(dir, `${name.replace(/\W+/g, "-")}.mjs`);
    if (body !== undefined) fs.writeFileSync(bin, `${body}\n`);
    const { io, err } = capture();
    assert.equal(verify(VERIFY_ROOT, io, { specGraph: () => ({ bin, pin: PIN }), runner: runNode }), 2, name);
    assert.match(err.join("\n"), message, name);
  }
  const runs: [string, Partial<Run>, RegExp][] = [
    ["a signal", { status: null, signal: "SIGTERM" }, /was stopped by SIGTERM/],
    ["a spawn error", { status: null, error: new Error("spawn EACCES") }, /did not run: spawn EACCES/],
    ["a timeout", { status: null, signal: "SIGTERM", error: Object.assign(new Error("spawnSync node ETIMEDOUT"), { code: "ETIMEDOUT" }) }, /did not finish within 900 s/],
    ["no status", { status: null }, /exited null/],
  ];
  for (const [name, run, message] of runs) {
    const { io, err } = capture();
    assert.equal(verify(VERIFY_ROOT, io, stub(run)), 2, name);
    assert.match(err.join("\n"), message, name);
  }
  // A spec-graph that spec-graph-certified refuses exits 2 before it runs: here the lockfile pins another version.
  const fake = temporary("register-form-pin-");
  const certified = certifiedRoot(fake);
  write(fake, "package-lock.json", lockText(lockEntry("9.8.8")));
  const { io, err } = capture();
  assert.equal(verify(VERIFY_ROOT, io, { specGraph: () => resolveSpecGraph(fake, certified), runner: () => assert.fail("spec-graph ran") }), 2);
  assert.deepEqual(err, [`register-form: package-lock.json:4: spec-graph-certified/pin: pins 9.8.8, not ${FAKE_VERSION}, the spec-graph whose contract a record re-certified; re-certify it (docs/rules/release-process.md#spec-graph-certified)`]);
  const outside = temporary("register-form-bin-");
  const bin = certifiedRoot(outside, { bin: "../../x.js" });
  assert.throws(() => resolveSpecGraph(outside, bin), /lies outside its package/);
});

// spec-graph-certified ([[spec-graph-certified]]): the tree runs only the spec-graph whose installed files a record certifies.

const PACKAGE_JSON = `${PACKAGE}/package.json`;
/** A finding of spec-graph-certified, as certificationFindings writes it. */
const finding = (where: string, check: string, text: string): string => `${where}: spec-graph-certified/${check}: ${text}`;
const pinsOther = (found: string, certified: string): string =>
  `pins ${found}, not ${certified}, the spec-graph whose contract a record re-certified; re-certify it (docs/rules/release-process.md#spec-graph-certified)`;
const filesOther = (found: string, certified: string): string =>
  `the installed files of spec-graph hash to ${found}, not the certified ${certified}; run npm ci, or re-certify`;

/** A fresh root that certifies a fake spec-graph, with its identity and the folder of its package. */
function fresh(fake: Fake = {}): { root: string; certified: CertifiedSpecGraph; pkg: string } {
  const root = temporary("register-form-certified-");
  return { root, certified: certifiedRoot(root, fake), pkg: path.join(root, PACKAGE) };
}

test("this repository runs the certified spec-graph, on every system it is checked on", () => {
  assert.deepEqual(certificationFindings(REPO), []);
  assert.equal(PIN, CERTIFIED_SPEC_GRAPH.version);
});

test("the digest is the sha256 of the manifest `<sha256> *<path>\\n` of every file, the paths in byte order", () => {
  const dir = temporary("register-form-digest-");
  write(dir, "a.js", "x");
  write(dir, "a/b.js", "y");
  write(dir, "bin/s.js", "z");
  const hash = (text: string): string => createHash("sha256").update(text).digest("hex");
  // a.js before a/b.js, since "." is below "/".
  const literal = `${hash("x")} *a.js\n${hash("y")} *a/b.js\n${hash("z")} *bin/s.js\n`;
  assert.equal(packageDigest(dir), hash(literal));
  const entries = [
    { path: "a/b.js", sha256: hash("y") },
    { path: "bin/s.js", sha256: hash("z") },
    { path: "a.js", sha256: hash("x") },
  ];
  assert.equal(manifest(entries), literal);
});

test("the keys the lockfile entry of spec-graph may hold name no dependency and no install script", () => {
  const named = ["dependencies", "optionalDependencies", "peerDependencies", "peerDependenciesMeta", "bundleDependencies", "inBundle", "hasShrinkwrap", "hasInstallScript"];
  for (const key of named) assert.ok(!SPEC_GRAPH_LOCK_KEYS.includes(key), key);
});

test("a root that certifies its spec-graph passes, and resolveSpecGraph gives its bin and the certified version", () => {
  const { root, certified, pkg } = fresh();
  assert.deepEqual(certificationFindings(root, certified), []);
  assert.deepEqual(resolveSpecGraph(root, certified), { bin: path.join(pkg, "bin", "spec-graph.js"), pin: FAKE_VERSION });
});

test("pin: the lockfile must pin the certified version, under one key, and be read and parsed", () => {
  const other = fresh();
  write(other.root, "package-lock.json", lockText(lockEntry("9.8.8")));
  assert.deepEqual(certificationFindings(other.root, other.certified), [finding("package-lock.json:4", "pin", pinsOther("9.8.8", FAKE_VERSION))]);
  const none = fresh();
  write(none.root, "package-lock.json", `${JSON.stringify({ lockfileVersion: 3, packages: {} }, null, 2)}\n`);
  assert.deepEqual(certificationFindings(none.root, none.certified), [finding("package-lock.json:1", "pin", "pins no version of @spec-family/spec-graph")]);
  const empty = fresh();
  write(empty.root, "package-lock.json", lockText(lockEntry("")));
  assert.deepEqual(certificationFindings(empty.root, empty.certified), [finding("package-lock.json:4", "pin", "pins no version of @spec-family/spec-graph")]);
  // JSON.parse keeps the second, right, entry; the text holds the key twice, refused at the second.
  const twice = fresh();
  const key = `    "${PACKAGE}": {`;
  write(twice.root, "package-lock.json", lockText(lockEntry()).replace(key, `    "${PACKAGE}": { "version": "0.0.1" },\r\n${key}`));
  assert.deepEqual(certificationFindings(twice.root, twice.certified), [finding("package-lock.json:5", "pin", `holds the key "${PACKAGE}" on more than one line`)]);
  // No fs or JSON error text, which would carry the fake root's path, is printed.
  const missing = fresh();
  fs.rmSync(path.join(missing.root, "package-lock.json"));
  assert.deepEqual(certificationFindings(missing.root, missing.certified), [finding("package-lock.json:1", "pin", "cannot be read")]);
  const garbled = fresh();
  write(garbled.root, "package-lock.json", "{ not json\n");
  assert.deepEqual(certificationFindings(garbled.root, garbled.certified), [finding("package-lock.json:1", "pin", "is not JSON")]);
});

test("lock-entry: the entry of spec-graph holds no key outside SPEC_GRAPH_LOCK_KEYS, a key no denylist would name included", () => {
  const keys: [string, unknown][] = [
    ["dependencies", { "left-pad": "1.3.0" }],
    ["hasInstallScript", true],
    ["os", ["linux"]],
  ];
  for (const [key, value] of keys) {
    const { root, certified } = fresh();
    write(root, "package-lock.json", lockText({ ...lockEntry(), [key]: value }));
    const expected = finding("package-lock.json:4", "lock-entry", `the entry of spec-graph holds "${key}", which spec-graph-certified does not admit`);
    assert.deepEqual(certificationFindings(root, certified), [expected], key);
  }
  // A key is quoted and escaped once, so its \ prints as \u005c.
  const odd = fresh();
  write(odd.root, "package-lock.json", lockText({ ...lockEntry(), "a\\b": 1 }));
  const expected = finding("package-lock.json:4", "lock-entry", 'the entry of spec-graph holds "a\\u005cb", which spec-graph-certified does not admit');
  assert.deepEqual(certificationFindings(odd.root, odd.certified), [expected]);
});

test("installed: the installed package.json must be read and hold the certified version", () => {
  // Every path a finding names is a POSIX literal. A path.join in a message would print \ on Windows and fail here, but on
  // Linux it prints the same /, so only the run on Windows catches it.
  const other = fresh();
  const changed = fakeFiles("9.8.8");
  write(other.root, PACKAGE_JSON, changed["package.json"]!);
  assert.deepEqual(certificationFindings(other.root, other.certified), [
    finding(`${PACKAGE_JSON}:1`, "installed", `the installed spec-graph is "9.8.8", not ${FAKE_VERSION}; run npm ci`),
    finding("package-lock.json:4", "files", filesOther(oracleDigest(changed), other.certified.files)),
  ]);
  const missing = fresh();
  fs.rmSync(path.join(missing.pkg, "package.json"));
  const rest = Object.fromEntries(Object.entries(fakeFiles()).filter(([file]) => file !== "package.json"));
  assert.deepEqual(certificationFindings(missing.root, missing.certified), [
    finding(`${PACKAGE_JSON}:1`, "installed", "cannot be read; run npm ci"),
    finding("package-lock.json:4", "files", filesOther(oracleDigest(rest), missing.certified.files)),
  ]);
  // A package.json that is not JSON is refused by a fixed message, with no JSON error text, and no second installed finding.
  const garbled = fresh();
  write(garbled.root, PACKAGE_JSON, "{ not json\n");
  assert.deepEqual(certificationFindings(garbled.root, garbled.certified), [
    finding(`${PACKAGE_JSON}:1`, "installed", "is not JSON; run npm ci"),
    finding("package-lock.json:4", "files", filesOther(oracleDigest({ ...fakeFiles(), "package.json": "{ not json\n" }), garbled.certified.files)),
  ]);
});

test("files: a byte changed, a file renamed with the same bytes, and a file added each change the digest", () => {
  const bin = "bin/spec-graph.js";
  const original = fakeFiles();
  const changes: [string, (pkg: string) => void, Record<string, string>][] = [
    ["a byte changed", (pkg) => write(pkg, bin, original[bin]!.replace("exit(0)", "exit(1)")), { ...original, [bin]: original[bin]!.replace("exit(0)", "exit(1)") }],
    [
      "a file renamed",
      (pkg) => fs.renameSync(path.join(pkg, bin), path.join(pkg, "bin/spec-graph.mjs")),
      { "package.json": original["package.json"]!, "bin/spec-graph.mjs": original[bin]! },
    ],
    ["a file added", (pkg) => write(pkg, "extra.js", "x"), { ...original, "extra.js": "x" }],
  ];
  for (const [name, change, files] of changes) {
    const { root, certified, pkg } = fresh();
    change(pkg);
    assert.deepEqual(certificationFindings(root, certified), [finding("package-lock.json:4", "files", filesOther(oracleDigest(files), certified.files))], name);
  }
});

test("entry: a link, the package folder a link, a path outside printable ASCII and an empty folder are refused, and no digest is taken", () => {
  // A junction needs no privilege on Windows; on Linux the same call makes a symlink.
  const link = fresh();
  fs.symlinkSync(path.join(link.pkg, "bin"), path.join(link.pkg, "link"), "junction");
  assert.deepEqual(certificationFindings(link.root, link.certified), [finding(`${PACKAGE}/link:1`, "entry", "is neither a file nor a folder")]);
  const folder = fresh();
  const real = temporary("register-form-real-");
  for (const [file, text] of Object.entries(fakeFiles())) write(real, file, text);
  fs.rmSync(folder.pkg, { recursive: true });
  fs.symlinkSync(real, folder.pkg, "junction");
  assert.deepEqual(certificationFindings(folder.root, folder.certified), [finding(`${PACKAGE}:1`, "entry", "is not a folder: a link, a junction or a file stands there")]);
  const accent = fresh();
  write(accent.pkg, "\u00e9.js", "x");
  assert.deepEqual(certificationFindings(accent.root, accent.certified), [finding(`${PACKAGE}/\\u00e9.js:1`, "entry", "is a path outside printable ASCII or holding \\")]);
  const empty = fresh();
  fs.mkdirSync(path.join(empty.pkg, "empty"));
  assert.deepEqual(certificationFindings(empty.root, empty.certified), [finding(`${PACKAGE}/empty:1`, "entry", "is a folder that holds no entry")]);
  // Windows cannot create a file whose name holds "\", so the pure test is given the paths.
  assert.equal(refusedPath("a\\b.js"), true);
  assert.equal(refusedPath("\u00e9.js"), true);
  assert.equal(refusedPath("dist/cli.js"), false);
  assert.equal(refusedPath(" ~.js"), false);
});

test("record: its name must be a record of docs/records/ and carry the certified version, which must be three numbers", () => {
  for (const record of ["../x.md", "sub/2026-12-21-x.md", "2026-12-21-x.md.bak", "spec-graph-9-8-7.md"]) {
    const { root, certified } = fresh();
    const expected = finding(`docs/records/${record}:1`, "record", "is not the name of a record of docs/records/, <YYYY-MM-DD>-<slug>.md");
    assert.deepEqual(certificationFindings(root, { ...certified, record }), [expected], record);
  }
  // The name tie: a record that holds the right line but is named for another version is refused.
  for (const record of ["2026-12-21-spec-graph-0-29-0-x.md", "2026-12-21-spec-graph-0-30-01-x.md"]) {
    const { root, certified } = fresh({ version: "0.30.0", record });
    const expected = finding(`docs/records/${record}:1`, "record", "does not carry the certified version in its name, as -spec-graph-0-30-0- or a final -spec-graph-0-30-0.md");
    assert.deepEqual(certificationFindings(root, certified), [expected], record);
  }
  const unnumbered: [string, string][] = [
    ["0.31.0-rc.1", "2026-12-21-spec-graph-0-31-0-rc-1.md"],
    ["1.0.0+b", "2026-12-21-spec-graph-1-0-0-b.md"],
  ];
  for (const [version, record] of unnumbered) {
    const { root, certified } = fresh({ version, record });
    const expected = finding(`docs/records/${record}:1`, "record", `the certified version ${version} is not three numbers X.Y.Z; a prerelease or a build is never certified`);
    assert.deepEqual(certificationFindings(root, certified), [expected], version);
  }
  for (const record of ["2026-12-21-spec-graph-0-30-0-x.md", "2026-12-21-spec-graph-0-30-0.md"]) {
    const { root, certified } = fresh({ version: "0.30.0", record });
    assert.deepEqual(certificationFindings(root, certified), [], record);
  }
});

test("record: it must be read and hold exactly one certifies line, the one built from the identity", () => {
  const { certified } = fresh();
  const at = `docs/records/${certified.record}`;
  const line = certifiesLine(certified.version, certified.files);
  const cases: [string, string | null, string[]][] = [
    ["missing", null, [finding(`${at}:1`, "record", "cannot be read")]],
    ["no line", recordText("No line here."), [finding(`${at}:1`, "record", `holds no line that certifies spec-graph; it must hold the one line ${line}`)]],
    ["two lines, the right one first", recordText(line, line), [finding(`${at}:7`, "record", `holds a second line that certifies spec-graph; it must hold only the one line ${line}`)]],
    ["trailing text", recordText(`${line} (checked)`), [finding(`${at}:5`, "record", `is not the line that certifies spec-graph ${FAKE_VERSION}, ${line}`)]],
    ["a listed look-alike, its marker in lower case", recordText(line, `- ${line.replace("**Certifies:**", "**certifies:**")}`), [finding(`${at}:7`, "record", `holds a second line that certifies spec-graph; it must hold only the one line ${line}`)]],
    ["a look-alike with a full-width colon", recordText(line, "__Certifies__\uff1a 9.8.7"), [finding(`${at}:7`, "record", `holds a second line that certifies spec-graph; it must hold only the one line ${line}`)]],
    ["CRLF", recordText(line).replace(/\n/g, "\r\n"), []],
    ["the words, not the marker", recordText(line, "The Decision names the line that certifies them."), []],
  ];
  for (const [name, text, expected] of cases) {
    const { root, certified: own } = fresh();
    const file = path.join(root, "docs", "records", own.record);
    if (text === null) fs.rmSync(file);
    else fs.writeFileSync(file, text);
    assert.deepEqual(certificationFindings(root, own), expected, name);
  }
  // A record that is a folder cannot be read, and no fs error text is printed.
  const folder = fresh();
  const record = "2026-12-21-spec-graph-9-8-7-x.md";
  fs.mkdirSync(path.join(folder.root, "docs", "records", record));
  assert.deepEqual(certificationFindings(folder.root, { ...folder.certified, record }), [finding(`docs/records/${record}:1`, "record", "cannot be read")]);
});

test("each finding is a line of its own after the reader's name, and spec-graph does not run", () => {
  // Another identity than the root certifies: the lockfile, the installed version and the record each refuse it.
  const { root, certified } = fresh();
  const other = { ...certified, version: "9.8.8", record: "2026-12-21-spec-graph-9-8-8-fake.md" };
  const { io, err } = capture();
  assert.equal(main([], VERIFY_ROOT, io, { specGraph: () => resolveSpecGraph(root, other), runner: () => assert.fail("spec-graph ran") }), 2);
  assert.deepEqual(err, [
    `register-form: ${finding("package-lock.json:4", "pin", pinsOther(FAKE_VERSION, "9.8.8"))}`,
    `register-form: ${finding(`${PACKAGE_JSON}:1`, "installed", `the installed spec-graph is "${FAKE_VERSION}", not 9.8.8; run npm ci`)}`,
    `register-form: ${finding("docs/records/2026-12-21-spec-graph-9-8-8-fake.md:1", "record", "cannot be read")}`,
  ]);
});
