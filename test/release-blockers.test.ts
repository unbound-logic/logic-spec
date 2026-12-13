// Tests of scripts/release-blockers.ts ([[release-blockers-strict]]): how a
// register row's status cell names the release it must close before, which rows block a release,
// and the report and strict modes of the command line.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import {
  blockersOf,
  compareVersions,
  gitLastChange,
  isMajorRelease,
  keyText,
  main,
  parseRegister,
  parseVersion,
  readFrontmatter,
  readRegisterConfig,
  splitRow,
  statusWord,
  strictBlockersOf,
  type RegisterRow,
  type Version,
} from "../scripts/release-blockers.ts";

const CONFIG = {
  registers: {
    files: ["docs/ledger.md"],
    resolution: "Resolution",
    statuses: {
      open: {},
      proposed: { needs: ["resolution"] },
      decided: { needs: ["resolution"] },
      done: { closes: true, needs: ["citation", "commit"] },
      superseded: { closes: true, needs: ["citation"] },
    },
  },
};
const CLOSING = new Set(["done", "superseded"]);

function v(text: string): Version {
  const parsed = parseVersion(text);
  assert.ok(parsed, `${text} is a version`);
  return parsed;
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

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

/** A root holding `.spec-graph.json` and `docs/ledger.md` with `ledger`, removed once the tests end. */
function rootWith(ledger: string, config: unknown = CONFIG): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "release-blockers-"));
  roots.push(root);
  fs.mkdirSync(path.join(root, "docs"));
  fs.writeFileSync(path.join(root, ".spec-graph.json"), JSON.stringify(config));
  fs.writeFileSync(path.join(root, "docs", "ledger.md"), ledger);
  return root;
}

function run(argv: string[], root: string): { code: number; out: string[]; err: string[] } {
  const out: string[] = [];
  const err: string[] = [];
  const code = main(argv, root, { out: (line) => out.push(line), err: (line) => err.push(line) });
  return { code, out, err };
}

const LEDGER = [
  "# Ledger",
  "",
  table(
    row("a-done", 'done: [`core.md`](../spec/core.md) §2 (commit "spec: x")'),
    row("b-seven", "decided (before v0.7.0)"),
    row("c-seven-open", "open (before v0.7.0)"),
    row("d-ten", "proposed (before v0.10.0)"),
    row("e-untargeted", "decided"),
    row("f-done-targeted", 'done (before v0.7.0): `x` (commit "feat: y")'),
    row("g-two-one", "decided (before v2.1.0)"),
  ),
  "",
].join("\r\n");

test("the parser reads the key and status of each register row, as spec-graph finds them", () => {
  const text = [
    "Intro | with a pipe, not a table.",
    "",
    "| Key | Status |",
    "| --- | :---: |",
    "| `k1` | decided |",
    "| [`k2`](#k2) | **done**: [a link](x.md) |",
    "",
    "A table with no status column is no register:",
    "",
    "| Key | Note |",
    "| --- | --- |",
    "| `n1` | decided (before v0.1.0) |",
    "",
    "```md",
    "| Key | Status |",
    "| --- | --- |",
    "| `fenced` | open (before v0.1.0) |",
    "```",
    "",
    "<!--",
    "| Key | Status |",
    "| --- | --- |",
    "| `commented` | open |",
    "-->",
    "",
    "| Status | Note | ID |",
    "| --- | --- | --- |",
    "| superseded | x | `k3` |",
    "| open | a row with no key |  |",
    "| open | a placeholder key | - |",
  ].join("\r\n");
  const { rows, warnings } = parseRegister(text, "docs/x.md");
  assert.deepEqual(keysOf(rows), ["k1", "k2", "k3"]);
  assert.deepEqual(
    rows.map((r) => [r.line, r.status, r.rawStatus]),
    [
      [5, "decided", "decided"],
      [6, "done", "done: a link"],
      [28, "superseded", "superseded"],
    ],
  );
  assert.equal(rows[0]!.file, "docs/x.md");
  assert.deepEqual(warnings, []);
});

test("a key cell that opens with an explicit anchor is named by the key it shows, as spec-graph 0.28.0 names it", () => {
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

test("a key cell that holds an anchor and no key is a row named by its whole cell, a warning and a blocker of every strict check", () => {
  const { rows, warnings } = parseRegister(
    table(
      '| <a id="x-alone"></a> | x | y | open (before v0.7.0) |',
      '| <a id="x-tbd"></a>`TBD` | x | y | decided |',
      "| - | a placeholder with no anchor is no row | y | open |",
      '| <a id="k-ok"></a>`k-ok` | x | y | open (before v0.9.0) |',
    ),
    "docs/ledger.md",
  );
  assert.deepEqual(
    rows.map((r) => [r.key, r.malformedKey, r.target === undefined]),
    [
      ['<a id="x-alone"></a>', true, false],
      ['<a id="x-tbd"></a>TBD', true, true],
      ["k-ok", false, false],
    ],
  );
  assert.deepEqual(warnings.map((w) => [w.key, w.line]), [['<a id="x-alone"></a>', 3], ['<a id="x-tbd"></a>TBD', 4]]);
  assert.match(warnings[0]!.message, /holds an anchor and no key/);
  assert.deepEqual(keysOf(strictBlockersOf(rows, CLOSING, v("v0.0.1"))), ['<a id="x-alone"></a>', '<a id="x-tbd"></a>TBD']);
  const root = rootWith(table('| <a id="x-alone"></a> | x | y | done: `x` (commit "feat: y") |'));
  const strict = run(["--release", "v0.1.0"], root);
  assert.equal(strict.code, 1);
  assert.match(strict.err.join("\n"), /a malformed key blocks every release/);
  assert.match(strict.err.join("\n"), /<a id="x-alone"><\/a> \(done, malformed key\)/);
});

/** spec-graph's own reading of a register file: each row's key and raw status, and the release target it reads. */
async function specGraphReading(text: string, file: string): Promise<{ key: string; status: string; target: Version | undefined; malformed: boolean }[]> {
  const { extractSpecifications } = await import("@spec-family/spec-graph");
  // releaseTargetOf is not in the package's exports; the pinned package's module is read by its path, so a bump that
  // moves or changes it fails here.
  const url = new URL("../node_modules/@spec-family/spec-graph/dist/registers.js", import.meta.url);
  const { releaseTargetOf } = (await import(url.href)) as {
    releaseTargetOf(raw: string): { target: Version | null; malformed: readonly unknown[] };
  };
  return extractSpecifications({ path: file, text, ledger: true })
    .filter((entry) => entry.row !== null && entry.row !== undefined)
    .map((entry) => {
      const raw = entry.document.rawStatus ?? "";
      const { target, malformed } = releaseTargetOf(raw);
      return { key: entry.document.id, status: statusWord(raw), target: target ?? undefined, malformed: malformed.length > 0 };
    });
}

test("on the ledger, release-blockers reads every register row's key, status and target as the pinned spec-graph reads them", async () => {
  const file = "docs/design-review.md";
  const text = fs.readFileSync(new URL(`../${file}`, import.meta.url), "utf8");
  const ours = parseRegister(text, file);
  const theirs = await specGraphReading(text, file);
  assert.ok(theirs.length > 0, "spec-graph reads the ledger's rows");
  assert.deepEqual(
    ours.rows.map((r) => [r.key, r.status, r.target, r.malformedTarget || r.malformedKey]),
    theirs.map((r) => [r.key, r.status, r.target, r.malformed]),
  );
  assert.deepEqual(ours.warnings, []);
});

test("where release-blockers and spec-graph read a status cell apart, release-blockers refuses it, and so does spec-graph or dev-method", async () => {
  const text = table(
    row("see-then-target", "open; see (before v0.8.0)"),
    row("second-target", "open (before v0.8.0) (before v0.9.0)"),
    row("off-pattern", "open (before v0.8)"),
    '| <a id="x-alone"></a> | x | y | open (before v0.8.0) |',
  );
  const ours = parseRegister(text, "f.md").rows;
  const theirs = await specGraphReading(text, "f.md");
  // A target after other words: spec-graph reads it, and still blocks v0.8.0 with it; release-blockers refuses it and blocks every release.
  assert.deepEqual([ours[0]!.key, ours[0]!.malformedTarget], ["see-then-target", true]);
  assert.deepEqual([theirs[0]!.key, theirs[0]!.target, theirs[0]!.malformed], ["see-then-target", { major: 0, minor: 8, patch: 0 }, false]);
  // A second target: both refuse it.
  assert.deepEqual([ours[1]!.key, ours[1]!.malformedTarget], ["second-target", true]);
  assert.deepEqual([theirs[1]!.key, theirs[1]!.malformed], ["second-target", true]);
  // A target that does not follow the pattern: both refuse it.
  assert.deepEqual([ours[2]!.key, ours[2]!.malformedTarget], ["off-pattern", true]);
  assert.deepEqual([theirs[2]!.key, theirs[2]!.malformed], ["off-pattern", true]);
  // An anchor and no key: spec-graph reads no row, which dev-method refuses in a Key table; release-blockers refuses it.
  assert.equal(theirs.length, 3);
  assert.deepEqual([ours[3]!.key, ours[3]!.malformedKey], ['<a id="x-alone"></a>', true]);
});

/** .spec-graph.json as it must be, key for key; a change to it changes this literal in the same commit, with its reason. */
const SPEC_GRAPH_CONFIG = {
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
  },
  orientation: { files: ["README.md"], extensions: [".md"] },
};

test(".spec-graph.json is held exactly, so no key can pass a malformed target or a closed row quietly", () => {
  // release-blockers reads registers.files and the closing statuses, and spec-graph's severities, strict and baseline decide
  // whether a malformed target fails: any change to any of them fails here until this literal changes with it.
  const text = fs.readFileSync(new URL("../.spec-graph.json", import.meta.url), "utf8");
  assert.ok(!text.startsWith("\uFEFF"), ".spec-graph.json opens with no byte order mark");
  assert.deepStrictEqual(JSON.parse(text), SPEC_GRAPH_CONFIG);
});

/** The fixture file written for each glob of .spec-graph.json that reads documents; every such glob must be here. */
const FIXTURE_FOR_GLOB: Readonly<Record<string, string>> = { "spec/**/*.md": "spec/fixture.md", "README.md": "README.md" };

/**
 * Runs package.json's own spec-graph script, as npm runs it, in a root of its own holding the real .spec-graph.json, with
 * `--format json` after it, and returns its exit code and the findings of its JSON report, which no platform's output style
 * changes.
 */
function specGraphRun(ledger: string): { code: number | null; findings: { rule: string; file: string; line: number }[]; output: string } {
  const repo = fileURLToPath(new URL("../", import.meta.url));
  const script = (JSON.parse(fs.readFileSync(path.join(repo, "package.json"), "utf8")) as { scripts: Record<string, string> }).scripts["spec-graph"];
  assert.ok(script, "package.json has a spec-graph script");
  const config = JSON.parse(fs.readFileSync(path.join(repo, ".spec-graph.json"), "utf8")) as typeof SPEC_GRAPH_CONFIG;
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "release-blockers-sg-"));
  roots.push(root);
  fs.copyFileSync(path.join(repo, ".spec-graph.json"), path.join(root, ".spec-graph.json"));
  // One file for each place the configuration reads: the register files hold the ledger, the others a line of text.
  const write = (file: string, text: string): void => {
    fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    fs.writeFileSync(path.join(root, file), text);
  };
  for (const glob of [...config.claims.files, ...config.orientation.files]) {
    const file = FIXTURE_FOR_GLOB[glob];
    assert.ok(file !== undefined, `a fixture file is named for the glob ${glob}`);
    write(file, "# Fixture\n\nNothing.\n");
  }
  for (const file of config.registers.files) write(file, ledger);
  const bin = path.join(repo, "node_modules", ".bin");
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
  // release-blockers-defined says so of `npm run spec-graph`; this holds the outcome, whatever the configuration, the
  // script or the pinned spec-graph would make of it.
  const ledger = (...statuses: string[]): string =>
    `# Ledger\n\n${table(...statuses.map((status, i) => row(`fixture-row-${"abcd"[i]}`, status)))}\n`;
  const good = specGraphRun(ledger("open (before v0.7.0)", "open (before v0.8.0)", "open (before v0.9.0)", "open"));
  assert.equal(good.code, 0, `the control run passes: ${good.output}`);
  assert.deepEqual(good.findings.filter((f) => f.rule === "malformed-release-target"), [], good.output);
  const bad = specGraphRun(ledger("open (before v0.7)", "open (before v0.8.0) (before v0.9.0)", "open (before0.7.0)", "open (before v0.07.0)"));
  assert.notEqual(bad.code, 0, "the run fails");
  // The four rows are lines 5 to 8 of the register file, under its heading, a blank line, the header and the delimiter row.
  const [register] = SPEC_GRAPH_CONFIG.registers.files;
  assert.deepEqual(
    bad.findings.filter((f) => f.rule === "malformed-release-target").map((f) => [f.file, f.line]),
    [5, 6, 7, 8].map((line) => [register, line]),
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
      row("spaced", "Decided (  BEFORE   V1.2.3 )"),
      row("tight", "open(before v0.7.0)"),
      row("cited", 'done (before v0.6.0): `x` (commit "feat: y")'),
      row("bare", "decided"),
    ),
    "f.md",
  );
  assert.deepEqual(warnings, []);
  assert.deepEqual(
    rows.map((r) => [r.key, r.status, r.target]),
    [
      ["plain", "decided", { major: 0, minor: 7, patch: 0 }],
      ["spaced", "decided", { major: 1, minor: 2, patch: 3 }],
      ["tight", "open", { major: 0, minor: 7, patch: 0 }],
      ["cited", "done", { major: 0, minor: 6, patch: 0 }],
      ["bare", "decided", undefined],
    ],
  );
  // spec-graph's statusWord cuts at whitespace and "(", so the target leaves the status as it was.
  assert.equal(statusWord("decided (before v0.7.0)"), "decided");
  assert.equal(statusWord("Done: x"), "done");
  assert.equal(statusWord(""), "");
});

test("a malformed or misplaced target is a warning naming its row, untargeted for the blocker rule and a blocker of every strict check", () => {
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
    "docs/ledger.md",
  );
  assert.ok(rows.every((r) => r.target === undefined && r.status === "decided"));
  assert.deepEqual(
    warnings.map((w) => [w.key, w.line, w.file]),
    [
      ["no-v", 3, "docs/ledger.md"],
      ["two-numbers", 4, "docs/ledger.md"],
      ["bare-v", 5, "docs/ledger.md"],
      ["pre-release", 6, "docs/ledger.md"],
      ["unclosed", 7, "docs/ledger.md"],
      ["misplaced", 8, "docs/ledger.md"],
      ["second", 9, "docs/ledger.md"],
    ],
  );
  assert.match(warnings[1]!.message, /malformed release target "\(before v0\.7\)"/);
  assert.match(warnings[5]!.message, /must follow the status word directly/);
  assert.match(warnings[6]!.message, /a second release target follows "\(before v0\.7\.0\)"/);
  // By the blocker rule a malformed target counts as untargeted: it blocks the next major release, and no minor one.
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v0.7.0"))), []);
  assert.equal(blockersOf(rows, CLOSING, v("v1.0.0")).length, rows.length);
  // The strict check fails closed: every malformed target blocks every release, and prose that names no target does not.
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
  assert.deepEqual(keysOf(strictBlockersOf(rows, CLOSING, v("v0.0.1"))), ["no-v", "two-numbers", "bare-v", "pre-release", "unclosed", "misplaced", "second"]);
  assert.equal(strictBlockersOf(rows, CLOSING, v("v1.0.0")).length, rows.length);
});

test("versions compare by number at each place, so v0.10.0 is above v0.9.0", () => {
  assert.deepEqual(parseVersion("v0.10.0"), { major: 0, minor: 10, patch: 0 });
  assert.deepEqual(parseVersion("0.10.0"), { major: 0, minor: 10, patch: 0 });
  assert.deepEqual(parseVersion(" V1.2.3 "), { major: 1, minor: 2, patch: 3 });
  for (const bad of ["v0.7", "0.7", "v0.7.0.1", "v0.7.0-rc.1", "vv0.7.0", "", "release"]) {
    assert.equal(parseVersion(bad), undefined, bad);
  }
  assert.ok(compareVersions(v("v0.10.0"), v("v0.9.0")) > 0);
  assert.ok(compareVersions(v("v0.9.0"), v("v0.10.0")) < 0);
  assert.ok(compareVersions(v("v1.0.0"), v("v0.99.99")) > 0);
  assert.ok(compareVersions(v("v0.7.10"), v("v0.7.9")) > 0);
  assert.equal(compareVersions(v("v0.7.0"), v("0.7.0")), 0);
  // Target at or below the release blocks it; above does not.
  const { rows } = parseRegister(LEDGER, "docs/ledger.md");
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v0.6.9"))), []);
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v0.7.0"))), ["b-seven", "c-seven-open"]);
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v0.9.0"))), ["b-seven", "c-seven-open"]);
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v0.10.0"))), ["b-seven", "c-seven-open", "d-ten"]);
});

test("a major release waits for every open row, targeted at or below it or untargeted", () => {
  assert.equal(isMajorRelease(v("v1.0.0")), true);
  assert.equal(isMajorRelease(v("v2.0.0")), true);
  assert.equal(isMajorRelease(v("v0.0.0")), false);
  assert.equal(isMajorRelease(v("v1.0.1")), false);
  assert.equal(isMajorRelease(v("v1.1.0")), false);
  const { rows } = parseRegister(LEDGER, "docs/ledger.md");
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v1.0.0"))), ["b-seven", "c-seven-open", "d-ten", "e-untargeted"]);
  // A row targeted past the major release does not block it, and a minor release after it skips the untargeted rows.
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v1.0.1"))), ["b-seven", "c-seven-open", "d-ten"]);
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v2.0.0"))), ["b-seven", "c-seven-open", "d-ten", "e-untargeted"]);
  assert.deepEqual(keysOf(blockersOf(rows, CLOSING, v("v2.1.0"))), ["b-seven", "c-seven-open", "d-ten", "g-two-one"]);
});

test("the closing statuses are those .spec-graph.json marks closes: true", () => {
  const config = readRegisterConfig(JSON.stringify(CONFIG));
  assert.deepEqual(config.files, ["docs/ledger.md"]);
  assert.deepEqual([...config.closing].sort(), ["done", "superseded"]);
  const retired = { registers: { files: ["docs/ledger.md"], statuses: { open: {}, Retired: { closes: true }, done: {} } } };
  assert.deepEqual([...readRegisterConfig(JSON.stringify(retired)).closing], ["retired"]);
  const { rows } = parseRegister(table(row("x", "retired (before v0.1.0)"), row("y", "done (before v0.1.0)")), "f.md");
  assert.deepEqual(keysOf(blockersOf(rows, readRegisterConfig(JSON.stringify(retired)).closing, v("v0.1.0"))), ["y"]);
  assert.throws(() => readRegisterConfig("{}"), /names no registers/);
  assert.throws(() => readRegisterConfig(JSON.stringify({ registers: { files: [], statuses: {} } })), /registers.files/);
  assert.throws(() => readRegisterConfig(JSON.stringify({ registers: { files: ["docs/*.md"], statuses: {} } })), /is a pattern/);
  assert.throws(() => readRegisterConfig(JSON.stringify({ registers: { files: ["a.md"], statuses: { open: {} } } })), /no register status closes/);
});

test("report mode lists the open rows by target and the untargeted ones, and never fails", () => {
  const root = rootWith(LEDGER + "\r\n" + table(row("h-bad", "decided (before v0.8)")));
  const { code, out, err } = run([], root);
  assert.equal(code, 0);
  assert.deepEqual(out, [
    "release-blockers: 8 register rows, 6 open",
    "  before v0.7.0: 2 rows block it: b-seven, c-seven-open",
    "  before v0.10.0: 1 row blocks it: d-ten",
    "  before v2.1.0: 1 row blocks it: g-two-one",
    "  untargeted: 2 rows block the next major release: e-untargeted, h-bad",
  ]);
  assert.equal(err.length, 1);
  assert.match(err[0]!, /^warning: docs\/ledger\.md:\d+ h-bad: malformed release target "\(before v0\.8\)"/);
  const clean = run([], rootWith(table(row("a", "done: x (commit \"y\")"))));
  assert.equal(clean.code, 0);
  assert.deepEqual(clean.out, [
    "release-blockers: 1 register row, 0 open",
    "  no open row names a release target",
    "  untargeted: 0 rows block the next major release",
  ]);
});

test("strict mode fails and lists the blockers of the release while any remain", () => {
  const root = rootWith(LEDGER);
  const blocked = run(["--release", "v0.7.0"], root);
  assert.equal(blocked.code, 1);
  assert.deepEqual(blocked.out, []);
  assert.deepEqual(blocked.err, [
    "release-blockers: 2 rows block v0.7.0 (open rows targeted at or below it):",
    "  docs/ledger.md:6 b-seven (decided, before v0.7.0)",
    "  docs/ledger.md:7 c-seven-open (open, before v0.7.0)",
  ]);
  const major = run(["--release=1.0.0"], root);
  assert.equal(major.code, 1);
  assert.equal(major.err[0], "release-blockers: 4 rows block v1.0.0 (a major release waits for every open row):");
  assert.match(major.err[4]!, /e-untargeted \(decided, no target\)$/);
  const clear = run(["--release", "0.6.0"], root);
  assert.equal(clear.code, 0);
  assert.deepEqual(clear.out, ["release-blockers: v0.6.0 is clear: no open row targets it or an earlier release"]);
  assert.deepEqual(clear.err, []);
  const done = run(["--release", "v1.0.0"], rootWith(table(row("a", "superseded: by [b](#b)"))));
  assert.equal(done.code, 0);
  assert.deepEqual(done.out, ["release-blockers: v1.0.0 is clear: no open row remains"]);
});

test("strict mode fails closed on a malformed target, at a minor and at a major release", () => {
  // h-bad is open and meant v0.7; i-done-bad is closed, but its target cannot be read either.
  const root = rootWith(LEDGER + "\r\n" + table(row("h-bad", "decided (before v0.7)"), row("i-done-bad", "done (before 0.6.0): x (commit \"y\")")));
  const warnings = [
    /^warning: docs\/ledger\.md:15 h-bad: malformed release target "\(before v0\.7\)"/,
    /^warning: docs\/ledger\.md:16 i-done-bad: malformed release target "\(before 0\.6\.0\)"/,
  ];
  // A minor release that no well-formed target reaches still fails.
  const minor = run(["--release", "v0.6.0"], root);
  assert.equal(minor.code, 1);
  assert.deepEqual(minor.out, []);
  assert.equal(minor.err.length, 5);
  assert.match(minor.err[0]!, warnings[0]!);
  assert.match(minor.err[1]!, warnings[1]!);
  assert.deepEqual(minor.err.slice(2), [
    "release-blockers: 2 rows block v0.6.0 (open rows targeted at or below it; a malformed target blocks every release):",
    "  docs/ledger.md:15 h-bad (decided, malformed target)",
    "  docs/ledger.md:16 i-done-bad (done, malformed target)",
  ]);
  // At a major release the open malformed row is listed once, as a malformed target, beside the other open rows.
  const major = run(["--release", "v1.0.0"], root);
  assert.equal(major.code, 1);
  assert.deepEqual(major.err.slice(2), [
    "release-blockers: 6 rows block v1.0.0 (a major release waits for every open row; a malformed target blocks every release):",
    "  docs/ledger.md:6 b-seven (decided, before v0.7.0)",
    "  docs/ledger.md:7 c-seven-open (open, before v0.7.0)",
    "  docs/ledger.md:8 d-ten (proposed, before v0.10.0)",
    "  docs/ledger.md:9 e-untargeted (decided, no target)",
    "  docs/ledger.md:15 h-bad (decided, malformed target)",
    "  docs/ledger.md:16 i-done-bad (done, malformed target)",
  ]);
  // Report mode only warns.
  const reported = run([], root);
  assert.equal(reported.code, 0);
  assert.equal(reported.err.length, 2);
});

test("a bad argument, version, configuration or register exits 2", () => {
  const root = rootWith(LEDGER);
  for (const argv of [["--release"], ["--release", "v0.7"], ["--release", "v1.0.0", "--release", "v2.0.0"], ["v0.7.0"], ["--strict"]]) {
    const { code, out } = run(argv, root);
    assert.equal(code, 2, argv.join(" "));
    assert.deepEqual(out, []);
  }
  assert.match(run(["--release", "v0.7"], root).err[0]!, /"v0\.7" is not a release version/);
  const noRegister = run([], rootWith(LEDGER, { registers: { files: ["docs/missing.md"], statuses: CONFIG.registers.statuses } }));
  assert.equal(noRegister.code, 2);
  assert.match(noRegister.err[0]!, /ENOENT/);
  const badConfig = run(["--release", "v0.7.0"], rootWith(LEDGER, { patterns: [] }));
  assert.equal(badConfig.code, 2);
  assert.match(badConfig.err[0]!, /names no registers/);
});

test("strict mode holds each document of spec/ to the release's version and to a date no earlier than its last change", () => {
  const root = rootWith(table(row("a", "superseded: by [b](#b)")));
  fs.mkdirSync(path.join(root, "spec"));
  const write = (name: string, version: string | undefined, date: string | undefined): void => {
    const lines = ["---", "title: X"];
    if (version !== undefined) lines.push(`version: ${version}`);
    if (date !== undefined) lines.push(`date: ${date}`);
    fs.writeFileSync(path.join(root, "spec", name), [...lines, "---", "", "# X", ""].join("\r\n"));
  };
  const changes = new Map([
    ["spec/a.md", "2026-12-10"],
    ["spec/b.md", "2026-12-09"],
  ]);
  const runWith = (argv: string[]): { code: number; out: string[]; err: string[] } => {
    const out: string[] = [];
    const err: string[] = [];
    const io = { out: (line: string) => out.push(line), err: (line: string) => err.push(line) };
    return { code: main(argv, root, io, (file) => changes.get(file)), out, err };
  };
  write("a.md", "1.0.0", "2026-12-10");
  write("b.md", "1.0.0", "2026-12-11");
  const clear = runWith(["--release", "v1.0.0"]);
  assert.equal(clear.code, 0);
  assert.deepEqual(clear.err, []);
  write("a.md", "0.7.1", "2026-11-30");
  // Report mode reads no frontmatter.
  assert.equal(runWith([]).code, 0);
  const stale = runWith(["--release", "v1.0.0"]);
  assert.equal(stale.code, 1);
  assert.deepEqual(stale.out, ["release-blockers: v1.0.0 is clear: no open row remains"]);
  assert.deepEqual(stale.err, [
    "release-blockers: the frontmatter of spec/ blocks v1.0.0 (the release commit sets each version and date):",
    "  spec/a.md: version 0.7.1, not 1.0.0",
    "  spec/a.md: date 2026-11-30 is earlier than its last change, 2026-12-10",
  ]);
  write("a.md", undefined, "12/10/2026");
  changes.delete("spec/b.md");
  assert.deepEqual(runWith(["--release", "v1.0.0"]).err.slice(1), [
    "  spec/a.md: version missing, not 1.0.0",
    "  spec/a.md: date 12/10/2026, not a YYYY-MM-DD date",
    "  spec/b.md: git gives no last change of it",
  ]);
  // A row that blocks and a document that blocks both fail the release, each listed.
  const both = rootWith(table(row("open-row", "decided")));
  fs.mkdirSync(path.join(both, "spec"));
  fs.writeFileSync(path.join(both, "spec", "a.md"), "---\nversion: 0.9.0\ndate: 2026-12-10\n---\n");
  const err: string[] = [];
  assert.equal(main(["--release", "v1.0.0"], both, { out: () => {}, err: (line) => err.push(line) }, () => "2026-12-01"), 1);
  assert.equal(err.length, 4);
  assert.match(err[3]!, /spec\/a\.md: version 0\.9\.0, not 1\.0\.0/);
});

test("readFrontmatter reads the version and date of the frontmatter only", () => {
  assert.deepEqual(readFrontmatter("---\r\nversion: 0.7.1\r\ndate: 2026-11-30\r\n---\r\nversion: 9.9.9\r\n"), {
    version: "0.7.1",
    date: "2026-11-30",
  });
  assert.deepEqual(readFrontmatter("# No frontmatter\nversion: 1.0.0\n"), {});
});

test("gitLastChange gives nothing for a file outside a git repository", () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "release-blockers-nogit-"));
  roots.push(dir);
  fs.writeFileSync(path.join(dir, "x.md"), "x");
  assert.equal(gitLastChange(dir, "x.md"), undefined);
});
