// Tests of scripts/release-blockers.ts ([[release-blockers-strict]], [[release-blockers-defined]]):
// the canonical form a register file is read in, how a register row's status cell names the release
// it must close before, which rows block a release, and the report and strict modes of the command line.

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
function rootWith(ledger: string | Uint8Array, config: unknown = CONFIG): string {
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

test("a key cell that names nothing is a row named by its whole cell, a warning and a blocker of every strict check", () => {
  const { rows, warnings } = parseRegister(
    table(
      '| <a id="x-alone"></a> | x | y | open (before v0.7.0) |',
      '| <a id="x-tbd"></a>`TBD` | x | y | decided |',
      "| - | a placeholder with no anchor is a row too | y | open |",
      "|  | an empty key cell is a row too | y | open |",
      '| <a id="k-ok"></a>`k-ok` | x | y | open (before v0.9.0) |',
    ),
    "docs/ledger.md",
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
  assert.deepEqual(keysOf(strictBlockersOf(rows, CLOSING, v("v0.0.1"))), ['<a id="x-alone"></a>', '<a id="x-tbd"></a>TBD', "-", "(line 6)"]);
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
  // The configured run reads a register file as no status ledger; so does this.
  return extractSpecifications({ path: file, text })
    .filter((entry) => entry.row !== null && entry.row !== undefined)
    .map((entry) => {
      const raw = entry.document.rawStatus ?? "";
      const { target, malformed } = releaseTargetOf(raw);
      return { key: entry.document.id, status: statusWord(raw), target: target ?? undefined, malformed: malformed.length > 0 };
    });
}

test("on the ledger, release-blockers reads every register row's key, status and target as the pinned spec-graph reads them", async () => {
  const config = readRegisterConfig(fs.readFileSync(new URL("../.spec-graph.json", import.meta.url), "utf8"));
  assert.ok(config.files.length > 0);
  for (const file of config.files) {
    const text = fs.readFileSync(new URL(`../${file}`, import.meta.url), "utf8");
    const ours = parseRegister(text, file, config.words, config.closing);
    const theirs = await specGraphReading(text, file);
    assert.ok(theirs.length > 0, `spec-graph reads the rows of ${file}`);
    assert.deepEqual(
      ours.rows.map((r) => [r.key, r.status, r.target, r.malformedTarget || r.malformedKey]),
      theirs.map((r) => [r.key, r.status, r.target, r.malformed]),
    );
    assert.deepEqual(ours.warnings, []);
  }
});

test("where release-blockers and spec-graph read a status cell apart, release-blockers refuses it, and so does spec-graph or dev-method", async () => {
  const text = table(
    row("see-then-target", "open; see (before v0.8.0)"),
    row("second-target", "open (before v0.8.0) (before v0.9.0)"),
    row("off-pattern", "open (before v0.8)"),
    '| <a id="x-alone"></a> | x | y | open (before v0.8.0) |',
    row("no-space", "open (before0.7.0)"),
    row("leading-zero", "open (before v0.07.0)"),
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
  assert.equal(theirs.length, 5);
  assert.deepEqual([ours[3]!.key, ours[3]!.malformedKey], ['<a id="x-alone"></a>', true]);
  // spec-graph's trigger and numbers: a target with no space after "before", or a number with a leading zero, both refuse.
  for (const [i, key] of [[4, "no-space"], [5, "leading-zero"]] as const) {
    assert.deepEqual([ours[i]!.key, ours[i]!.malformedTarget], [key, true]);
    assert.deepEqual([theirs[i - 1]!.key, theirs[i - 1]!.malformed], [key, true]);
  }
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
    // An open row with no target blocks the next major release in spec-graph's reading too, as strictBlockersOf has it.
    untargeted: "major",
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
  // Each open row's status cell is outside the exact grammar as well, "(beforehand)" included: a warning of its own.
  const grammar = (w: { message: string }): boolean => /the status cell of an open row/.test(w.message);
  assert.deepEqual(warnings.filter(grammar).map((w) => w.key), ["no-v", "two-numbers", "bare-v", "pre-release", "unclosed", "misplaced", "second", "prose"]);
  const targets = warnings.filter((w) => !grammar(w));
  assert.deepEqual(
    targets.map((w) => [w.key, w.line, w.file]),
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
  assert.match(targets[1]!.message, /malformed release target "\(before v0\.7\)"/);
  assert.match(targets[5]!.message, /must follow the status word directly/);
  assert.match(targets[6]!.message, /a second release target follows "\(before v0\.7\.0\)"/);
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

/** Today's register file, read as a checkout gives it. */
const TODAY = fs.readFileSync(new URL("../docs/design-review.md", import.meta.url), "utf8");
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

test("each input outside the canonical form, or a target outside the grammar, fails strict mode by itself and warns in report mode", () => {
  assert.deepEqual(parseRegister(TODAY, "docs/ledger.md").warnings, [], "today's ledger warns of nothing");
  assert.equal(run(["--release", "v0.7.0"], rootWith(TODAY)).code, 0, "today's ledger passes v0.7.0");
  for (const [name, text] of Object.entries(MUST_FAIL)) {
    assert.notEqual(text, TODAY, name);
    const strict = run(["--release", "v0.7.0"], rootWith(text));
    assert.equal(strict.code, 1, name);
    assert.ok(strict.err.some((line) => line.startsWith("warning: ")), name);
    const report = run([], rootWith(text));
    assert.equal(report.code, 0, name);
    assert.ok(report.err.length > 0, name);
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
    ["a pipe-less delimiter row", appended("Status\n:-\nopen\n"), /GFM reads as the delimiter row of a table/],
    ["a no-break space that would continue a table", appended(`${H}\n| ${A("k")} | x | y | done: x |\n\u00a0\nhide-x open\n`), /end a table with a blank line/],
    ["a backtick in a link destination", appended(`${H}\n| ${A("k")} | [a](x\`) (before v0.7.0) \`z | y | done: x |\n`), /link that is not \[text\]\(destination\)/],
    ["a backtick in a reference label", appended("See [a][x`y].\n"), /link that is not \[text\]\(destination\)/],
    ["`-:` under a line", appended("Status\n-:\nopen\n"), /GFM reads as the delimiter row of a table/],
    ["`|-|` under a line", appended("Status\n|-|\nopen\n"), /GFM reads as the delimiter row of a table/],
    ["`---|---` under a line", appended("Key | Status\n---|---\nk | open\n"), /GFM reads as the delimiter row of a table/],
    ["an indented `| --- |`", appended("| Status |\n   | --- |\n| open |\n"), /GFM reads as the delimiter row of a table/],
    ["a `---` outside front matter", appended("Some text.\n---\n"), /GFM reads as the delimiter row of a table/],
    ["a thematic break `---` after a blank line", appended("---\n"), /GFM reads as the delimiter row of a table/],
    ["a two-cell `| :--- | :--- |`", appended("| Key | Status |\n| :--- | :--- |\n| k | open |\n"), /GFM reads as the delimiter row of a table/],
    ["a register delimiter row with no header above it", appended("| :--- | :--- | :--- | :--- |\n"), /GFM reads as the delimiter row of a table/],
    ["a delimiter row as a row of a register table", appended(`${H}\n| :--- | :--- | :--- | :--- |\n`), /GFM reads as the delimiter row of a table/],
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
    ["a delimiter row in a block quote", appended("> Status\n> :-\n> open\n"), /GFM reads as the delimiter row of a table/],
    ["a delimiter row in a nested block quote", appended("> > Key | Status\n> > --- | ---\n> > k | open\n"), /GFM reads as the delimiter row of a table/],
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
    ["a hexadecimal character reference", appended("A &#x28; in prose.\n"), /holds a character reference/],
    ["a www. autolink", appended("Not yet www.x.org/`a (before v0.7.0) `z.\n"), /link that is not \[text\]\(destination\)/],
    ["a C1 control character", appended("next\u0085line\n"), /control character other than the tab/],
    ["a target split by code marks", appended("Not yet (b`e`fore v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target split by emphasis", appended("Not yet (*before* v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target split by a combining mark", appended("Not yet (\u0301before v0.7.0).\n"), /without its marks, holds a "\(before"/],
    ["a target in a heading", appended("### Wait (before v0.7.0)\n"), /holds a "\(before" outside a row/],
  ];
  for (const [name, text, message] of cases) {
    const { warnings } = parseRegister(text, "docs/ledger.md");
    assert.ok(warnings.some((w) => message.test(w.message)), `${name}: ${JSON.stringify(warnings.map((w) => w.message))}`);
  }
});

test("the canonical form passes today's ledger, a well-formed target, and a target quoted in a code span of a row or in a fence", () => {
  const MUST_PASS: Readonly<Record<string, string>> = {
    "today's ledger": TODAY,
    "today's ledger, CRLF": TODAY.replace(/\r?\n/g, "\r\n"),
    "today's ledger, LF": TODAY.replace(/\r\n/g, "\n"),
    "a target quoted in a code span of a Problem cell": appended(`${H}\n| ${A("k")} | \`(before vX.Y.Z)\` | y | done: x |\n`),
    "a malformed target inside a fence": appended("```\n(before v0.7)\n```\n"),
    "code inside a fence with an info string": appended("```ts\nassert.equal(before.x, 1);\n```\n"),
    "a tilde fence": appended("~~~\n| a | b |\n~~~\n"),
    "an escaped pipe in a row and in prose": appended(`${H}\n| ${A("k")} | \`a \\| b\` | y | done: x |\n\nOne \\| two.\n`),
  };
  for (const [name, text] of Object.entries(MUST_PASS)) {
    assert.deepEqual(parseRegister(text, "docs/ledger.md").warnings, [], name);
    assert.equal(run(["--release", "v0.7.0"], rootWith(text)).code, 0, name);
  }
  // A well-formed target blocks its release and those after it, and no earlier one.
  const targeted = rootWith(appended(`${H}\n| ${A("ctl")} | p | r | open (before v0.7.0) |\n`));
  const blocked = run(["--release", "v0.7.0"], targeted);
  assert.equal(blocked.code, 1);
  assert.ok(!blocked.err.some((line) => line.startsWith("warning: ")));
  assert.match(blocked.err.at(-1)!, /^ {2}docs\/ledger\.md:\d+ ctl \(open, before v0\.7\.0\)$/);
  assert.equal(run(["--release", "v0.6.0"], targeted).code, 0);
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
  const retired = { registers: { files: ["docs/ledger.md"], statuses: { open: {}, retired: { closes: true }, done: {} } } };
  assert.deepEqual([...readRegisterConfig(JSON.stringify(retired)).closing], ["retired"]);
  // A status word is read as written, so a key that is not lower case would close a row for one reading and not another.
  const upper = { registers: { files: ["docs/ledger.md"], statuses: { open: {}, Retired: { closes: true } } } };
  assert.throws(() => readRegisterConfig(JSON.stringify(upper)), /registers.statuses key "Retired" is not lower case/);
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
  // h-bad's target is malformed, and its status cell outside the grammar of an open row: two warnings.
  assert.equal(err.length, 2);
  assert.match(err[1]!, /^warning: docs\/ledger\.md:\d+ h-bad: the status cell of an open row/);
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
    /^warning: docs\/ledger\.md:15 h-bad: the status cell of an open row is its word alone or "decided \(before vX\.Y\.Z\)"/,
    /^warning: docs\/ledger\.md:16 i-done-bad: malformed release target "\(before 0\.6\.0\)"/,
  ];
  // A minor release that no well-formed target reaches still fails.
  const minor = run(["--release", "v0.6.0"], root);
  assert.equal(minor.code, 1);
  assert.deepEqual(minor.out, []);
  assert.equal(minor.err.length, 7);
  warnings.forEach((warning, i) => assert.match(minor.err[i]!, warning));
  assert.deepEqual(minor.err.slice(3), [
    "release-blockers: 3 warnings block v0.6.0: every warning of report mode fails strict mode",
    "release-blockers: 2 rows block v0.6.0 (open rows targeted at or below it; a malformed target blocks every release):",
    "  docs/ledger.md:15 h-bad (decided, malformed target)",
    "  docs/ledger.md:16 i-done-bad (done, malformed target)",
  ]);
  // At a major release the open malformed row is listed once, as a malformed target, beside the other open rows.
  const major = run(["--release", "v1.0.0"], root);
  assert.equal(major.code, 1);
  assert.deepEqual(major.err.slice(4), [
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
  assert.equal(reported.err.length, 3);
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
  // A register file that is not UTF-8, or holds no register row, cannot be read, so it passes no release.
  const notUtf8 = run([], rootWith(Uint8Array.from([...Buffer.from(LEDGER), 0xff, 0xfe])));
  assert.equal(notUtf8.code, 2);
  assert.match(notUtf8.err[0]!, /docs\/ledger\.md is not valid UTF-8/);
  for (const empty of ["", "# Ledger\n\nNo table yet.\n"]) {
    const none = run(["--release", "v0.7.0"], rootWith(empty));
    assert.equal(none.code, 2, JSON.stringify(empty));
    assert.match(none.err[0]!, /docs\/ledger\.md holds no register row/);
  }
  // A leading byte order mark is kept, a format character the canonical form refuses: strict mode fails on it.
  const bom = run(["--release", "v1.0.0"], rootWith(`\uFEFF# Ledger\n\n${table(row("a", "done: x (commit \"y\")"))}`));
  assert.equal(bom.code, 1);
  assert.match(bom.err[0]!, /^warning: docs\/ledger\.md:1 .*format or default-ignorable character/);
  assert.equal(run(["--release", "v1.0.0"], rootWith(table(row("a", "done: x (commit \"y\")")))).code, 0);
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
