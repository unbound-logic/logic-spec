// The proof run of the release gate's switch to spec-graph (docs/records/2026-12-14-release-gate-on-spec-graph.md):
// scripts/release-blockers.ts, which decides a release today, against the release findings of the pinned spec-graph, run
// with the arguments the gate gives it, `check --release V` with both release rules forced to error, in a git root of its
// own. A: today's ledger at ten releases; C: one register of every status and target at eleven; D: edge cases, each of
// which the script refuses, with what spec-graph alone makes of it. Each case also runs the gate, scripts/release-gate.ts,
// on the root committed with its frontmatter at the release: it refuses wherever the script refuses, with 2 where the
// script gives 2, and in A and C its release findings are the script's blockers, read alike by both readers. It lives as
// long as the script does.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { resolveSpecGraph, runNode } from "../scripts/register-form.ts";
import { check, parseVersion, readLedger, strictBlockersOf } from "../scripts/release-blockers.ts";
import { runGate } from "../scripts/release-gate.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));
const REGISTER = "docs/design-review.md";
const RELEASE_RULES: ReadonlySet<string> = new Set(["unmet-release-target", "malformed-release-target"]);

/** The environment of every child, without GIT_*, so that no variable a hook sets points git at another repository. */
const ENV = Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^GIT_/i.test(name)));

/** spec-graph's bin, as its installed package.json names it. */
const BIN = ((): string => {
  const dir = path.join(REPO, "node_modules", "@spec-family", "spec-graph");
  const manifest = JSON.parse(fs.readFileSync(path.join(dir, "package.json"), "utf8")) as { bin?: Record<string, string> };
  const bin = manifest.bin?.["spec-graph"];
  assert.ok(typeof bin === "string", "spec-graph's package.json names its bin");
  return path.join(dir, bin);
})();

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

function git(cwd: string, ...args: string[]): string {
  const result = spawnSync("git", ["-C", cwd, ...args], { env: ENV, shell: false, encoding: "utf8" });
  assert.equal(result.status, 0, `git ${args.join(" ")}: ${result.stderr}`);
  return result.stdout.trim();
}

function write(root: string, file: string, text: string): void {
  fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
  fs.writeFileSync(path.join(root, file), text);
}

/**
 * A git root of its own whose object store reaches this repository's through git's alternates and whose HEAD is this
 * repository's HEAD, so that the commits today's ledger cites resolve, as spec-graph requires once a register cites a
 * commit. It holds the real .spec-graph.json, one document for each other place the configuration reads, and the register
 * as each case writes it.
 */
function scratchRoot(): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "release-compare-"));
  roots.push(root);
  git(root, "init", "--quiet");
  const objects = path.resolve(REPO, git(REPO, "rev-parse", "--git-common-dir"), "objects");
  write(root, ".git/objects/info/alternates", `${objects}\n`);
  git(root, "update-ref", "HEAD", git(REPO, "rev-parse", "HEAD"));
  const config = fs.readFileSync(path.join(REPO, ".spec-graph.json"), "utf8");
  assert.deepEqual((JSON.parse(config) as { registers: { files: unknown } }).registers.files, [REGISTER]);
  write(root, ".spec-graph.json", config);
  for (const file of ["README.md", "spec/fixture.md"]) write(root, file, "# Fixture\n\nNothing.\n");
  return root;
}

/** Writes the register of `root`, or removes it for null. */
function setRegister(root: string, ledger: string | null): void {
  if (ledger === null) fs.rmSync(path.join(root, REGISTER), { force: true });
  else write(root, REGISTER, ledger);
}

/** The script's strict reading of the register: its exit (2 when it cannot read it), its warnings and the lines of its strict blockers. */
function script(root: string, release: string): { exit: number; warnings: number; lines: number[] } {
  const version = parseVersion(release);
  assert.ok(version, release);
  let read: ReturnType<typeof readLedger>;
  try {
    read = readLedger(root);
  } catch {
    return { exit: 2, warnings: 0, lines: [] };
  }
  const exit = check(read.ledger, read.closing, version, { out: () => {}, err: () => {} });
  const lines = strictBlockersOf(read.ledger.rows, read.closing, version).map((row) => row.line);
  return { exit, warnings: read.ledger.warnings.length, lines: [...new Set(lines)].sort((a, b) => a - b) };
}

interface Finding {
  rule: string;
  severity: string;
  file: string;
  line: number;
  message: string;
}

/** spec-graph's run with the gate's arguments: its exit and its release findings, as `rule:line`, and their lines. */
function specGraph(root: string, release: string): { status: number; findings: string[]; lines: number[] } {
  const argv = ["check", "--release", release, "--rule", "unmet-release-target=error", "--rule", "malformed-release-target=error", "--format", "json"];
  const result = spawnSync(process.execPath, [BIN, ...argv], { cwd: root, env: ENV, shell: false, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  const output = `${result.stdout}\n${result.stderr}`;
  assert.equal(result.error, undefined, output);
  assert.equal(result.signal, null, output);
  assert.ok(result.status === 0 || result.status === 1, `spec-graph checked the root: ${output}`);
  const report = JSON.parse(result.stdout) as { release?: unknown; problems?: unknown; findings?: Finding[] };
  assert.equal(report.release, release.slice(1), output);
  assert.deepEqual(report.problems, [], output);
  assert.ok(Array.isArray(report.findings), output);
  const found = report.findings.filter((f) => RELEASE_RULES.has(f.rule));
  for (const f of found) assert.deepEqual([f.file, f.severity], [REGISTER, "error"], `${release}: ${f.rule} ${f.message}`);
  return {
    status: result.status,
    findings: found.map((f) => `${f.rule}:${f.line}`).sort(),
    lines: [...new Set(found.map((f) => f.line))].sort((a, b) => a - b),
  };
}

/**
 * The gate on `release`, run on `root` once it is committed with the frontmatter of spec/ at the release: its exit, the
 * lines of its release findings, and whether it found the two readers apart.
 */
function gate(root: string, release: string): { exit: number; lines: number[]; differ: boolean; output: string } {
  write(root, "spec/fixture.md", `---\nversion: ${release.slice(1)}\ndate: 2999-12-31\n---\n\n# Fixture\n\nNothing.\n`);
  git(root, "add", "-A");
  git(root, "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false", "commit", "--quiet", "--no-verify", "--allow-empty", "-m", `chore: ${release}`);
  const output: string[] = [];
  const io = { out: (line: string) => output.push(line), err: (line: string) => output.push(line) };
  const exit = runGate([release], { root, io, specGraph: () => resolveSpecGraph(REPO), runner: runNode });
  const lines = new Set<number>();
  for (const line of output) {
    const found = /^ {2}error (?:unmet-release-target|malformed-release-target) docs\/design-review\.md:(\d+): /.exec(line);
    if (found !== null) lines.add(Number(found[1]));
  }
  return {
    exit,
    lines: [...lines].sort((a, b) => a - b),
    differ: output.some((line) => line.startsWith("register-form: the readers differ")),
    output: output.join("\n"),
  };
}

/** The gate refuses wherever the script refuses: with 2 where the script gives 2, and with at least 1 where it gives 1. */
function refusesAsTheScript(script: number, gated: number, name: string): void {
  if (script === 2) assert.equal(gated, 2, name);
  else if (script === 1) assert.ok(gated >= 1, `${name}: the gate exits ${gated}`);
}

const TODAY = fs.readFileSync(path.join(REPO, REGISTER), "utf8");
/** A key cell as the ledger writes it: the anchor, then the same key in backticks. */
const A = (id: string): string => `<a id="${id}"></a>\`${id}\``;
const H = "| Key | Problem | Resolution | Status |\n|---|---|---|---|";

test("A: on today's ledger, the script's blockers are spec-graph's release findings, line for line, at ten releases", () => {
  const root = scratchRoot();
  setRegister(root, TODAY);
  let compared = 0;
  for (const release of ["v0.6.0", "v0.7.0", "v0.7.1", "v0.8.0", "v0.9.0", "v0.10.0", "v1.0.0", "v1.0.1", "v1.1.0", "v2.0.0"]) {
    const ours = script(root, release);
    assert.equal(ours.warnings, 0, `${release}: the script reads today's ledger with no warning`);
    assert.deepEqual(specGraph(root, release).lines, ours.lines, release);
    const gated = gate(root, release);
    refusesAsTheScript(ours.exit, gated.exit, `${release}:\n${gated.output}`);
    assert.deepEqual([gated.lines, gated.differ], [ours.lines, false], `${release}:\n${gated.output}`);
    compared += ours.lines.length;
  }
  // A sweep in which nothing blocks would compare nothing: the untargeted open rows block the major releases.
  assert.ok(compared > 0, "some release has a blocker");
});

const STATUSES = ["open", "proposed", "decided", "done", "superseded"];
const TARGETS = ["", " (before v0.7.0)", " (before v0.10.0)", " (before v1.0.0)", " (before v1.2.3)", " (before v2.0.0)"];
/** A key for each status and target, in letters only, since a digit would make no difference to either reader. */
const keyOf = (status: string, target: string): string =>
  `${status}-${target === "" ? "none" : target.replace(/[^0-9]/g, "x")}`.replace(/[0-9]/g, (d) => "abcdefghij"[Number(d)]!);
const MATRIX = `# R\n\n${H}\n${STATUSES.flatMap((s) => TARGETS.map((t) => `| ${A(keyOf(s, t))} | p | r | ${s}${t} |`)).join("\n")}\n`;

test("C: on one register of every status and target, the script's blockers are spec-graph's release findings at eleven releases", () => {
  const root = scratchRoot();
  setRegister(root, MATRIX);
  const blocked = new Set<number>();
  for (const release of ["v0.6.9", "v0.7.0", "v0.9.9", "v0.10.0", "v0.11.0", "v1.0.0", "v1.2.2", "v1.2.3", "v1.3.0", "v2.0.0", "v3.0.0"]) {
    const ours = script(root, release);
    assert.equal(ours.warnings, 0, `${release}: the script reads the register with no warning`);
    assert.deepEqual(specGraph(root, release).lines, ours.lines, release);
    const gated = gate(root, release);
    refusesAsTheScript(ours.exit, gated.exit, `${release}:\n${gated.output}`);
    assert.deepEqual([gated.lines, gated.differ], [ours.lines, false], `${release}:\n${gated.output}`);
    for (const line of ours.lines) blocked.add(line);
  }
  // Each of the 18 rows of an open status (lines 5 to 22) blocks some release, and no closed row (lines 23 to 34) blocks one.
  assert.deepEqual([...blocked].sort((a, b) => a - b), Array.from({ length: 18 }, (_, i) => i + 5));
});

/** A register of one row, on line 5. */
const one = (row: string): string => `# R\n\n${H}\n${row}\n`;

test("D: the script refuses each edge case, six of which spec-graph alone passes", () => {
  // `script` is the script's strict exit at v0.7.0; `specGraph` is spec-graph's exit and release findings with the gate's
  // arguments, recorded as the pinned version gives them, so that the evidence of what the gate needs beyond spec-graph
  // is a run, not a note.
  const cases: readonly { name: string; ledger: string | null; script: number; status: number; findings: string[] }[] = [
    { name: "a missing register", ledger: null, script: 2, status: 0, findings: [] },
    { name: "an empty register", ledger: "", script: 2, status: 0, findings: [] },
    { name: "a header with no row", ledger: `# R\n\n${H}\n`, script: 2, status: 0, findings: [] },
    { name: "an anchor-only key cell", ledger: one(`| <a id="k-anchor"></a> | p | r | open (before v0.7.0) |`), script: 1, status: 0, findings: [] },
    { name: "two targets in one cell", ledger: one(`| ${A("k-two")} | p | r | open (before v2.0.0) (before v0.7.0) |`), script: 1, status: 1, findings: ["malformed-release-target:5"] },
    { name: "'open, blocks v0.7.0'", ledger: one(`| ${A("k-blocks")} | p | r | open, blocks v0.7.0 |`), script: 1, status: 0, findings: [] },
    { name: "a no-break space in the target", ledger: one(`| ${A("k-nbsp")} | p | r | open (before v0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
    { name: "an upper-case status word", ledger: one(`| ${A("k-upper")} | p | r | OPEN (before v0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
    { name: "'(Before V0.7.0)'", ledger: one(`| ${A("k-capv")} | p | r | open (Before V0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
    { name: "an unknown status word", ledger: one(`| ${A("k-unknown")} | p | r | pending (before v0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
    { name: "a leading zero", ledger: one(`| ${A("k-zero")} | p | r | open (before v0.07.0) |`), script: 1, status: 1, findings: ["malformed-release-target:5"] },
    { name: "the dash form", ledger: one(`| ${A("k-dash")} | p | r | open — before v0.7.0 |`), script: 1, status: 0, findings: [] },
    { name: "a target after a note", ledger: one(`| ${A("k-note")} | p | r | open: see below (before v0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
    { name: "the well-formed control", ledger: one(`| ${A("k-ok")} | p | r | open (before v0.7.0) |`), script: 1, status: 1, findings: ["unmet-release-target:5"] },
  ];
  const root = scratchRoot();
  for (const c of cases) {
    setRegister(root, c.ledger);
    assert.equal(script(root, "v0.7.0").exit, c.script, `${c.name}: the script`);
    const theirs = specGraph(root, "v0.7.0");
    assert.deepEqual([theirs.status, theirs.findings], [c.status, c.findings], `${c.name}: spec-graph`);
    const gated = gate(root, "v0.7.0");
    refusesAsTheScript(c.script, gated.exit, `${c.name}: the gate\n${gated.output}`);
  }
  assert.equal(cases.filter((c) => c.status === 0).length, 6, "six cases pass spec-graph alone");
});
