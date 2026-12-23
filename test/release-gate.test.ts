// Tests of scripts/release-gate.ts ([[release-blockers-strict]], [[release-blockers-defined]], [[confirm-each-tag]]): the one
// argument it takes, the clean tree at one HEAD, the part main and the local git state that could fool it, A's run of the
// pinned spec-graph and the contract of its report, and the gate's decision on one register of every status and target at
// eleven releases, with the real spec-graph in a git root of its own.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { CERTIFIED_SPEC_GRAPH, checkForm, childEnv, resolveSpecGraph, runNode, SPEC_GRAPH_CONFIG, type Deps, type Run } from "../scripts/register-form.ts";
import { checkOnMain, gitAt, runGate, type Git } from "../scripts/release-gate.ts";
import { certifiedRoot, FAKE_VERSION, lockEntry, lockText } from "./spec-graph-fake.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));
const REGISTER = "docs/design-review.md";
/** The certified spec-graph of this checkout, run as the gate runs it. */
const REAL: Deps = { specGraph: () => resolveSpecGraph(REPO), runner: runNode };
const PIN = CERTIFIED_SPEC_GRAPH.version;
/** The arguments the gate gives spec-graph, by the rule. */
const ARGV = (release: string): string[] => [
  "check",
  "--release",
  release,
  "--rule",
  "unmet-release-target=error",
  "--rule",
  "malformed-release-target=error",
  "--format",
  "json",
];
/** Every step of a run that gets past the argument, in order. */
const STEPS = ["tree", "main", "config", "form", "spec-graph", "agreement", "frontmatter", "tree"];
/** The ref the part main reads. */
const MAIN_REF = "refs/remotes/origin/main";

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

function temporary(prefix: string): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), prefix));
  roots.push(root);
  return root;
}

function write(root: string, file: string, text: string): void {
  fs.mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
  fs.writeFileSync(path.join(root, file), text);
}

function git(cwd: string, ...args: string[]): string {
  const result = spawnSync("git", ["-C", cwd, ...args], { env: childEnv(), shell: false, encoding: "utf8" });
  assert.equal(result.status, 0, `git ${args.join(" ")}: ${result.stderr}`);
  return result.stdout.trim();
}

/** The exit status of git, for a control that may fail. */
function gitStatus(cwd: string, ...args: string[]): number | null {
  return spawnSync("git", ["-C", cwd, ...args], { env: childEnv(), shell: false, encoding: "utf8" }).status;
}

/** The identity and options every commit of a fixture is made with. */
const AS_FIXTURE = ["-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false"];

/** Commits everything under `root` and leaves refs/remotes/origin/main behind, off main. */
function commitOffMain(root: string, message = "chore: off main"): string {
  git(root, "add", "-A");
  git(root, ...AS_FIXTURE, "commit", "--quiet", "--no-verify", "--allow-empty", "-m", message);
  return git(root, "rev-parse", "HEAD");
}

/** Commits everything under `root`, so that the gate reads a clean tree, and moves refs/remotes/origin/main to it. */
function commitAll(root: string, message = "chore: the fixture"): string {
  const head = commitOffMain(root, message);
  git(root, "update-ref", MAIN_REF, head);
  return head;
}

/** Writes the one document of spec/, with its frontmatter at `version`. */
function setVersion(root: string, version: string): void {
  write(root, "spec/fixture.md", `---\nversion: ${version}\ndate: 2999-12-31\n---\n\n# Fixture\n\nNothing.\n`);
}

/** Writes the register, or removes it for null. */
function setRegister(root: string, ledger: string | null): void {
  if (ledger === null) fs.rmSync(path.join(root, REGISTER), { force: true });
  else write(root, REGISTER, ledger);
}

/**
 * A git root of its own, committed: the literal configuration, a README, one spec/ document at `version` and the register,
 * with this repository's objects reachable through git's alternates and its first commit on this repository's HEAD, so
 * that the commits a register cites resolve, as spec-graph requires.
 */
function scratchRoot(ledger: string | null, version = "0.7.0"): string {
  const root = temporary("release-gate-git-");
  git(root, "init", "--quiet");
  const objects = path.resolve(REPO, git(REPO, "rev-parse", "--git-common-dir"), "objects");
  write(root, ".git/objects/info/alternates", `${objects}\n`);
  git(root, "update-ref", "HEAD", git(REPO, "rev-parse", "HEAD"));
  write(root, ".spec-graph.json", `${JSON.stringify(SPEC_GRAPH_CONFIG, null, 2)}\n`);
  write(root, "README.md", "# Fixture\n\nNothing.\n");
  setVersion(root, version);
  setRegister(root, ledger);
  commitAll(root);
  return root;
}

/** The gate on `argv` in `root`, with what it printed and the steps it ran. */
function rawGate(argv: readonly string[], root: string, deps: Deps = REAL): { code: number; out: string[]; err: string[]; ran: string[] } {
  const out: string[] = [];
  const err: string[] = [];
  const ran: string[] = [];
  const code = runGate(argv, { ...deps, root, io: { out: (line) => out.push(line), err: (line) => err.push(line) }, ran: (step) => ran.push(step) });
  return { code, out, err, ran };
}

/** A line the part main prints when it refuses. */
const MAIN_REFUSAL = /^release-gate: (?:\S+ is not on main: |refs\/remotes\/origin\/main cannot be read: |git merge-base )/;

/**
 * The gate as rawGate runs it, on a root whose HEAD is on main: when the part main ran, it passed, printing its line right
 * after the commit the gate reads and no refusal, so that no other part's test takes its 2 from main.
 */
function gate(argv: readonly string[], root: string, deps: Deps = REAL): { code: number; out: string[]; err: string[]; ran: string[] } {
  const run = rawGate(argv, root, deps);
  if (run.ran.includes("main")) {
    const head = /^release-gate: v\S+ at ([0-9a-f]{40})$/.exec(run.out[0] ?? "")?.[1];
    assert.ok(head !== undefined, `the commit the gate reads: ${String(run.out[0])}`);
    assert.match(run.out[1] ?? "", new RegExp(`^release-gate: ${head} is on main at [0-9a-f]{40}$`));
    assert.deepEqual(run.err.filter((line) => MAIN_REFUSAL.test(line)), []);
  }
  return run;
}

/** A runner that runs nothing and gives `run`. */
function stub(run: Partial<Run>): Deps {
  return {
    specGraph: () => ({ bin: "stub", pin: PIN }),
    runner: () => ({ status: 0, signal: null, stdout: "", stderr: "", error: undefined, ...run }),
  };
}

/** A key cell as the ledger writes it: the anchor, then the same key in backticks. */
const A = (id: string): string => `<a id="${id}"></a>\`${id}\``;
const H = "| Key | Problem | Resolution | Status |\n|---|---|---|---|";
/** A register of one row, on line 5. */
const one = (row: string): string => `# R\n\n${H}\n${row}\n`;
/** Open rows, none of which blocks v0.7.0. */
const OPEN_LEDGER = `# R\n\n${H}\n| ${A("k-open")} | p | r | open |\n| ${A("k-eight")} | p | r | decided (before v0.8.0) |\n`;
/** A committed root holding OPEN_LEDGER at v0.7.0, for the stub runs. */
const STUB_ROOT = scratchRoot(OPEN_LEDGER);
/** The stdout of a real run of spec-graph, with the gate's arguments at v0.7.0, on STUB_ROOT: it passes. */
const BASE = ((): string => {
  const run = runNode(resolveSpecGraph(REPO).bin, ARGV("v0.7.0"), STUB_ROOT);
  assert.equal(run.status, 0, `${run.stdout}\n${run.stderr}`);
  return run.stdout;
})();

/** A copy of the base report, changed by `change`. */
function changed(change: (report: Record<string, unknown>) => void): string {
  const report = JSON.parse(BASE) as Record<string, unknown>;
  change(report);
  return JSON.stringify(report);
}

test("the gate takes exactly one argument, vX.Y.Z with no leading zero, and refuses anything else before any step", () => {
  const nowhere = path.join(temporary("release-gate-args-"), "nowhere");
  const never: Deps = { specGraph: () => assert.fail("spec-graph was resolved"), runner: () => assert.fail("spec-graph ran") };
  const cases: string[][] = [
    [],
    ["v1.0.0", "v1.0.1"],
    ["--help"],
    ["v1.0.0", "--help"],
    ["--rule", "unmet-release-target=off"],
    ["V1.0.0"],
    ["1.0.0"],
    ["v01.0.0"],
    ["v1.0"],
    ["v1.0.0-rc.1"],
    [""],
    [" v1.0.0"],
    ["v1.0.0\n"],
    ["v1.0.0.0"],
  ];
  for (const argv of cases) {
    const { code, out, err, ran } = gate(argv, nowhere, never);
    assert.equal(code, 2, JSON.stringify(argv));
    assert.deepEqual([ran, out], [[], []], JSON.stringify(argv));
    assert.match(err[0]!, /^release-gate: takes exactly one argument, a release vX\.Y\.Z with no leading zero; got /, JSON.stringify(argv));
    assert.match(err[1]!, /^usage: node scripts\/release-gate\.ts vX\.Y\.Z/, JSON.stringify(argv));
  }
  // The command line takes the same one argument, run as written or through a link to the repository: node runs the real
  // path of its entry, and a gate that did not know itself there would exit 0 having checked nothing. A junction needs no
  // privilege on Windows and is a symbolic link elsewhere.
  const link = path.join(temporary("release-gate-link-"), "repo");
  fs.symlinkSync(path.resolve(REPO), link, "junction");
  try {
    for (const base of [REPO, link]) {
      const cli = spawnSync(process.execPath, [path.join(base, "scripts", "release-gate.ts")], { cwd: REPO, env: childEnv(), shell: false, encoding: "utf8" });
      assert.equal(cli.status, 2, `${base}: ${cli.stderr}`);
      assert.equal(cli.stdout, "", base);
      assert.deepEqual(cli.stderr.split(/\r?\n/).slice(0, 2), ["release-gate: takes exactly one argument, a release vX.Y.Z with no leading zero; got none", "usage: node scripts/release-gate.ts vX.Y.Z   (npm run release-gate -- vX.Y.Z)"], base);
    }
  } finally {
    fs.unlinkSync(link);
  }
});

test("A runs the pinned spec-graph under this Node, in the root, with the fixed arguments and no GIT_ variable", () => {
  const calls: [string, readonly string[], string][] = [];
  const recorded: Deps = {
    specGraph: () => ({ bin: "stub", pin: PIN }),
    runner: (bin, args, cwd) => {
      calls.push([bin, args, cwd]);
      return { status: 0, signal: null, stdout: BASE, stderr: "", error: undefined };
    },
  };
  const { code, out, err, ran } = gate(["v0.7.0"], STUB_ROOT, recorded);
  assert.equal(code, 0, err.join("\n"));
  assert.deepEqual(calls, [["stub", ARGV("v0.7.0"), STUB_ROOT]]);
  assert.deepEqual(ran, STEPS);
  const head = git(STUB_ROOT, "rev-parse", "HEAD");
  assert.equal(out[0], `release-gate: v0.7.0 at ${head}`);
  assert.equal(out[1], `release-gate: ${head} is on main at ${head}`);
  assert.equal(out.at(-1), `release-gate: ${head} is on main at ${head}; it may be tagged v0.7.0`);
  // runNode, which the gate and verify run spec-graph by: a bin that writes what it was given.
  const bin = path.join(temporary("release-gate-bin-"), "echo.mjs");
  fs.writeFileSync(
    bin,
    "process.stdout.write(JSON.stringify({ argv: process.argv.slice(2), cwd: process.cwd(), node: process.execPath, git: Object.keys(process.env).filter((name) => /^git_/i.test(name)) }));\n",
  );
  const saved = Object.entries(process.env).filter(([name]) => /^GIT_/i.test(name));
  try {
    process.env["GIT_DIR"] = path.join(STUB_ROOT, "elsewhere");
    process.env["Git_Work_Tree"] = REPO;
    const run = runNode(bin, ARGV("v0.7.0"), STUB_ROOT);
    assert.deepEqual([run.status, run.signal, run.error], [0, null, undefined], run.stderr);
    const seen = JSON.parse(run.stdout) as { argv: string[]; cwd: string; node: string; git: string[] };
    assert.deepEqual(seen.argv, ARGV("v0.7.0"));
    assert.equal(fs.realpathSync(seen.cwd), fs.realpathSync(STUB_ROOT));
    assert.equal(seen.node, process.execPath);
    assert.deepEqual(seen.git, []);
  } finally {
    for (const name of Object.keys(process.env)) if (/^GIT_/i.test(name)) delete process.env[name];
    for (const [name, value] of saved) process.env[name] = value;
  }
});

test("each run of spec-graph that does not finish by itself with a report under the contract exits 2, after every part", () => {
  const cases: [string, Partial<Run>, RegExp][] = [
    ["a spawn error", { status: null, error: new Error("spawn ENOENT") }, /spec-graph check --release v0\.7\.0 .* did not run: spawn ENOENT/],
    ["a signal", { status: null, signal: "SIGKILL" }, /was stopped by SIGKILL/],
    [
      "a timeout",
      { status: null, signal: "SIGTERM", error: Object.assign(new Error("spawnSync node ETIMEDOUT"), { code: "ETIMEDOUT" }) },
      /spec-graph check --release v0\.7\.0 .* did not finish within 900 s/,
    ],
    ["status 3", { status: 3, stdout: BASE }, /exited 3/],
    ["status 2", { status: 2, stdout: BASE, stderr: "spec-graph: an unknown rule" }, /exited 2: a usage or configuration error, or git failed\nspec-graph: an unknown rule/],
    ["status 0 with empty output", { stdout: "" }, /\$: the output is not one JSON value \(it is empty\)/],
    ["status 0 with foreign JSON", { stdout: '{"hello":"world"}' }, /\$\.tool: missing/],
    ["status 0 with ok false", { stdout: changed((report) => (report["ok"] = false)) }, /\$\.ok: false, with exit status 0/],
    ["status 1 with ok true", { status: 1, stdout: BASE }, /\$\.ok: true, with exit status 1/],
    ["a toolVersion other than the pin", { stdout: changed((report) => (report["toolVersion"] = "0.28.0")) }, /\$\.toolVersion: "0\.28\.0", not the pinned /],
    ["a release other than X.Y.Z", { stdout: changed((report) => (report["release"] = "0.8.0")) }, /\$\.release: "0\.8\.0", not 0\.7\.0/],
    ["a release in the form vX.Y.Z", { stdout: changed((report) => (report["release"] = "v0.7.0")) }, /\$\.release: "v0\.7\.0", not 0\.7\.0/],
  ];
  for (const [name, run, message] of cases) {
    const { code, err, ran } = gate(["v0.7.0"], STUB_ROOT, stub(run));
    assert.equal(code, 2, name);
    assert.deepEqual(ran, STEPS, name);
    const text = err.join("\n");
    assert.match(text, message, name);
    assert.match(text, /^release-gate: the agreement of the two readers is not checked: one of them read nothing$/m, name);
    assert.equal(err.at(-1), "release-gate: v0.7.0 is refused (exit 2)", name);
  }
  // A spec-graph that spec-graph-certified refuses exits 2 before it runs ([[spec-graph-certified]]): here the lockfile pins
  // another version than the certified one, a finding of one line after the gate's name.
  const fake = temporary("release-gate-pin-");
  const certified = certifiedRoot(fake);
  write(fake, "package-lock.json", lockText(lockEntry("9.8.8")));
  const pinned = gate(["v0.7.0"], STUB_ROOT, { specGraph: () => resolveSpecGraph(fake, certified), runner: () => assert.fail("spec-graph ran") });
  assert.equal(pinned.code, 2);
  assert.deepEqual(
    pinned.err.filter((line) => line.includes("spec-graph-certified/")),
    [`release-gate: package-lock.json:4: spec-graph-certified/pin: pins 9.8.8, not ${FAKE_VERSION}, the spec-graph whose contract a record re-certified; re-certify it (docs/rules/release-process.md#spec-graph-certified)`],
  );
  // The control: the real spec-graph passes STUB_ROOT, as BASE's run shows, and the gate passes BASE, as A's test shows;
  // the decision table passes the real spec-graph's report through the gate at v0.6.9.
});

test("the tree must be clean before and after the parts, at one HEAD", () => {
  const root = scratchRoot(OPEN_LEDGER);
  const passing = stub({ stdout: BASE });
  assert.equal(gate(["v0.7.0"], root, passing).code, 0);
  const before: [string, () => void, RegExp][] = [
    ["a tracked change", () => write(root, "README.md", "# Changed\n"), /^ {2} M README\.md$/m],
    ["an untracked file", () => write(root, "notes.txt", "x\n"), /^ {2}\?\? notes\.txt$/m],
    ["an untracked file in an untracked directory", () => write(root, "docs/new/x.md", "# X\n"), /^ {2}\?\? docs\/new\/x\.md$/m],
    ["a staged change", () => (write(root, "README.md", "# Staged\n"), git(root, "add", "README.md")), /^ {2}M {2}README\.md$/m],
  ];
  for (const [name, change, line] of before) {
    change();
    const { code, out, err, ran } = gate(["v0.7.0"], root, passing);
    assert.equal(code, 2, name);
    assert.deepEqual([ran, out], [["tree"], []], name);
    assert.match(err[0]!, /^release-gate: the tree is not clean before the run; the gate reads only a committed tree:$/, name);
    assert.match(err.join("\n"), line, name);
    git(root, "reset", "--quiet", "--hard");
    git(root, "clean", "--quiet", "-d", "--force");
  }
  // git status shows no change to a file that git assumes unchanged or skips in the worktree, so the gate reads the marks
  // of `git ls-files -v` too: a lowercase tag is assume-unchanged, S is skip-worktree, and s is both.
  const marked: [string, string[], RegExp][] = [
    ["assume-unchanged", ["--assume-unchanged"], /^ {2}h README\.md$/m],
    ["skip-worktree", ["--skip-worktree"], /^ {2}S README\.md$/m],
    ["assume-unchanged and skip-worktree", ["--assume-unchanged", "--skip-worktree"], /^ {2}s README\.md$/m],
  ];
  for (const [name, flags, line] of marked) {
    // update-index applies one mark of its arguments, so each is set, and cleared, by a run of its own.
    for (const flag of flags) git(root, "update-index", flag, "README.md");
    write(root, "README.md", "# Hidden\n");
    assert.equal(git(root, "status", "--porcelain=v1", "--untracked-files=all"), "", `${name}: git status shows no change`);
    const { code, out, err, ran } = gate(["v0.7.0"], root, passing);
    assert.equal(code, 2, name);
    assert.deepEqual([ran, out], [["tree"], []], name);
    assert.equal(err[0], "release-gate: git marks tracked files assume-unchanged or skip-worktree before the run, so git status may hide their changes:", name);
    assert.match(err.join("\n"), line, name);
    git(root, "update-index", "--no-assume-unchanged", "README.md");
    git(root, "update-index", "--no-skip-worktree", "README.md");
    git(root, "reset", "--quiet", "--hard");
  }
  const during: [string, () => void, RegExp][] = [
    ["a file written during the run", () => write(root, "spec/new.md", "# New\n"), /^release-gate: the tree is not clean after the run;[^]*\?\? spec\/new\.md$/m],
    [
      "a file marked assume-unchanged during the run",
      () => git(root, "update-index", "--assume-unchanged", "README.md"),
      /^release-gate: git marks tracked files assume-unchanged or skip-worktree after the run, so git status may hide their changes:\n {2}h README\.md$/m,
    ],
    ["a commit made during the run", () => commitAll(root, "chore: during the run"), /^release-gate: HEAD moved during the run, from [0-9a-f]{40} to [0-9a-f]{40}$/m],
  ];
  for (const [name, change, message] of during) {
    const head = git(root, "rev-parse", "HEAD");
    const { code, err, ran } = gate(["v0.7.0"], root, {
      specGraph: () => ({ bin: "stub", pin: PIN }),
      runner: () => {
        change();
        return { status: 0, signal: null, stdout: BASE, stderr: "", error: undefined };
      },
    });
    assert.equal(code, 2, name);
    assert.deepEqual(ran, STEPS, `${name}:\n${err.join("\n")}`);
    assert.match(err.join("\n"), message, name);
    git(root, "update-index", "--no-assume-unchanged", "README.md");
    git(root, "reset", "--quiet", "--hard", head);
    git(root, "clean", "--quiet", "-d", "--force");
  }
  // A root that is no git repository has no tree to read.
  const bare = temporary("release-gate-nogit-");
  const outside = gate(["v0.7.0"], bare, passing);
  assert.equal(outside.code, 2);
  assert.deepEqual([outside.ran, outside.out], [["tree"], []]);
  assert.match(outside.err[0]!, /^release-gate: git status failed before the run: /);
});

/** The commit the unit tests of the part main tag, and main's commit, as a fake git names them. */
const HEAD_SHA = "a".repeat(40);
const MAIN_SHA = "b".repeat(40);
/** The two calls of the part main, as it makes them. */
const SHOW_REF = ["show-ref", "--verify", "--hash", MAIN_REF];
const MERGE_BASE = ["--no-replace-objects", "-c", "core.commitGraph=false", "merge-base", "--is-ancestor", HEAD_SHA, MAIN_SHA];
/** A run of git that did not finish within TIMEOUT_MS, as spawnSync reports one. */
const TIMEOUT: Partial<Run> = { status: null, signal: "SIGTERM", error: Object.assign(new Error("spawnSync git ETIMEDOUT"), { code: "ETIMEDOUT" }) };

/** checkOnMain on HEAD_SHA with a git that gives `answers` in order, with what it printed and each call it made. */
function onMain(answers: readonly Partial<Run>[]): {
  code: number;
  main: string | undefined;
  out: string[];
  err: string[];
  calls: [readonly string[], Readonly<Record<string, string>> | undefined][];
} {
  const out: string[] = [];
  const err: string[] = [];
  const calls: [readonly string[], Readonly<Record<string, string>> | undefined][] = [];
  const fake: Git = (args, extraEnv) => {
    calls.push([args, extraEnv]);
    const answer = answers[calls.length - 1];
    assert.ok(answer !== undefined, `a call past the answers: git ${args.join(" ")}`);
    return { status: 0, signal: null, stdout: "", stderr: "", error: undefined, ...answer };
  };
  const { code, main } = checkOnMain(HEAD_SHA, { out: (line) => out.push(line), err: (line) => err.push(line) }, fake);
  return { code, main, out, err, calls };
}

test("the part main reads its ref and the ancestry by exit status, and anything but a clear yes refuses with 2", () => {
  // The pass: two calls, the first with no override, the second with GIT_GRAFT_FILE emptied and nothing else.
  const pass = onMain([{ stdout: `${MAIN_SHA}\n` }, { status: 0 }]);
  assert.deepEqual([pass.code, pass.main, pass.out, pass.err], [0, MAIN_SHA, [`release-gate: ${HEAD_SHA} is on main at ${MAIN_SHA}`], []]);
  assert.deepEqual(pass.calls, [
    [SHOW_REF, undefined],
    [MERGE_BASE, { GIT_GRAFT_FILE: "" }],
  ]);
  // A ref that cannot be read refuses before merge-base is asked, though merge-base would answer 0.
  const unreadable: [string, Partial<Run>, string][] = [
    ["status 128", { status: 128, stderr: "fatal: 'refs/remotes/origin/main' - not a valid ref\n" }, "fatal: 'refs/remotes/origin/main' - not a valid ref"],
    ["status 1 with no stderr", { status: 1, stdout: `${MAIN_SHA}\n` }, "git exited 1"],
    ["a signal", { status: null, signal: "SIGKILL" }, "git was stopped by SIGKILL"],
    ["a signal after a full answer", { status: 0, signal: "SIGTERM", stdout: `${MAIN_SHA}\n` }, "git was stopped by SIGTERM"],
    ["a timeout", TIMEOUT, "git did not finish within 900 s"],
    ["a spawn error", { status: null, error: new Error("spawnSync git ENOENT") }, "git did not run: spawnSync git ENOENT"],
    ["a name that is no object name", { stdout: "main\n" }, 'not an object name: "main"'],
    ["39 hex digits", { stdout: `${"b".repeat(39)}\n` }, `not an object name: "${"b".repeat(39)}"`],
    ["uppercase hex digits", { stdout: `${"B".repeat(40)}\n` }, `not an object name: "${"B".repeat(40)}"`],
    ["41 hex digits", { stdout: `${"b".repeat(41)}\n` }, `not an object name: "${"b".repeat(41)}"`],
    ["65 hex digits", { stdout: `${"b".repeat(65)}\n` }, `not an object name: "${"b".repeat(65)}"`],
    ["two object names", { stdout: `${MAIN_SHA}\n${MAIN_SHA}\n` }, `not an object name: "${MAIN_SHA}\\n${MAIN_SHA}"`],
    ["no output", { stdout: "" }, 'not an object name: ""'],
  ];
  for (const [name, answer, why] of unreadable) {
    const run = onMain([answer, { status: 0 }]);
    assert.deepEqual([run.code, run.main, run.out], [2, undefined, []], name);
    assert.deepEqual(run.err, [`release-gate: refs/remotes/origin/main cannot be read: ${why}; fetch main first`], name);
    assert.deepEqual(
      run.calls.map(([args]) => args),
      [SHOW_REF],
      `${name}: merge-base is never asked`,
    );
  }
  // Only merge-base's 0, from a git that finished by itself, passes.
  const refused: [string, Partial<Run>, string][] = [
    ["status 1", { status: 1 }, `release-gate: ${HEAD_SHA} is not on main: not an ancestor of refs/remotes/origin/main at ${MAIN_SHA}`],
    ["status 128", { status: 128, stderr: "fatal: Not a valid commit name x\n" }, "release-gate: git merge-base failed (status 128): fatal: Not a valid commit name x"],
    ["a signal", { status: null, signal: "SIGKILL" }, "release-gate: git merge-base was stopped by SIGKILL"],
    ["a timeout", TIMEOUT, "release-gate: git merge-base did not finish within 900 s"],
    ["status 0 with a spawn error", { status: 0, error: new Error("spawnSync git ENOBUFS") }, "release-gate: git merge-base did not run: spawnSync git ENOBUFS"],
  ];
  for (const [name, answer, line] of refused) {
    const run = onMain([{ stdout: `${MAIN_SHA}\n` }, answer]);
    assert.deepEqual([run.code, run.main, run.out, run.err], [2, undefined, [], [line]], name);
    assert.equal(run.calls.length, 2, name);
  }
});

test("the gate passes a commit on main, behind its tip too, and refuses with 2 one off main or a missing ref, after every part", () => {
  const root = scratchRoot(OPEN_LEDGER);
  const passing = stub({ stdout: BASE });
  // Strictly behind main: the commit to tag is the parent of main's tip, and both lines name the tip.
  const behind = git(root, "rev-parse", "HEAD");
  const tip = commitAll(root, "chore: main moves on");
  git(root, "reset", "--quiet", "--hard", behind);
  const run = gate(["v0.7.0"], root, passing);
  assert.equal(run.code, 0, run.err.join("\n"));
  assert.deepEqual(run.ran, STEPS);
  assert.equal(run.out[1], `release-gate: ${behind} is on main at ${tip}`);
  assert.equal(run.out.at(-1), `release-gate: ${behind} is on main at ${tip}; it may be tagged v0.7.0`);
  // Off main: a commit on the parent of main's tip that main does not reach.
  const off = commitOffMain(root);
  const refused = rawGate(["v0.7.0"], root, passing);
  assert.equal(refused.code, 2, refused.err.join("\n"));
  assert.deepEqual(refused.ran, STEPS);
  assert.deepEqual(refused.err.filter((line) => MAIN_REFUSAL.test(line)), [`release-gate: ${off} is not on main: not an ancestor of refs/remotes/origin/main at ${tip}`]);
  assert.equal(refused.err.at(-1), "release-gate: v0.7.0 is refused (exit 2)");
  assert.ok(!refused.out.some((line) => line.includes("may be tagged")), refused.out.join("\n"));
  // No ref to read: a checkout that never fetched main.
  git(root, "update-ref", "-d", MAIN_REF);
  const missing = rawGate(["v0.7.0"], root, passing);
  assert.equal(missing.code, 2);
  assert.deepEqual(missing.ran, STEPS);
  assert.deepEqual(
    missing.err.filter((line) => MAIN_REFUSAL.test(line)).map((line) => /^release-gate: refs\/remotes\/origin\/main cannot be read: .+; fetch main first$/.test(line)),
    [true],
    missing.err.join("\n"),
  );
});

test("no local git state passes a commit off main: a shorter ref, a replace ref or a graft, each beside a control it fools", () => {
  // B is main's tip, A its parent, and C, the commit to tag, a child of A that main does not reach.
  const root = scratchRoot(OPEN_LEDGER);
  const passing = stub({ stdout: BASE });
  const a = git(root, "rev-parse", "HEAD");
  const b = commitAll(root, "chore: B, main's tip");
  git(root, "reset", "--quiet", "--hard", a);
  const c = commitOffMain(root, "chore: C, off main");
  const refusedOffMain = (name: string, line: string): void => {
    const run = rawGate(["v0.7.0"], root, passing);
    assert.equal(run.code, 2, `${name}:\n${[...run.out, ...run.err].join("\n")}`);
    assert.deepEqual(run.ran, STEPS, name);
    assert.deepEqual(run.err.filter((each) => MAIN_REFUSAL.test(each)), [line], name);
    assert.ok(!run.out.some((each) => each.includes("may be tagged")), name);
  };
  const notOnMain = `release-gate: ${c} is not on main: not an ancestor of refs/remotes/origin/main at ${b}`;
  refusedOffMain("no attack", notOnMain);

  // A tag named origin/main at C: the short name now means the tag, but the gate reads the ref by its full name.
  git(root, "tag", "origin/main", c);
  assert.equal(git(root, "rev-parse", "origin/main^{commit}"), c, "the control: origin/main names the tag");
  assert.equal(gitStatus(root, "merge-base", "--is-ancestor", c, "origin/main"), 0, "the control: C is an ancestor of origin/main");
  refusedOffMain("a tag named origin/main", notOnMain);
  git(root, "tag", "-d", "origin/main");

  // The ref deleted, and a tag named refs/remotes/origin/main at C: that name now means the tag, but no such ref exists.
  git(root, "update-ref", "-d", MAIN_REF);
  git(root, "update-ref", "refs/tags/refs/remotes/origin/main", c);
  assert.equal(git(root, "rev-parse", "--verify", "--quiet", `${MAIN_REF}^{commit}`), c, "the control: refs/remotes/origin/main names the tag");
  const run = rawGate(["v0.7.0"], root, passing);
  assert.equal(run.code, 2);
  assert.deepEqual(run.ran, STEPS);
  assert.ok(run.err.some((line) => /^release-gate: refs\/remotes\/origin\/main cannot be read: .+; fetch main first$/.test(line)), run.err.join("\n"));
  assert.ok(!run.out.some((line) => line.includes("is on main")), run.out.join("\n"));
  git(root, "update-ref", "-d", "refs/tags/refs/remotes/origin/main");
  git(root, "update-ref", MAIN_REF, b);

  // A replace ref that gives B the parents A and C.
  git(root, ...AS_FIXTURE, "replace", "--graft", b, a, c);
  assert.equal(gitStatus(root, "merge-base", "--is-ancestor", c, b), 0, "the control: the replace ref makes C an ancestor of B");
  refusedOffMain("a replace ref", notOnMain);
  git(root, "replace", "--delete", b);

  // A grafts file that gives B the parents A and C. The control fails the test, not skips it: a git that no longer reads
  // grafts would leave this case checking nothing. Its message names that git's version, and says that this test and the
  // GIT_GRAFT_FILE override of the part main are removed in one change, so that neither outlives the other.
  write(root, ".git/info/grafts", `${b} ${a} ${c}\n`);
  assert.equal(
    gitStatus(root, "merge-base", "--is-ancestor", c, b),
    0,
    `the control: this git (${git(root, "--version")}) reads .git/info/grafts, and the graft makes C an ancestor of B; if this git no longer reads grafts, remove this test and the GIT_GRAFT_FILE override in one change`,
  );
  refusedOffMain("a grafts file", notOnMain);
  fs.rmSync(path.join(root, ".git", "info", "grafts"));
});

test("gitAt gives git childEnv(), with no GIT_* variable of this process, and then the override it is given", () => {
  const root = temporary("release-gate-env-");
  git(root, "init", "--quiet");
  git(root, "config", "user.name", "config");
  git(root, "config", "user.email", "config@example.invalid");
  const saved = process.env["GIT_AUTHOR_NAME"];
  process.env["GIT_AUTHOR_NAME"] = "outer";
  try {
    const ident = (extraEnv?: Readonly<Record<string, string>>): string => {
      const run = gitAt(root)(["var", "GIT_AUTHOR_IDENT"], extraEnv);
      assert.deepEqual([run.status, run.signal, run.error], [0, null, undefined], run.stderr);
      return run.stdout;
    };
    // Without an override git does not see the outer name, so it takes the configuration's.
    assert.match(ident(), /^config <config@example\.invalid> /);
    // With one it sees the override, past the filter of childEnv().
    assert.match(ident({ GIT_AUTHOR_NAME: "extra" }), /^extra <config@example\.invalid> /);
    assert.equal(process.env["GIT_AUTHOR_NAME"], "outer", "gitAt leaves this process's environment as it was");
  } finally {
    if (saved === undefined) delete process.env["GIT_AUTHOR_NAME"];
    else process.env["GIT_AUTHOR_NAME"] = saved;
  }
});

const STATUSES = ["open", "proposed", "decided", "done", "superseded"];
const TARGETS = ["", "v0.7.0", "v0.10.0", "v1.0.0", "v1.2.3", "v2.0.0"];
/** A status cell; a closed row cites what closed it, as the configuration requires. */
function cell(status: string, target: string): string {
  const t = target === "" ? "" : ` (before ${target})`;
  if (status === "done") return `done${t}: [fixture](../spec/fixture.md) (commit "chore: the fixture")`;
  if (status === "superseded") return `superseded${t}: by [fixture](../spec/fixture.md)`;
  return `${status}${t}`;
}
const keyOf = (status: string, target: string): string => `${status}-${target === "" ? "none" : target.slice(1).replaceAll(".", "-")}`;
/** One register of every status and target: the row of status s and target t is on line 5 + 6s + t. */
const DECISION_LEDGER = `# R\n\n${H}\n${STATUSES.flatMap((s) => TARGETS.map((t) => `| ${A(keyOf(s, t))} | p | r | ${cell(s, t)} |`)).join("\n")}\n`;
/**
 * The targets whose open rows block each release, written from [[release-blockers-defined]]: an open row (open, proposed
 * or decided; done and superseded close) blocks every release at or above its target, in numeric order, and an open row
 * with no target blocks every major release, X >= 1 with Y = Z = 0.
 */
const BLOCKING: Readonly<Record<string, readonly string[]>> = {
  "v0.6.9": [],
  "v0.7.0": ["v0.7.0"],
  "v0.9.9": ["v0.7.0"],
  "v0.10.0": ["v0.7.0", "v0.10.0"],
  "v0.11.0": ["v0.7.0", "v0.10.0"],
  "v1.0.0": ["", "v0.7.0", "v0.10.0", "v1.0.0"],
  "v1.2.2": ["v0.7.0", "v0.10.0", "v1.0.0"],
  "v1.2.3": ["v0.7.0", "v0.10.0", "v1.0.0", "v1.2.3"],
  "v1.3.0": ["v0.7.0", "v0.10.0", "v1.0.0", "v1.2.3"],
  "v2.0.0": ["", "v0.7.0", "v0.10.0", "v1.0.0", "v1.2.3", "v2.0.0"],
  "v3.0.0": ["", "v0.7.0", "v0.10.0", "v1.0.0", "v1.2.3", "v2.0.0"],
};

/** The release findings the gate printed, as `rule:line`, each an error on the register. */
function findingsOf(lines: readonly string[]): string[] {
  const found: string[] = [];
  for (const line of lines) {
    const match = /^ {2}(\S+) (\S+) (\S+):(\d+): /.exec(line);
    if (match === null) continue;
    assert.deepEqual([match[1], match[3]], ["error", REGISTER], line);
    found.push(`${match[2]}:${match[4]}`);
  }
  return found;
}

test("the decision table: one register of every status and target, with the real spec-graph, at eleven releases", () => {
  const root = scratchRoot(DECISION_LEDGER, "0.6.9");
  const blocked = new Set<number>();
  let stdout = "";
  const kept: Deps = {
    ...REAL,
    runner: (...run) => {
      const ended = REAL.runner(...run);
      stdout = ended.stdout;
      return ended;
    },
  };
  for (const [release, targets] of Object.entries(BLOCKING)) {
    setVersion(root, release.slice(1));
    commitAll(root, `chore: set the frontmatter to ${release}`);
    const lines = [0, 1, 2].flatMap((s) => targets.map((t) => 5 + 6 * s + TARGETS.indexOf(t))).sort((a, b) => a - b);
    const { code, out, err, ran } = gate([release], root, kept);
    const all = [...out, ...err];
    assert.equal(code, lines.length === 0 ? 0 : 1, `${release}:\n${all.join("\n")}`);
    assert.deepEqual(ran, STEPS, release);
    assert.deepEqual(findingsOf(all), lines.map((line) => `unmet-release-target:${line}`), release);
    assert.ok(!all.some((line) => line.startsWith("register-form:")), `${release}: B passes the register:\n${all.join("\n")}`);
    assert.ok(!all.some((line) => line.startsWith("release-frontmatter:")), `${release}: the frontmatter holds the release`);
    // The account lists the same rows as the findings, each with its key and target.
    const { account } = JSON.parse(stdout) as { account: { blocking: unknown; passed: unknown } };
    const rows = lines.map((line) => {
      const [status, target] = [STATUSES[Math.floor((line - 5) / 6)]!, TARGETS[(line - 5) % 6]!];
      return { file: REGISTER, line, key: keyOf(status, target), target: target === "" ? null : target.slice(1) };
    });
    assert.deepEqual(account.blocking, rows, release);
    assert.equal(account.passed, lines.length === 0, release);
    for (const line of lines) blocked.add(line);
  }
  // Each of the 18 rows of an open status (lines 5 to 22) blocks some release, and no closed row blocks one.
  assert.deepEqual([...blocked].sort((a, b) => a - b), Array.from({ length: 18 }, (_, i) => i + 5));
});

test("B1: a configuration that turns a release rule down exits 2 through B, and A's arguments alone still make it an error", () => {
  // An unmet target on line 5 and a malformed one on line 6, at v0.7.0.
  const ledger = `# R\n\n${H}\n| ${A("k-seven")} | p | r | open (before v0.7.0) |\n| ${A("k-zero")} | p | r | open (before v0.07.0) |\n`;
  const root = scratchRoot(ledger);
  const literal = (): Record<string, unknown> => structuredClone(SPEC_GRAPH_CONFIG) as unknown as Record<string, unknown>;
  // Each configuration turns both rules down, and each rule meets each of the three levels in one of them. The gate runs
  // every part, so A's report is printed after B's refusal: both findings are errors, and A fails by itself.
  const levels: [string, string][] = [["off", "warn"], ["warn", "info"], ["info", "off"]];
  for (const [unmet, malformed] of levels) {
    const name = `unmet-release-target ${unmet}, malformed-release-target ${malformed}`;
    const severities = { "unmet-release-target": unmet, "malformed-release-target": malformed };
    write(root, ".spec-graph.json", `${JSON.stringify({ ...literal(), severities }, null, 2)}\n`);
    commitAll(root, `chore: ${name}`);
    const { code, out, err, ran } = gate(["v0.7.0"], root);
    const all = [...out, ...err];
    assert.equal(code, 2, `${name}:\n${all.join("\n")}`);
    assert.deepEqual(ran, STEPS, name);
    assert.match(err.join("\n"), /^register-form: \.spec-graph\.json is not the configuration this repository holds .*, at \$\.severities: a key the literal does not hold$/m, name);
    assert.deepEqual(findingsOf(all), ["unmet-release-target:5", "malformed-release-target:6"], `${name}: A's --rule makes each an error`);
    assert.ok(err.includes("release-gate: spec-graph check --release v0.7.0 fails: each error above blocks v0.7.0"), `${name}: A fails by itself`);
  }
  // B refuses a configuration under which open closes whatever A reports.
  const closes = literal();
  ((closes["registers"] as Record<string, unknown>)["statuses"] as Record<string, unknown>)["open"] = { closes: true };
  write(root, ".spec-graph.json", `${JSON.stringify(closes, null, 2)}\n`);
  commitAll(root, "chore: open closes");
  const closing = gate(["v0.7.0"], root, stub({ stdout: BASE }));
  assert.equal(closing.code, 2);
  assert.match(closing.err.join("\n"), /at \$\.registers\.statuses\.open\.closes: a key the literal does not hold$/m);
});

test("the edge cases spec-graph alone passes or reads apart: B refuses them, or A does with the gate's arguments", () => {
  // B decides these alone, whatever A reports, and the gate exits with the larger code of its parts: B's form check is
  // run on each, as the gate runs it, with no spec-graph run.
  const refused: [string, string | null, number, RegExp][] = [
    ["a missing register", null, 2, /^register-form: ENOENT/m],
    ["an empty register", "", 2, /^register-form: docs\/design-review\.md holds no register row;/m],
    ["a header with no row", `# R\n\n${H}\n`, 2, /^register-form: docs\/design-review\.md holds no register row;/m],
    ["'open, blocks v0.7.0'", one(`| ${A("k-blocks")} | p | r | open, blocks v0.7.0 |`), 1, /^register-form: warning: docs\/design-review\.md:5 /m],
    ["the dash form", one(`| ${A("k-dash")} | p | r | open — before v0.7.0 |`), 1, /^register-form: warning: docs\/design-review\.md:5 /m],
  ];
  for (const [name, ledger, expected, message] of refused) {
    const root = temporary("release-gate-form-");
    setRegister(root, ledger);
    const err: string[] = [];
    const form = checkForm(root, { out: () => {}, err: (line) => err.push(line) });
    assert.equal(form.code, expected, `${name}:\n${err.join("\n")}`);
    assert.match(err.join("\n"), message, name);
  }
  // These need the real spec-graph, with the gate's arguments, through the gate.
  const root = scratchRoot(OPEN_LEDGER);
  const cases: [string, string, number, RegExp][] = [
    // spec-graph lists no register for a table whose one row has no key, so its report breaks the contract too.
    ["an anchor-only key cell", one(`| <a id="k-anchor"></a> | p | r | open (before v0.7.0) |`), 2, /^register-form: warning: docs\/design-review\.md:5 [^]*\$\.registers: 0 entries/m],
    // Both readers take a fence for no row, so only spec-graph's account names the table that hides a due row in one.
    ["a due row in a whole table in a fence", `${OPEN_LEDGER}\n\`\`\`\n${H}\n| ${A("k-hidden")} | p | r | open (before v0.6.0) |\n\`\`\`\n`, 2, /\$\.account\.uncounted: not empty: spec-graph counted no row for docs\/design-review\.md:9 /m],
    // Two targets in one cell on line 5, and a leading zero on line 6: A makes each malformed target an error.
    [
      "two targets in one cell, and a leading zero",
      `# R\n\n${H}\n| ${A("k-two")} | p | r | open (before v2.0.0) (before v0.7.0) |\n| ${A("k-zero")} | p | r | open (before v0.07.0) |\n`,
      1,
      /^ {2}error malformed-release-target docs\/design-review\.md:5: [^]*^ {2}error malformed-release-target docs\/design-review\.md:6: /m,
    ],
  ];
  for (const [name, ledger, expected, message] of cases) {
    setRegister(root, ledger);
    commitAll(root, `chore: ${name}`);
    const { code, out, err, ran } = gate(["v0.7.0"], root);
    assert.equal(code, expected, `${name}:\n${[...out, ...err].join("\n")}`);
    assert.deepEqual(ran, STEPS, name);
    assert.match([...out, ...err].join("\n"), message, name);
  }
});

test("a spec/ that is missing or holds no Markdown file, or a frontmatter at another version, refuses the release", () => {
  const root = scratchRoot(OPEN_LEDGER, "0.6.0");
  const stale = gate(["v0.7.0"], root, stub({ stdout: BASE }));
  assert.equal(stale.code, 1);
  assert.match(stale.err.join("\n"), /^ {2}spec\/fixture\.md: version 0\.6\.0, not 0\.7\.0$/m);
  fs.rmSync(path.join(root, "spec", "fixture.md"));
  write(root, "spec/README.txt", "no Markdown here\n");
  commitAll(root, "chore: no Markdown in spec/");
  const empty = gate(["v0.7.0"], root, stub({ stdout: BASE }));
  assert.equal(empty.code, 2);
  assert.match(empty.err.join("\n"), /^release-frontmatter: spec\/ holds no Markdown file;/m);
  fs.rmSync(path.join(root, "spec"), { recursive: true });
  commitAll(root, "chore: no spec/");
  const missing = gate(["v0.7.0"], root, stub({ stdout: BASE }));
  assert.equal(missing.code, 2);
  assert.deepEqual(missing.ran, STEPS);
  assert.match(missing.err.join("\n"), /^release-frontmatter: spec\/ is missing; a release holds the documents of spec\/ to its version$/m);
});
