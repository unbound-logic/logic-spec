// The release gate ([[release-blockers-strict]]): whether the committed tree may be tagged vX.Y.Z.
//
//   node scripts/release-gate.ts vX.Y.Z     (npm run release-gate -- vX.Y.Z)
//
// It accepts exactly one argument, vX.Y.Z with no leading zero; anything else exits 2 before any
// other step. The tree, at the parent of this script's directory, must be clean, by
// `git status --porcelain=v1 --untracked-files=all`, with no tracked file that `git ls-files -v` tags
// lowercase (assume-unchanged) or S (skip-worktree), whose changes git status does not show; the gate
// prints the commit it reads, HEAD. Then every part runs, so that one run lists everything:
//
// 1. B (scripts/register-form.ts): .spec-graph.json is the literal, and the register is canonical;
// 2. A: the pinned spec-graph, the only child process but git, runs
//    `check --release vX.Y.Z --rule unmet-release-target=error --rule malformed-release-target=error --format json`
//    and decides the blockers ([[release-blockers-defined]]);
// 3. B again: A's report holds the contract, and A reads the register as B does;
// 4. C (scripts/release-frontmatter.ts): the frontmatter of spec/ holds X.Y.Z ([[release-frontmatter-set]]).
//
// The tree must still be clean, at the same HEAD, after the parts. The gate exits 2 if any step gave
// 2, otherwise 1 if any part gave 1, otherwise 0; an unexpected error exits 2. Every git and spec-graph
// process runs for at most TIMEOUT_MS, 300 s, and one that times out, is stopped by a signal or does not
// start makes its step give 2.

import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import {
  agreeAll,
  checkConfig,
  checkForm,
  childEnv,
  isMain,
  MAX_BUFFER,
  resolveSpecGraph,
  runNode,
  runSpecGraph,
  stoppedBy,
  TIMEOUT_MS,
  type Deps,
  type Output,
  type Report,
} from "./register-form.ts";
import { checkFrontmatter, gitLastChange } from "./release-frontmatter.ts";

/** The one argument the gate accepts: a release vX.Y.Z, its numbers with no leading zero. */
const RELEASE = /^v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
const USAGE = "usage: node scripts/release-gate.ts vX.Y.Z   (npm run release-gate -- vX.Y.Z)";

/**
 * Runs git under `root` with no shell and without the GIT_* variables, which could point it at another repository, for at
 * most TIMEOUT_MS. A git that did not finish by itself fails, and its stderr says why.
 */
function runGit(root: string, args: readonly string[]): { ok: boolean; stdout: string; stderr: string } {
  const result = spawnSync("git", ["-C", root, ...args], { shell: false, encoding: "utf8", maxBuffer: MAX_BUFFER, env: childEnv(), timeout: TIMEOUT_MS });
  const stopped = stoppedBy(result);
  return {
    ok: stopped === undefined && result.status === 0,
    stdout: result.stdout ?? "",
    stderr: stopped === undefined ? (result.stderr ?? "") : `git ${stopped}`,
  };
}

/**
 * What the gate reads and runs: the root, the output, and spec-graph's bin and runner. Tests give stubs here; the command line
 * gives the real ones and takes nothing from its arguments or the environment beyond the one release.
 */
export interface GateDeps extends Deps {
  readonly root: string;
  readonly io: Output;
  /** Told the name of each step as it starts, so that a test can see which ran. */
  readonly ran?: (step: string) => void;
}

/** The commit a clean tree is at, or undefined, with the reason printed. */
function cleanHead(root: string, io: Output, when: string): string | undefined {
  const status = runGit(root, ["status", "--porcelain=v1", "--untracked-files=all"]);
  if (!status.ok) {
    io.err(`release-gate: git status failed ${when}: ${status.stderr.trim()}`);
    return undefined;
  }
  if (status.stdout !== "") {
    io.err(`release-gate: the tree is not clean ${when}; the gate reads only a committed tree:`);
    for (const line of status.stdout.split("\n")) if (line !== "") io.err(`  ${line}`);
    return undefined;
  }
  // git status shows no change to a file that git assumes unchanged (a lowercase tag) or skips in the worktree (S).
  const files = runGit(root, ["ls-files", "-v"]);
  if (!files.ok) {
    io.err(`release-gate: git ls-files failed ${when}: ${files.stderr.trim()}`);
    return undefined;
  }
  const marked = files.stdout.split("\n").filter((line) => /^(?:[a-z]|S) /.test(line));
  if (marked.length > 0) {
    io.err(`release-gate: git marks tracked files assume-unchanged or skip-worktree ${when}, so git status may hide their changes:`);
    for (const line of marked) io.err(`  ${line}`);
    return undefined;
  }
  const head = runGit(root, ["rev-parse", "HEAD"]);
  const commit = head.stdout.trim();
  if (!head.ok || !/^[0-9a-f]{40}(?:[0-9a-f]{24})?$/.test(commit)) {
    io.err(`release-gate: git rev-parse HEAD failed ${when}: ${head.stderr.trim()}`);
    return undefined;
  }
  return commit;
}

/** A: spec-graph's decision on release `v`, from a report that holds the contract; its findings are printed. */
function decide(root: string, v: string, deps: GateDeps, io: Output): { code: number; report: Report | undefined } {
  const args = ["check", "--release", v, "--rule", "unmet-release-target=error", "--rule", "malformed-release-target=error", "--format", "json"];
  const report = runSpecGraph(root, args, v.slice(1), deps, io, "release-gate");
  if (report === undefined) return { code: 2, report };
  const print = (line: string): void => (report.ok ? io.out(line) : io.err(line));
  for (const finding of report.findings) {
    const where = typeof finding.file === "string" && typeof finding.line === "number" ? ` ${finding.file}:${finding.line}` : "";
    print(`  ${finding.severity} ${finding.rule}${where}: ${finding.message}`);
  }
  if (report.ok) {
    io.out(`release-gate: spec-graph check --release ${v} passes`);
    return { code: 0, report };
  }
  io.err(`release-gate: spec-graph check --release ${v} fails: each error above blocks ${v}`);
  return { code: 1, report };
}

/** The gate on `argv`, which must be one release vX.Y.Z. Returns the exit code. */
export function runGate(argv: readonly string[], deps: GateDeps): number {
  const { root, io } = deps;
  const ran = deps.ran ?? ((): void => {});
  if (argv.length !== 1 || !RELEASE.test(argv[0]!)) {
    io.err(`release-gate: takes exactly one argument, a release vX.Y.Z with no leading zero; got ${argv.length === 0 ? "none" : argv.map((arg) => JSON.stringify(arg)).join(" ")}`);
    io.err(USAGE);
    return 2;
  }
  const v = argv[0]!;
  ran("tree");
  const head = cleanHead(root, io, "before the run");
  if (head === undefined) return 2;
  io.out(`release-gate: ${v} at ${head}`);
  const codes: number[] = [];
  ran("config");
  codes.push(checkConfig(root, io));
  ran("form");
  const form = checkForm(root, io);
  codes.push(form.code);
  ran("spec-graph");
  const decision = decide(root, v, deps, io);
  codes.push(decision.code);
  ran("agreement");
  if (form.ledger === undefined || decision.report === undefined) {
    io.err("release-gate: the agreement of the two readers is not checked: one of them read nothing");
    codes.push(2);
  } else {
    codes.push(agreeAll(form.ledger, decision.report, io));
  }
  ran("frontmatter");
  codes.push(checkFrontmatter(root, v.slice(1), io, (file) => gitLastChange(root, file)));
  ran("tree");
  const after = cleanHead(root, io, "after the run");
  if (after === undefined) codes.push(2);
  else if (after !== head) {
    io.err(`release-gate: HEAD moved during the run, from ${head} to ${after}`);
    codes.push(2);
  }
  const code = codes.includes(2) ? 2 : codes.includes(1) ? 1 : 0;
  if (code === 0) io.out(`release-gate: ${head} may be tagged ${v}`);
  else io.err(`release-gate: ${v} is refused (exit ${code})`);
  return code;
}

if (isMain(import.meta.url)) {
  const fail = (error: unknown): void => {
    console.error(`release-gate: unexpected error: ${error instanceof Error ? (error.stack ?? error.message) : String(error)}`);
    process.exit(2);
  };
  process.on("uncaughtException", fail);
  process.on("unhandledRejection", fail);
  const root = fileURLToPath(new URL("..", import.meta.url));
  try {
    process.exitCode = runGate(process.argv.slice(2), {
      root,
      io: { out: (line) => console.log(line), err: (line) => console.error(line) },
      specGraph: () => resolveSpecGraph(root),
      runner: runNode,
    });
  } catch (error) {
    fail(error);
  }
}
