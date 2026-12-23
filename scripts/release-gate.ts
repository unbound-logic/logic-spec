// The release gate ([[release-blockers-strict]]): whether the committed tree may be tagged vX.Y.Z.
//
//   node scripts/release-gate.ts vX.Y.Z     (npm run release-gate -- vX.Y.Z)
//
// It accepts exactly one argument, vX.Y.Z with no leading zero; anything else exits 2 before any
// other step. The tree, at the parent of this script's directory, must be clean, by
// `git status --porcelain=v1 --untracked-files=all`, with no tracked file that `git ls-files -v` tags
// lowercase (assume-unchanged) or S (skip-worktree), whose changes git status does not show; the gate
// prints the commit it reads, HEAD. Then every part runs, so that one run lists every refusal
// and, when spec-graph ends with a report the contract accepts, every blocker:
//
// 1. main: HEAD is reachable from refs/remotes/origin/main, read as that exact ref, by a merge-base that no
//    replace ref, graft or commit-graph file can fool ([[confirm-each-tag]]);
// 2. B (scripts/register-form.ts): .spec-graph.json is the literal, and the register is canonical;
// 3. A: the pinned spec-graph, the only child process but git, runs
//    `check --release vX.Y.Z --rule unmet-release-target=error --rule malformed-release-target=error --format json`
//    and decides the blockers ([[release-blockers-defined]]), once it is the spec-graph that CERTIFIED_SPEC_GRAPH of
//    scripts/register-form.ts certifies, by its version, its installed files and a record ([[spec-graph-certified]]);
//    otherwise A gives 2 before spec-graph runs, with one line for each finding;
// 4. B again: A's report holds the contract, and A reads the register as B does;
// 5. C (scripts/release-frontmatter.ts): the frontmatter of spec/ holds X.Y.Z ([[release-frontmatter-set]]).
//
// The tree must still be clean, at the same HEAD, after the parts. On a pass the last line is
// `release-gate: <HEAD> is on main at <main>; it may be tagged vX.Y.Z`. The gate exits 2 if any step gave
// 2, otherwise 1 if any part gave 1, otherwise 0; an unexpected error exits 2. Every git and spec-graph
// process runs for at most TIMEOUT_MS, 900 s, and one that times out, is stopped by a signal or does not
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
  type Run,
} from "./register-form.ts";
import { checkFrontmatter, gitLastChange } from "./release-frontmatter.ts";

/** The one argument the gate accepts: a release vX.Y.Z, its numbers with no leading zero. */
const RELEASE = /^v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
const USAGE = "usage: node scripts/release-gate.ts vX.Y.Z   (npm run release-gate -- vX.Y.Z)";

/** git run at a root, with `extraEnv` added to its environment; a test gives a stub. */
export type Git = (args: readonly string[], extraEnv?: Readonly<Record<string, string>>) => Run;

/**
 * Runs `git -C root ...args` with no shell, for at most TIMEOUT_MS. Its environment is childEnv(), without the GIT_* variables,
 * which could point it at another repository, and then `extraEnv`, so that the override is the only GIT_* variable git sees.
 */
export function gitAt(root: string): Git {
  return (args, extraEnv = {}) => {
    const result = spawnSync("git", ["-C", root, ...args], {
      shell: false,
      encoding: "utf8",
      maxBuffer: MAX_BUFFER,
      env: { ...childEnv(), ...extraEnv },
      timeout: TIMEOUT_MS,
    });
    return { status: result.status, signal: result.signal, stdout: result.stdout ?? "", stderr: result.stderr ?? "", error: result.error };
  };
}

/** Runs git under `root` as gitAt does. A git that did not finish by itself fails, and its stderr says why. */
function runGit(root: string, args: readonly string[]): { ok: boolean; stdout: string; stderr: string } {
  const result = gitAt(root)(args);
  const stopped = stoppedBy(result);
  return {
    ok: stopped === undefined && result.status === 0,
    stdout: result.stdout,
    stderr: stopped === undefined ? result.stderr : `git ${stopped}`,
  };
}

/** A full object name, as git prints one: 40 hex digits, or 64 under SHA-256. */
const OBJECT_NAME = /^[0-9a-f]{40}(?:[0-9a-f]{24})?$/;

/** The ref the part `main` reads, by its full name, so that no tag or branch of a shorter name can stand in for it. */
const MAIN_REF = "refs/remotes/origin/main";

/**
 * The part `main`: whether `head` is reachable from refs/remotes/origin/main. The ref is read by its full name with
 * `show-ref --verify`; the ancestry is read with replace refs and the commit-graph cache turned off and an empty
 * GIT_GRAFT_FILE, so that no local file redefines a commit's parents. Anything but a clear yes gives 2: the commit to tag is
 * the gate's input, and a commit off main is not releasable. On a pass it returns main's commit, which the last line names.
 */
export function checkOnMain(head: string, io: Output, git: Git): { code: 0 | 2; main: string | undefined } {
  const ref = git(["show-ref", "--verify", "--hash", MAIN_REF]);
  const refStopped = stoppedBy(ref);
  const main = ref.stdout.trim();
  if (refStopped !== undefined || ref.status !== 0 || !OBJECT_NAME.test(main)) {
    const why = refStopped !== undefined ? `git ${refStopped}` : ref.status !== 0 ? (ref.stderr.trim() || `git exited ${String(ref.status)}`) : `not an object name: ${JSON.stringify(main)}`;
    io.err(`release-gate: ${MAIN_REF} cannot be read: ${why}; fetch main first`);
    return { code: 2, main: undefined };
  }
  const base = git(["--no-replace-objects", "-c", "core.commitGraph=false", "merge-base", "--is-ancestor", head, main], { GIT_GRAFT_FILE: "" });
  const stopped = stoppedBy(base);
  if (stopped !== undefined) {
    io.err(`release-gate: git merge-base ${stopped}`);
    return { code: 2, main: undefined };
  }
  if (base.status === 0) {
    io.out(`release-gate: ${head} is on main at ${main}`);
    return { code: 0, main };
  }
  if (base.status === 1) {
    io.err(`release-gate: ${head} is not on main: not an ancestor of ${MAIN_REF} at ${main}`);
    return { code: 2, main: undefined };
  }
  io.err(`release-gate: git merge-base failed (status ${String(base.status)}): ${base.stderr.trim()}`);
  return { code: 2, main: undefined };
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
  if (!head.ok || !OBJECT_NAME.test(commit)) {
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
  ran("main");
  const onMain = checkOnMain(head, io, gitAt(root));
  codes.push(onMain.code);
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
  if (code === 0) io.out(`release-gate: ${head} is on main at ${onMain.main!}; it may be tagged ${v}`);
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
