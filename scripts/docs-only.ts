// What a run of verify checks, and whether a pull request changes only Markdown documents, so that
// its required checks run only the documentation checks (.github/workflows/verify.yml and
// .github/workflows/mutation-gate.yml; [[docs-only-pull-requests]]).
//
//   node scripts/docs-only.ts --event <GITHUB_EVENT_NAME> --ref <GITHUB_REF>
//
// It prints `mode=` and `docs_only=` alone on stdout, for the workflow's GITHUB_OUTPUT, and why,
// with the files, on stderr. The mode comes from an allowlist of events and kinds of ref (chooseMode
// below): a pull request runs the documentation checks (`docs`) or every check (`full`); a tag,
// whatever its name, pushed or started by hand, runs only the release check (`release`), whose gate
// judges the name; a branch started by hand runs every check. Any other event or ref exits 1 with
// nothing on stdout, so that the job fails rather than pass having checked nothing. For a pull request the decision is
// default-deny: `docs` only when each of these is shown, and anything else, anything git cannot give
// or this script cannot read included, gives `full`:
// - HEAD has exactly two parents, as the merge commit GitHub makes of a pull request and its base
//   does (a shallow checkout that lacks them shows none);
// - `git diff --raw -z --no-renames --no-abbrev --ignore-submodules=none HEAD^1 HEAD`, the changes
//   against the base, lists at least one file, and each is a regular file, not executable, that the merge adds (mode 000000 to
//   100644, status A) or modifies (100644 to 100644, status M), at a path under docs/ or at the top
//   level that ends in `.md`.
// A deleted, renamed or retyped file, a symbolic link, a submodule and any other path run in full.
// An argument it cannot read exits 2, with nothing on stdout.

import { execFileSync } from "node:child_process";
import path from "node:path";
import { pathToFileURL } from "node:url";

export type Read<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly why: string };

/** One file of `git diff --raw`: its status letter, its modes before and after, and its path. */
export interface Change {
  readonly status: string;
  readonly from: string;
  readonly to: string;
  readonly path: string;
}

const RECORD = /^:([0-7]{6}) ([0-7]{6}) (?:[0-9a-f]{40}|[0-9a-f]{64}) (?:[0-9a-f]{40}|[0-9a-f]{64}) ([A-Z])([0-9]{0,3})$/;

/**
 * Reads the output of `git diff --raw -z` into its changes, or says why it cannot: each record is
 * a line of modes, object names and status, then its path, each ended by NUL; a copy or a rename,
 * which `--no-renames` should never give, has two paths.
 */
export function parseRaw(raw: string): Read<Change[]> {
  if (raw === "") return { ok: true, value: [] };
  if (!raw.endsWith("\0")) return { ok: false, why: "the diff does not end with NUL" };
  const fields = raw.slice(0, -1).split("\0");
  const changes: Change[] = [];
  for (let i = 0; i < fields.length; ) {
    const record = RECORD.exec(fields[i]!);
    if (record === null) return { ok: false, why: `field ${i + 1} of the diff is no record: ${JSON.stringify(fields[i]!.slice(0, 120))}` };
    const status = record[3]!;
    const paths = status === "R" || status === "C" ? 2 : 1;
    const named = fields.slice(i + 1, i + 1 + paths);
    if (named.length !== paths || named.some((p) => p === "")) return { ok: false, why: `the record at field ${i + 1} of the diff lacks its path` };
    changes.push({ status, from: record[1]!, to: record[2]!, path: named[named.length - 1]! });
    i += 1 + paths;
  }
  return { ok: true, value: changes };
}

/** A Markdown document: a path under docs/, at any depth, or at the top level, that ends in `.md`. */
export function isDocument(file: string): boolean {
  return /^docs\/(?:[^/]+\/)*[^/]+\.md$/.test(file) || /^[^/]+\.md$/.test(file);
}

export interface Decision {
  readonly docsOnly: boolean;
  readonly why: string;
}

/** The decision on the changes of a pull request's merge commit against its base. */
export function decide(changes: readonly Change[]): Decision {
  if (changes.length === 0) return { docsOnly: false, why: "the pull request changes no file against its base" };
  for (const change of changes) {
    const added = change.status === "A" && change.from === "000000" && change.to === "100644";
    const modified = change.status === "M" && change.from === "100644" && change.to === "100644";
    if (!added && !modified) {
      return { docsOnly: false, why: `${JSON.stringify(change.path)} is ${change.status} with modes ${change.from} to ${change.to}, neither a regular file added nor one modified` };
    }
    if (!isDocument(change.path)) return { docsOnly: false, why: `${JSON.stringify(change.path)} is no Markdown file under docs/ or at the top level` };
  }
  return { docsOnly: true, why: `the pull request adds or modifies only Markdown documents, ${changes.length} file(s)` };
}

export interface Output {
  readonly out: (line: string) => void;
  readonly err: (line: string) => void;
}

/** Runs git with the arguments in the working directory, and gives its stdout or why it failed. */
export type Git = (args: readonly string[]) => Read<string>;

export const runGit: Git = (args) => {
  try {
    return { ok: true, value: execFileSync("git", args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: 64 * 2 ** 20 }) };
  } catch (error) {
    return { ok: false, why: `git ${args.join(" ")} failed: ${error instanceof Error ? error.message.split("\n")[0] : String(error)}` };
  }
};

const USAGE = "usage: node scripts/docs-only.ts --event <GITHUB_EVENT_NAME> --ref <GITHUB_REF>";

/** The decision for the checkout git sees, as the workflow reads it. */
export function decideCheckout(event: string, git: Git): Decision & { readonly files: readonly string[] } {
  const no = (why: string, files: readonly string[] = []) => ({ docsOnly: false, why, files });
  if (event !== "pull_request") return no(`the event is ${JSON.stringify(event)}, not pull_request`);
  const parents = git(["rev-list", "--parents", "-n", "1", "HEAD"]);
  if (!parents.ok) return no(parents.why);
  const commits = parents.value.trim().split(/\s+/);
  if (commits.length !== 3) return no(`HEAD has ${commits.length - 1} parent(s) here, not the two of a pull request's merge commit`);
  const raw = git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", "--ignore-submodules=none", "HEAD^1", "HEAD"]);
  if (!raw.ok) return no(raw.why);
  const changes = parseRaw(raw.value);
  if (!changes.ok) return no(changes.why);
  const files = changes.value.map((change) => `${change.status} ${change.from} ${change.to} ${JSON.stringify(change.path)}`);
  return { ...decide(changes.value), files };
}

/** What a run of verify checks: the documentation checks, every check, or only a tag's release check. */
export type Mode = "docs" | "full" | "release";

export interface Choice {
  readonly mode: Mode | null;
  readonly why: string;
  readonly files: readonly string[];
}

/**
 * The mode of a run, from an exhaustive table of events and kinds of ref ([[no-second-verify-run]]):
 * for a pull request, `docs` or `full` as decideCheckout decides; for a tag, whatever its name,
 * pushed or started by hand, `release`, since the release gate judges the name; for a branch started
 * by hand, `full`. Any other pair has none.
 */
export function chooseMode(event: string, ref: string, git: Git): Choice {
  if (event === "pull_request") {
    const decision = decideCheckout(event, git);
    return { mode: decision.docsOnly ? "docs" : "full", why: decision.why, files: decision.files };
  }
  const tag = ref.startsWith("refs/tags/");
  if (event === "push" && tag) return { mode: "release", why: `the push of the tag ${JSON.stringify(ref.slice("refs/tags/".length))}`, files: [] };
  if (event === "workflow_dispatch" && tag) return { mode: "release", why: `the run was started by hand on the tag ${JSON.stringify(ref.slice("refs/tags/".length))}`, files: [] };
  if (event === "workflow_dispatch" && ref.startsWith("refs/heads/")) return { mode: "full", why: `the run was started by hand, on ${JSON.stringify(ref)}`, files: [] };
  return { mode: null, why: `the event ${JSON.stringify(event)} on ${JSON.stringify(ref)} is none that verify runs on`, files: [] };
}

const LABELS: Readonly<Record<Mode, string>> = { docs: "Documentation checks only", full: "Every check", release: "The release check only" };

/**
 * The command line. Returns the exit code: 0 with a mode, 1 for an event or ref that has none, and 2
 * when an argument cannot be read; only 0 prints anything on stdout.
 */
export function main(argv: readonly string[], io: Output, git: Git = runGit): number {
  if (argv.length !== 4 || argv[0] !== "--event" || argv[1] === "" || argv[2] !== "--ref" || argv[3] === "") {
    io.err(`docs-only: unexpected arguments ${JSON.stringify(argv)}`);
    io.err(USAGE);
    return 2;
  }
  const choice = chooseMode(argv[1]!, argv[3]!, git);
  for (const file of choice.files) io.err(file);
  if (choice.mode === null) {
    io.err(`docs-only: no mode: ${choice.why}.`);
    return 1;
  }
  io.err(`${LABELS[choice.mode]}: ${choice.why}.`);
  io.out(`mode=${choice.mode}`);
  io.out(`docs_only=${choice.mode === "docs"}`);
  return 0;
}

if (process.argv[1] !== undefined && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  process.exitCode = main(process.argv.slice(2), {
    out: (line) => console.log(line),
    err: (line) => console.error(line),
  });
}
