// The frontmatter part of the release gate ([[release-frontmatter-set]]): each Markdown file directly
// under spec/ opens with a frontmatter whose `version` is the release's X.Y.Z, as text, and whose
// `date` (YYYY-MM-DD) is no earlier than the committer date of the last commit that changed the file,
// so the release commit sets both. A document whose frontmatter lacks either, or whose last change git
// cannot give, blocks the release; a spec/ that is missing or holds no Markdown file blocks it too, and
// a git that times out (after TIMEOUT_MS), is stopped by a signal or does not start refuses it, exit 2.
//
// A module only: scripts/release-gate.ts runs it with the release it has already read.

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { childEnv, stoppedBy, TIMEOUT_MS, type Output } from "./register-form.ts";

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

/** A git that did not finish by itself, in place of a last change: why it did not. */
export interface GitStopped {
  readonly stopped: string;
}

/** What gives the last change of a document of spec/: its date, none, or a git that did not finish by itself. */
export type LastChange = (file: string) => string | undefined | GitStopped;

/**
 * The committer date, YYYY-MM-DD, of the last commit that changed `file` under `root`, by git; undefined when git gives none or
 * fails, and why, when git times out (after TIMEOUT_MS), is stopped by a signal or does not start.
 */
export function gitLastChange(root: string, file: string): string | undefined | GitStopped {
  const result = spawnSync("git", ["-C", root, "log", "-1", "--format=%cs", "--", file], { shell: false, encoding: "utf8", env: childEnv(), timeout: TIMEOUT_MS });
  const stopped = stoppedBy(result);
  if (stopped !== undefined) return { stopped: `git log ${stopped}` };
  if (result.status !== 0) return undefined;
  const date = result.stdout.trim();
  return date === "" ? undefined : date;
}

/** The Markdown documents directly under spec/, as `spec/<name>`, sorted; undefined when `root` has no spec/ directory. */
export function specDocuments(root: string): string[] | undefined {
  const dir = path.join(root, "spec");
  if (!fs.existsSync(dir) || !fs.statSync(dir).isDirectory()) return undefined;
  return fs
    .readdirSync(dir)
    .filter((name) => name.endsWith(".md"))
    .sort()
    .map((name) => `spec/${name}`);
}

/**
 * Why each document of spec/ blocks release `version`, which is X.Y.Z: a frontmatter whose `version` is not that text, whose
 * `date` is missing, malformed or earlier than the document's last change, or a last change that cannot be read. Empty when
 * spec/ holds no Markdown file; `checkFrontmatter` refuses that case itself.
 */
export function frontmatterBlockersOf(root: string, version: string, lastChange: (file: string) => string | undefined): string[] {
  const blockers: string[] = [];
  for (const file of specDocuments(root) ?? []) {
    const front = readFrontmatter(fs.readFileSync(path.join(root, file), "utf8"));
    if (front.version !== version) blockers.push(`${file}: version ${front.version ?? "missing"}, not ${version}`);
    const changed = lastChange(file);
    if (front.date === undefined || !/^\d{4}-\d{2}-\d{2}$/.test(front.date)) {
      blockers.push(`${file}: date ${front.date ?? "missing"}, not a YYYY-MM-DD date`);
    } else if (changed === undefined) {
      blockers.push(`${file}: git gives no last change of it`);
    } else if (front.date < changed) {
      blockers.push(`${file}: date ${front.date} is earlier than its last change, ${changed}`);
    }
  }
  return blockers;
}

/**
 * The frontmatter part of the gate for release `version`, X.Y.Z: 2 when spec/ is missing or holds no Markdown file, or when
 * the last change of a document is not known because git did not finish by itself, 1 when a document blocks the release,
 * listing each, and 0 otherwise.
 */
export function checkFrontmatter(root: string, version: string, io: Output, lastChange: LastChange): number {
  const documents = specDocuments(root);
  if (documents === undefined || documents.length === 0) {
    io.err(`release-frontmatter: spec/ ${documents === undefined ? "is missing" : "holds no Markdown file"}; a release holds the documents of spec/ to its version`);
    return 2;
  }
  const changes = new Map<string, string | undefined>();
  for (const file of documents) {
    const change = lastChange(file);
    if (typeof change === "object") {
      io.err(`release-frontmatter: the last change of ${file} is not known: ${change.stopped}`);
      return 2;
    }
    changes.set(file, change);
  }
  const blockers = frontmatterBlockersOf(root, version, (file) => changes.get(file));
  if (blockers.length === 0) return 0;
  io.err(`release-frontmatter: the frontmatter of spec/ blocks v${version} (the release commit sets each version and date):`);
  for (const line of blockers) io.err(`  ${line}`);
  return 1;
}
