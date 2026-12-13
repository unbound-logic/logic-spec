// Tests of scripts/release-frontmatter.ts ([[release-frontmatter-set]]): each document of spec/ holds the release's
// version, as text, and a date no earlier than its last change; a spec/ that is missing or holds no Markdown file refuses.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { checkFrontmatter, frontmatterBlockersOf, gitLastChange, readFrontmatter, specDocuments, type LastChange } from "../scripts/release-frontmatter.ts";
import { childEnv } from "../scripts/register-form.ts";

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

function temporary(): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "release-frontmatter-"));
  roots.push(root);
  return root;
}

/** Writes spec/`name` under `root` with a frontmatter of a title and, when given, a version and a date. */
function document(root: string, name: string, version: string | undefined, date: string | undefined): void {
  const lines = ["---", "title: X"];
  if (version !== undefined) lines.push(`version: ${version}`);
  if (date !== undefined) lines.push(`date: ${date}`);
  fs.mkdirSync(path.join(root, "spec"), { recursive: true });
  fs.writeFileSync(path.join(root, "spec", name), [...lines, "---", "", "# X", ""].join("\r\n"));
}

function run(root: string, version: string, lastChange: LastChange): { code: number; out: string[]; err: string[] } {
  const out: string[] = [];
  const err: string[] = [];
  const code = checkFrontmatter(root, version, { out: (line) => out.push(line), err: (line) => err.push(line) }, lastChange);
  return { code, out, err };
}

test("each document of spec/ is held to the release's version and to a date no earlier than its last change", () => {
  const root = temporary();
  const changes = new Map([
    ["spec/a.md", "2026-12-10"],
    ["spec/b.md", "2026-12-09"],
  ]);
  const lastChange = (file: string): string | undefined => changes.get(file);
  document(root, "a.md", "1.0.0", "2026-12-10");
  document(root, "b.md", "1.0.0", "2026-12-11");
  // A file that is not Markdown is no document.
  fs.writeFileSync(path.join(root, "spec", "notes.txt"), "version: 9.9.9\n");
  assert.deepEqual(specDocuments(root), ["spec/a.md", "spec/b.md"]);
  const clear = run(root, "1.0.0", lastChange);
  assert.equal(clear.code, 0);
  assert.deepEqual([clear.out, clear.err], [[], []]);
  document(root, "a.md", "0.7.1", "2026-11-30");
  const stale = run(root, "1.0.0", lastChange);
  assert.equal(stale.code, 1);
  assert.deepEqual(stale.err, [
    "release-frontmatter: the frontmatter of spec/ blocks v1.0.0 (the release commit sets each version and date):",
    "  spec/a.md: version 0.7.1, not 1.0.0",
    "  spec/a.md: date 2026-11-30 is earlier than its last change, 2026-12-10",
  ]);
  document(root, "a.md", undefined, "12/10/2026");
  changes.delete("spec/b.md");
  assert.deepEqual(run(root, "1.0.0", lastChange).err.slice(1), [
    "  spec/a.md: version missing, not 1.0.0",
    "  spec/a.md: date 12/10/2026, not a YYYY-MM-DD date",
    "  spec/b.md: git gives no last change of it",
  ]);
  document(root, "a.md", "1.0.0", undefined);
  assert.deepEqual(frontmatterBlockersOf(root, "1.0.0", () => "2026-12-01"), ["spec/a.md: date missing, not a YYYY-MM-DD date"]);
});

test("the version is compared as text, so a leading zero or a v refuses", () => {
  const root = temporary();
  for (const version of ["01.0.1", "v1.0.1", "1.0.01", "1.0.1.0", "1.0"]) {
    document(root, "a.md", version, "2999-12-31");
    const { code, err } = run(root, "1.0.1", () => "2026-12-01");
    assert.equal(code, 1, version);
    assert.equal(err[1], `  spec/a.md: version ${version}, not 1.0.1`, version);
  }
  document(root, "a.md", "1.0.1", "2999-12-31");
  assert.equal(run(root, "1.0.1", () => "2026-12-01").code, 0);
});

test("a spec/ that is missing or holds no Markdown file exits 2", () => {
  const root = temporary();
  const missing = run(root, "1.0.0", () => "2026-12-01");
  assert.equal(missing.code, 2);
  assert.match(missing.err.join("\n"), /^release-frontmatter: spec\/ is missing; a release holds the documents of spec\/ to its version$/);
  assert.equal(specDocuments(root), undefined);
  fs.writeFileSync(path.join(root, "spec"), "a file, not a directory\n");
  assert.equal(run(root, "1.0.0", () => "2026-12-01").code, 2);
  fs.rmSync(path.join(root, "spec"));
  fs.mkdirSync(path.join(root, "spec"));
  fs.writeFileSync(path.join(root, "spec", "README.txt"), "no Markdown here\n");
  const empty = run(root, "1.0.0", () => "2026-12-01");
  assert.equal(empty.code, 2);
  assert.match(empty.err.join("\n"), /^release-frontmatter: spec\/ holds no Markdown file;/);
  assert.deepEqual(specDocuments(root), []);
});

test("a git that does not finish by itself, for any document, exits 2", () => {
  const root = temporary();
  document(root, "a.md", "1.0.0", "2026-12-10");
  document(root, "b.md", "1.0.0", "2026-12-10");
  const stopped = run(root, "1.0.0", (file) => (file === "spec/b.md" ? { stopped: "git log did not finish within 300 s" } : "2026-12-01"));
  assert.equal(stopped.code, 2);
  assert.deepEqual([stopped.out, stopped.err], [[], ["release-frontmatter: the last change of spec/b.md is not known: git log did not finish within 300 s"]]);
  assert.equal(run(root, "1.0.0", () => "2026-12-01").code, 0);
});

test("readFrontmatter reads the version and date of the frontmatter only", () => {
  assert.deepEqual(readFrontmatter("---\r\nversion: 0.7.1\r\ndate: 2026-11-30\r\n---\r\nversion: 9.9.9\r\n"), {
    version: "0.7.1",
    date: "2026-11-30",
  });
  assert.deepEqual(readFrontmatter("# No frontmatter\nversion: 1.0.0\n"), {});
});

test("gitLastChange gives the committer date of a file's last commit, and nothing outside a git repository", () => {
  const dir = temporary();
  fs.writeFileSync(path.join(dir, "x.md"), "x");
  assert.equal(gitLastChange(dir, "x.md"), undefined);
  const git = (...args: string[]): void => {
    const result = spawnSync("git", ["-C", dir, ...args], { env: { ...childEnv(), GIT_COMMITTER_DATE: "2026-12-01T12:00:00Z" }, encoding: "utf8" });
    assert.equal(result.status, 0, result.stderr);
  };
  git("init", "--quiet");
  assert.equal(gitLastChange(dir, "x.md"), undefined, "a file no commit holds has no last change");
  git("add", "x.md");
  git("-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "-c", "commit.gpgsign=false", "commit", "--quiet", "--no-verify", "-m", "chore: x");
  assert.equal(gitLastChange(dir, "x.md"), "2026-12-01");
});
