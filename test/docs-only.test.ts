// Tests of scripts/docs-only.ts, which decides whether a pull request changes only Markdown
// documents ([[docs-only-pull-requests]]): only an added or modified regular
// Markdown file under docs/ or at the top level, on a pull request's two-parent merge commit, lets
// the required checks run the documentation checks alone, and anything else runs them in full.

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { after, test } from "node:test";
import { readYaml, type Yaml } from "../scripts/check-lines.ts";
import { chooseMode, decide, decideCheckout, isDocument, main, parseRaw, type Change, type Git, type Read } from "../scripts/docs-only.ts";

const A = "a".repeat(40);
const B = "b".repeat(40);
const Z = "0".repeat(40);

/** One record of `git diff --raw -z --no-abbrev`. */
function record(status: string, from: string, to: string, ...paths: string[]): string {
  return `:${from} ${to} ${from === "000000" ? Z : A} ${to === "000000" ? Z : B} ${status}\0${paths.map((p) => `${p}\0`).join("")}`;
}

const added = (file: string) => record("A", "000000", "100644", file);
const modified = (file: string) => record("M", "100644", "100644", file);

function decideRaw(raw: string) {
  const changes = parseRaw(raw);
  assert.ok(changes.ok, changes.ok ? "" : changes.why);
  return decide(changes.value);
}

test("added or modified Markdown documents under docs/ or at the top level run the documentation checks alone", () => {
  for (const raw of [
    modified("docs/todo.md"),
    added("docs/rules/new-rule.md"),
    modified("README.md") + modified("AGENTS.md") + added("docs/a b/c.md"),
    modified("docs/design-review.md") + added("NOTES.md"),
  ]) {
    assert.equal(decideRaw(raw).docsOnly, true, JSON.stringify(raw));
  }
});

test("a path that is no Markdown document under docs/ or at the top level runs every check", () => {
  for (const file of ["spec/core.md", "test/oracle/AMBIGUITIES.md", ".dev-method/1.10.0/checks/todo-triggers.md", ".github/CODEOWNERS", "docs/todo.MD", "README.MD", "docs/todo.md.bak", "docs/image.png", "src/kernel.ts", "LICENSE", "package.json", "docs", ".md"]) {
    assert.equal(isDocument(file), false, file);
    assert.equal(decideRaw(modified(file)).docsOnly, false, file);
  }
  const mixed = decideRaw(modified("docs/todo.md") + modified("src/kernel.ts"));
  assert.equal(mixed.docsOnly, false);
  assert.match(mixed.why, /"src\/kernel\.ts" is no Markdown file/);
});

test("a document deleted, renamed, copied, retyped, made executable, linked or unmerged runs every check", () => {
  for (const raw of [
    record("D", "100644", "000000", "docs/todo.md"),
    record("R100", "100644", "100644", "docs/a.md", "docs/b.md"),
    record("C075", "100644", "100644", "docs/a.md", "docs/b.md"),
    record("T", "100644", "120000", "docs/todo.md"),
    record("M", "100644", "100755", "docs/todo.md"),
    record("A", "000000", "100755", "docs/run.md"),
    record("A", "000000", "120000", "docs/link.md"),
    record("A", "000000", "160000", "docs/module.md"),
    record("M", "100755", "100644", "docs/todo.md"),
    record("A", "100644", "100644", "docs/todo.md"),
    record("U", "100644", "100644", "docs/todo.md"),
    record("X", "100644", "100644", "docs/todo.md"),
  ]) {
    const decision = decideRaw(raw);
    assert.equal(decision.docsOnly, false, JSON.stringify(raw));
    assert.match(decision.why, /neither a regular file added nor one modified/);
  }
});

test("an empty diff runs every check", () => {
  assert.deepEqual(decideRaw(""), { docsOnly: false, why: "the pull request changes no file against its base" });
});

test("a diff that cannot be read as records is refused", () => {
  for (const raw of [
    "docs/todo.md\0",
    modified("docs/todo.md").slice(0, -1),
    `:100644 100644 ${A} ${B} M\0`,
    `:100644 100644 ${A} ${B} M\0\0`,
    `:100644 100644 ${A.slice(1)} ${B} M\0docs/todo.md\0`,
    `:100644 100644 ${A} ${B} m\0docs/todo.md\0`,
    `:100644 100648 ${A} ${B} M\0docs/todo.md\0`,
    `:100644 100644 ${A} ${B} R100\0docs/a.md\0`,
    `100644 100644 ${A} ${B} M\0docs/todo.md\0`,
  ]) {
    assert.equal(parseRaw(raw).ok, false, JSON.stringify(raw));
  }
  const two = parseRaw(record("R100", "100644", "100644", "docs/a.md", "docs/b.md") + modified("docs/c.md"));
  assert.ok(two.ok);
  assert.deepEqual(two.value.map((change: Change) => [change.status, change.path]), [["R", "docs/b.md"], ["M", "docs/c.md"]]);
});

/** A git that answers from a table, and records what it was asked. */
function fakeGit(answers: Record<string, Read<string>>): Git & { asked: string[] } {
  const asked: string[] = [];
  const git = ((args: readonly string[]) => {
    asked.push(args.join(" "));
    return answers[args.join(" ")] ?? { ok: false, why: `unexpected git ${args.join(" ")}` };
  }) as Git & { asked: string[] };
  git.asked = asked;
  return git;
}

const PARENTS = "rev-list --parents -n 1 HEAD";
const DIFF = "diff --raw -z --no-renames --no-abbrev --ignore-submodules=none HEAD^1 HEAD";

test("only a pull request's two-parent merge commit is read, and anything git cannot give runs every check", () => {
  const ok = (value: string): Read<string> => ({ ok: true, value });
  const docs = fakeGit({ [PARENTS]: ok(`${A} ${B} ${Z}\n`), [DIFF]: ok(modified("docs/todo.md")) });
  assert.equal(decideCheckout("pull_request", docs).docsOnly, true);
  assert.deepEqual(docs.asked, [PARENTS, DIFF]);
  for (const event of ["push", "workflow_dispatch", "schedule", "pull_request_target", ""]) {
    const git = fakeGit({});
    assert.equal(decideCheckout(event, git).docsOnly, false, event);
    assert.deepEqual(git.asked, [], "no other event reads the checkout");
  }
  for (const parents of [`${A}\n`, `${A} ${B}\n`, `${A} ${B} ${Z} ${A}\n`]) {
    assert.equal(decideCheckout("pull_request", fakeGit({ [PARENTS]: ok(parents), [DIFF]: ok(modified("docs/todo.md")) })).docsOnly, false, parents);
  }
  assert.equal(decideCheckout("pull_request", fakeGit({ [DIFF]: ok(modified("docs/todo.md")) })).docsOnly, false);
  assert.equal(decideCheckout("pull_request", fakeGit({ [PARENTS]: ok(`${A} ${B} ${Z}\n`) })).docsOnly, false);
  assert.equal(decideCheckout("pull_request", fakeGit({ [PARENTS]: ok(`${A} ${B} ${Z}\n`), [DIFF]: ok("garbage") })).docsOnly, false);
});

test("a run's mode comes from an exhaustive table of events and kinds of ref, and any other pair has none", () => {
  const ok = (value: string): Read<string> => ({ ok: true, value });
  const docs = () => fakeGit({ [PARENTS]: ok(`${A} ${B} ${Z}\n`), [DIFF]: ok(modified("docs/todo.md")) });
  const code = () => fakeGit({ [PARENTS]: ok(`${A} ${B} ${Z}\n`), [DIFF]: ok(modified("src/engine.ts")) });
  assert.equal(chooseMode("pull_request", "refs/pull/1/merge", docs()).mode, "docs");
  assert.equal(chooseMode("pull_request", "refs/pull/1/merge", code()).mode, "full");
  assert.equal(chooseMode("pull_request", "refs/pull/1/merge", fakeGit({})).mode, "full", "a checkout git cannot read runs every check");
  // Every tag, whatever its name: the release gate judges the name ([[release-blockers-at-tag]]).
  for (const ref of ["refs/tags/v1.0.1", "refs/tags/v", "refs/tags/x1", "refs/tags/V1", "refs/tags/0.7.0", "refs/tags/v1/x", "refs/tags/origin/main", "refs/tags/"]) {
    const git = docs();
    assert.equal(chooseMode("push", ref, git).mode, "release", ref);
    assert.deepEqual(git.asked, [], "a tag's run reads no diff");
  }
  for (const ref of ["refs/tags/v1.0.1", "refs/tags/x1"]) {
    const git = docs();
    assert.equal(chooseMode("workflow_dispatch", ref, git).mode, "release", ref);
    assert.deepEqual(git.asked, [], "a run started by hand on a tag reads no diff");
  }
  for (const ref of ["refs/heads/main", "refs/heads/todos-ci", "refs/heads/v1"]) {
    const git = docs();
    assert.equal(chooseMode("workflow_dispatch", ref, git).mode, "full", ref);
    assert.deepEqual(git.asked, [], "a run started by hand reads no diff");
  }
  const tagEvents = ["schedule", "pull_request_target", "merge_group", "workflow_call", ""].map((event) => [event, "refs/tags/v1.0.1"] as const);
  const otherRefs = [["push", "refs/tagsx"], ["workflow_dispatch", "refs/headsx"], ["workflow_dispatch", "refs/pull/1/merge"], ["workflow_dispatch", "refs/remotes/origin/main"], ["workflow_dispatch", ""], ["push", ""]] as const;
  for (const [event, ref] of [["push", "refs/heads/main"], ["push", "refs/heads/v1"], ["schedule", "refs/heads/main"], ["pull_request_target", "refs/heads/main"], ["merge_group", "refs/heads/gh-readonly-queue/main/x"], ["workflow_call", "refs/heads/main"], ["", "refs/heads/main"], ...tagEvents, ...otherRefs] as const) {
    const git = docs();
    const choice = chooseMode(event, ref, git);
    assert.equal(choice.mode, null, `${event} ${ref}`);
    assert.deepEqual(git.asked, [], "an event without a mode reads nothing");
  }
});

test("the command line prints the mode alone on stdout, exits 1 for an event without one and 2 on an argument it cannot read", () => {
  const run = (argv: readonly string[], git: Git) => {
    const out: string[] = [];
    const err: string[] = [];
    const code = main(argv, { out: (line) => out.push(line), err: (line) => err.push(line) }, git);
    return { code, out, err };
  };
  const yes = run(["--event", "pull_request", "--ref", "refs/pull/1/merge"], fakeGit({ [PARENTS]: { ok: true, value: `${A} ${B} ${Z}` }, [DIFF]: { ok: true, value: modified("docs/todo.md") } }));
  assert.equal(yes.code, 0);
  assert.deepEqual(yes.out, ["mode=docs", "docs_only=true"]);
  assert.deepEqual(yes.err, ['M 100644 100644 "docs/todo.md"', "Documentation checks only: the pull request adds or modifies only Markdown documents, 1 file(s)."]);
  const full = run(["--event", "workflow_dispatch", "--ref", "refs/heads/main"], fakeGit({}));
  assert.equal(full.code, 0);
  assert.deepEqual(full.out, ["mode=full", "docs_only=false"]);
  const release = run(["--event", "push", "--ref", "refs/tags/v1.0.1"], fakeGit({}));
  assert.equal(release.code, 0);
  assert.deepEqual(release.out, ["mode=release", "docs_only=false"]);
  const byHand = run(["--event", "workflow_dispatch", "--ref", "refs/tags/v1.0.1"], fakeGit({}));
  assert.equal(byHand.code, 0);
  assert.deepEqual(byHand.out, ["mode=release", "docs_only=false"], "a run started by hand on a tag runs only the release check");
  const none = run(["--event", "push", "--ref", "refs/heads/main"], fakeGit({}));
  assert.equal(none.code, 1);
  assert.deepEqual(none.out, [], "nothing on stdout");
  assert.match(none.err.join("\n"), /no mode/);
  for (const argv of [[], ["--event"], ["--event", ""], ["--event", "pull_request"], ["--events", "pull_request", "--ref", "r"], ["--event", "pull_request", "--ref"], ["--event", "pull_request", "--ref", ""], ["--ref", "r", "--event", "pull_request"], ["--event", "pull_request", "--ref", "r", "--x"]]) {
    const bad = run(argv, fakeGit({}));
    assert.equal(bad.code, 2, JSON.stringify(argv));
    assert.deepEqual(bad.out, [], "nothing on stdout");
  }
});

test("verify runs on every tag and on no branch push, beside pull requests and runs started by hand", () => {
  const workflow = readYaml(fs.readFileSync(new URL("../.github/workflows/verify.yml", import.meta.url), "utf8"));
  const map = (y: Yaml | undefined, what: string): ReadonlyMap<string, Yaml> => {
    assert.ok(y instanceof Map, `${what} is a mapping`);
    return y;
  };
  const on = map(map(workflow, "the workflow").get("on"), "on:");
  assert.deepEqual([...on.keys()], ["push", "pull_request", "workflow_dispatch"]);
  // "**" matches every tag name, a "/" included; only tags given, so no branch push starts a run.
  assert.deepEqual(on.get("push"), new Map([["tags", ["**"]]]));
});

const root = fs.mkdtempSync(path.join(os.tmpdir(), "docs-only-"));
after(() => fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 }));

/** Runs git in a directory of the temporary root, with a fixed identity and no signing. */
function git(dir: string, ...args: string[]): string {
  return execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false", ...args], { cwd: dir, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
}

const gitIn = (dir: string): Git => (args) => {
  try {
    return { ok: true, value: git(dir, ...args) };
  } catch (error) {
    return { ok: false, why: error instanceof Error ? error.message : String(error) };
  }
};

/** A repository whose HEAD merges a branch that `change` made into a base that moved on. */
function merged(name: string, change: (dir: string) => void): string {
  const dir = path.join(root, name);
  fs.mkdirSync(path.join(dir, "docs"), { recursive: true });
  git(dir, "init", "-q", "-b", "main");
  fs.writeFileSync(path.join(dir, "README.md"), "readme\n");
  fs.writeFileSync(path.join(dir, "docs", "todo.md"), "todo\n");
  fs.mkdirSync(path.join(dir, "src"));
  fs.writeFileSync(path.join(dir, "src", "a.ts"), "export {};\n");
  git(dir, "add", "-A");
  git(dir, "commit", "-q", "-m", "base");
  git(dir, "checkout", "-q", "-b", "topic");
  change(dir);
  git(dir, "add", "-A");
  git(dir, "commit", "-q", "-m", "topic");
  git(dir, "checkout", "-q", "main");
  fs.writeFileSync(path.join(dir, "src", "b.ts"), "export {};\n");
  git(dir, "add", "-A");
  git(dir, "commit", "-q", "-m", "base moves on");
  git(dir, "merge", "-q", "--no-ff", "-m", "merge", "topic");
  return dir;
}

test("on real merge commits, documents alone run the documentation checks, and a shallow checkout without the parents runs every check", () => {
  const docs = merged("docs", (dir) => {
    fs.appendFileSync(path.join(dir, "docs", "todo.md"), "more\n");
    fs.mkdirSync(path.join(dir, "docs", "rules"));
    fs.writeFileSync(path.join(dir, "docs", "rules", "a.md"), "rule\n");
    fs.appendFileSync(path.join(dir, "README.md"), "more\n");
  });
  const decision = decideCheckout("pull_request", gitIn(docs));
  assert.equal(decision.docsOnly, true, decision.why);
  assert.equal(decision.files.length, 3, "the base's own change is not the pull request's");
  for (const [name, change] of [
    ["code", (dir: string) => fs.appendFileSync(path.join(dir, "src", "a.ts"), "export const a = 1;\n")],
    ["deleted", (dir: string) => fs.rmSync(path.join(dir, "docs", "todo.md"))],
    ["renamed", (dir: string) => fs.renameSync(path.join(dir, "docs", "todo.md"), path.join(dir, "docs", "done.md"))],
    ["spec", (dir: string) => {
      fs.mkdirSync(path.join(dir, "spec"));
      fs.writeFileSync(path.join(dir, "spec", "core.md"), "spec\n");
    }],
  ] as const) {
    const result = decideCheckout("pull_request", gitIn(merged(name, change)));
    assert.equal(result.docsOnly, false, `${name}: ${result.why}`);
  }
  const shallow = path.join(root, "shallow");
  git(root, "clone", "-q", "--depth", "1", pathToFileURL(docs).href, shallow);
  const cut = decideCheckout("pull_request", gitIn(shallow));
  assert.equal(cut.docsOnly, false);
  assert.match(cut.why, /HEAD has 0 parent\(s\) here/);
  const fromSubdirectory = decideCheckout("pull_request", gitIn(path.join(root, "docs", "src")));
  assert.equal(fromSubdirectory.docsOnly, true, "git finds the repository from a subdirectory as well");
});

test("verify is the typecheck and the documentation checks, so that only a check that reads no Markdown stands outside verify:docs", () => {
  const scripts = JSON.parse(fs.readFileSync(new URL("../package.json", import.meta.url), "utf8")).scripts;
  // typecheck reads only TypeScript: tsc --noEmit over tsconfig.json's src/**/*.ts and test/**/*.ts.
  assert.equal(scripts.verify, "npm run typecheck && npm run verify:docs");
  assert.equal(scripts.typecheck, "tsc --noEmit");
  const tsconfig = JSON.parse(fs.readFileSync(new URL("../tsconfig.json", import.meta.url), "utf8"));
  assert.deepEqual(tsconfig.include, ["src/**/*.ts", "test/**/*.ts"]);
  assert.match(scripts["verify:docs"], /^npm test && npm run spec-graph && /);
});
