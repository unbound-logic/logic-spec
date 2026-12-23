// Tests of the plan job's check that no test file left out as running no code of src/ runs any
// (scripts/mutation/src-marks.mjs), on small repositories of their own: one test file by each route
// that its imports do not show, and each way in which the check could pass with nothing shown.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const SRC_MARKS = fileURLToPath(new URL("./src-marks.mjs", import.meta.url));

const HEAD = 'import { test } from "node:test";\nimport assert from "node:assert/strict";\nimport { spawnSync } from "node:child_process";\nimport fs from "node:fs";\n';
const APART = 'test("is apart", () => {});';

/** A repository whose list names `listed`, with src/a.ts, which src/b.ts imports, and the control test file. */
const base = (listed) => ({
  "package.json": '{ "type": "module" }\n',
  ".git/HEAD": "ref: refs/heads/main\n",
  "node_modules/dep/index.js": "module.exports = 1;\n",
  "scripts/mutation/run-tests.mjs": `if (process.argv[2] === "--left-out") console.log(JSON.stringify({ READS_SRC_TEXT: ["test/reads.test.ts"], REACHES_NO_SRC: ${JSON.stringify(listed)} }));\n`,
  "src/a.ts": "// The first line.\nexport const a: number = 1;\n",
  "src/deep/b.ts": 'import { a } from "../a.ts";\nexport const b: number = a;\n',
  "test/item-key.test.ts": 'import { test } from "node:test";\nimport { b } from "../src/deep/b.ts";\ntest("runs src/", () => { if (b !== 1) throw new Error(); });\n',
  "test/reads.test.ts": 'throw new Error("ran");\n',
});

/** Runs the check in a repository that holds `files`, and returns its result and what it left. */
function check(files, { listed = ["test/one.test.ts"], args, before } = {}) {
  const top = fs.mkdtempSync(path.join(os.tmpdir(), "src-marks-"));
  try {
    const root = path.join(top, "repo");
    for (const [name, text] of Object.entries({ ...base(listed), ...files })) {
      if (text === undefined) continue;
      fs.mkdirSync(path.dirname(path.join(root, name)), { recursive: true });
      fs.writeFileSync(path.join(root, name), text);
    }
    before?.(top);
    const r = spawnSync(process.execPath, [SRC_MARKS, ...(args?.(top) ?? [path.join(top, "copy")])], { cwd: root, encoding: "utf8" });
    return { status: r.status, out: r.stdout, err: r.stderr, src: fs.readFileSync(path.join(root, "src/a.ts"), "utf8"), left: fs.readdirSync(top).sort() };
  } finally {
    fs.rmSync(top, { recursive: true, force: true });
  }
}

test("a listed file that runs nothing of src/ passes, and only the copy is edited", () => {
  const r = check({ "test/one.test.ts": `${HEAD}import dep from "dep";\ntest("has the packages and git's directory", () => { assert.equal(dep, 1); assert.ok(fs.existsSync(".git/HEAD")); });` });
  assert.equal(r.status, 0, r.out + r.err);
  assert.match(r.out, /^test\/item-key\.test\.ts: passes, .* evaluated src\/a\.ts, src\/deep\/b\.ts$/m);
  assert.match(r.out, /^test\/one\.test\.ts: passes, .* evaluated nothing of src\/$/m);
  assert.doesNotMatch(r.out, /reads\.test/);
  assert.equal(r.src, base([])["src/a.ts"]);
  assert.deepEqual(r.left, ["copy", "repo"]);
});

// Each route, by the test's body. All but the first are apart from src/ by their imports, or start
// what is not.
const node = "process.execPath";
const ROUTES = {
  "an import": 'await import("../src/a.ts");',
  "a script it starts, whose import leads to src/": `spawnSync(${node}, ["scripts/reads-a.ts"]);`,
  "a process with an empty environment": `spawnSync(${node}, ["scripts/reads-a.ts"], { env: {} });`,
  "a process that is killed once it has loaded src/": `spawnSync(${node}, ["scripts/dies.ts"]);`,
  "a process that aborts once it has loaded src/": `spawnSync(${node}, ["scripts/aborts.ts"]);`,
  "a module that throws while it loads": `spawnSync(${node}, ["src/throws.ts"]);`,
  "a copy of src/ in another folder": `fs.cpSync("src", "elsewhere", { recursive: true }); spawnSync(${node}, ["elsewhere/deep/b.ts"]);`,
  "a worker": 'const { Worker } = process.getBuiltinModule("node:worker_threads"); await new Promise((end) => new Worker("./scripts/reads-a.ts").on("exit", end));',
};
const SCRIPTS = {
  "scripts/reads-a.ts": 'import "../src/a.ts";\n',
  "scripts/dies.ts": 'import "../src/a.ts";\nprocess.kill(process.pid, "SIGKILL");\n',
  "scripts/aborts.ts": 'import "../src/a.ts";\nprocess.abort();\n',
};
for (const [route, body] of Object.entries(ROUTES)) {
  test(`a listed file that runs src/ by ${route} fails the check, which names it and the module`, () => {
    const files = { ...SCRIPTS, "test/one.test.ts": `${HEAD}test("passes", async () => { ${body} });` };
    if (body.includes("throws.ts")) files["src/throws.ts"] = 'throw new Error("while it loads");\n';
    const r = check(files);
    assert.equal(r.status, 1, r.out + r.err);
    assert.match(r.out, /^test\/one\.test\.ts: passes, /m, "the file itself passes, so only the mark shows the route");
    const module = body.includes("throws.ts") ? "src/throws.ts" : body.includes("deep/b.ts") ? "src/a.ts, src/deep/b.ts" : "src/a.ts";
    assert.ok(r.err.includes(`::error::test/one.test.ts is in REACHES_NO_SRC of run-tests.mjs but ran ${module}, so it may kill mutants`), r.err);
    assert.equal(r.err.trim().split("\n").length, 1, r.err);
  });
}

test("a mark belongs to the file that left it: of three files, only the one that runs src/ is named", () => {
  const files = { ...SCRIPTS, "test/one.test.ts": HEAD + APART, "test/two.test.ts": `${HEAD}test("passes", () => { ${ROUTES["a script it starts, whose import leads to src/"]} });`, "test/three.test.ts": HEAD + APART };
  const r = check(files, { listed: ["test/one.test.ts", "test/two.test.ts", "test/three.test.ts"] });
  assert.equal(r.status, 1);
  assert.match(r.err.trim(), /^::error::test\/two\.test\.ts is in REACHES_NO_SRC [^\n]*$/);
});

test("a listed file that changes a module of the copy fails the check, which runs no file after it", () => {
  for (const [module, change] of [["src/a.ts", 'fs.writeFileSync("src/a.ts", "export const a = 1;\\n");'], ["src/deep/b.ts", 'fs.rmSync("src/deep/b.ts");']]) {
    const files = { ...SCRIPTS, "test/one.test.ts": `${HEAD}test("passes", () => { ${change} });`, "test/two.test.ts": `${HEAD}test("passes", () => { ${ROUTES["a script it starts, whose import leads to src/"]} });` };
    const r = check(files, { listed: ["test/one.test.ts", "test/two.test.ts"] });
    assert.equal(r.status, 1, r.out + r.err);
    assert.ok(r.err.startsWith(`::error::test/one.test.ts changed ${module} of the copy it runs in, `), r.err);
    assert.equal(r.err.trim().split("\n").length, 1, r.err);
    assert.doesNotMatch(r.out, /two\.test/);
  }
});

test("a listed file that fails, or is gone, fails the check, whose log holds why", () => {
  const r = check({ "test/one.test.ts": `${HEAD}test("fails", () => { assert.fail("for this reason"); });` });
  assert.equal(r.status, 1);
  assert.match(r.err, /^::error::test\/one\.test\.ts fails in a copy in which [^\n]*: exit 1$/m);
  assert.match(r.out, /for this reason/);
  const gone = check({});
  assert.equal(gone.status, 1);
  assert.match(gone.err, /^::error::test\/one\.test\.ts fails /m);
});

test("a control that leaves no mark, fails or is gone fails the check, since no other mark then shows nothing", () => {
  const files = { "test/one.test.ts": HEAD + APART };
  const silent = check({ ...files, "test/item-key.test.ts": HEAD + APART });
  assert.equal(silent.status, 1);
  assert.match(silent.err.trim(), /^::error::test\/item-key\.test\.ts, the control, runs code of src\/ but left no mark[^\n]*$/);
  const failing = check({ ...files, "test/item-key.test.ts": `${HEAD}import "../src/a.ts";\ntest("fails", () => { assert.fail(); });` });
  assert.equal(failing.status, 1);
  assert.match(failing.err.trim(), /^::error::test\/item-key\.test\.ts, the control, fails [^\n]*$/);
  assert.equal(check({ ...files, "test/item-key.test.ts": undefined }).status, 1);
});

test("the check refuses to write anywhere but to a copy that it makes, and a list or a module it cannot read", () => {
  const files = { "test/one.test.ts": HEAD + APART };
  const refused = (more, options, message) => {
    const r = check({ ...files, ...more }, options);
    assert.equal(r.status, 1, r.out);
    assert.match(r.err, message);
    assert.equal(r.src, base([])["src/a.ts"]);
    assert.doesNotMatch(r.out, /passes/, "no file ran");
  };
  refused({}, { args: () => [] }, /takes one argument/);
  refused({}, { args: (top) => [path.join(top, "copy"), "more"] }, /takes one argument/);
  refused({}, { args: (top) => [path.join(top, "repo")] }, /outside it/);
  refused({}, { args: () => ["inside"] }, /outside it/);
  refused({}, { before: (top) => fs.mkdirSync(path.join(top, "copy")) }, /exists already/);
  refused({}, { before: (top) => fs.writeFileSync(path.join(top, "copy.marks"), "") }, /exists already/);
  refused({ ".git/HEAD": undefined, ".git": "gitdir: elsewhere\n" }, {}, /whose \.git is a directory/);
  refused({}, { listed: [] }, /names no file of REACHES_NO_SRC/);
  refused({ "scripts/mutation/run-tests.mjs": "process.exit(2);\n" }, {}, /--left-out failed/);
  refused({ "src/c.js": "export {};\n" }, {}, /src\/c\.js is none/);
  refused({ "src/c.ts": "#!/usr/bin/env node\nexport {};\n" }, {}, /the "#!" line of src\/c\.ts/);
  refused({ "test/ab.test.ts": HEAD + APART }, { listed: ["test/a[bc].test.ts"] }, /which "test\/a\[bc\]\.test\.ts" is not/);
  refused({}, { listed: ["--version"] }, /which "--version" is not/);
});
