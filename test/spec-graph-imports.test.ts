// Tests of scripts/spec-graph-imports.ts ([[spec-graph-certified]]): the scan of what a spec-graph release imports, which a
// re-certification runs and explains in its record. Each test runs the command line over fake packages only, since a test of
// the installed release would only repeat what the record shows, and asserts stdout and the exit code, never stderr, where
// --experimental-vm-modules prints an ExperimentalWarning.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { childEnv } from "../scripts/register-form.ts";
import { printed, type ImportScan } from "../scripts/spec-graph-imports.ts";

const REPO = fileURLToPath(new URL("../", import.meta.url));
const SCRIPT = path.join(REPO, "scripts", "spec-graph-imports.ts");

const roots: string[] = [];
after(() => {
  for (const root of roots) fs.rmSync(root, { recursive: true, force: true });
});

/** A fresh folder holding a package folder `pkg` with `files`, by their paths inside it; returns the package folder. */
function fake(files: Record<string, string>): string {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "spec-graph-imports-"));
  roots.push(root);
  const pkg = path.join(root, "pkg");
  fs.mkdirSync(pkg);
  for (const [file, text] of Object.entries(files)) {
    fs.mkdirSync(path.dirname(path.join(pkg, file)), { recursive: true });
    fs.writeFileSync(path.join(pkg, file), text);
  }
  return pkg;
}

/** The scan of `pkg` from the command line: its exit code and the lines of its stdout. */
function scan(pkg: string): { status: number | null; lines: string[] } {
  const run = spawnSync(process.execPath, ["--experimental-vm-modules", SCRIPT, pkg], { cwd: REPO, env: childEnv(), shell: false, encoding: "utf8" });
  return { status: run.status, lines: run.stdout.split(/\r?\n/).filter((line) => line !== "") };
}

const SHAPE = "is not a plain relative path to a .js, .mjs, .cjs or .json file";

test("each way out of the package a literal specifier takes is refused, and a require of no literal is flagged", () => {
  const pkg = fake({
    "abs.mjs": 'export * from "/etc/x.js";\n',
    "bare.mjs": 'import y from "barepkg";\nexport default y;\n',
    "dyn.mjs": "export const load = () => import('../outside.js');\n",
    "internal.mjs": 'import z from "#internal";\nexport default z;\n',
    "rel.mjs": 'import x from "../outside.js";\nexport default x;\n',
    "req.cjs": "const r = require('rpkg');\nconst m = require(process.argv[2]);\nmodule.exports = { r, m };\n",
    "side.mjs": 'import "sidepkg";\n',
  });
  assert.deepEqual(scan(pkg), {
    status: 1,
    lines: [
      'refused abs.mjs: static: "/etc/x.js" is neither node: nor relative',
      'refused bare.mjs: static: "barepkg" is neither node: nor relative',
      'refused dyn.mjs:1: "../outside.js" resolves outside the package',
      'refused internal.mjs: static: "#internal" is neither node: nor relative',
      'refused rel.mjs: static: "../outside.js" resolves outside the package',
      'refused req.cjs:1: "rpkg" is neither node: nor relative',
      'refused side.mjs: static: "sidepkg" is neither node: nor relative',
      "flagged req.cjs:2: require(",
      "node: modules: ",
      "7 files, 7 specifiers, 7 refused, 1 flagged",
    ],
  });
});

test("a folder beside the package whose name begins with the package's is outside it", () => {
  const pkg = fake({ "m.js": 'import "../pkg-evil/x.js";\n' });
  fs.mkdirSync(path.join(pkg, "..", "pkg-evil"));
  fs.writeFileSync(path.join(pkg, "..", "pkg-evil", "x.js"), "export {};\n");
  assert.deepEqual(scan(pkg), {
    status: 1,
    lines: ['refused m.js: static: "../pkg-evil/x.js" resolves outside the package', "node: modules: ", "1 files, 1 specifiers, 1 refused, 0 flagged"],
  });
});

test("a .js file that does not parse as a module and a .node file are flagged", () => {
  assert.deepEqual(scan(fake({ "bad.js": "this is not ( javascript\n" })), {
    status: 1,
    lines: ["flagged bad.js:1: does not parse as a module", "node: modules: ", "1 files, 0 specifiers, 0 refused, 1 flagged"],
  });
  assert.deepEqual(scan(fake({ "addon.node": "\u0000" })), {
    status: 1,
    lines: ["flagged addon.node:1: a native addon", "node: modules: ", "1 files, 0 specifiers, 0 refused, 1 flagged"],
  });
});

test("a package of node: and in-folder imports only passes, with the count line", () => {
  const pkg = fake({
    "index.js": 'import fs from "node:fs";\nimport { b } from "./lib/b.js";\nexport { fs, b };\n',
    "lib/b.js": 'import path from "node:path";\nexport const b = path.sep;\n',
    "package.json": "{}\n",
  });
  assert.deepEqual(scan(pkg), { status: 0, lines: ["node: modules: node:fs node:path", "3 files, 3 specifiers, 0 refused, 0 flagged"] });
});

test("a relative specifier not of the plain shape is refused by its shape, whatever it would resolve to", () => {
  // Node resolves by URL rules, which read %2e%2e as .. and \ as / in a file: URL, while the scan resolves by path rules: the
  // shape keeps the two in step on every system. A target of another extension is a file the scan would not read.
  const pkg = fake({
    "dist/data.txt": "x\n",
    "dist/m.js": 'import "./%2e%2e/%2e%2e/x.js";\nimport "./%2E%2e/x.js";\nimport "./..\\\\..\\\\x.js";\nimport "../lib/a.js";\n',
    "dist/n.cjs": 'module.exports = require("./data.txt");\n',
    "lib/a.js": "export const a = 1;\n",
  });
  assert.deepEqual(scan(pkg), {
    status: 1,
    lines: [
      `refused dist/m.js: static: "./%2e%2e/%2e%2e/x.js" ${SHAPE}`,
      `refused dist/m.js: static: "./%2E%2e/x.js" ${SHAPE}`,
      `refused dist/m.js: static: "./..\\..\\x.js" ${SHAPE}`,
      `refused dist/n.cjs:1: "./data.txt" ${SHAPE}`,
      "node: modules: ",
      "4 files, 5 specifiers, 4 refused, 0 flagged",
    ],
  });
});

test("the printed lines are the refusals, then the flags, then the node: modules, then the counts", () => {
  const found: ImportScan = { refused: ['a.js: static: "x" is neither node: nor relative'], flagged: ["b.js:3: eval("], builtins: ["node:fs", "node:path"], files: 2, specifiers: 4 };
  assert.deepEqual(printed(found), [
    'refused a.js: static: "x" is neither node: nor relative',
    "flagged b.js:3: eval(",
    "node: modules: node:fs node:path",
    "2 files, 4 specifiers, 1 refused, 1 flagged",
  ]);
});
