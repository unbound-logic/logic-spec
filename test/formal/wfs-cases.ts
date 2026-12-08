/**
 * The test cases of the Lean `wfs` executable (formal/Main.lean).
 *
 * Runs `wfs` on every formal/test/*.json and compares what it prints with the .out file beside
 * it, then checks that `wfs` refuses each malformed input below. Prints one `ok` or `FAIL` line per
 * case and the number of cases, and exits with 1 when a case fails.
 *
 * As the bash script it replaces did: carriage returns are dropped and trailing newlines trimmed
 * on both sides before the comparison; `wfs` writes its standard error through; a test case on
 * which `wfs` itself fails stops the run with `wfs`'s exit status; and any failure of `wfs` on a
 * malformed input, a signal included, counts as a refusal.
 *
 * Usage: node test/formal/wfs-cases.ts [wfs executable]
 * (default formal/.lake/build/bin/wfs, or wfs.exe beside it when that is not executable, after
 * `lake build` in formal/). Runs from any directory.
 */

import { spawnSync } from "node:child_process";
import { accessSync, constants, readdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const formalDir = resolve(dirname(fileURLToPath(import.meta.url)), "../../formal");

/** Inputs `wfs` must refuse: a rule without a head, a head that is not a string, a body that is
 * not a list, a document that is not an object, and text that is not JSON. */
const MALFORMED = [
  '{"rules": [{"pos": ["a"]}]}',
  '{"rules": [{"head": 1}]}',
  '{"rules": [{"head": "a", "neg": "b"}]}',
  "[]",
  "not json",
];

function executable(path: string): boolean {
  try {
    accessSync(path, constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

/** What bash's `$(…)` keeps of an output read through `tr -d '\r'`. */
function normalize(text: string): string {
  return text.replaceAll("\r", "").replace(/\n+$/, "");
}

function defaultExe(): string {
  const exe = join(formalDir, ".lake/build/bin/wfs");
  return executable(exe) ? exe : `${exe}.exe`;
}

const exe = process.argv[2] ?? defaultExe();

let fail = false;
let count = 0;

const inputs = readdirSync(join(formalDir, "test"))
  .filter((name) => name.endsWith(".json"))
  .sort()
  .map((name) => `test/${name}`);

for (const input of inputs) {
  const expected = normalize(readFileSync(join(formalDir, input.replace(/\.json$/, ".out")), "utf8"));
  const run = spawnSync(exe, {
    input: readFileSync(join(formalDir, input)),
    stdio: ["pipe", "pipe", "inherit"],
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  if (run.error !== undefined) {
    console.error(`cannot run ${exe}: ${run.error.message}`);
    process.exit(127);
  }
  if (run.status !== 0) {
    console.error(`${exe} failed on ${input} with ${run.signal ?? `exit status ${run.status}`}`);
    process.exit(run.status ?? 1);
  }
  const actual = normalize(run.stdout);
  count += 1;
  if (actual === expected) {
    console.log(`ok   ${input}`);
  } else {
    console.log(`FAIL ${input}`);
    console.log(`  expected: ${expected}`);
    console.log(`  actual:   ${actual}`);
    fail = true;
  }
}

for (const bad of MALFORMED) {
  count += 1;
  const run = spawnSync(exe, { input: bad, stdio: ["pipe", "ignore", "ignore"] });
  if (run.error !== undefined) {
    console.error(`cannot run ${exe}: ${run.error.message}`);
    process.exit(127);
  }
  if (run.status === 0) {
    console.log(`FAIL malformed input accepted: ${bad}`);
    fail = true;
  } else {
    console.log(`ok   malformed input refused: ${bad}`);
  }
}

console.log(`${count} cases`);
process.exit(fail ? 1 : 0);
