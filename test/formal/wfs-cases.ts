/**
 * The test cases of the Lean `wfs` executable (formal/Main.lean).
 *
 * formal/test/ holds the cases as pairs: an input `<name>.json` and the output `<name>.out` that
 * `wfs` must print for it. The directory is read by default-deny before `wfs` runs: it must hold
 * at least one pair, and each of its entries must be a file named `<name>.json` or `<name>.out`,
 * the extension in lowercase, whose partner is there too. Any other entry, such as an `.out`
 * without its input, `case.JSON` or `case.json.bak`, fails the run with one `FAIL` line each, so
 * that no case is skipped unseen and an empty directory fails.
 *
 * Then it runs `wfs` on every input and compares what it prints with the output beside it, then
 * checks that `wfs` refuses each malformed input below. It prints one `ok` or `FAIL` line per case
 * and the number of cases, and exits with 1 when a case fails.
 *
 * As the bash script it replaces did: carriage returns are dropped and trailing newlines trimmed
 * on both sides before the comparison; `wfs` writes its standard error through; a test case on
 * which `wfs` itself fails stops the run with `wfs`'s exit status (127 when it cannot be started);
 * and any failure of `wfs` on a malformed input, a signal included, counts as a refusal.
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

/** A case's file: its name, and whether it is the input or the output. */
const CASE_FILE = /^(.+)\.(json|out)$/;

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

/**
 * The cases of formal/test/, as the paths of their inputs relative to formal/, sorted, and the
 * entries that are not half of a pair, each with why.
 */
function readCases(dir: string): { inputs: string[]; refused: string[] } {
  const halves = new Map<string, Set<string>>();
  const refused: string[] = [];
  for (const entry of readdirSync(dir, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))) {
    const m = CASE_FILE.exec(entry.name);
    if (!entry.isFile()) refused.push(`test/${entry.name}: not a file`);
    else if (m === null) refused.push(`test/${entry.name}: neither <name>.json nor <name>.out`);
    else halves.set(m[1]!, (halves.get(m[1]!) ?? new Set()).add(m[2]!));
  }
  const inputs: string[] = [];
  for (const [name, has] of halves) {
    if (!has.has("json")) refused.push(`test/${name}.out: no input test/${name}.json beside it`);
    else if (!has.has("out")) refused.push(`test/${name}.json: no output test/${name}.out beside it`);
    else inputs.push(`test/${name}.json`);
  }
  if (inputs.length === 0) refused.push("test/: no test case, a pair of <name>.json and <name>.out");
  return { inputs, refused };
}

function main(): number {
  const { inputs, refused } = readCases(join(formalDir, "test"));
  if (refused.length > 0) {
    for (const why of refused) console.log(`FAIL ${why}`);
    return 1;
  }

  const fallback = join(formalDir, ".lake/build/bin/wfs");
  const exe = process.argv[2] ?? (executable(fallback) ? fallback : `${fallback}.exe`);
  let fail = false;
  let count = 0;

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
      return 127;
    }
    if (run.status !== 0) {
      console.error(`${exe} failed on ${input} with ${run.signal ?? `exit status ${run.status}`}`);
      return run.status ?? 1;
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
      return 127;
    }
    if (run.status === 0) {
      console.log(`FAIL malformed input accepted: ${bad}`);
      fail = true;
    } else {
      console.log(`ok   malformed input refused: ${bad}`);
    }
  }

  console.log(`${count} cases`);
  return fail ? 1 : 0;
}

// The exit status, not process.exit(), so that no write to a pipe is dropped.
process.exitCode = main();
