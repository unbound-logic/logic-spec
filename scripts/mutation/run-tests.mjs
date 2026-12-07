// The test command of a mutation run (stryker.config.json): every test file, one after another,
// the slowest last, stopping at the first that fails. A mutant some test catches stops there
// rather than waiting for the slowest files; one that no test catches runs every file, as
// `npm test` does. A new test file joins the run by itself.
//
// A mutant that makes a test loop without end fails that test rather than waiting out Stryker's
// timeout, so that its stop names a test or file:
// - each file runs in `node --test` with --test-timeout, which fails an asynchronous test that runs
//   past TEST_TIMEOUT_MS and names it, but cannot fail a synchronous test, which never yields to
//   its timer; every test of the kernel is synchronous;
// - so each file's process is killed past FILE_TIMEOUT_MS, which fails the file and names it, and
//   which stops every loop of a kernel test. The file runs in the test runner's own process
//   (--test-isolation=none, one file per process anyway), so the kill leaves no test process behind.
// Both bounds sit well above the slowest test and file when four mutants run at once, and below
// Stryker's timeout for a mutant (1.5 times the dry run plus 40 s): the plan job reports the
// slowest of each (mutation-triage-and-sharding in docs/design-review.md).
//
// A stop on a bound shows only that time ran out, which a slow runner gives a mutant that no test
// catches as readily as a loop does. So the command says why it stopped: a reporter beside `spec`
// (stop-reporter.mjs) records each failure of a file, and when a file fails, the last line the
// command writes to stdout is the verdict `mutation-stop: <kind> <file> <test>`
// (scripts/mutation/lib.mjs), whose kind says whether a failure that counts as evidence came before
// any bound. Stryker keeps the command's stdout and stderr, interleaved, as the mutant's
// statusReason; the report reads exactly one verdict line anywhere in it, and counts a Killed
// mutant as caught only on an `assertion` verdict. The command prints a verdict exactly when it
// stops at a test file. It exits 2 without one on a configuration it refuses, which fails
// Stryker's dry run and the plan job's baseline: a Node major other than those the failure records
// were measured on (MEASURED_NODE_MAJORS), or one without --test-isolation (under process isolation
// a killed file reads as a failed test), a test file whose path a verdict cannot hold, or an
// invalid MUTATION_BOUND_SCALE.
//
// With --times=FILE, it writes each file's time to FILE; with --limits, it prints the two bounds.
// MUTATION_BOUND_SCALE, a number above 0 and at most 100, multiplies both bounds.

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { MAX_BOUND_SCALE, MEASURED_NODE_MAJORS, STOP_FILE, classifyStop, formatStopVerdict, parseBoundScale, parseRecords, removeQuietly } from "./lib.mjs";

// With four at once on GitHub's runners (runs 46180440523 and 46180556481), the slowest test took
// up to 3.2 s and the slowest file, differential, up to 6.5 s, against 0.8 s and 1.6 s alone; a
// shard's runner may be twice as slow as the plan's (Stryker's dry run took 3 to 8 s alone). Bounds
// of 5 s and 10 s stopped 16 mutants that no test catches in differential (run 46180440523), so
// each bound is now over four times the slowest seen: 15 s a test, 30 s a file. A test stuck in the
// last file is then stopped at most 30 s after the files before it, 6.5 s, or 13 s on a runner
// twice as slow, below Stryker's timeout of 1.5 times the dry run plus 40 s.
const TEST_TIMEOUT_MS = 15000;
const FILE_TIMEOUT_MS = 30000;

// The slowest files, in this order at the end: differential alone takes about as long as all the
// others together, and property-fuzz is the next slowest.
const LAST = ["test/property-fuzz.test.ts", "test/differential.test.ts"];

/** Refuses a configuration: exit 2, and no verdict, since no test file stopped. */
function refuse(message) {
  console.error(`run-tests: ${message}`);
  process.exitCode = 2;
}

/** The failure records of a file; none when they cannot be read, which hides evidence, never adds it. */
function readRecords(file) {
  try {
    return parseRecords(fs.readFileSync(file, "utf8"));
  } catch {
    return [];
  }
}

// Every exit sets process.exitCode and returns, so that the output, a pipe under Stryker, is written
// out before the process ends: process.exit() may drop a write to a pipe on Linux.
function main() {
  const scale = parseBoundScale(process.env.MUTATION_BOUND_SCALE);
  if (scale === undefined) {
    return refuse(`MUTATION_BOUND_SCALE must be a number above 0 and at most ${MAX_BOUND_SCALE}, not ${JSON.stringify(process.env.MUTATION_BOUND_SCALE)}`);
  }
  const testMs = Math.ceil(TEST_TIMEOUT_MS * scale);
  const fileMs = Math.ceil(FILE_TIMEOUT_MS * scale);
  if (process.argv.includes("--limits")) {
    console.log(`test_ms=${testMs}\nfile_ms=${fileMs}`);
    return;
  }
  if (!MEASURED_NODE_MAJORS.includes(Number(process.versions.node.split(".")[0])) || !process.allowedNodeEnvironmentFlags.has("--test-isolation")) {
    const measured = MEASURED_NODE_MAJORS.join(" or ");
    return refuse(`a stop verdict needs Node ${measured} with --test-isolation, the majors its failure records were measured on, and this is Node ${process.versions.node}`);
  }

  const files = fs
    .readdirSync("test")
    .filter((f) => f.endsWith(".test.ts"))
    .map((f) => `test/${f}`)
    .sort();
  const order = [...files.filter((f) => !LAST.includes(f)), ...LAST.filter((f) => files.includes(f))];
  const unstated = order.filter((f) => !STOP_FILE.test(f));
  if (unstated.length > 0) return refuse(`a stop verdict cannot name ${unstated.map((f) => JSON.stringify(f)).join(", ")}: a test file's path may hold no whitespace and no double quote`);
  const times = process.argv.find((a) => a.startsWith("--times="))?.slice("--times=".length);
  if (times) fs.writeFileSync(times, "");

  // `npm test` gives each test file's process NODE_TEST_CONTEXT, and a `node --test` that inherits
  // it reports to a parent runner in V8's binary form and ignores the reporters given below.
  const env = { ...process.env };
  delete env.NODE_TEST_CONTEXT;
  const reporter = new URL("./stop-reporter.mjs", import.meta.url).href;
  // Stryker runs its mutants at once in one sandbox, so each run keeps its records apart.
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-stop-"));
  for (const [n, file] of order.entries()) {
    const records = path.join(dir, `${n}.jsonl`);
    const start = process.hrtime.bigint();
    const args = ["--test", `--test-timeout=${testMs}`, "--test-isolation=none"];
    args.push("--test-reporter=spec", "--test-reporter-destination=stdout", `--test-reporter=${reporter}`, `--test-reporter-destination=${records}`, file);
    const result = spawnSync(process.execPath, args, { stdio: "inherit", env, timeout: fileMs, killSignal: "SIGKILL" });
    if (times) fs.appendFileSync(times, `${(Number(process.hrtime.bigint() - start) / 1e9).toFixed(1).padStart(7)} s  ${file}\n`);
    const killed = result.error?.code === "ETIMEDOUT";
    if (result.error && !killed) {
      // The file never ran, so nothing stopped it: no verdict.
      removeQuietly(dir);
      console.error(`run-tests: ${file} could not run: ${result.error.message}`);
      process.exitCode = 1;
      return;
    }
    if (!killed && result.status === 0) continue;
    if (killed) console.error(`✖ ${file} stopped after ${fileMs / 1000} s: a test did not return`);
    const stop = classifyStop(readRecords(records), { killed, file });
    removeQuietly(dir);
    process.stdout.write(`\n${formatStopVerdict(stop)}\n`);
    process.exitCode = 1;
    return;
  }
  removeQuietly(dir);
}

main();
