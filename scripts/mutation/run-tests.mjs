// The test command of a mutation run (stryker.config.json): every test file, one after another,
// the slowest last, stopping at the first that fails. A mutant some test catches stops there
// rather than waiting for the slowest files; one that no test catches runs every file, as
// `npm test` does. A new test file joins the run by itself.
//
// A mutant that makes a test loop without end fails that test rather than waiting out Stryker's
// timeout, so that it counts as caught with a failed test to show for it:
// - each file runs in `node --test` with --test-timeout, which fails a test that runs past
//   TEST_TIMEOUT_MS and names it, but cannot stop a test stuck in synchronous code;
// - so each file's process is killed past FILE_TIMEOUT_MS, which fails the file and names it. The
//   file runs in the test runner's own process (--test-isolation=none, one file per process
//   anyway), so the kill leaves no test process behind.
// Both bounds sit well above the slowest test and file when four mutants run at once, and below
// Stryker's timeout for a mutant (1.5 times the dry run plus 40 s): the plan job reports the
// slowest of each (mutation-triage-and-sharding in docs/design-review.md).
//
// With --times=FILE, it writes each file's time to FILE; with --limits, it prints the two bounds.

import { spawnSync } from "node:child_process";
import fs from "node:fs";

// With four at once on GitHub's runners (runs 46180440523 and 46180556481), the slowest test took
// up to 3.2 s and the slowest file, differential, up to 6.5 s, against 0.8 s and 1.6 s alone; a
// shard's runner may be twice as slow as the plan's (Stryker's dry run took 3 to 8 s alone). Bounds
// of 5 s and 10 s stopped 16 mutants that no test catches in differential (run 46180440523), so
// each bound is now over four times the slowest seen: 15 s a test, 30 s a file. A test stuck in the
// last file is then stopped at most 30 s after the files before it, 6.5 s, or 13 s on a runner
// twice as slow, below Stryker's timeout of 1.5 times the dry run plus 40 s.
const TEST_TIMEOUT_MS = 15000;
const FILE_TIMEOUT_MS = 30000;

if (process.argv.includes("--limits")) {
  console.log(`test_ms=${TEST_TIMEOUT_MS}\nfile_ms=${FILE_TIMEOUT_MS}`);
  process.exit(0);
}

// The slowest files, in this order at the end: differential alone takes about as long as all the
// others together, and property-fuzz is the next slowest.
const LAST = ["test/property-fuzz.test.ts", "test/differential.test.ts"];

const files = fs
  .readdirSync("test")
  .filter((f) => f.endsWith(".test.ts"))
  .map((f) => `test/${f}`)
  .sort();
const order = [...files.filter((f) => !LAST.includes(f)), ...LAST.filter((f) => files.includes(f))];
const times = process.argv.find((a) => a.startsWith("--times="))?.slice("--times=".length);
if (times) fs.writeFileSync(times, "");
// A Node without --test-isolation runs each file in a child of the runner, which the kill may leave.
const isolation = process.allowedNodeEnvironmentFlags.has("--test-isolation") ? ["--test-isolation=none"] : [];

for (const file of order) {
  const start = process.hrtime.bigint();
  const result = spawnSync(process.execPath, ["--test", `--test-timeout=${TEST_TIMEOUT_MS}`, ...isolation, file], {
    stdio: "inherit",
    timeout: FILE_TIMEOUT_MS,
    killSignal: "SIGKILL",
  });
  if (times) fs.appendFileSync(times, `${(Number(process.hrtime.bigint() - start) / 1e9).toFixed(1).padStart(7)} s  ${file}\n`);
  if (result.error?.code === "ETIMEDOUT") {
    console.error(`✖ ${file} stopped after ${FILE_TIMEOUT_MS / 1000} s: a test did not return`);
    process.exit(1);
  }
  if (result.status !== 0) process.exit(result.status ?? 1);
}
