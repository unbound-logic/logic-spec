// The test command of a mutation run (stryker.config.json): every test file but those that can
// kill no mutant (LEFT_OUT, below), one after another, the slowest last, stopping at the first
// that fails. A mutant some test catches stops there rather than waiting for the slowest files; one
// that no test catches runs every one of them. A new test file joins the run by itself.
//
// A mutant that makes a test loop without end fails that test rather than waiting out Stryker's
// timeout, so that its stop names a test or file:
// - each file runs in `node --test` with --test-timeout, which fails an asynchronous test that runs
//   past TEST_TIMEOUT_MS and names it, but cannot fail a synchronous test, which never yields to
//   its timer; every test of the kernel is synchronous;
// - so each file's process is killed past FILE_TIMEOUT_MS, which fails the file and names it, and
//   which stops every loop of a kernel test. The file runs in the test runner's own process
//   (--test-isolation=none, one file per process anyway), so the kill leaves no test process behind.
// Each bound is relative to the file's own time in Stryker's dry run, which runs no mutant on the
// same instrumented code and runner: when MUTATION_DRY_RUN_FILE names a file, the dry run (no
// active mutant) writes each file's time and its own there, and each mutant run reads them and
// bounds file f at scale × max(floor, timeoutFactor × its dry-run time), with the floors 15 s a test
// and 30 s a file and timeoutFactor read from stryker.config.json. A command deadline, Stryker's
// timeout for that dry run less 5 s, caps every file, so that a loop stops here, never at Stryker's
// own timeout (lib.mjs, "time bounds"). A mutant run without a record, as by hand, takes the floors.
// The dry run that records takes the floors at a scale of at least 4 (lib.mjs, dryRunScale): it
// measures the original code, which must pass whatever room the mutant runs get, so its bounds only
// catch a hang, and a scale below 1, which a test dispatch gives so that kills rest on elapsed time,
// bounds only the mutant runs.
// A mutant run whose record is missing or does not match the test files is refused, as below. When
// MUTATION_RATIO_FILE names a file too, each mutant run appends how close it came to its bounds, the
// shard's margins, which the report tabulates (lib.mjs, "margins"). When MUTATION_VERDICT_FILE names
// a file, each mutant run appends its verdict there with its active mutant's id before it prints
// the verdict, since Stryker may stop reading the output before the verdict line comes (lib.mjs,
// "verdict record"). When MUTATION_RUN_DEADLINE gives its shard's deadline, a mutant run whose
// Stryker timeout, counted from its start, would end after it runs nothing and prints the verdict
// `mutation-stop: budget - -` (lib.mjs, "shard deadline").
//
// Each file's process runs with its old generation capped at HEAP_CAP_MB, whatever the scale, so
// that a mutant that allocates without end exhausts its own heap within seconds rather than the
// runner's memory (lib.mjs, "heap cap"). The dry run that records also measures each file's peak
// with a third reporter (heap-reporter.mjs), writes it to the record, and refuses a file whose peak
// passes the cap over HEAP_ROOM, or whose peak it cannot read. Each file's stderr goes to a file
// beside its records and, once the file ends, on to the command's own stderr, so that Stryker keeps
// it: a process that ended by SIGABRT with V8's line for a full heap at the end of that stderr
// stopped on its heap, the `heap` verdict (lib.mjs, `heapExhausted`).
//
// A stop on a bound shows only that time ran out, which a slow runner gives a mutant that no test
// catches as readily as a loop does. So the command says why it stopped: a reporter beside `spec`
// (stop-reporter.mjs) records each failure of a file, and when a file fails, the last line the
// command writes to stdout is the verdict `mutation-stop: <kind> <file> <test>`
// (scripts/mutation/lib.mjs), whose kind says whether a failure that counts as evidence came before
// any bound. Stryker keeps the command's stdout and stderr, interleaved (each file's stderr once
// the file ends), as the mutant's statusReason; the report reads exactly one verdict line anywhere
// in it, and counts a Killed mutant as caught at once only on an `assertion` or a `heap` verdict.
// The command prints a verdict exactly when it stops at a test file. It exits 2 without one on a configuration it refuses, which fails
// Stryker's dry run and the plan job's baseline: a Node major other than those the failure records
// were measured on (MEASURED_NODE_MAJORS), or one without --test-isolation (under process isolation
// a killed file reads as a failed test), a test file whose path a verdict cannot hold, an invalid
// MUTATION_BOUND_SCALE, timeout settings in stryker.config.json that leave no room for the deadline,
// a MUTATION_RUN_DEADLINE that is not a whole number of milliseconds or lies more than 360 minutes
// ahead, or, in a mutant run, a dry-run record it cannot read or that names other test files, or
// none while a deadline is set; a dry run that cannot write its record fails too.
//
// With --times=FILE, it writes each file's time to FILE; with --limits, it prints the floors of the
// two bounds, the factor, and the timeout settings Stryker is to be given at the scale
// (timeout_factor, timeout_ms), which the deadline assumes; with --left-out, it prints the two lists
// of the test files it leaves out, as JSON. MUTATION_BOUND_SCALE, a number above 0 and at most 100,
// multiplies the bounds and those settings.

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import {
  ACTIVE_MUTANT_ENV,
  BUDGET_STOP,
  DEADLINE_MARGIN_MS,
  MAX_DEADLINE_AHEAD_MS,
  RUN_DEADLINE_ENV,
  DRY_RUN_FILE_ENV,
  HEAP_CAP_MB,
  HEAP_PEAK_LIMIT,
  HEAP_ROOM,
  HEAP_TAIL_BYTES,
  MAX_BOUND_SCALE,
  MEASURED_NODE_MAJORS,
  MIN_START_MS,
  STOP_FILE,
  classifyStop,
  commandDeadline,
  dryRunScale,
  fileBounds,
  formatDryRun,
  formatRatio,
  fitsDeadline,
  formatStopVerdict,
  formatVerdictRecord,
  heapExhausted,
  mib,
  parseBoundScale,
  parseRunDeadline,
  parseDryRun,
  parseHeapPeak,
  wholeLines,
  RATIO_FILE_ENV,
  VERDICT_FILE_ENV,
  parseRecords,
  readTimeouts,
  removeQuietly,
  strykerTimeouts,
} from "./lib.mjs";

// The floors (lib.mjs). With four at once on GitHub's runners (runs 46180440523 and 46180556481),
// the slowest test took up to 3.2 s and the slowest file, differential, up to 6.5 s, against 0.8 s
// and 1.6 s alone; a shard's runner may be twice as slow as the plan's (Stryker's dry run took 3
// to 8 s alone). Bounds of 5 s and 10 s stopped 16 mutants that no test catches in differential
// (run 46180440523), so each floor is over four times the slowest seen: 15 s a test, 30 s a file.
// The relative part of a bound gives every file the same room over its own dry-run time, which a
// slow runner or a share of placed mutants that slows the tests stretches with them (full run
// 47761414203, whose shard 7 took 40 s for its dry run against 17 to 29 s for the others).

// Slow files, at the end in this order, so that a quicker file stops a mutant first when one can: the
// slowest limit test and the random states of CORE-23, property-fuzz, differential, and m1-links, which is
// the slowest.
const LAST = ["test/evidence-limits.test.ts", "test/claimant-acts.test.ts", "test/claimant-acts-rest.test.ts", "test/property-fuzz.test.ts", "test/differential.test.ts", "test/m1-links.test.ts"];

// The test files that check the text of src/, by a TypeScript program built over it; this command
// leaves them out, and `npm test` and CI run them as any other. In Stryker's sandbox that text is
// the instrumented copy, the same for every mutant, so they can kill no mutant, and what they check
// of it is the instrumentation, not the kernel: on it their checks fail, which fails the dry run
// (rule mutation-test-bounds). run-tests.test.mjs checks that the list names exactly the test files
// whose text holds a call of createProgram.
const READS_SRC_TEXT = ["test/guard-inventory.test.ts", "test/refusal-brand.test.ts"];

// The test files that run no code of src/: their imports, followed through every module of the
// repository, reach none of it. They can kill no mutant, and every mutant that no test catches would
// pay their whole time. run-tests.test.mjs follows the imports and checks that the list names exactly
// these files, but for those it names itself, which run src/ by another route than an import and stay
// in. The plan job runs each file of the list over a copy of the repository that shows whether any
// process of it runs src/ (src-marks.mjs).
const REACHES_NO_SRC = [
  "test/check-lines.test.ts",
  "test/citation.test.ts",
  "test/class-tags.test.ts",
  "test/docs-only.test.ts",
  "test/record-links.test.ts",
  "test/register-form.test.ts",
  "test/register-headings.test.ts",
  "test/release-frontmatter.test.ts",
  "test/release-gate.test.ts",
  "test/rule-homes.test.ts",
  "test/scheduled-alarm.test.ts",
  "test/spec-graph-imports.test.ts",
];

/** What this command leaves out. A run with --times, the plan job's, prints it in its log. */
const LEFT_OUT = [...READS_SRC_TEXT, ...REACHES_NO_SRC];

/** The milliseconds since `start`, a process.hrtime.bigint() reading. */
const since = (start) => Number(process.hrtime.bigint() - start) / 1e6;

/** Refuses a configuration: exit 2, and no verdict, since no test file stopped. */
function refuse(message) {
  console.error(`run-tests: ${message}`);
  process.exitCode = 2;
}

/** The text of a file, or undefined when it cannot be read. */
function readText(file) {
  try {
    return fs.readFileSync(file, "utf8");
  } catch {
    return undefined;
  }
}

/**
 * Writes a file on to this process's stderr, a chunk at a time, and returns the whole lines of its
 * last `tail` bytes as text (lib.mjs, wholeLines); "" when it cannot be read. src/ writes nothing to
 * stdout or stderr, so a test file's stderr holds what its tests, the test runner and V8 write,
 * which stays small; should src/ ever write there, a mutant could fill it, and this should then
 * pass on only a bounded tail.
 */
function passOn(file, tail) {
  let fd;
  try {
    fd = fs.openSync(file, "r");
  } catch {
    return "";
  }
  try {
    const chunk = Buffer.alloc(1 << 20);
    // One byte more than the tail, which shows whether the tail begins a line.
    let last = Buffer.alloc(0);
    let total = 0;
    for (let n; (n = fs.readSync(fd, chunk, 0, chunk.length, null)) > 0; ) {
      const piece = Buffer.from(chunk.subarray(0, n));
      process.stderr.write(piece);
      total += n;
      last = Buffer.concat([last, piece]);
      if (last.length > tail + 1) last = last.subarray(last.length - tail - 1);
    }
    return wholeLines(last, total);
  } finally {
    fs.closeSync(fd);
  }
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
  const start = process.hrtime.bigint();
  const scale = parseBoundScale(process.env.MUTATION_BOUND_SCALE);
  if (scale === undefined) {
    return refuse(`MUTATION_BOUND_SCALE must be a number above 0 and at most ${MAX_BOUND_SCALE}, not ${JSON.stringify(process.env.MUTATION_BOUND_SCALE)}`);
  }
  let timeouts;
  try {
    // The configuration beside this script, which Stryker's sandbox copies with it.
    timeouts = readTimeouts(fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8"));
  } catch (error) {
    return refuse(`stryker.config.json leaves no room for the command's deadline: ${error.message}`);
  }
  const stryker = strykerTimeouts(timeouts, scale);
  if (process.argv.includes("--left-out")) {
    console.log(JSON.stringify({ READS_SRC_TEXT, REACHES_NO_SRC }, undefined, 2));
    return;
  }
  if (process.argv.includes("--limits")) {
    const floors = fileBounds({ scale, factor: timeouts.factor });
    console.log(`test_ms=${floors.testMs}\nfile_ms=${floors.fileMs}\nfactor=${timeouts.factor}\ntimeout_factor=${stryker.factor}\ntimeout_ms=${stryker.ms}`);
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
    .filter((f) => !LEFT_OUT.includes(f))
    .sort();
  const order = [...files.filter((f) => !LAST.includes(f)), ...LAST.filter((f) => files.includes(f))];
  const unstated = order.filter((f) => !STOP_FILE.test(f));
  if (unstated.length > 0) return refuse(`a stop verdict cannot name ${unstated.map((f) => JSON.stringify(f)).join(", ")}: a test file's path may hold no whitespace and no double quote`);

  // Stryker's dry run runs no mutant; each mutant run reads what it recorded.
  const recordFile = process.env[DRY_RUN_FILE_ENV] || undefined;
  const mutant = process.env[ACTIVE_MUTANT_ENV] !== undefined;
  let dry;
  if (recordFile && mutant) {
    try {
      dry = parseDryRun(fs.readFileSync(recordFile, "utf8"), order);
    } catch (error) {
      return refuse(`the dry-run record ${recordFile} cannot bound this mutant run: ${error.message}`);
    }
  }
  const deadline = dry === undefined ? Infinity : commandDeadline(stryker, dry.total);
  const measured = new Map();
  const passed = new Map();
  // A mutant run with a record appends how close it came to its bounds; a failed append warns, and
  // changes neither the verdict nor the exit.
  const ratioFile = process.env[RATIO_FILE_ENV] || undefined;
  const note = () => {
    if (!ratioFile || dry === undefined) return;
    try {
      fs.appendFileSync(ratioFile, formatRatio(passed, dry, since(start), timeouts.factor));
    } catch (error) {
      console.error(`warning: could not append to the ratio record ${ratioFile}: ${error.message}`);
    }
  };

  // A mutant run appends its verdict to the verdict record, if one is named, before it prints it; a
  // failed append warns, and changes neither the verdict nor the exit.
  const verdictFile = process.env[VERDICT_FILE_ENV] || undefined;
  const emitVerdict = (stop) => {
    const line = formatStopVerdict(stop);
    if (verdictFile && mutant) {
      try {
        fs.appendFileSync(verdictFile, formatVerdictRecord(process.env[ACTIVE_MUTANT_ENV], line));
      } catch (error) {
        console.error(`warning: could not append to the verdict record ${verdictFile}: ${error.message}`);
      }
    }
    process.stdout.write(`\n${line}\n`);
  };

  // The shard's deadline: a mutant run starts its files only when its own deadline, counted from
  // now, plus the margin, a lower bound of Stryker's timeout for it, ends by then (lib.mjs, "shard
  // deadline"). A deadline that does not read is refused in
  // any run, so that Stryker's dry run fails on it before a mutant runs.
  const runDeadline = parseRunDeadline(process.env[RUN_DEADLINE_ENV], Date.now());
  if (runDeadline === undefined) {
    return refuse(`${RUN_DEADLINE_ENV} must be a whole number of milliseconds since the epoch, at most ${MAX_DEADLINE_AHEAD_MS / 60000} minutes ahead, not ${JSON.stringify(process.env[RUN_DEADLINE_ENV])}`);
  }
  if (runDeadline !== null && mutant) {
    if (dry === undefined) return refuse(`${RUN_DEADLINE_ENV} is set, but this mutant run has no dry-run record, so its own deadline is unknown`);
    if (!fitsDeadline(Date.now(), stryker, dry.total, runDeadline)) {
      const timeoutS = Math.ceil((commandDeadline(stryker, dry.total) + DEADLINE_MARGIN_MS) / 1000);
      console.error(`✖ not started: this mutant run's deadline plus the margin, ${timeoutS} s, would end after its shard's deadline, ${Math.max(0, Math.floor((runDeadline - Date.now()) / 1000))} s from now`);
      emitVerdict(BUDGET_STOP);
      process.exitCode = 1;
      return;
    }
  }

  const times = process.argv.find((a) => a.startsWith("--times="))?.slice("--times=".length);
  if (times) {
    fs.writeFileSync(times, "");
    console.log(`run-tests leaves out, as they read the text of src/: ${READS_SRC_TEXT.join(", ")}`);
    console.log(`run-tests leaves out, as they run no code of src/: ${REACHES_NO_SRC.join(", ")}`);
  }

  // `npm test` gives each test file's process NODE_TEST_CONTEXT, and a `node --test` that inherits
  // it reports to a parent runner in V8's binary form and ignores the reporters given below.
  const env = { ...process.env };
  delete env.NODE_TEST_CONTEXT;
  // Only this command writes the verdict record and reads the deadline; a test file's process keeps
  // __STRYKER_ACTIVE_MUTANT__, which activates the mutant in the instrumented code.
  delete env[VERDICT_FILE_ENV];
  delete env[RUN_DEADLINE_ENV];
  const reporter = new URL("./stop-reporter.mjs", import.meta.url).href;
  const heapReporter = new URL("./heap-reporter.mjs", import.meta.url).href;
  // Each file's process inherits this process's core dump limit, which every workflow step that runs
  // tests sets to 0 first (.github/workflows/mutation.yml says why), so an abort, such as V8's on a
  // full heap, writes no core dump there.
  // Stryker runs its mutants at once in one sandbox, so each run keeps its records apart.
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-stop-"));
  // The dry run that records: it bounds the files at a scale of at least 4 and measures their heap.
  const recording = recordFile !== undefined && !mutant;
  const fileScale = recording ? dryRunScale(scale) : scale;
  const peaks = new Map();
  for (const [n, file] of order.entries()) {
    const bounds = fileBounds({ scale: fileScale, factor: timeouts.factor, dryMs: dry?.files.get(file) });
    const left = Math.floor(deadline - since(start));
    if (left < MIN_START_MS) {
      // Too little time is left to start the file: the deadline stops it unstarted.
      removeQuietly(dir);
      note();
      console.error(`✖ ${file} not started: ${Math.max(left, 0)} ms were left before the command's deadline`);
      emitVerdict(classifyStop([], { killed: true, file }));
      process.exitCode = 1;
      return;
    }
    const fileMs = Math.min(bounds.fileMs, left);
    const records = path.join(dir, `${n}.jsonl`);
    const fileStart = process.hrtime.bigint();
    const peakFile = path.join(dir, `${n}.heap.jsonl`);
    const errFile = path.join(dir, `${n}.stderr`);
    const args = [`--max-old-space-size=${HEAP_CAP_MB}`, "--test", `--test-timeout=${bounds.testMs}`, "--test-isolation=none"];
    args.push("--test-reporter=spec", "--test-reporter-destination=stdout", `--test-reporter=${reporter}`, `--test-reporter-destination=${records}`);
    if (recording) args.push(`--test-reporter=${heapReporter}`, `--test-reporter-destination=${peakFile}`);
    args.push(file);
    // The file's stderr goes to a file, which no pipe's buffer limits, and on to ours once it ends.
    let errFd;
    try {
      errFd = fs.openSync(errFile, "w");
    } catch (error) {
      removeQuietly(dir);
      note();
      console.error(`run-tests: ${file} could not run: its stderr could not be opened: ${error.message}`);
      process.exitCode = 1;
      return;
    }
    const result = spawnSync(process.execPath, args, { stdio: ["inherit", "inherit", errFd], env, timeout: fileMs, killSignal: "SIGKILL" });
    fs.closeSync(errFd);
    const took = since(fileStart);
    const stderrTail = passOn(errFile, HEAP_TAIL_BYTES);
    measured.set(file, Math.round(took));
    if (times) fs.appendFileSync(times, `${(took / 1000).toFixed(1).padStart(7)} s  ${file}\n`);
    const killed = result.error?.code === "ETIMEDOUT";
    if (result.error && !killed) {
      // The file never ran, so nothing stopped it: no verdict.
      removeQuietly(dir);
      note();
      console.error(`run-tests: ${file} could not run: ${result.error.message}`);
      process.exitCode = 1;
      return;
    }
    if (!killed && result.status === 0) {
      passed.set(file, took);
      if (recording) {
        const peak = parseHeapPeak(readText(peakFile));
        if (peak === undefined || peak > HEAP_PEAK_LIMIT) {
          removeQuietly(dir);
          return refuse(
            peak === undefined
              ? `the dry run read no heap peak of ${file}, which the mutant runs' room rests on`
              : `${file} held ${mib(peak)} MiB in its old generation at its peak in the dry run, above ${mib(HEAP_PEAK_LIMIT)} MiB, the heap cap of ${HEAP_CAP_MB} MiB over ${HEAP_ROOM}: raise HEAP_CAP_MB in scripts/mutation/lib.mjs with the memory it is tied to, or make the file hold less`,
          );
        }
        peaks.set(file, peak);
      }
      continue;
    }
    if (killed) console.error(`✖ ${file} stopped after ${fileMs / 1000} s${fileMs < bounds.fileMs ? ", at the command's deadline" : ""}: a test did not return`);
    const heap = heapExhausted({ signal: result.signal, killed, stderrTail });
    if (heap) console.error(`✖ ${file} aborted on its heap, capped at ${HEAP_CAP_MB} MiB: a test did not stop allocating`);
    const stop = classifyStop(readRecords(records), { killed, heap, file });
    removeQuietly(dir);
    note();
    emitVerdict(stop);
    process.exitCode = 1;
    return;
  }
  removeQuietly(dir);
  note();
  if (recording) {
    // The dry run passed: its record, written whole or not at all, bounds the mutant runs.
    try {
      const partial = `${recordFile}.${process.pid}.tmp`;
      fs.writeFileSync(partial, formatDryRun(measured, Math.round(since(start)), { factor: timeouts.factor, scale, heap: peaks }));
      fs.renameSync(partial, recordFile);
    } catch (error) {
      return refuse(`the dry run passed, but its record ${recordFile} could not be written: ${error.message}`);
    }
  }
}

main();
