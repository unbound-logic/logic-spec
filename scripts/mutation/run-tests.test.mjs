// Tests of the mutation test command (scripts/mutation/run-tests.mjs) on fixture test files: the
// verdict it prints for each way a file can stop, none when every file passes, the configurations
// it refuses, and the failure records it leaves behind, none. The bounds are scaled down so that a
// stop on a bound takes seconds: MUTATION_BOUND_SCALE 0.3 gives 4.5 s a test and 9 s a file, and
// every expected end lies at least 4 s from the file bound. Each fixture's shape is what Node does
// with it: an asynchronous test that never settles is failed at the test bound and its file ends;
// one that waits on a live timer outlives the test bound until the file is killed; a synchronous
// loop starves the reporter, so its file's records are lost. The tests run as `npm test` runs
// them, with NODE_TEST_CONTEXT set, which run-tests must not pass on. On a Node major whose failure
// records were not measured, they check only that run-tests refuses it.

import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { DEADLINE_MARGIN_MS, HEAP_CAP_MB, HEAP_OVERHEAD_MB, MEASURED_NODE_MAJORS, commandDeadline, formatDryRun, parseDryRun, parseStopVerdict, readTimeouts, readVerdictRecord, strykerTimeouts } from "./lib.mjs";

const RUN_TESTS = fileURLToPath(new URL("./run-tests.mjs", import.meta.url));
const timeouts = readTimeouts(fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8"));
const supported = MEASURED_NODE_MAJORS.includes(Number(process.versions.node.split(".")[0])) && process.allowedNodeEnvironmentFlags.has("--test-isolation");
const skip = supported ? false : `run-tests refuses Node ${process.versions.node}`;

const HEAD = 'import { test, before } from "node:test";\nimport assert from "node:assert/strict";\n';

/**
 * Runs run-tests in a fresh root whose test/ holds `files` (name → source after HEAD), and resolves
 * to its exit code, its output, the verdict its output holds, what it left in its temporary
 * directory, and what the root held when it ended; the root is then removed.
 */
function run(files, { env = {}, args = [], head = HEAD, record, capture, ratios, verdicts } = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-run-tests-"));
  const tmp = path.join(root, "tmp");
  fs.mkdirSync(path.join(root, "test"));
  fs.mkdirSync(tmp);
  fs.writeFileSync(path.join(root, "package.json"), '{ "type": "module" }\n');
  for (const [name, source] of Object.entries(files)) fs.writeFileSync(path.join(root, "test", name), `${head}${source}\n`);
  // A dry-run record given as text is written to the root; MUTATION_DRY_RUN_FILE names it then, and
  // when `capture` asks for what the run records there.
  const recordFile = path.join(root, "dry-run.json");
  if (record !== undefined) fs.writeFileSync(recordFile, record);
  const childEnv = { ...process.env, NODE_TEST_CONTEXT: "child-v8", MUTATION_BOUND_SCALE: "0.3", TMPDIR: tmp, TEMP: tmp, TMP: tmp, ...env };
  delete childEnv.__STRYKER_ACTIVE_MUTANT__;
  delete childEnv.MUTATION_DRY_RUN_FILE;
  if (record !== undefined || capture) childEnv.MUTATION_DRY_RUN_FILE = recordFile;
  // With `ratios`, MUTATION_RATIO_FILE names a file in the root, whose text the result holds.
  const ratioFile = path.join(root, "ratios.jsonl");
  delete childEnv.MUTATION_RATIO_FILE;
  if (ratios) childEnv.MUTATION_RATIO_FILE = ratioFile;
  // With `verdicts`, MUTATION_VERDICT_FILE names a file in the root, whose text the result holds.
  const verdictFile = path.join(root, "verdicts.jsonl");
  delete childEnv.MUTATION_VERDICT_FILE;
  delete childEnv.MUTATION_RUN_DEADLINE;
  if (verdicts) childEnv.MUTATION_VERDICT_FILE = verdictFile;
  Object.assign(childEnv, env);
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [RUN_TESTS, ...args], { cwd: root, env: childEnv });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (c) => (stdout += c));
    child.stderr.on("data", (c) => (stderr += c));
    child.on("error", reject);
    child.on("close", (status) => {
      try {
        const verdict = parseStopVerdict(`${stdout}\n${stderr}`);
        const recorded = capture && fs.existsSync(recordFile) ? fs.readFileSync(recordFile, "utf8") : undefined;
        const ratioText = ratios && fs.existsSync(ratioFile) ? fs.readFileSync(ratioFile, "utf8") : undefined;
        const verdictText = verdicts && fs.existsSync(verdictFile) ? fs.readFileSync(verdictFile, "utf8") : undefined;
        const result = { status, stdout, stderr, verdict, root, recorded, ratioText, verdictText, left: fs.readdirSync(tmp), held: fs.readdirSync(root), last: stdout.trimEnd().split("\n").at(-1) };
        fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 });
        resolve(result);
      } catch (error) {
        reject(error);
      }
    });
  });
}

/**
 * Asserts that a run stopped at `file` with a verdict of `kind`, naming `name` unless it is
 * undefined, printed as the last line of its stdout.
 */
function stopped(result, kind, name, file = "test/a.test.ts") {
  const shown = `stdout:\n${result.stdout}\nstderr:\n${result.stderr}`;
  assert.equal(result.status, 1, shown);
  assert.equal(result.verdict.kind, kind, shown);
  assert.equal(result.verdict.file, file, shown);
  if (name !== undefined) assert.equal(result.verdict.test, name, shown);
  assert.match(result.last, /^mutation-stop: /, shown);
  assert.deepEqual(result.left, [], "the failure records are removed");
}

test("run-tests prints the verdict of each way a test file can stop", { skip, concurrency: true }, async (t) => {
  await Promise.all([
    t.test("every file passes: no verdict, exit 0", async () => {
      const r = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("passes too", () => {});' });
      assert.equal(r.status, 0, r.stderr);
      assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
      assert.match(r.stdout, /✔ passes too \([0-9.]+ms\)/, "spec still reports to stdout");
      assert.deepEqual(r.left, []);
    }),
    t.test("an assertion fails: assertion, and the files after it do not run", async () => {
      const r = await run({
        "a.test.ts": 'test("fails", () => { assert.equal(1, 2); });',
        "b.test.ts": 'import fs from "node:fs";\nfs.writeFileSync("b-ran", "");\ntest("passes", () => {});',
      });
      stopped(r, "assertion", "fails");
      assert.ok(!r.held.includes("b-ran"));
    }),
    t.test("a file passes and the next one fails: the verdict names the failing file from its own records", async () => {
      const r = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("fails in b", () => { assert.equal(1, 2); });' });
      stopped(r, "assertion", "fails in b", "test/b.test.ts");
      assert.match(r.stdout, /✔ passes \([0-9.]+ms\)/);
    }),
    t.test("an asynchronous test never settles: test-time", async () => {
      stopped(await run({ "a.test.ts": 'test("never settles", async () => { await new Promise(() => {}); });' }), "test-time", "never settles");
    }),
    t.test("an assertion fails after a test ran past the test bound: test-time, the failure not counted", async () => {
      const r = await run({ "a.test.ts": 'test("never settles", async () => { await new Promise(() => {}); });\ntest("fails after", () => { assert.ok(false); });' });
      stopped(r, "test-time", "never settles");
      assert.match(r.stdout, /✖ fails after/);
    }),
    t.test("a test runs past the test bound, then the next one loops: file-time, naming the first", async () => {
      // The loop starts after a wait, which lets the reporter write the first test's record.
      const r = await run({
        "a.test.ts": 'test("never settles", async () => { await new Promise(() => {}); });\ntest("loops", async () => { await new Promise((r) => setTimeout(r, 100)); for (;;) {} });',
      });
      stopped(r, "file-time", "never settles");
      assert.match(r.stderr, /✖ test\/a\.test\.ts stopped after 9 s/);
    }),
    t.test("an assertion fails, then a test outlives both bounds: assertion", async () => {
      const r = await run({ "a.test.ts": 'test("fails", () => { assert.ok(false); });\ntest("waits", async () => { await new Promise(() => setInterval(() => {}, 1000)); });' });
      stopped(r, "assertion", "fails");
      assert.match(r.stderr, /✖ test\/a\.test\.ts stopped after 9 s: a test did not return/);
    }),
    t.test("an assertion fails, then a synchronous test loops: file-time, the records lost", async () => {
      const r = await run({ "a.test.ts": 'test("fails", () => { assert.ok(false); });\ntest("loops", () => { for (;;) {} });' });
      stopped(r, "file-time", null);
      assert.match(r.stderr, /✖ test\/a\.test\.ts stopped after 9 s/);
    }),
    t.test("a test exits the process: unclassified", async () => {
      stopped(await run({ "a.test.ts": 'test("exits", () => { process.exit(3); });' }), "unclassified", null);
    }),
    t.test("a test allocates without end: heap, from the abort and V8's line, before the file bound", { skip: process.platform === "win32" ? "Node aborts by exit status 134 on Windows, which no heap stop reads" : false }, async () => {
      // At scale 1 the file bound is 30 s, beside the other tests' loops that hold the runner's cores.
      const r = await run({ "a.test.ts": 'const keep = [];\ntest("allocates", () => { for (;;) keep.push(new Array(131072).fill(0.5)); });' }, { env: { MUTATION_BOUND_SCALE: "1" } });
      stopped(r, "heap", null);
      assert.match(r.stderr, /^FATAL ERROR: .*Allocation failed - JavaScript heap out of memory$/m, "the file's stderr is passed on");
      assert.match(r.stderr, /✖ test\/a\.test\.ts aborted on its heap, capped at 1024 MiB/);
      assert.doesNotMatch(r.stderr, /stopped after/);
    }),
    t.test("a process that aborts without V8's line: unclassified", async () => {
      // At scale 1 the file bound is 30 s, so an abort that a crash handler slows, where core dumps
      // are on, still ends well before it.
      const r = await run({ "a.test.ts": 'test("aborts", () => { process.abort(); });' }, { env: { MUTATION_BOUND_SCALE: "1" } });
      stopped(r, "unclassified", null);
    }),
    t.test("a test that writes V8's line and exits: unclassified", async () => {
      const r = await run({
        "a.test.ts": 'test("pretends", () => { process.stderr.write("FATAL ERROR: Reached heap limit Allocation failed - JavaScript heap out of memory\\n"); process.exit(134); });',
      });
      stopped(r, "unclassified", null);
      assert.match(r.stderr, /^FATAL ERROR: Reached heap limit/m);
    }),
    t.test("a hook throws: unclassified, since a hook's failure may be its timeout", async () => {
      // A file-level `after` hook that throws leaves the file passing, so `before` it is.
      stopped(await run({ "a.test.ts": 'before(() => { throw new Error("setup"); });\ntest("set up", () => {});' }), "unclassified", "set up");
    }),
    t.test("an error is thrown after its test ended: unclassified", async () => {
      const r = await run({
        "a.test.ts": 'test("returns", () => { setTimeout(() => { throw new Error("late"); }, 10); });\ntest("waits", async () => { await new Promise((r) => setTimeout(r, 200)); });',
      });
      stopped(r, "unclassified", null);
    }),
    t.test("a module throws while it loads: assertion, naming the file", async () => {
      const r = await run({ "a.test.ts": 'throw new Error("load");' });
      stopped(r, "assertion");
      assert.equal(path.resolve(r.root, r.verdict.test), path.resolve(r.root, "test/a.test.ts"));
    }),
  ]);
});

test("run-tests records each file's time in a dry run and bounds a mutant run's files by it, under the deadline", { skip, concurrency: true }, async (t) => {
  // A file whose dry-run time times the factor is twice the file floor: its bound is that, not the floor.
  const slow = (total) => formatDryRun(new Map([["test/a.test.ts", (2 * 30000) / timeouts.factor]]), total);
  const loops = { "a.test.ts": 'test("loops", () => { for (;;) {} });' };
  await Promise.all([
    t.test("a dry run that passes records every file's time and its own", async () => {
      const r = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("passes too", () => {});' }, { capture: true });
      assert.equal(r.status, 0, r.stderr);
      assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
      const dry = parseDryRun(r.recorded, ["test/a.test.ts", "test/b.test.ts"]);
      assert.ok(dry.files.get("test/a.test.ts") > 0 && dry.files.get("test/b.test.ts") > 0);
      assert.ok(dry.total >= dry.files.get("test/a.test.ts") + dry.files.get("test/b.test.ts"), r.recorded);
      const heap = JSON.parse(r.recorded).heap;
      assert.deepEqual(Object.keys(heap).sort(), ["test/a.test.ts", "test/b.test.ts"], r.recorded);
      assert.ok(Object.values(heap).every((bytes) => Number.isSafeInteger(bytes) && bytes > 0), r.recorded);
      assert.deepEqual(
        r.held.filter((f) => f.startsWith("dry-run")),
        ["dry-run.json"],
        "the record is written whole, through a renamed temporary file",
      );
    }),
    t.test("a dry run that records takes the floors at a scale of at least 4", async () => {
      // At 0.1 the floors are 1.5 s a test and 3 s a file, which the test below outlasts.
      const r = await run({ "a.test.ts": 'test("waits", async () => { await new Promise((r) => setTimeout(r, 2000)); });' }, { capture: true, env: { MUTATION_BOUND_SCALE: "0.1" } });
      assert.equal(r.status, 0, r.stderr);
      assert.ok(parseDryRun(r.recorded, ["test/a.test.ts"]).files.get("test/a.test.ts") >= 2000, r.recorded);
    }),
    t.test("every test file runs with its old generation capped, in a dry run and in a mutant run", async () => {
      // V8's limit is the cap plus the young generation it sizes from the cap.
      const capped = {
        "a.test.ts": `import v8 from "node:v8";\ntest("capped", () => { const limit = v8.getHeapStatistics().heap_size_limit / 2 ** 20; assert.ok(limit > ${HEAP_CAP_MB} && limit <= ${HEAP_CAP_MB + HEAP_OVERHEAD_MB / 2}, String(limit)); });`,
      };
      const dryRun = await run(capped, { capture: true });
      assert.equal(dryRun.status, 0, dryRun.stderr);
      const mutantRun = await run(capped, { record: formatDryRun(new Map([["test/a.test.ts", 100]]), 100), env: { __STRYKER_ACTIVE_MUTANT__: "7" } });
      assert.equal(mutantRun.status, 0, mutantRun.stderr);
    }),
    t.test("a dry run refuses a file whose heap peaks above the cap over its room, and records nothing", async () => {
      // 320 arrays of 2^17 doubles, 1 MiB each, live until the process ends: above 256 MiB, far below the cap.
      const holds = { "a.test.ts": 'const keep = [];\ntest("holds", () => { for (let i = 0; i < 320; i++) keep.push(new Array(131072).fill(0.5)); });' };
      const r = await run(holds, { capture: true });
      assert.equal(r.status, 2, r.stderr);
      assert.match(r.stderr, /run-tests: test\/a\.test\.ts held [0-9.]+ MiB in its old generation at its peak in the dry run, above 256\.0 MiB, the heap cap of 1024 MiB over 4/);
      assert.equal(r.recorded, undefined);
      assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
      assert.deepEqual(r.left, []);
      const byHand = await run(holds);
      assert.equal(byHand.status, 0, "only the dry run that records measures the peak");
    }),
    t.test("a dry run refuses a file whose heap peak it cannot read", async () => {
      // A process that exits in a test ends before its reporters do: the heap reporter writes nothing.
      const r = await run({ "a.test.ts": 'test("exits", () => { process.exit(0); });' }, { capture: true });
      assert.equal(r.status, 2, r.stderr);
      assert.match(r.stderr, /run-tests: the dry run read no heap peak of test\/a\.test\.ts/);
      assert.equal(r.recorded, undefined);
    }),
    t.test("a dry run that fails records nothing", async () => {
      const r = await run({ "a.test.ts": 'test("fails", () => { assert.equal(1, 2); });' }, { capture: true });
      stopped(r, "assertion", "fails");
      assert.equal(r.recorded, undefined);
    }),
    t.test("a mutant run bounds a file by its factor times its dry-run time, above the floor", async () => {
      const r = await run(loops, { record: slow(20000), env: { __STRYKER_ACTIVE_MUTANT__: "7", MUTATION_BOUND_SCALE: "0.1" } });
      stopped(r, "file-time", null);
      assert.match(r.stderr, /✖ test\/a\.test\.ts stopped after 6 s: a test did not return/, "0.1 × 60 s, where the floor alone gives 3 s");
    }),
    t.test("the command's deadline cuts a file's bound short", async () => {
      const r = await run(loops, { record: slow(0), env: { __STRYKER_ACTIVE_MUTANT__: "7" } });
      stopped(r, "file-time", null);
      const after = /✖ test\/a\.test\.ts stopped after ([0-9.]+) s, at the command's deadline: a test did not return/.exec(r.stderr);
      assert.ok(after, r.stderr);
      // Stryker's fixed part at 0.3, less the margin, less the time before the file started.
      assert.ok(Number(after[1]) <= (Math.ceil(0.3 * timeouts.ms) - 5000) / 1000, after[1]);
    }),
    t.test("with less than a second left before the deadline, a file is not started and the deadline stops it", async () => {
      const r = await run({ "a.test.ts": 'test("passes", () => {});' }, { record: formatDryRun(new Map([["test/a.test.ts", 100]]), 0), env: { __STRYKER_ACTIVE_MUTANT__: "7", MUTATION_BOUND_SCALE: "0.05" } });
      stopped(r, "file-time", null);
      assert.match(r.stderr, /✖ test\/a\.test\.ts not started: 0 ms were left before the command's deadline/);
      assert.doesNotMatch(r.stdout, /✔ passes/);
    }),
    t.test("a mutant run with a ratio record appends one line, whether it stops or passes", async () => {
      // a's dry-run time gives it a relative bound, the factor times 2 s above the test floor; b's does not.
      const two = formatDryRun(new Map([["test/a.test.ts", 2000], ["test/b.test.ts", 400]]), 2400, { factor: timeouts.factor, scale: 0.3 });
      const env = { __STRYKER_ACTIVE_MUTANT__: "7" };
      const stops = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("fails", () => { assert.equal(1, 2); });' }, { record: two, ratios: true, env });
      stopped(stops, "assertion", "fails", "test/b.test.ts");
      const [line, ...rest] = stops.ratioText.split("\n").filter(Boolean);
      assert.deepEqual(rest, []);
      const read = JSON.parse(line);
      assert.equal(read.passed, 1);
      assert.equal(read.file, "test/a.test.ts");
      assert.ok(read.max > 0 && read.elapsed > 0, line);
      const passes = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("passes too", () => {});' }, { record: two, ratios: true, env });
      assert.equal(passes.status, 0, passes.stderr);
      assert.equal(JSON.parse(passes.ratioText).passed, 2);
      const dryRun = await run({ "a.test.ts": 'test("passes", () => {});', "b.test.ts": 'test("passes too", () => {});' }, { capture: true, ratios: true });
      assert.equal(dryRun.ratioText, undefined, "a dry run appends nothing");
    }),
    t.test("a mutant run with a verdict record appends its verdict there with its mutant's id, before it prints it; a run that passes or a dry run appends nothing", async () => {
      const env = { __STRYKER_ACTIVE_MUTANT__: "7" };
      const record = formatDryRun(new Map([["test/a.test.ts", 100]]), 100);
      const stops = await run({ "a.test.ts": 'test("fails", () => { assert.equal(1, 2); });' }, { record, verdicts: true, env });
      stopped(stops, "assertion", "fails");
      const read = readVerdictRecord(stops.verdictText);
      assert.deepEqual(read.problems, []);
      assert.deepEqual([...read.verdicts], [["7", [stops.last]]], "the line it prints last");
      const passes = await run({ "a.test.ts": 'test("passes", () => {});' }, { record, verdicts: true, env });
      assert.equal(passes.status, 0, passes.stderr);
      assert.equal(passes.verdictText, undefined);
      const dryRun = await run({ "a.test.ts": 'test("fails", () => { assert.equal(1, 2); });' }, { verdicts: true });
      stopped(dryRun, "assertion", "fails");
      assert.equal(dryRun.verdictText, undefined, "only a mutant run appends");
    }),
    t.test("a mutant run without a record takes the floors, as a run by hand does", async () => {
      const r = await run(loops, { env: { __STRYKER_ACTIVE_MUTANT__: "7", MUTATION_BOUND_SCALE: "0.1" } });
      stopped(r, "file-time", null);
      assert.match(r.stderr, /✖ test\/a\.test\.ts stopped after 3 s: a test did not return/);
    }),
  ]);
});

test("run-tests refuses what a verdict cannot state, with exit 2 and no verdict", { skip, concurrency: true }, async (t) => {
  await Promise.all([
    ...["abc", "0", "-1", "Infinity", "101", "1e7"].map((scale) =>
      t.test(`MUTATION_BOUND_SCALE=${scale}`, async () => {
        const r = await run({ "a.test.ts": 'test("passes", () => {});' }, { env: { MUTATION_BOUND_SCALE: scale } });
        assert.equal(r.status, 2, r.stderr);
        assert.match(r.stderr, /MUTATION_BOUND_SCALE must be a number above 0 and at most 100/);
        assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
      }),
    ),
    t.test("a test file whose path holds a space", async () => {
      const r = await run({ "a b.test.ts": 'test("passes", () => {});' });
      assert.equal(r.status, 2, r.stderr);
      assert.match(r.stderr, /a stop verdict cannot name "test\/a b\.test\.ts"/);
      assert.doesNotMatch(r.stdout, /mutation-stop:/);
    }),
    t.test("--limits prints the scaled floors, the factor, and Stryker's timeout settings at the scale", async () => {
      const r = await run({}, { args: ["--limits"], env: { MUTATION_BOUND_SCALE: "2" } });
      assert.equal(r.status, 0, r.stderr);
      assert.equal(r.stdout, `test_ms=30000\nfile_ms=60000\nfactor=${timeouts.factor}\ntimeout_factor=${2 * timeouts.factor}\ntimeout_ms=${2 * timeouts.ms}\n`);
    }),
    ...[
      ["is missing", undefined, /the dry-run record .* cannot bound this mutant run: ENOENT/],
      ["is not JSON", "{", /cannot bound this mutant run: .*JSON/],
      ["names another test file", formatDryRun(new Map([["test/b.test.ts", 100]]), 100), /names other test files than the command runs \(missing \["test\/a\.test\.ts"\], extra \["test\/b\.test\.ts"\]\)/],
    ].map(([what, record, why]) =>
      t.test(`a mutant run whose dry-run record ${what}`, async () => {
        const r = await run({ "a.test.ts": 'test("passes", () => {});' }, { record, capture: record === undefined, env: { __STRYKER_ACTIVE_MUTANT__: "7" } });
        assert.equal(r.status, 2, r.stderr);
        assert.match(r.stderr, why);
        assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
      }),
    ),
  ]);
});

test("run-tests refuses a Node whose failure records were not measured, with exit 2 and no verdict", { skip: supported ? "this Node was measured" : false }, async () => {
  const r = await run({ "a.test.ts": 'test("fails", () => { assert.equal(1, 2); });' });
  assert.equal(r.status, 2, r.stderr);
  assert.match(r.stderr, /a stop verdict needs Node 24 with --test-isolation, the majors its failure records were measured on/);
  assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
});

test("a mutant run starts its files only when its own deadline plus the margin ends by its shard's deadline", { skip, concurrency: true }, async (t) => {
  const record = formatDryRun(new Map([["test/a.test.ts", 100]]), 100);
  const passes = { "a.test.ts": 'test("passes", () => {});' };
  const env = (deadline) => ({ __STRYKER_ACTIVE_MUTANT__: "7", MUTATION_RUN_DEADLINE: deadline });
  await Promise.all([
    t.test("a deadline already past runs nothing and stops on budget, in the record too", async () => {
      const r = await run(passes, { record, verdicts: true, env: env(String(Date.now() - 1000)) });
      assert.equal(r.status, 1, r.stderr);
      assert.equal(r.last, "mutation-stop: budget - -");
      assert.deepEqual(r.verdict, { kind: "budget", file: "-", test: null });
      assert.match(r.stderr, /✖ not started: this mutant run's deadline plus the margin, [0-9]+ s, would end after its shard's deadline, 0 s from now/);
      assert.doesNotMatch(r.stdout, /✔ passes/);
      assert.deepEqual([...readVerdictRecord(r.verdictText).verdicts], [["7", ["mutation-stop: budget - -"]]]);
      assert.deepEqual(r.left, [], "nothing was started, so nothing is left");
    }),
    t.test("a deadline just short of the run's own deadline plus the margin runs nothing either", async () => {
      // At scale 0.3 that sum is the factor times 100 ms at that scale, plus Stryker's fixed part.
      const stryker = strykerTimeouts(timeouts, 0.3);
      const r = await run(passes, { record, env: env(String(Date.now() + commandDeadline(stryker, 100) + DEADLINE_MARGIN_MS - 2000)) });
      assert.equal(r.verdict.kind, "budget", r.stderr);
    }),
    t.test("a deadline far enough ahead runs the files as without one", async () => {
      const r = await run(passes, { record, env: env(String(Date.now() + 30 * 60000)) });
      assert.equal(r.status, 0, r.stderr);
      assert.match(r.stdout, /✔ passes/);
    }),
    ...[
      ["is no number", "soon"],
      ["is fractional", `${Date.now() + 60000}.5`],
      ["lies more than 360 minutes ahead", String(Date.now() + 361 * 60000)],
      ["is negative", "-5"],
    ].map(([what, deadline]) =>
      t.test(`a deadline that ${what} is refused, in a mutant run and in the dry run`, async () => {
        for (const options of [{ record, env: env(deadline) }, { capture: true, env: { MUTATION_RUN_DEADLINE: deadline } }]) {
          const r = await run(passes, options);
          assert.equal(r.status, 2, r.stderr);
          assert.match(r.stderr, /MUTATION_RUN_DEADLINE must be a whole number of milliseconds since the epoch, at most 360 minutes ahead/);
          assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
        }
      }),
    ),
    t.test("a deadline in a mutant run without a dry-run record is refused", async () => {
      const r = await run(passes, { env: env(String(Date.now() + 30 * 60000)) });
      assert.equal(r.status, 2, r.stderr);
      assert.match(r.stderr, /MUTATION_RUN_DEADLINE is set, but this mutant run has no dry-run record/);
      assert.doesNotMatch(`${r.stdout}${r.stderr}`, /mutation-stop:/);
    }),
    t.test("the dry run checks no deadline beyond its form", async () => {
      const r = await run(passes, { capture: true, env: { MUTATION_RUN_DEADLINE: String(Date.now() - 1000) } });
      assert.equal(r.status, 0, r.stderr);
    }),
  ]);
});

// The test files run-tests leaves out, since they can kill no mutant: those that check the text of
// src/ (READS_SRC_TEXT), which in Stryker's sandbox is the instrumented copy, the same for every
// mutant, and on which their checks fail; and those that run no code of src/ (REACHES_NO_SRC).
const REPO = fileURLToPath(new URL("../../", import.meta.url));
const leftOut = () => {
  const r = spawnSync(process.execPath, [RUN_TESTS, "--left-out"], { cwd: REPO, encoding: "utf8", env: { ...process.env, MUTATION_BOUND_SCALE: "1" } });
  assert.equal(r.status, 0, r.stderr);
  return JSON.parse(r.stdout);
};

/**
 * Test files that stay in the run although their imports do not show that they run code of src/, each
 * with the route by which they do: a process or a worker of its own, node:vm, or a loader that is not
 * an import. No file is one today.
 */
const RUNS_SRC_OTHERWISE = new Map([]);

/** The modules outside the repository that a test file may import and still be apart from src/: none of them imports it. */
const APART_FROM_SRC = new Set([
  "@spec-family/spec-graph",
  "node:assert/strict",
  "node:child_process",
  "node:crypto",
  "node:fs",
  "node:os",
  "node:path",
  "node:test",
  "node:url",
  "node:util",
  "node:vm",
  "typescript",
]);

/**
 * Where a module's imports lead, followed through every module of the repository: "src" when one
 * leads to a module of src/, "apart" when all are followed and none does, and "unknown" otherwise.
 * `read` gives a file's text by its path from the root, or undefined. Only a .ts module it can read,
 * a .json file and a module of APART_FROM_SRC are followed: a computed import(), an import equals,
 * node:module, a .cjs helper, an address of another scheme and a package not listed are not. What a
 * file runs by another route than an import it does not see; src-marks.mjs, which the plan job runs,
 * looks for that.
 */
function importsLeadTo(file, read) {
  const seen = new Set();
  const todo = [file];
  let answer = "apart";
  for (let at; (at = todo.pop()) !== undefined; ) {
    if (seen.has(at)) continue;
    seen.add(at);
    if (at.startsWith("src/")) return "src";
    if (at.endsWith(".json")) continue;
    const text = at.endsWith(".ts") ? read(at) : undefined;
    if (text === undefined) {
      answer = "unknown";
      continue;
    }
    const follow = (specifier) => {
      if (!specifier || !ts.isStringLiteralLike(specifier)) answer = "unknown";
      else if (/^\.\.?\//.test(specifier.text)) todo.push(path.posix.join(path.posix.dirname(at), specifier.text));
      else if (!APART_FROM_SRC.has(specifier.text)) answer = "unknown";
    };
    const visit = (node) => {
      if ((ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) && node.moduleSpecifier) follow(node.moduleSpecifier);
      else if (ts.isImportEqualsDeclaration(node)) answer = "unknown";
      else if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword) follow(node.arguments[0]);
      ts.forEachChild(node, visit);
    };
    visit(ts.createSourceFile(at, text, ts.ScriptTarget.Latest));
  }
  return answer;
}

test("a test file's imports lead to src/ through any module, and one that cannot be followed is unknown, never apart", () => {
  const files = {
    "src/a.ts": "",
    "test/helper.ts": 'export * from "./deeper.ts";',
    "test/deeper.ts": 'import type { A } from "../src/a.ts";',
    "test/loop.ts": 'import "./loop.ts"; import "node:fs"; import ts from "typescript"; import x from "./x.json" with { type: "json" };',
    "test/x.json": "{}",
    "test/plain.cjs": "",
  };
  const lead = (text) => importsLeadTo("test/t.test.ts", (f) => (f === "test/t.test.ts" ? text : files[f]));
  for (const text of [
    'import { a } from "../src/a.ts";',
    'import "./helper.ts";',
    'export { a } from "./helper.ts";',
    'const load = () => import("./helper.ts");',
    'import "a-package-not-listed"; import "./helper.ts"; import "./gone.ts";',
  ])
    assert.equal(lead(text), "src", text);
  for (const text of [
    "const load = (m) => import(m);",
    'import "./gone.ts";',
    'import { createRequire } from "node:module";',
    'import module from "module";',
    'import x = require("./x.cjs");',
    'import "#src/a.ts";',
    'import "file:///src/a.ts";',
    'import "data:text/javascript,0";',
    'import "/src/a.ts";',
    'import "./plain.cjs";',
    'import { Worker } from "node:worker_threads";',
    'import "fs";',
    'import "a-package-not-listed"; import "./loop.ts";',
  ])
    assert.equal(lead(text), "unknown", text);
  for (const text of ["", 'import "./loop.ts";', 'const s = `import "../src/a.ts"`; // import "../src/a.ts"', 'import "../scripts/../test/loop.ts";']) assert.equal(lead(text), "apart", text);
});

test("run-tests leaves out exactly the test files that build a TypeScript program, which read the text of src/, and those that run no code of src/", () => {
  const { READS_SRC_TEXT, REACHES_NO_SRC, ...rest } = leftOut();
  assert.deepEqual(rest, {});
  // By each file's text, never by its name: every test file whose text holds a call of createProgram
  // checks the text of src/ through that program, and every other one whose imports are apart from
  // src/ runs none of it, unless RUNS_SRC_OTHERWISE names it.
  const read = (file) => {
    try {
      return fs.readFileSync(path.join(REPO, file), "utf8");
    } catch {
      return undefined;
    }
  };
  const all = fs
    .readdirSync(path.join(REPO, "test"))
    .filter((f) => f.endsWith(".test.ts"))
    .map((f) => `test/${f}`)
    .sort();
  const reading = all.filter((f) => /\bcreateProgram\s*\(/.test(read(f)));
  const others = all.filter((f) => !reading.includes(f));
  const lead = (answer) => others.filter((f) => importsLeadTo(f, read) === answer);
  const apart = lead("apart");
  const unknown = lead("unknown");
  assert.ok(reading.length > 0 && apart.length > 0);
  assert.deepEqual(READS_SRC_TEXT, reading, "READS_SRC_TEXT of run-tests.mjs names the test files whose text holds a call of createProgram, in order");
  for (const file of RUNS_SRC_OTHERWISE.keys()) assert.ok(apart.includes(file) || unknown.includes(file), `${file} is in RUNS_SRC_OTHERWISE, but its imports lead to src/, or it is gone`);
  assert.deepEqual(
    unknown.filter((f) => !RUNS_SRC_OTHERWISE.has(f)),
    [],
    "a test file imports what this test cannot follow and nothing that leads to src/: write the import so that it can be followed (a .ts module, by a literal), add a module from outside the repository to APART_FROM_SRC if it imports nothing of src/, or, if the file runs code of src/ by it, add the file to RUNS_SRC_OTHERWISE with that route",
  );
  assert.deepEqual(
    REACHES_NO_SRC,
    apart.filter((f) => !RUNS_SRC_OTHERWISE.has(f)),
    "a test file whose imports are apart from src/ goes on one list, in order: on REACHES_NO_SRC of run-tests.mjs if it runs no code of src/ in any way, a process it starts included, or, if it does so by another route than an import, on RUNS_SRC_OTHERWISE of this file with that route; no other file is on either",
  );
});

test("run-tests runs every other test file, in its dry run and in a mutant run, and records only those", { skip }, async () => {
  const listed = Object.values(leftOut()).flat();
  const files = { "a.test.ts": 'test("passes", () => {});', "z.test.ts": 'test("passes too", () => {});' };
  for (const file of listed) files[path.posix.basename(file)] = 'test("is left out", () => { assert.fail("a file left out ran"); });';
  const dry = await run(files, { capture: true });
  assert.equal(dry.status, 0, `${dry.stdout}\n${dry.stderr}`);
  assert.doesNotMatch(dry.stdout, /is left out/);
  assert.match(dry.stdout, /✔ passes too/);
  const ran = ["test/a.test.ts", "test/z.test.ts"];
  assert.deepEqual(Object.keys(JSON.parse(dry.recorded).files).sort(), ran, "the record names the files run, and nothing else is left out");
  assert.deepEqual([...parseDryRun(dry.recorded, ran).files.keys()].sort(), ran);
  // A mutant run reads that record as naming exactly the files it runs.
  const mutant = await run(files, { record: dry.recorded, env: { __STRYKER_ACTIVE_MUTANT__: "7" } });
  assert.equal(mutant.status, 0, `${mutant.stdout}\n${mutant.stderr}`);
  assert.doesNotMatch(mutant.stdout, /is left out/);
});
