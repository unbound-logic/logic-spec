// Tests of the mutation report (scripts/mutation/report.mjs) and its gate (--gate), the diff gate of
// a pull request: a diff that holds an unexplained survivor or a Timeout fails the gate, a diff whose
// mutants are all killed or ignored with a reason passes it, and so does a diff that holds no mutant;
// a run that does not stand fails it as it fails the report. Without --gate the report fails on none
// of the outcomes. A Killed mutant counts as killed on its test command's `assertion` stop verdict;
// a kill that rests on elapsed time alone counts by its shard's rerun, by each row of a closed
// table, and one the rerun leaves unconfirmed fails the run, named by a precise equivalence comment
// or not; the rerun's report must hold exactly the selected kills and the mutants placed with them.
// Every run writes stops.json and summary.json, whose digest closes the log, with a status digest
// that a kill confirmed in the first pass or in its rerun leaves the same. The shards' margins, from
// the records their test commands left, are printed and only warned of.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { BUDGET_STOP, CAUGHT_KINDS, RERUN_KINDS, SHARD_IGNORE_REASON, STOP_KINDS, UNRUN_KINDS, formatDryRun, formatStopVerdict, formatVerdictRecord, mutantKey, parseTimeLeft, readTimeouts, readVerdictRecord, stopOf } from "./lib.mjs";
import { parseSummary } from "../scheduled-alarm.ts";

const REPORT = fileURLToPath(new URL("./report.mjs", import.meta.url));
/** The configured timeout factor, which a rerun's dry-run record must name. */
const FACTOR = readTimeouts(fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8")).factor;
/** The dry-run record of a rerun at `scale` with `factor`. */
const rerunRecord = (scale = 4, factor = FACTOR) => formatDryRun(new Map([["test/a.test.ts", 200]]), 200, { factor, scale });

/** A planned mutant of src/a.ts on `line`, dealt to `shard`. */
const planned = (line, replacement = "false", shard = 0) => ({ file: "src/a.ts", sl: line, sc: 4, el: line, ec: 9, mutator: "BooleanLiteral", replacement, shard });

/** The stops.json of a run that judged no mutant. */
const noStops = {
  kinds: ["assertion", "heap", "test-time", "file-time", "unclassified", "budget", "no-verdict"],
  all: { assertion: 0, heap: 0, "test-time": 0, "file-time": 0, unclassified: 0, budget: 0, "no-verdict": 0 },
  shards: [],
  rerunShards: [],
  reruns: [],
  unconfirmed: [],
  heapKills: [],
  margins: [],
};

/** The output of the test command that stopped with a verdict of `kind`, as Stryker's statusReason holds it. */
const output = (kind) =>
  `✔ passes (1.2ms)\n✖ fails (2.3ms)\n  AssertionError: 1 !== 2\n\n${formatStopVerdict({ kind, file: "test/a.test.ts", test: ["file-time", "unclassified", "heap"].includes(kind) ? null : "fails" })}\n`;

/**
 * That mutant as a Stryker report gives it, with `status` and `reason` as its statusReason: by
 * default, a Killed mutant's test command stopped on an assertion; null leaves it out.
 */
const reported = (m, status, id, reason) => ({
  id: String(id),
  mutatorName: m.mutator,
  replacement: m.replacement,
  location: { start: { line: m.sl, column: m.sc + 1 }, end: { line: m.el, column: m.ec + 1 } },
  status,
  ...(reason === null ? {} : { statusReason: reason ?? (status === "Killed" ? output("assertion") : undefined) }),
});

/** The SHA-256 of the sorted lines `<mutant key>\t<status>`, as summary.json's statusDigest. */
const digestOf = (list) =>
  crypto
    .createHash("sha256")
    .update(list.map(([m, status]) => `${mutantKey(m)}\t${status}`).sort().join("\n"))
    .digest("hex");

/**
 * Runs the report on a plan of `mutants`, each paired with the status its shard's first pass reports
 * for it (null: the shard does not report it), optionally its statusReason, and optionally its
 * rerun, [status, reason, shard]: the rerun report of `shard`, by default the mutant's own, then lists
 * it with that status and statusReason. A shard's rerun report is written when a pair puts a mutant
 * in it, beside a mutant its ignorer left Ignored, which the report skips, with the rerun's dry-run
 * record at the plan's rerun scale. Each Stryker run leaves an empty verdict record, so that each
 * stop is read from its output. `records` maps a shard to the files its test commands left, by
 * name under the shard's directory, null removing one. Returns the exit code,
 * summary, output, stops.json and summary.json; the run's directory is then removed.
 */
function run(pairs, { gate, ignored = [], equivalent = [], planResult = "success", shardsResult, strykerResult, scope = "diff", records = {} } = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-report-"));
  const plan = path.join(root, "plan");
  const reports = path.join(root, "reports");
  const out = path.join(root, "out");
  fs.mkdirSync(plan);
  const mutants = pairs.map(([m]) => m);
  const shards = mutants.length === 0 ? 0 : Math.max(...mutants.map((m) => m.shard)) + 1;
  fs.writeFileSync(
    path.join(plan, "plan.json"),
    JSON.stringify({
      scope,
      described: "the mutants that span a line of src/ changed since origin/main",
      base: "origin/main",
      head: "0123456789abcdef0123456789abcdef01234567",
      boundScale: 1,
      confirmScale: 4,
      shards,
      mutants,
      ignored,
      equivalent,
    }),
  );
  for (let k = 0; k < shards; k += 1) {
    const dir = path.join(reports, `mutation-shard-${k}`);
    fs.mkdirSync(dir, { recursive: true });
    const listed = pairs.filter(([m, status]) => m.shard === k && status !== null).map(([m, status, reason], n) => reported(m, status, n, reason));
    fs.writeFileSync(path.join(dir, "mutation.json"), JSON.stringify({ files: { "src/a.ts": { language: "typescript", source: "", mutants: listed } } }));
    fs.writeFileSync(path.join(dir, "verdicts.jsonl"), "");
    const reran = pairs.filter(([m, , , r]) => r !== undefined && (r[2] ?? m.shard) === k).map(([m, , , [status, reason]], n) => reported(m, status, `c${n}`, reason));
    if (reran.length > 0) {
      fs.mkdirSync(path.join(dir, "confirm"));
      const placed = [...reran, reported(planned(999), "Ignored", "c-ignored", SHARD_IGNORE_REASON)];
      fs.writeFileSync(path.join(dir, "confirm", "mutation.json"), JSON.stringify({ files: { "src/a.ts": { language: "typescript", source: "", mutants: placed } } }));
      fs.writeFileSync(path.join(dir, "confirm", "dry-run.json"), rerunRecord());
      fs.writeFileSync(path.join(dir, "confirm", "verdicts.jsonl"), "");
    }
    for (const [name, text] of Object.entries(records[k] ?? {})) {
      fs.mkdirSync(path.dirname(path.join(dir, name)), { recursive: true });
      if (text === null) fs.rmSync(path.join(dir, name), { force: true });
      else fs.writeFileSync(path.join(dir, name), text);
    }
  }
  const args = [REPORT, "--plan", plan, "--reports", reports, "--out", out, "--plan-result", planResult];
  args.push("--shards-result", shardsResult ?? (mutants.length === 0 ? "skipped" : "success"));
  if (strykerResult !== undefined) args.push("--stryker-result", strykerResult);
  if (gate) args.push("--gate");
  const result = spawnSync(process.execPath, args, { encoding: "utf8" });
  const stops = path.join(out, "stops.json");
  const json = path.join(out, "summary.json");
  const outcome = {
    status: result.status,
    summary: fs.readFileSync(path.join(out, "summary.md"), "utf8"),
    stdout: result.stdout,
    stderr: result.stderr,
    stops: fs.existsSync(stops) ? JSON.parse(fs.readFileSync(stops, "utf8")) : undefined,
    json: fs.existsSync(json) ? JSON.parse(fs.readFileSync(json, "utf8")) : undefined,
  };
  if (outcome.json !== undefined) {
    // The alarm of the scheduled full run reads every summary.json this report writes.
    const read = parseSummary(fs.readFileSync(json, "utf8"));
    assert.ok(read.ok, `the alarm reads summary.json: ${read.ok ? "" : read.why}`);
  }
  fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 });
  return outcome;
}

test("the gate fails on an unexplained survivor in the diff, and names it; the report alone does not", () => {
  const pairs = [
    [planned(3), "Killed"],
    [planned(5), "Survived"],
  ];
  const gate = run(pairs, { gate: true });
  assert.equal(gate.status, 1);
  assert.match(gate.summary, /src\/a\.ts:5:5 BooleanLiteral → false/);
  assert.match(gate.summary, /\*\*The gate fails: 1 unexplained survivor\(s\)\.\*\*/);
  assert.match(gate.stderr, /::error::the mutation gate fails: 1 unexplained survivor\(s\)/);
  assert.equal(run(pairs, { gate: false }).status, 0);
});

test("the gate fails on a Timeout in the diff and on a mutant no test covers", () => {
  const timeout = run([[planned(3), "Timeout"]], { gate: true });
  assert.equal(timeout.status, 1);
  assert.match(timeout.summary, /The gate fails: 1 Timeout\(s\)/);
  const uncovered = run([[planned(3), "NoCoverage"]], { gate: true });
  assert.equal(uncovered.status, 1);
  assert.match(uncovered.summary, /NoCoverage src\/a\.ts:3:5/);
  assert.equal(run([[planned(3), "Timeout"]], { gate: false }).status, 0);
});

test("the gate passes a diff whose mutants are killed or ignored with a reason, and lists the reasons", () => {
  const disabled = { ...planned(7), reason: "Ignored by a disable comment: the guard is unreachable." };
  const named = planned(9, "true");
  const result = run(
    [
      [planned(3), "Killed"],
      [named, "Survived"],
    ],
    { gate: true, ignored: [disabled], equivalent: [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:8" }] },
  );
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /\*\*The gate passes\.\*\*/);
  assert.match(result.summary, /src\/a\.ts:7:5 BooleanLiteral → false\n {4}Ignored by a disable comment: the guard is unreachable\./);
  assert.match(result.summary, /src\/a\.ts:9:5 BooleanLiteral → true\n {4}mutation-equivalent: the branch is guarded above\./);
});

test("the gate passes a diff that holds no mutant", () => {
  const result = run([], { gate: true });
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /Nothing to mutate/);
  assert.match(result.summary, /\*\*The gate passes\.\*\*/);
  assert.deepEqual(result.stops, noStops, "stops.json is written, with nothing counted");
});

test("the gate fails and says so when Stryker itself cannot start, whatever the scope holds", () => {
  // The plan job fails at its dry run, so the plan's result is a failure too.
  const failed = run([], { gate: true, planResult: "failure", strykerResult: "failed" });
  assert.equal(failed.status, 1);
  assert.match(failed.summary, /### Problems\n\n- Stryker itself cannot start: the plan job's dry run, which runs no mutant, failed/);
  assert.match(failed.summary, /The gate fails: the run does not stand/);
  // The problem stands on its own, even beside a plan that succeeded.
  const alone = run([], { gate: true, strykerResult: "failed" });
  assert.equal(alone.status, 1);
  assert.match(alone.summary, /Stryker itself cannot start/);
  // A dry run that started, or a run without the result, adds nothing.
  for (const strykerResult of ["started", ""]) {
    const started = run([], { gate: true, strykerResult });
    assert.equal(started.status, 0, started.summary);
    assert.doesNotMatch(started.summary, /Stryker itself/);
  }
});

test("the gate fails when the run does not stand: a failed plan, a failed shard, a missing mutant", () => {
  const plan = run([], { gate: true, planResult: "failure" });
  assert.equal(plan.status, 1);
  assert.match(plan.summary, /The gate fails: the run does not stand/);
  assert.deepEqual(plan.stops, noStops, "stops.json is written, with nothing counted");
  assert.equal(run([[planned(3), "Killed"]], { gate: true, shardsResult: "failure" }).status, 1);
  assert.equal(run([[planned(3), "Killed"]], { gate: true, shardsResult: "cancelled" }).status, 1);
  const missing = run(
    [
      [planned(3), "Killed"],
      [planned(5), null],
    ],
    { gate: true },
  );
  assert.equal(missing.status, 1);
  assert.match(missing.summary, /src\/a\.ts:5:4-5:9 BooleanLiteral "false" in shard 0: expected 1 more time\(s\)/);
  assert.match(missing.summary, /The gate fails: the run does not stand/);
});

test("a kill that rests on elapsed time alone counts by its rerun: a failure or a second stop on time confirms it, and a rerun that survives, times out or errs passes that on", () => {
  const pairs = [
    [planned(3), "Killed"],
    [planned(5), "Killed", output("file-time"), ["Killed"]],
    [planned(7), "Killed", output("test-time"), ["Killed", output("test-time")]],
    [planned(9), "Killed", output("unclassified"), ["Killed"]],
    [planned(11), "Killed", output("file-time"), ["Killed", output("test-time")]],
    [planned(13), "Killed", output("test-time"), ["Survived"]],
    [planned(15), "Killed", output("file-time"), ["NoCoverage"]],
    [planned(17), "Killed", output("test-time"), ["Timeout"]],
    [planned(19), "Killed", output("file-time"), ["CompileError"]],
  ];
  const report = run(pairs, { scope: "full" });
  assert.equal(report.status, 0, report.summary);
  assert.match(report.summary, /\| \*\*All\*\* \| 75\.00% \| 62\.50% \| 5 \| 0 \| 1 \| 1 \| 1 \| 0 \| 1 \| 2 \|/);
  assert.match(
    report.summary,
    /### Reruns of the kills that rest on elapsed time alone\n\n.*\n.*\n\| 0 \| 8 \| 2 \| 0 \| 2 \| 2 \| 1 \| 1 \| 0 \| 0 \|\n\| \*\*All\*\* \| 8 \| 2 \| 0 \| 2 \| 2 \| 1 \| 1 \| 0 \| 0 \|\n\n.* 4 times wider, at scale 4:/,
  );
  assert.match(
    report.summary,
    /### Kills confirmed by time alone\n\n```text\nsrc\/a\.ts:7:5 BooleanLiteral → false {2}\[test-time, test\/a\.test\.ts, "fails"; then test-time, test\/a\.test\.ts, "fails" in the rerun; shard 0\]\nsrc\/a\.ts:11:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts; then test-time, test\/a\.test\.ts, "fails" in the rerun; shard 0\]\n```/,
  );
  assert.match(report.summary, /### Unconfirmed kills, which fail the run\n\nNone\./);
  assert.doesNotMatch(report.summary, /### Problems/);
  // The kills by stop verdict stay as the first pass stopped them.
  assert.deepEqual(report.stops.all, { assertion: 1, heap: 0, "test-time": 3, "file-time": 4, unclassified: 1, budget: 0, "no-verdict": 0 });
  assert.deepEqual(
    report.stops.reruns.map((r) => [r.mutant.split(" ")[0], r.outcome, r.status]),
    [
      ["src/a.ts:5:5", "assertion", "Killed"],
      ["src/a.ts:7:5", "time", "Killed"],
      ["src/a.ts:9:5", "assertion", "Killed"],
      ["src/a.ts:11:5", "time", "Killed"],
      ["src/a.ts:13:5", "survived", "Survived"],
      ["src/a.ts:15:5", "survived", "NoCoverage"],
      ["src/a.ts:17:5", "timeouts", "Timeout"],
      ["src/a.ts:19:5", "errors", "CompileError"],
    ],
  );
  assert.deepEqual(report.stops.reruns[1].first, { kind: "test-time", file: "test/a.test.ts", test: "fails" });
  assert.deepEqual(report.stops.reruns[1].rerun, { status: "Killed", stop: { kind: "test-time", file: "test/a.test.ts", test: "fails" } });
  assert.deepEqual(report.stops.reruns[4].rerun, { status: "Survived", stop: null });
  assert.deepEqual(report.json.confirmation, { scale: 4, limit: 64, rerun: 8, assertion: 2, heap: 0, time: 2, survived: 2, timeouts: 1, errors: 1, unconfirmed: 0, over: 0 });
  assert.equal(report.json.boundScale, 1);
  assert.deepEqual(report.json.unconfirmed, []);
  assert.deepEqual(
    report.json.unexplained.map((m) => [m.line, m.status]),
    [
      [13, "Survived"],
      [15, "NoCoverage"],
    ],
  );
  // The gate refuses the survivors and the Timeout the reruns found, and annotates nothing.
  const gate = run(pairs, { gate: true });
  assert.equal(gate.status, 1);
  assert.match(gate.summary, /\*\*The gate fails: 2 unexplained survivor\(s\) and 1 Timeout\(s\)\.\*\*/);
  assert.match(gate.summary, /### Unexplained survivors in the diff since origin\/main\n\n```text\nsrc\/a\.ts:13:5 BooleanLiteral → false\nNoCoverage src\/a\.ts:15:5 BooleanLiteral → false\n```/);
  assert.doesNotMatch(gate.stderr, /::warning/);
});

test("a kill its rerun does not confirm stays Unconfirmed, with the reason, and the run does not stand", () => {
  const pairs = [
    [planned(3), "Killed"],
    [planned(5), "Killed", output("unclassified"), ["Killed", output("file-time")]],
    [planned(7), "Killed", output("test-time"), ["Killed", output("unclassified")]],
    [planned(9), "Killed", output("file-time"), ["Killed", null]],
    [planned(11), "Killed", output("unclassified"), ["Weird"]],
    [planned(13), "Killed", output("test-time"), ["Ignored", SHARD_IGNORE_REASON]],
    [planned(15), "Killed", output("file-time")],
  ];
  for (const gate of [false, true]) {
    const result = run(pairs, { gate, scope: "full" });
    assert.equal(result.status, 1, result.summary);
    assert.equal(result.json.stands, false);
    assert.deepEqual(
      result.json.unconfirmed.map((m) => [m.line, m.why]),
      [
        [5, "stopped unclassified, then on file-time in the rerun: one stop on time is not two"],
        [7, "the rerun stopped unclassified, after a stop on test-time"],
        [9, "the rerun left no stop verdict"],
        [11, 'the rerun reports it "Weird"'],
        [13, "not rerun: its shard's rerun report does not hold it"],
        [15, "not rerun: its shard's rerun report does not hold it"],
      ],
    );
    assert.deepEqual(result.json.confirmation, { scale: 4, limit: 64, rerun: 6, assertion: 0, heap: 0, time: 0, survived: 0, timeouts: 0, errors: 0, unconfirmed: 6, over: 0 });
    const problems = result.json.problems;
    assert.equal(problems.length, 4, problems.join("\n"));
    assert.equal(problems[0], 'src/a.ts:13:4-13:9 BooleanLiteral "false" in the rerun of shard 0: expected 1 more time(s)');
    assert.equal(problems[1], 'src/a.ts:15:4-15:9 BooleanLiteral "false" in the rerun of shard 0: expected 1 more time(s)');
    assert.match(problems[2], /^src\/a\.ts:9:5 BooleanLiteral → false in shard 0 is Killed in its rerun, but its test command left no stop verdict: run-tests did not stop as designed\./);
    assert.match(problems[3], /^6 kill\(s\) stay unconfirmed: /);
    assert.match(result.summary, /\| \*\*All\*\* \| 100\.00% \| 14\.29% \| 1 \| 6 \| 0 \| 0 \| 0 \| 0 \| 0 \| 0 \|/);
    assert.match(result.summary, /src\/a\.ts:5:5 BooleanLiteral → false {2}\[unclassified, test\/a\.test\.ts; stopped unclassified, then on file-time in the rerun: one stop on time is not two; shard 0\]/);
    assert.equal(result.stops.reruns[2].rerun.stop.kind, "no-verdict");
    assert.deepEqual(
      result.stops.unconfirmed.map((u) => [u.kind, u.why]),
      result.json.unconfirmed.map((m, i) => [["unclassified", "test-time", "file-time", "unclassified", "test-time", "file-time"][i], m.why]),
    );
    if (gate) assert.match(result.summary, /The gate fails: the run does not stand/);
    assert.doesNotMatch(result.stderr, /::warning/);
    // The log names each unconfirmed kill and each problem before its last line, the digest.
    const log = result.stderr.trimEnd().split("\n");
    assert.ok(log.includes("unconfirmed: src/a.ts:5:5 BooleanLiteral → false  [unclassified, test/a.test.ts; stopped unclassified, then on file-time in the rerun: one stop on time is not two; shard 0]"), result.stderr);
    assert.equal(log.filter((l) => l.startsWith("unconfirmed: ")).length, 6);
    assert.deepEqual(
      log.filter((l) => l.startsWith("problem: ")),
      problems.map((p) => `problem: ${p}`),
    );
    assert.match(log.at(-1), /^summary\.json: /);
  }
});

test("a shard that left no report of its rerun leaves each kill it was to rerun Unconfirmed, and past 100 the summary leaves the rest to stops.json", () => {
  const one = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed", output("file-time")],
    ],
    { scope: "full" },
  );
  assert.equal(one.status, 1);
  assert.match(one.summary, /- shard 0 left no report of its rerun, which was to confirm 1 kill\(s\) that rest on elapsed time alone/);
  assert.deepEqual(
    one.json.unconfirmed.map((u) => u.why),
    ["not rerun: its shard's rerun report does not hold it"],
  );
  assert.equal(one.json.problems.length, 2, "the missing report, and the kill it leaves unconfirmed");
  const many = run(
    Array.from({ length: 101 }, (_, n) => [planned(n + 1), "Killed", output("file-time")]),
    { gate: true },
  );
  assert.equal(many.status, 1);
  assert.match(many.summary, /which was to confirm 64 kill\(s\)/);
  assert.match(many.summary, /src\/a\.ts:100:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts; not rerun: past its shard's limit of 64 reruns; shard 0\]\n… and 1 more, in stops\.json\n```/);
  assert.doesNotMatch(many.summary, /src\/a\.ts:101:5/);
  assert.equal(many.stops.unconfirmed.length, 101);
  assert.equal(many.stops.unconfirmed[100].mutant, "src/a.ts:101:5 BooleanLiteral → false");
  assert.deepEqual([many.json.confirmation.rerun, many.json.confirmation.unconfirmed, many.json.confirmation.over], [64, 64, 37]);
  const log = many.stderr.split("\n");
  assert.equal(log.filter((l) => l.startsWith("unconfirmed: src/a.ts:")).length, 50, "the log names 50 unconfirmed kills");
  assert.ok(log.includes("unconfirmed: … and 51 more, in stops.json"), many.stderr);
  assert.doesNotMatch(many.stderr, /::warning/);
});

test("a shard reruns at most 64 kills, those a comment names first, and the rest stay Unconfirmed", () => {
  const named = planned(66, "true");
  const equivalent = [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:65" }];
  const pairs = [
    ...Array.from({ length: 63 }, (_, n) => [planned(n + 1), "Killed", output("test-time"), ["Killed"]]),
    [planned(64), "Killed", output("test-time")],
    [planned(65), "Killed", output("file-time")],
    [named, "Killed", output("file-time"), ["Survived"]],
  ];
  const result = run(pairs, { scope: "full", equivalent });
  assert.equal(result.status, 1);
  assert.deepEqual(result.json.confirmation, { scale: 4, limit: 64, rerun: 64, assertion: 63, heap: 0, time: 0, survived: 1, timeouts: 0, errors: 0, unconfirmed: 0, over: 2 });
  assert.deepEqual(
    result.json.unconfirmed.map((m) => [m.line, m.why]),
    [
      [64, "not rerun: past its shard's limit of 64 reruns"],
      [65, "not rerun: past its shard's limit of 64 reruns"],
    ],
  );
  assert.equal(result.json.outcomes.Ignored, 1, "the named mutant survived its rerun");
  assert.equal(result.json.problems.length, 1, result.json.problems.join("\n"));
  assert.match(result.json.problems[0], /^2 kill\(s\) stay unconfirmed/);
  assert.match(result.summary, /\| 0 \| 64 \| 63 \| 0 \| 0 \| 1 \| 0 \| 0 \| 0 \| 2 \|/);
  assert.deepEqual(
    result.stops.reruns.filter((r) => r.outcome === "over").map((r) => r.key),
    ['src/a.ts:64:4-64:9 BooleanLiteral "false"', 'src/a.ts:65:4-65:9 BooleanLiteral "false"'],
  );
});

test("the rerun's report holds exactly the selected kills and the mutants placed with them, whose outcomes stay their own", () => {
  const time = planned(3, "false");
  const beside = planned(3, "true");
  const elsewhere = planned(3, "null", 1);
  const base = [
    [time, "Killed", output("file-time"), ["Killed"]],
    [beside, "Survived", undefined, ["Killed"]],
    [elsewhere, "Killed", undefined, ["Survived", undefined, 0]],
  ];
  const ok = run(base, { scope: "full" });
  assert.equal(ok.status, 0, ok.summary);
  assert.deepEqual(ok.json.problems, []);
  assert.deepEqual([ok.json.outcomes.Killed, ok.json.outcomes.Survived], [2, 1], "each extra keeps its own first pass's outcome");
  assert.equal(ok.json.confirmation.rerun, 1);
  const lacking = run([base[0], [beside, "Survived"], base[2]], { scope: "full" });
  assert.equal(lacking.status, 1);
  assert.deepEqual(lacking.json.problems, ['src/a.ts:3:4-3:9 BooleanLiteral "true" in the rerun of shard 0: expected 1 more time(s)']);
  const more = run([...base, [planned(5), "Killed", undefined, ["Killed"]]], { scope: "full" });
  assert.equal(more.status, 1);
  assert.deepEqual(more.json.problems, ['src/a.ts:5:4-5:9 BooleanLiteral "false" in the rerun of shard 0: found 1 more time(s) than expected']);
  // A shard with nothing to rerun needs no rerun report, and one it left anyway must hold nothing.
  const stray = run([[planned(3), "Killed", undefined, ["Killed"]]], { scope: "full" });
  assert.deepEqual(stray.json.problems, ['src/a.ts:3:4-3:9 BooleanLiteral "false" in the rerun of shard 0: found 1 more time(s) than expected']);
});

test("kills are counted by stop verdict in each shard, and their reruns by outcome", () => {
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed", output("file-time"), ["Killed"]],
      [planned(7, "false", 1), "Killed", output("test-time"), ["Killed"]],
      [planned(9, "false", 1), "Survived"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /### Kills by stop verdict\n\n.*\n.*\n\| 0 \| 1 \| 0 \| 0 \| 1 \| 0 \| 0 \| 0 \|\n\| 1 \| 0 \| 0 \| 1 \| 0 \| 0 \| 0 \| 0 \|\n\| \*\*All\*\* \| 1 \| 0 \| 1 \| 1 \| 0 \| 0 \| 0 \|/);
  assert.deepEqual(result.stops.shards, [
    { shard: 0, assertion: 1, heap: 0, "test-time": 0, "file-time": 1, unclassified: 0, budget: 0, "no-verdict": 0 },
    { shard: 1, assertion: 0, heap: 0, "test-time": 1, "file-time": 0, unclassified: 0, budget: 0, "no-verdict": 0 },
  ]);
  assert.deepEqual(
    result.stops.reruns.map((r) => [r.key, r.shard, r.outcome]),
    [
      ['src/a.ts:5:4-5:9 BooleanLiteral "false"', 0, "assertion"],
      ['src/a.ts:7:4-7:9 BooleanLiteral "false"', 1, "assertion"],
    ],
  );
  assert.deepEqual(
    result.stops.rerunShards.map((s) => [s.shard, s.rerun, s.assertion]),
    [
      [0, 1, 1],
      [1, 1, 1],
    ],
  );
});

test("a Timeout, Survived or NoCoverage mutant keeps its status whatever verdict its output holds", () => {
  const result = run(
    [
      [planned(3), "Timeout", output("assertion")],
      [planned(5), "Survived", output("assertion")],
      [planned(7), "NoCoverage", output("file-time")],
      [planned(9), "Timeout", "mutation-stop: assertion\n"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /\| \*\*All\*\* \| 50\.00% \| 0\.00% \| 0 \| 0 \| 2 \| 1 \| 1 \| 0 \| 0 \| 2 \|/);
  assert.deepEqual(result.stops.all, noStops.all);
  assert.deepEqual([result.stops.unconfirmed, result.stops.reruns], [[], []]);
  assert.doesNotMatch(result.summary, /### Problems/);
});

test("an unconfirmed kill counts against Killed only, and a kill that survives its rerun against both scores", () => {
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed", output("file-time"), ["Killed", output("unclassified")]],
      [planned(7), "Killed", output("file-time"), ["Survived"]],
      [planned(9), "Survived"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 1, result.summary);
  assert.match(result.summary, /\| \*\*All\*\* \| 50\.00% \| 25\.00% \| 1 \| 1 \| 0 \| 2 \| 0 \| 0 \| 0 \| 2 \|/);
  // A full run lists its survivors in survivors.txt, and its unconfirmed kills in the summary.
  assert.match(result.summary, /### Unconfirmed kills, which fail the run\n\n```text\nsrc\/a\.ts:5:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts; the rerun stopped unclassified, after a stop on file-time; shard 0\]\n```/);
});

test("a kill on an exhausted heap counts as caught in either pass, without a rerun of its own, and is listed apart, in the log too", () => {
  const result = run(
    [
      [planned(3), "Killed", output("heap")],
      [planned(5), "Killed", output("file-time"), ["Killed", output("heap")]],
      [planned(7), "Killed", output("unclassified"), ["Killed", output("heap")]],
      [planned(9), "Killed"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 0, result.summary);
  assert.equal(result.json.stands, true);
  assert.equal(result.json.outcomes.Killed, 4);
  assert.equal(result.json.heap, 1);
  assert.deepEqual(result.json.confirmation, { scale: 4, limit: 64, rerun: 2, assertion: 0, heap: 2, time: 0, survived: 0, timeouts: 0, errors: 0, unconfirmed: 0, over: 0 });
  assert.deepEqual(result.stops.all, { assertion: 1, heap: 1, "test-time": 0, "file-time": 1, unclassified: 1, budget: 0, "no-verdict": 0 });
  assert.deepEqual(
    result.stops.reruns.map((r) => [r.mutant.split(" ")[0], r.outcome, r.status]),
    [
      ["src/a.ts:5:5", "heap", "Killed"],
      ["src/a.ts:7:5", "heap", "Killed"],
    ],
  );
  assert.deepEqual(
    result.stops.heapKills.map((k) => [k.mutant.split(" ")[0], k.pass, k.file]),
    [
      ["src/a.ts:3:5", "first", "test/a.test.ts"],
      ["src/a.ts:5:5", "rerun", "test/a.test.ts"],
      ["src/a.ts:7:5", "rerun", "test/a.test.ts"],
    ],
  );
  assert.match(
    result.summary,
    /### Kills by an exhausted heap\n\n```text\nsrc\/a\.ts:3:5 BooleanLiteral → false {2}\[heap, test\/a\.test\.ts; shard 0\]\nsrc\/a\.ts:5:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts; then heap, test\/a\.test\.ts in the rerun; shard 0\]\nsrc\/a\.ts:7:5 BooleanLiteral → false {2}\[unclassified, test\/a\.test\.ts; then heap, test\/a\.test\.ts in the rerun; shard 0\]\n```/,
  );
  assert.match(result.summary, /### Kills confirmed by time alone\n\nNone\./);
  const digest = JSON.parse(result.stderr.trimEnd().split("\n").at(-1).slice("summary.json: ".length));
  assert.equal(digest.heapKills, 3);
  assert.equal(digest.confirmedTime, 0);
  assert.deepEqual(
    result.stderr.split("\n").filter((l) => l.startsWith("heap kill: ")),
    [
      "heap kill: src/a.ts:3:5 BooleanLiteral → false  [heap, test/a.test.ts; shard 0]",
      "heap kill: src/a.ts:5:5 BooleanLiteral → false  [file-time, test/a.test.ts; then heap, test/a.test.ts in the rerun; shard 0]",
      "heap kill: src/a.ts:7:5 BooleanLiteral → false  [unclassified, test/a.test.ts; then heap, test/a.test.ts in the rerun; shard 0]",
    ],
  );
  // The log names 50 of them at most, and says how many more stops.json holds.
  const many = run(Array.from({ length: 51 }, (_, n) => [planned(n + 1), "Killed", output("heap")]), { scope: "full" });
  assert.equal(many.status, 0, many.summary);
  assert.equal(many.stops.heapKills.length, 51);
  const log = many.stderr.split("\n");
  assert.equal(log.filter((l) => l.startsWith("heap kill: src/a.ts:")).length, 50, "the log names 50 heap kills");
  assert.ok(log.includes("heap kill: … and 1 more, in stops.json"), many.stderr);
  assert.doesNotMatch(many.stderr, /heap kill: src\/a\.ts:51:5/);
  // A named mutant that its heap stops refutes its comment.
  const equivalent = [{ ...planned(3), comment: "src/a.ts:2", reason: "only a log line" }];
  const named = run([[planned(3), "Killed", output("heap")]], { gate: true, equivalent });
  assert.equal(named.status, 1);
  assert.match(named.summary, /and the run reports it Killed, by an exhausted heap: the comment's reason does not hold/);
});

test("the outcome after a rerun has a row for every first stop it reruns and every way its rerun can end, and every stop kind counts at once, is rerun or ran no test", () => {
  assert.deepEqual([...CAUGHT_KINDS, ...RERUN_KINDS, ...UNRUN_KINDS].sort(), [...STOP_KINDS].sort(), "the three lists part the stop kinds, each kind in one");
  const carried = ["Survived", "NoCoverage", "Timeout", "CompileError", "RuntimeError", "Pending"];
  // Each way a rerun can end: a Killed rerun with each kind of verdict or none, each status passed
  // on, another status, and none.
  const ends = [...STOP_KINDS, "no verdict", ...carried, "Weird", "missing"];
  /** What a rerun that ends so gives after a first stop of `first`: [status, outcome or why]. */
  const expected = (first, end) => {
    if (end === "assertion" || end === "heap") return ["Killed", end];
    if (end === "test-time" || end === "file-time") return first === "unclassified" ? ["Unconfirmed", `stopped unclassified, then on ${end} in the rerun: one stop on time is not two`] : ["Killed", "time"];
    if (end === "unclassified") return ["Unconfirmed", first === "unclassified" ? "the rerun stopped unclassified too" : `the rerun stopped unclassified, after a stop on ${first}`];
    if (end === "budget") return ["Unconfirmed", "not rerun: its shard's deadline came before this rerun could end"];
    if (end === "no verdict") return ["Unconfirmed", "the rerun left no stop verdict"];
    if (carried.includes(end)) return [end, null];
    if (end === "Weird") return ["Unconfirmed", 'the rerun reports it "Weird"'];
    if (end === "missing") return ["Unconfirmed", "not rerun: its shard's rerun report does not hold it"];
    return undefined;
  };
  const cases = RERUN_KINDS.flatMap((first) => ends.map((end) => ({ first, end })));
  for (const { first, end } of cases) assert.ok(expected(first, end), `a row for ${first}, then ${end}`);
  const pairs = cases.map(({ first, end }, i) => {
    const m = planned(3 + 2 * i);
    if (end === "missing") return [m, "Killed", output(first)];
    const rerun = STOP_KINDS.includes(end) ? ["Killed", output(end)] : end === "no verdict" ? ["Killed", null] : [end];
    return [m, "Killed", output(first), rerun];
  });
  const result = run(pairs, { scope: "full" });
  const reruns = new Map(result.stops.reruns.map((r) => [r.key, r]));
  const why = new Map(result.json.unconfirmed.map((u) => [u.line, u.why]));
  cases.forEach(({ first, end }, i) => {
    const m = planned(3 + 2 * i);
    const [status, detail] = expected(first, end);
    const r = reruns.get(mutantKey(m));
    assert.equal(r?.status, status, `${first}, then ${end}`);
    if (status === "Killed") assert.equal(r.outcome, detail, `${first}, then ${end}`);
    if (status === "Unconfirmed") assert.equal(why.get(m.sl), detail, `${first}, then ${end}`);
  });
});

test("a rerun that stops unclassified says what the first stop was", () => {
  const result = run(
    [
      [planned(3), "Killed", output("unclassified"), ["Killed", output("unclassified")]],
      [planned(5), "Killed", output("file-time"), ["Killed", output("unclassified")]],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 1, result.summary);
  assert.deepEqual(
    result.json.unconfirmed.map((m) => [m.line, m.why]),
    [
      [3, "the rerun stopped unclassified too"],
      [5, "the rerun stopped unclassified, after a stop on file-time"],
    ],
  );
});

test("a Killed mutant whose output holds no verdict, several or a malformed one fails the run, and the problem quotes the output", () => {
  const verdict = formatStopVerdict({ kind: "assertion", file: "test/a.test.ts", test: "fails" });
  const cases = [
    [null, /left no stop verdict/],
    ["", /left no stop verdict/],
    ["✖ fails (2ms)\n", /left no stop verdict/],
    [`${verdict}\n${verdict}\n`, /left 2 stop verdicts/],
    ["mutation-stop: assertion test/a.test.ts\n", /left a malformed stop verdict: "mutation-stop: assertion test\/a\.test\.ts"/],
    // Stryker joins the pieces it read with a line break, wherever a piece ends.
    [`✖ fails\n${verdict.slice(0, 30)}\n${verdict.slice(30)}\n`, /left a malformed stop verdict/],
  ];
  for (const [reason, problem] of cases) {
    for (const gate of [true, false]) {
      const result = run([[planned(3), "Killed", reason]], { gate });
      assert.equal(result.status, 1, result.summary);
      assert.match(result.summary, /### Problems\n\n- src\/a\.ts:3:5 BooleanLiteral → false in shard 0 is Killed, but its test command left /);
      assert.match(result.summary, problem);
      assert.match(result.summary, /run-tests did not stop as designed, so the kill is not counted\. Its output ends: "/);
      assert.match(result.summary, /\| \*\*All\*\* \| 100\.00% \| 0\.00% \| 0 \| 1 \|/);
      assert.equal(result.stops.all["no-verdict"], 1);
      assert.deepEqual(result.stops.reruns, [], "a kill without a verdict is not rerun");
      if (gate) assert.match(result.summary, /The gate fails: the run does not stand/);
    }
  }
});

test("a named mutant counts by its rerun as any other: a survivor stays Ignored, a confirmed kill refutes its comment, and an unconfirmed one is listed with it", () => {
  const named = planned(9, "true");
  const equivalent = [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:8" }];
  for (const kind of ["file-time", "test-time", "unclassified"]) {
    const gate = run([[named, "Killed", output(kind), ["Survived"]]], { gate: true, equivalent });
    assert.equal(gate.status, 0, gate.summary);
    assert.match(gate.summary, /\*\*The gate passes\.\*\*/);
    assert.match(gate.summary, /\| \*\*All\*\* \| n\/a \| n\/a \| 0 \| 0 \| 0 \| 0 \| 0 \| 1 \| 0 \| 0 \|/);
    assert.match(gate.summary, /src\/a\.ts:9:5 BooleanLiteral → true\n {4}mutation-equivalent: the branch is guarded above\./);
  }
  const loop = run([[named, "Killed", output("test-time"), ["Killed", output("file-time")]]], { gate: true, equivalent });
  assert.equal(loop.status, 1);
  assert.match(loop.summary, /and the run reports it Killed, by time confirmed in its rerun: the comment's reason does not hold/);
  assert.deepEqual(
    loop.json.refuted.map((m) => m.comment),
    ["src/a.ts:8"],
  );
  const open = run([[named, "Killed", output("test-time"), ["Killed", output("unclassified")]]], { gate: true, equivalent });
  assert.equal(open.status, 1);
  assert.match(open.summary, /src\/a\.ts:9:5 BooleanLiteral → true {2}\[test-time, test\/a\.test\.ts, "fails"; the rerun stopped unclassified, after a stop on test-time; shard 0; named at src\/a\.ts:8\]/);
  assert.equal(open.stops.unconfirmed[0].named, true);
  assert.deepEqual(open.json.refuted, []);
  const caught = run([[named, "Killed"]], { gate: true, equivalent });
  assert.equal(caught.status, 1);
  assert.match(caught.summary, /and the run reports it Killed: the comment's reason does not hold/);
  const lost = run([[named, "Killed", null]], { gate: true, equivalent });
  assert.equal(lost.status, 1);
  assert.equal(lost.json.problems.length, 2, "the missing verdict, and the kill it leaves unconfirmed");
  assert.deepEqual(lost.json.refuted, []);
});

test("every run writes summary.json: the plan's scope, the counts, each unexplained survivor and Timeout as new, and the status digest", () => {
  const result = run([
    [planned(3), "Killed"],
    [planned(5), "Survived"],
    [planned(7), "NoCoverage"],
    [planned(9), "Timeout"],
    [planned(11), "Killed", output("file-time"), ["Killed", output("test-time")]],
  ]);
  assert.equal(result.status, 0, result.summary);
  const json = result.json;
  assert.equal(json.format, 2);
  assert.equal(json.gate, false);
  assert.deepEqual([json.scope, json.base, json.commit, json.boundScale], ["diff", "origin/main", "0123456789abcdef0123456789abcdef01234567", 1]);
  assert.equal(json.stands, true);
  assert.deepEqual(json.problems, []);
  assert.equal(json.planned, 5);
  const outcomes = { Killed: 2, Unconfirmed: 0, Timeout: 1, Survived: 1, NoCoverage: 1, Ignored: 0, CompileError: 0, RuntimeError: 0, Pending: 0 };
  assert.deepEqual(json.outcomes, outcomes);
  const at = (line, status) => ({ status, file: "src/a.ts", line, column: 5, mutator: "BooleanLiteral", replacement: "false" });
  assert.deepEqual(json.unexplained, [at(5, "Survived"), at(7, "NoCoverage")]);
  assert.deepEqual(json.timeouts, [at(9, "Timeout")]);
  assert.deepEqual([json.refuted, json.unconfirmed], [[], []]);
  assert.deepEqual(json.confirmation, { scale: 4, limit: 64, rerun: 1, assertion: 0, heap: 0, time: 1, survived: 0, timeouts: 0, errors: 0, unconfirmed: 0, over: 0 });
  const digest = digestOf([
    [planned(3), "Killed"],
    [planned(5), "Survived"],
    [planned(7), "NoCoverage"],
    [planned(9), "Timeout"],
    [planned(11), "Killed"],
  ]);
  assert.equal(json.statusDigest, digest);
  // The digest, the last line of stderr, which the workflow's log keeps, says the same; stdout, which
  // the workflow discards, does not carry it.
  const line = { stands: true, scope: "diff", planned: 5, outcomes, unexplained: 2, timeouts: 1, refuted: 0, unconfirmed: 0, rerun: 1, confirmedTime: 1, heapKills: 0, statusDigest: digest };
  assert.ok(result.stderr.endsWith(`summary.json: ${JSON.stringify(line)}\n`), result.stderr);
  assert.doesNotMatch(result.stdout, /summary\.json:/);
  // The gate writes it too, and says so.
  assert.equal(run([[planned(3), "Killed"]], { gate: true }).json.gate, true);
});

test("the status digest is the same whether a mutant's outcome came from the first pass or its rerun, and differs when an outcome does", () => {
  const first = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Survived"],
      [planned(7), "Killed", output("test-time"), ["Killed", output("file-time")]],
    ],
    { scope: "full" },
  );
  const rerun = run(
    [
      [planned(3), "Killed", output("test-time"), ["Killed"]],
      [planned(5), "Killed", output("file-time"), ["Survived"]],
      [planned(7), "Killed", output("file-time"), ["Killed", output("test-time")]],
    ],
    { scope: "full" },
  );
  assert.equal(first.json.statusDigest, rerun.json.statusDigest);
  assert.equal(first.json.statusDigest.length, 64);
  const other = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed"],
      [planned(7), "Killed"],
    ],
    { scope: "full" },
  );
  assert.notEqual(other.json.statusDigest, first.json.statusDigest);
});

test("summary.json counts what a comment explains as known: ignored, not unexplained", () => {
  const disabled = { ...planned(7), reason: "Ignored by a disable comment: the guard is unreachable." };
  const named = planned(9, "true");
  const result = run(
    [
      [planned(3), "Killed"],
      [named, "Survived"],
    ],
    { scope: "full", ignored: [disabled], equivalent: [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:8" }] },
  );
  assert.equal(result.status, 0, result.summary);
  assert.equal(result.json.scope, "full");
  assert.equal(result.json.outcomes.Ignored, 2);
  assert.deepEqual([result.json.unexplained, result.json.timeouts, result.json.refuted], [[], [], []]);
});

test("past 20 problems, the log leaves the rest to summary.json", () => {
  const result = run(Array.from({ length: 25 }, (_, n) => [planned(n + 1), "Killed", null]), { scope: "full" });
  assert.equal(result.json.problems.length, 26, "25 kills without a verdict, and the kills they leave unconfirmed");
  const log = result.stderr.split("\n");
  assert.equal(log.filter((l) => l.startsWith("problem: src/a.ts:")).length, 20);
  assert.ok(log.includes("problem: … and 6 more, in summary.json"), result.stderr);
});

test("summary.json lists a refuted comment, and the run does not stand", () => {
  const named = planned(9, "true");
  const equivalent = [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:8" }];
  for (const status of ["Killed", "Timeout"]) {
    const result = run([[named, status]], { equivalent });
    assert.equal(result.status, 1);
    assert.equal(result.json.stands, false);
    assert.deepEqual(result.json.refuted, [{ status, file: "src/a.ts", line: 9, column: 5, mutator: "BooleanLiteral", replacement: "true", comment: "src/a.ts:8" }]);
    assert.match(result.json.problems[0], /the comment's reason does not hold/);
  }
});

test("summary.json of a run that does not stand or holds no mutant", () => {
  const failed = run([], { planResult: "failure" });
  assert.equal(failed.status, 1);
  assert.equal(failed.json.stands, false);
  assert.deepEqual([failed.json.scope, failed.json.base, failed.json.commit, failed.json.planned, failed.json.boundScale, failed.json.statusDigest], [null, null, null, 0, null, null]);
  assert.deepEqual(failed.json.confirmation, { scale: null, limit: 64, rerun: 0, assertion: 0, heap: 0, time: 0, survived: 0, timeouts: 0, errors: 0, unconfirmed: 0, over: 0 });
  assert.match(failed.json.problems[0], /the plan did not succeed \(failure\)/);
  assert.match(failed.stderr, /summary\.json: \{"stands":false,"scope":null,"planned":0,[^\n]*"statusDigest":null\}\n$/);
  const shard = run([[planned(3), "Killed"]], { shardsResult: "failure" });
  assert.equal(shard.json.stands, false);
  const empty = run([], { ignored: [{ ...planned(7), reason: "Ignored by a disable comment: the guard is unreachable." }] });
  assert.equal(empty.status, 0, empty.summary);
  assert.equal(empty.json.stands, true);
  assert.equal(empty.json.planned, 0);
  assert.equal(empty.json.outcomes.Ignored, 1);
  assert.equal(empty.json.statusDigest, digestOf([]));
});

test("the report prints each run's margins to its summary and log, warns below a margin of 2, and skips a ratio line it cannot read", () => {
  const dry = formatDryRun(new Map([["test/a.test.ts", 200], ["test/differential.test.ts", 13600]]), 40400, { factor: 10, scale: 1 });
  const wide = formatDryRun(new Map([["test/a.test.ts", 200], ["test/differential.test.ts", 13600]]), 40400, { factor: 10, scale: 4 });
  const ratios = ['{"passed":3,"max":2.2,"file":"test/differential.test.ts","elapsed":2.5}', '{"passed":1,"max":1.5,"fi', "garbage", '{"passed":0,"max":null,"file":null,"elapsed":0.1}', ""].join("\n");
  const tight = '{"passed":2,"max":6.2,"file":"test/a.test.ts","elapsed":3}\n';
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5, "true", 1), "Survived"],
      [planned(7, "false", 2), "Killed", output("file-time"), ["Killed"]],
    ],
    {
      records: {
        0: { "dry-run.json": dry, "ratios.jsonl": ratios },
        1: { "dry-run.json": dry, "ratios.jsonl": tight },
        2: { "dry-run.json": "{", "confirm/dry-run.json": wide, "confirm/ratios.jsonl": tight },
      },
    },
  );
  assert.equal(result.status, 0, result.stderr);
  const line0 = "shard 0 first pass: D 40.4 s, slowest test/differential.test.ts 13.6 s -> bound 136.0 s, max t/d 2.2 (test/differential.test.ts), max elapsed/D 2.5, factor 10, scale 1, heap -, 2 run(s), 2 line(s) skipped";
  assert.ok(result.summary.includes(["### Margins", "", "```text", line0, ""].join("\n")), result.summary);
  assert.match(result.summary, /shard 2 first pass: no dry-run record\nshard 2 rerun: D 40\.4 s, slowest test\/differential\.test\.ts 13\.6 s -> bound 544\.0 s, max t\/d 6\.2 \(test\/a\.test\.ts\), max elapsed\/D 3, factor 10, scale 4, heap -, 1 run\(s\)\n```/);
  assert.ok(result.stderr.includes(`margins: ${line0}`), result.stderr);
  assert.match(result.stderr, /::warning title=Ratio record::shard 0, first pass: 2 line\(s\) of the ratio record could not be read and were skipped/);
  assert.match(result.stderr, /::warning title=Mutation margin::shard 1, first pass: a mutant run took 6\.2 times its dry run, more than half the room of its bounds, 10 times \(factor 10 at scale 1\), a margin below 2/);
  assert.doesNotMatch(result.stderr, /title=Mutation margin::shard 0/);
  assert.doesNotMatch(result.stderr, /title=Mutation margin::shard 2/, "the rerun's room is four times wider");
  assert.match(result.stderr.trimEnd().split("\n").at(-1), /^summary\.json: /, "the digest stays the log's last line");
  assert.deepEqual(
    result.stops.margins.map((m) => [m.shard, m.pass, m.runs, m.skipped, m.tight]),
    [
      [0, "first", 2, 2, false],
      [1, "first", 1, 0, true],
      [2, "first", 0, 0, false],
      [2, "rerun", 1, 0, false],
    ],
  );
  // A shard without records, as every other test here has, prints a row that says so and passes.
  assert.match(run([[planned(3), "Killed"]]).summary, /shard 0 first pass: no dry-run record/);
});

test("a rerun whose own dry-run record shows another room than the plan's rerun scale and the configured factor, or none, is a problem, and the run does not stand", () => {
  const pairs = [[planned(3), "Killed", output("file-time"), ["Killed", output("file-time")]]];
  const good = run(pairs, { scope: "full" });
  assert.equal(good.json.stands, true, good.summary);
  assert.equal(good.json.confirmation.time, 1);
  for (const [record, why] of [
    [rerunRecord(1), "ran at scale 1, not the plan's rerun scale 4"],
    [rerunRecord(4, FACTOR + 1), `ran with factor ${FACTOR + 1}, not the configured factor ${FACTOR}`],
    ["{", "left a dry-run record that cannot be read"],
    [null, "left no dry-run record"],
  ]) {
    const r = run(pairs, { scope: "full", records: { 0: { "confirm/dry-run.json": record } } });
    assert.equal(r.status, 1, why);
    assert.equal(r.json.stands, false, why);
    assert.deepEqual(r.json.problems, [`the rerun of shard 0 ${why}, so its stops on time do not show the room a second stop needs`]);
  }
});

test("a Killed mutant's stop is read from its run's verdict record before its output, in the first pass and the rerun", () => {
  const line = (kind) => formatStopVerdict({ kind, file: "test/a.test.ts", test: null });
  const record = (...pairs) => pairs.map(([id, kind]) => formatVerdictRecord(id, line(kind))).join("");
  // Mutant 0's output lost its verdict, as when Stryker settles before reading it; mutant 1's output
  // says assertion, its record file-time; mutant 2 survived, so its line is ignored; the line
  // repeated is one verdict.
  const result = run(
    [
      [planned(3), "Killed", "✖ fails (2ms)\n"],
      [planned(5), "Killed", output("assertion"), ["Killed", "✖ fails (2ms)\n"]],
      [planned(7), "Survived"],
    ],
    { scope: "full", records: { 0: { "verdicts.jsonl": record(["0", "assertion"], ["1", "file-time"], ["1", "file-time"], ["2", "test-time"]), "confirm/verdicts.jsonl": record(["c0", "assertion"]) } } },
  );
  assert.equal(result.status, 0, result.summary);
  assert.deepEqual(result.json.problems, []);
  assert.deepEqual(result.stops.all, { assertion: 1, heap: 0, "test-time": 0, "file-time": 1, unclassified: 0, budget: 0, "no-verdict": 0 });
  assert.equal(result.stops.reruns.length, 1, "the record's file-time selects the rerun");
  assert.equal(result.stops.reruns[0].rerun.stop.kind, "assertion", "and the rerun's record confirms it");
});

test("two distinct verdicts of one mutant in its record are no verdict, and the run does not stand", () => {
  const line = (kind) => formatStopVerdict({ kind, file: "test/a.test.ts", test: null });
  const result = run([[planned(3), "Killed", output("assertion")]], { records: { 0: { "verdicts.jsonl": `${formatVerdictRecord("0", line("assertion"))}${formatVerdictRecord("0", line("file-time"))}` } } });
  assert.equal(result.status, 1, result.summary);
  assert.match(result.summary, /is Killed, but its test command left 2 distinct stop verdicts in its verdict record/);
  assert.equal(result.stops.all["no-verdict"], 1);
});

test("a verdict record missing, a line of one that does not read, and an id that names no mutant of its run are problems", () => {
  const line = formatStopVerdict({ kind: "assertion", file: "test/a.test.ts", test: null });
  const cases = [
    [{ 0: { "verdicts.jsonl": null } }, [[planned(3), "Killed"]], /the first pass of shard 0 left no verdict record, so the stops of its kills rest on their output alone/],
    [{ 0: { "verdicts.jsonl": `{"mutant":"0","verdict":"mutation-st\n` } }, [[planned(3), "Killed"]], /the verdict record of the first pass of shard 0: line 1 does not read as a verdict/],
    [{ 0: { "verdicts.jsonl": formatVerdictRecord("0", line).trimEnd() } }, [[planned(3), "Killed"]], /the verdict record of the first pass of shard 0: its last line has no line break/],
    [{ 0: { "verdicts.jsonl": formatVerdictRecord("9", line) } }, [[planned(3), "Killed"]], /the verdict record of the first pass of shard 0 names 1 mutant id\(s\) that its report does not hold: "9"/],
    [{ 0: { "confirm/verdicts.jsonl": null } }, [[planned(3), "Killed", output("file-time"), ["Killed", output("assertion")]]], /the rerun of shard 0 left no verdict record/],
    [{ 0: { "confirm/verdicts.jsonl": formatVerdictRecord("0", line) } }, [[planned(3), "Killed", output("file-time"), ["Killed", output("assertion")]]], /the verdict record of the rerun of shard 0 names 1 mutant id\(s\) that its report does not hold: "0"/],
  ];
  for (const [records, pairs, problem] of cases) {
    const result = run(pairs, { records });
    assert.equal(result.status, 1, result.summary);
    assert.match(result.summary, problem);
  }
  // A shard with no kill to confirm ran no rerun, and was to leave no rerun record.
  const none = run([[planned(3), "Killed"]], {});
  assert.equal(none.status, 0, none.summary);
});

test("a verdict record reads only lines of { mutant, verdict } with one verdict, each line ended by a line break", () => {
  const line = formatStopVerdict({ kind: "heap", file: "test/a.test.ts", test: null });
  assert.equal(formatVerdictRecord("4", line), `{"mutant":"4","verdict":${JSON.stringify(line)}}\n`);
  for (const bad of [["", line], [4, line], ["4", "no verdict"], ["4", `${line}\n${line}`]]) assert.throws(() => formatVerdictRecord(...bad), JSON.stringify(bad));
  assert.deepEqual(readVerdictRecord(""), { verdicts: new Map(), problems: [] });
  const twice = readVerdictRecord(`${formatVerdictRecord("4", line)}${formatVerdictRecord("4", line)}`);
  assert.deepEqual([...twice.verdicts], [["4", [line]]]);
  const unread = [
    "\n",
    "null\n",
    "[]\n",
    `{"mutant":"4"}\n`,
    `{"mutant":"","verdict":${JSON.stringify(line)}}\n`,
    `{"mutant":4,"verdict":${JSON.stringify(line)}}\n`,
    `{"mutant":"4","verdict":${JSON.stringify(line)},"extra":1}\n`,
    `{"mutant":"4","verdict":"mutation-stop: heap test/a.test.ts"}\n`,
    `{"mutant":"4","verdict":${JSON.stringify(`${line}\n${line}`)}}\n`,
  ];
  for (const text of unread) {
    const r = readVerdictRecord(text);
    assert.equal(r.verdicts.size, 0, JSON.stringify(text));
    assert.match(r.problems[0], /^line 1 does not read as a verdict/, JSON.stringify(text));
  }
  assert.deepEqual(stopOf({ id: "4", reason: "" }, twice.verdicts), { kind: "heap", file: "test/a.test.ts", test: null });
  assert.deepEqual(stopOf({ id: "5", reason: `${line}\n` }, twice.verdicts), { kind: "heap", file: "test/a.test.ts", test: null }, "no line for it: its output decides");
  assert.deepEqual(stopOf({ id: "5", reason: "" }, twice.verdicts), { problem: "no stop verdict" });
});

test("a mutant run its shard's deadline left unstarted stays Unconfirmed, is never rerun, and each such shard is a problem with the count", () => {
  const budget = `${formatStopVerdict(BUDGET_STOP)}\n`;
  assert.equal(budget, "mutation-stop: budget - -\n");
  const result = run(
    [
      [planned(3), "Killed", budget],
      [planned(5), "Killed", output("file-time"), ["Killed", budget]],
      [planned(7), "Killed", output("assertion")],
      [planned(9, "false", 1), "Killed", budget],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 1, result.summary);
  assert.deepEqual(
    result.json.unconfirmed.map((m) => [m.line, m.why]),
    [
      [3, "not run: its shard's deadline came before this mutant run could end"],
      [5, "not rerun: its shard's deadline came before this rerun could end"],
      [9, "not run: its shard's deadline came before this mutant run could end"],
    ],
  );
  assert.deepEqual(result.stops.reruns.map((r) => r.key), [mutantKey(planned(5))], "a first stop on budget is not rerun");
  assert.equal(result.stops.all.budget, 2);
  const deadline = result.json.problems.filter((p) => /deadline left/.test(p));
  assert.deepEqual(deadline, [
    "shard 0's deadline left 2 mutant run(s) unstarted (first pass 1, rerun 1): its mutant runs did not fit in the shard job's time limit less its reserve",
    "shard 1's deadline left 1 mutant run(s) unstarted (first pass 1, rerun 0): its mutant runs did not fit in the shard job's time limit less its reserve",
  ]);
  assert.ok(result.json.problems.some((p) => /^3 kill\(s\) stay unconfirmed/.test(p)), JSON.stringify(result.json.problems));
});

test("the report prints each shard's time left and warns, never fails, when it is under half the reserve", () => {
  const left = (text) => run([[planned(3), "Killed"]], { records: { 0: { "time-left.json": text } } });
  const ample = left('{"left":600,"reserve":900}\n');
  assert.equal(ample.status, 0, ample.summary);
  assert.match(ample.summary, /shard 0 time left: 600 s before the job's time limit, reserve 900 s/);
  assert.match(ample.stderr, /margins: shard 0 time left: 600 s/);
  assert.doesNotMatch(ample.stderr, /Shard reserve/);
  assert.deepEqual(ample.stops.margins[0].timeLeft, { left: 600, reserve: 900 });
  const short = left('{"left":449,"reserve":900}\n');
  assert.equal(short.status, 0, short.summary);
  assert.match(short.stderr, /::warning title=Shard reserve::shard 0 had 449 s left before its job's time limit when its mutant runs ended, under half its reserve of 900 s/);
  const past = left('{"left":-20,"reserve":900}\n');
  assert.match(past.stderr, /::warning title=Shard reserve::shard 0 had -20 s left/);
  for (const text of ["{", "null", '{"left":1.5,"reserve":900}', '{"left":600,"reserve":0}', '{"left":600}']) {
    const r = left(text);
    assert.equal(r.status, 0, r.summary);
    assert.doesNotMatch(`${r.summary}${r.stderr}`, /shard 0 time left|Shard reserve/, text);
    assert.equal(r.stops.margins[0].timeLeft, null, text);
  }
  assert.equal(parseTimeLeft(undefined), null);
});
