// Tests of the mutation report's gate (scripts/mutation/report.mjs --gate), the diff gate of a pull
// request: a diff that holds an unexplained survivor or a Timeout fails it, a diff whose mutants
// are all killed or ignored with a reason passes it, and so does a diff that holds no mutant; a run
// that does not stand fails it as it fails the report. Without --gate the report fails on none of
// the outcomes. A Killed mutant counts as killed only on its test command's `assertion` stop
// verdict: any other is Unconfirmed, listed and counted apart by verdict and shard, annotated when
// the gate lets it pass, named by a precise equivalence comment or not, and one without a verdict
// fails the run; no other status reads a verdict. Every run writes stops.json and summary.json.
// The shards' margins, from the records their test commands left, are printed and only warned of.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { formatDryRun, formatStopVerdict } from "./lib.mjs";
import { parseSummary } from "../scheduled-alarm.ts";

const REPORT = fileURLToPath(new URL("./report.mjs", import.meta.url));

/** A planned mutant of src/a.ts on `line`, dealt to `shard`. */
const planned = (line, replacement = "false", shard = 0) => ({ file: "src/a.ts", sl: line, sc: 4, el: line, ec: 9, mutator: "BooleanLiteral", replacement, shard });

/** The stops.json of a run that judged no mutant. */
const noStops = { kinds: ["assertion", "test-time", "file-time", "unclassified", "no-verdict"], all: { assertion: 0, "test-time": 0, "file-time": 0, unclassified: 0, "no-verdict": 0 }, shards: [], unconfirmed: [], margins: [] };

/** The output of the test command that stopped with a verdict of `kind`, as Stryker's statusReason holds it. */
const output = (kind) =>
  `✔ passes (1.2ms)\n✖ fails (2.3ms)\n  AssertionError: 1 !== 2\n\n${formatStopVerdict({ kind, file: "test/a.test.ts", test: kind === "file-time" || kind === "unclassified" ? null : "fails" })}\n`;

/**
 * That mutant as its shard's Stryker report gives it, with `status` and `reason` as its statusReason:
 * by default, a Killed mutant's test command stopped on an assertion; null leaves it out.
 */
const reported = (m, status, id, reason) => ({
  id: String(id),
  mutatorName: m.mutator,
  replacement: m.replacement,
  location: { start: { line: m.sl, column: m.sc + 1 }, end: { line: m.el, column: m.ec + 1 } },
  status,
  ...(reason === null ? {} : { statusReason: reason ?? (status === "Killed" ? output("assertion") : undefined) }),
});

/**
 * Runs the report on a diff plan of `mutants`, each paired with the status its shard reports for it
 * (null: the shard does not report it) and, optionally, its statusReason, and returns its exit
 * code, summary, error output and stops.json; the run's directory is then removed.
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
      shards,
      mutants,
      ignored,
      equivalent,
    }),
  );
  for (let k = 0; k < shards; k += 1) {
    fs.mkdirSync(path.join(reports, `mutation-shard-${k}`), { recursive: true });
    const listed = pairs.filter(([m, status]) => m.shard === k && status !== null).map(([m, status, reason], n) => reported(m, status, n, reason));
    const report = { files: { "src/a.ts": { language: "typescript", source: "", mutants: listed } } };
    fs.writeFileSync(path.join(reports, `mutation-shard-${k}`, "mutation.json"), JSON.stringify(report));
    // The test command's records the shard keeps beside its report: file name → text.
    for (const [name, text] of Object.entries(records[k] ?? {})) fs.writeFileSync(path.join(reports, `mutation-shard-${k}`, name), text);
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

test("a kill on a time bound or with no evidence is Unconfirmed: counted apart and listed, and the gate passes it for now", () => {
  const pairs = [
    [planned(3), "Killed"],
    [planned(5), "Killed", output("file-time")],
    [planned(7), "Killed", output("test-time")],
    [planned(9), "Killed", output("unclassified")],
  ];
  const gate = run(pairs, { gate: true });
  assert.equal(gate.status, 0, gate.summary);
  assert.match(gate.summary, /\| \*\*All\*\* \| 100\.00% \| 25\.00% \| 1 \| 3 \| 0 \| 0 \| 0 \| 0 \| 0 \| 0 \|/);
  assert.match(gate.summary, /\*\*Unexplained survivors: 0\. Timeouts: 0\. Unconfirmed kills: 3\.\*\*/);
  assert.match(gate.summary, /### Kills by stop verdict\n\n.*\n.*\n\| 0 \| 1 \| 1 \| 1 \| 1 \| 0 \|\n\| \*\*All\*\* \| 1 \| 1 \| 1 \| 1 \| 0 \|/);
  assert.match(gate.summary, /### Unconfirmed kills in the diff since origin\/main, not counted as caught\n\n```text\n/);
  assert.match(gate.summary, /src\/a\.ts:5:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts, shard 0\]/);
  assert.match(gate.summary, /src\/a\.ts:7:5 BooleanLiteral → false {2}\[test-time, test\/a\.test\.ts, "fails", shard 0\]/);
  assert.match(gate.summary, /src\/a\.ts:9:5 BooleanLiteral → false {2}\[unclassified, test\/a\.test\.ts, shard 0\]/);
  assert.match(gate.summary, /\*\*The gate passes\.\*\*/);
  // Each kill the gate lets pass is annotated on its line.
  const warnings = gate.stderr.split("\n").filter((l) => l.startsWith("::warning "));
  assert.equal(warnings.length, 3, gate.stderr);
  assert.match(
    warnings[0],
    /^::warning file=src\/a\.ts,line=5,title=Unconfirmed kill::src\/a\.ts:5:5 BooleanLiteral → false \[file-time, test\/a\.test\.ts, shard 0\]: Stryker reports it Killed, but its test command stopped without a failure that counts as evidence/,
  );
  assert.match(warnings[1], /^::warning file=src\/a\.ts,line=7,title=Unconfirmed kill::src\/a\.ts:7:5 BooleanLiteral → false \[test-time, test\/a\.test\.ts, "fails", shard 0\]/);
  assert.match(warnings[2], /^::warning file=src\/a\.ts,line=9,/);
  const counts = { assertion: 1, "test-time": 1, "file-time": 1, unclassified: 1, "no-verdict": 0 };
  assert.deepEqual(gate.stops.all, counts);
  assert.deepEqual(gate.stops.shards, [{ shard: 0, ...counts }]);
  assert.deepEqual(
    gate.stops.unconfirmed.map((u) => [u.mutant, u.kind, u.test, u.named, u.problem]),
    [
      ["src/a.ts:5:5 BooleanLiteral → false", "file-time", null, false, null],
      ["src/a.ts:7:5 BooleanLiteral → false", "test-time", "fails", false, null],
      ["src/a.ts:9:5 BooleanLiteral → false", "unclassified", null, false, null],
    ],
  );
  const report = run(pairs, { gate: false });
  assert.equal(report.status, 0);
  assert.doesNotMatch(report.stderr, /::warning/, "only the gate annotates");
});

test("past 10 unconfirmed kills, the gate annotates their count once, and past 100 the summary leaves the rest to stops.json", () => {
  const pairs = Array.from({ length: 101 }, (_, n) => [planned(n + 1), "Killed", output("file-time")]);
  const gate = run(pairs, { gate: true });
  assert.equal(gate.status, 0, gate.summary);
  assert.deepEqual(
    gate.stderr.split("\n").filter((l) => l.startsWith("::warning")),
    ["::warning title=Unconfirmed kills::101 unconfirmed kills in the scope, listed in the summary: not counted as caught, and not refused until a later run confirms them"],
  );
  assert.match(gate.summary, /src\/a\.ts:100:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts, shard 0\]\n… and 1 more, in stops\.json\n```/);
  assert.doesNotMatch(gate.summary, /src\/a\.ts:101:5/);
  assert.equal(gate.stops.unconfirmed.length, 101);
  assert.equal(gate.stops.unconfirmed[100].mutant, "src/a.ts:101:5 BooleanLiteral → false");
});

test("kills are counted by stop verdict in each shard", () => {
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed", output("file-time")],
      [planned(7, "false", 1), "Killed", output("test-time")],
      [planned(9, "false", 1), "Survived"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /### Kills by stop verdict\n\n.*\n.*\n\| 0 \| 1 \| 0 \| 1 \| 0 \| 0 \|\n\| 1 \| 0 \| 1 \| 0 \| 0 \| 0 \|\n\| \*\*All\*\* \| 1 \| 1 \| 1 \| 0 \| 0 \|/);
  assert.deepEqual(result.stops.shards, [
    { shard: 0, assertion: 1, "test-time": 0, "file-time": 1, unclassified: 0, "no-verdict": 0 },
    { shard: 1, assertion: 0, "test-time": 1, "file-time": 0, unclassified: 0, "no-verdict": 0 },
  ]);
  assert.match(result.summary, /src\/a\.ts:7:5 BooleanLiteral → false {2}\[test-time, test\/a\.test\.ts, "fails", shard 1\]/);
  assert.deepEqual(
    result.stops.unconfirmed.map((u) => [u.key, u.shard]),
    [
      ["src/a.ts:5:4-5:9 BooleanLiteral \"false\"", 0],
      ["src/a.ts:7:4-7:9 BooleanLiteral \"false\"", 1],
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
  assert.deepEqual(result.stops.unconfirmed, []);
  assert.doesNotMatch(result.summary, /### Problems/);
});

test("an unconfirmed kill counts against Killed only, as a Timeout does, and Stryker score stays Stryker's own", () => {
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5), "Killed", output("file-time")],
      [planned(7), "Survived"],
      [planned(9), "Survived"],
    ],
    { scope: "full" },
  );
  assert.equal(result.status, 0, result.summary);
  assert.match(result.summary, /\| \*\*All\*\* \| 50\.00% \| 25\.00% \| 1 \| 1 \| 0 \| 2 \| 0 \| 0 \| 0 \| 2 \|/);
  // A full run lists its survivors in survivors.txt, and its unconfirmed kills in the summary.
  assert.match(result.summary, /### Unconfirmed kills, not counted as caught\n\n```text\nsrc\/a\.ts:5:5 BooleanLiteral → false {2}\[file-time, test\/a\.test\.ts, shard 0\]\n```/);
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
      if (gate) assert.match(result.summary, /The gate fails: the run does not stand/);
    }
  }
});

test("a named mutant that a time bound stops is Unconfirmed as any other: listed with its comment, and the run passes", () => {
  const named = planned(9, "true");
  const equivalent = [{ ...named, reason: "the branch is guarded above.", comment: "src/a.ts:8" }];
  for (const kind of ["file-time", "test-time", "unclassified"]) {
    const gate = run([[named, "Killed", output(kind)]], { gate: true, equivalent });
    assert.equal(gate.status, 0, gate.summary);
    assert.doesNotMatch(gate.summary, /### Problems/);
    assert.match(gate.summary, /\*\*The gate passes\.\*\*/);
    // Neither refuted nor counted as Ignored: Unconfirmed, with the comment beside its stop.
    assert.match(gate.summary, /\| \*\*All\*\* \| 100\.00% \| 0\.00% \| 0 \| 1 \| 0 \| 0 \| 0 \| 0 \| 0 \| 0 \|/);
    assert.match(gate.summary, new RegExp(`src/a\\.ts:9:5 BooleanLiteral → true {2}\\[${kind}, test/a\\.test\\.ts.*, shard 0, named at src/a\\.ts:8\\]`));
    // The gate annotates it as any kill it lets pass.
    assert.match(gate.stderr, new RegExp(`::warning file=src/a\\.ts,line=9,title=Unconfirmed kill::src/a\\.ts:9:5 BooleanLiteral → true \\[${kind}, .*, named at src/a\\.ts:8\\]`));
    assert.equal(gate.stops.unconfirmed[0].named, true);
    assert.equal(run([[named, "Killed", output(kind)]], { gate: false, equivalent }).status, 0);
  }
  const caught = run([[named, "Killed"]], { gate: true, equivalent });
  assert.equal(caught.status, 1);
  assert.match(caught.summary, /and the run reports it Killed: the comment's reason does not hold/);
  const lost = run([[named, "Killed", null]], { gate: true, equivalent });
  assert.equal(lost.status, 1);
  assert.equal((lost.summary.match(/^- /gm) ?? []).length, 1, "one problem: the missing verdict alone");
});

test("every run writes summary.json: the plan's scope, the counts, and each unexplained survivor and Timeout as new", () => {
  const result = run([
    [planned(3), "Killed"],
    [planned(5), "Survived"],
    [planned(7), "NoCoverage"],
    [planned(9), "Timeout"],
    [planned(11), "Killed", output("file-time")],
  ]);
  assert.equal(result.status, 0, result.summary);
  const json = result.json;
  assert.equal(json.format, 1);
  assert.equal(json.gate, false);
  assert.deepEqual([json.scope, json.base, json.commit], ["diff", "origin/main", "0123456789abcdef0123456789abcdef01234567"]);
  assert.equal(json.stands, true);
  assert.deepEqual(json.problems, []);
  assert.equal(json.planned, 5);
  assert.deepEqual(json.outcomes, { Killed: 1, Unconfirmed: 1, Timeout: 1, Survived: 1, NoCoverage: 1, Ignored: 0, CompileError: 0, RuntimeError: 0, Pending: 0 });
  const at = (line, status) => ({ status, file: "src/a.ts", line, column: 5, mutator: "BooleanLiteral", replacement: "false" });
  assert.deepEqual(json.unexplained, [at(5, "Survived"), at(7, "NoCoverage")]);
  assert.deepEqual(json.timeouts, [at(9, "Timeout")]);
  assert.deepEqual(json.refuted, []);
  // The digest, the last line of stderr, which the workflow's log keeps, says the same; stdout, which
  // the workflow discards, does not carry it.
  assert.match(result.stderr, /summary\.json: \{"stands":true,"scope":"diff","planned":5,"unexplained":2,"timeouts":1,"refuted":0,"unconfirmed":1\}\n$/);
  assert.doesNotMatch(result.stdout, /summary\.json:/);
  // The gate writes it too, and says so.
  assert.equal(run([[planned(3), "Killed"]], { gate: true }).json.gate, true);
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
  assert.deepEqual([failed.json.scope, failed.json.base, failed.json.commit, failed.json.planned], [null, null, null, 0]);
  assert.match(failed.json.problems[0], /the plan did not succeed \(failure\)/);
  assert.match(failed.stderr, /summary\.json: \{"stands":false,"scope":null,"planned":0,[^\n]*\}\n$/);
  const shard = run([[planned(3), "Killed"]], { shardsResult: "failure" });
  assert.equal(shard.json.stands, false);
  const empty = run([], { ignored: [{ ...planned(7), reason: "Ignored by a disable comment: the guard is unreachable." }] });
  assert.equal(empty.status, 0, empty.summary);
  assert.equal(empty.json.stands, true);
  assert.equal(empty.json.planned, 0);
  assert.equal(empty.json.outcomes.Ignored, 1);
});

test("the report prints each shard's margins to its summary and log, warns below a margin of 2, and skips a ratio line it cannot read", () => {
  const dry = formatDryRun(new Map([["test/a.test.ts", 200], ["test/differential.test.ts", 13600]]), 40400, { factor: 10, scale: 1 });
  const ratios = ['{"passed":3,"max":2.2,"file":"test/differential.test.ts","elapsed":2.5}', '{"passed":1,"max":1.5,"fi', "garbage", '{"passed":0,"max":null,"file":null,"elapsed":0.1}', ""].join("\n");
  const tight = '{"passed":2,"max":6.2,"file":"test/a.test.ts","elapsed":3}\n';
  const result = run(
    [
      [planned(3), "Killed"],
      [planned(5, "true", 1), "Survived"],
      [planned(7, "false", 2), "Killed"],
    ],
    { records: { 0: { "dry-run.json": dry, "ratios.jsonl": ratios }, 1: { "dry-run.json": dry, "ratios.jsonl": tight }, 2: { "dry-run.json": "{" } } },
  );
  assert.equal(result.status, 0, result.stderr);
  const line0 = "shard 0 first pass: D 40.4 s, slowest test/differential.test.ts 13.6 s -> bound 136.0 s, max t/d 2.2 (test/differential.test.ts), max elapsed/D 2.5, factor 10, 2 run(s), 2 line(s) skipped";
  assert.ok(result.summary.includes(["### Margins", "", "```text", line0, ""].join("\n")), result.summary);
  assert.match(result.summary, /shard 2 first pass: no dry-run record/);
  assert.ok(result.stderr.includes(`margins: ${line0}`), result.stderr);
  assert.match(result.stderr, /::warning title=Ratio record::shard 0, first pass: 2 line\(s\) of the ratio record could not be read and were skipped/);
  assert.match(result.stderr, /::warning title=Mutation margin::shard 1, first pass: a mutant run took 6\.2 times its dry run, more than half the factor 10 of its bounds, a margin below 2/);
  assert.doesNotMatch(result.stderr, /title=Mutation margin::shard 0/);
  assert.match(result.stderr.trimEnd().split("\n").at(-1), /^summary\.json: /, "the digest stays the log's last line");
  assert.deepEqual(
    result.stops.margins.map((m) => [m.shard, m.pass, m.runs, m.skipped, m.tight]),
    [
      [0, "first", 2, 2, false],
      [1, "first", 1, 0, true],
      [2, "first", 0, 0, false],
    ],
  );
  // A shard without records, as every other test here has, prints a row that says so and passes.
  assert.match(run([[planned(3), "Killed"]]).summary, /shard 0 first pass: no dry-run record/);
});
