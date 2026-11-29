// Tests of the mutation report's gate (scripts/mutation/report.mjs --gate), the diff gate of a pull
// request: a diff that holds an unexplained survivor or a Timeout fails it, a diff whose mutants
// are all killed or ignored with a reason passes it, and so does a diff that holds no mutant; a run
// that does not stand fails it as it fails the report. Without --gate the report fails on none of
// the outcomes.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const REPORT = fileURLToPath(new URL("./report.mjs", import.meta.url));

/** A planned mutant of src/a.ts on `line`, dealt to shard 0. */
const planned = (line, replacement = "false") => ({ file: "src/a.ts", sl: line, sc: 4, el: line, ec: 9, mutator: "BooleanLiteral", replacement, shard: 0 });

/** That mutant as shard 0's Stryker report gives it, with `status`. */
const reported = (m, status, id) => ({
  id: String(id),
  mutatorName: m.mutator,
  replacement: m.replacement,
  location: { start: { line: m.sl, column: m.sc + 1 }, end: { line: m.el, column: m.ec + 1 } },
  status,
});

/**
 * Runs the report on a diff plan of `mutants`, each paired with the status shard 0 reports for it
 * (null: the shard does not report it), and returns its exit code, summary and error output.
 */
function run(pairs, { gate, ignored = [], equivalent = [], planResult = "success", shardsResult, strykerResult } = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "mutation-report-"));
  const plan = path.join(root, "plan");
  const reports = path.join(root, "reports");
  const out = path.join(root, "out");
  fs.mkdirSync(plan);
  const mutants = pairs.map(([m]) => m);
  fs.writeFileSync(
    path.join(plan, "plan.json"),
    JSON.stringify({
      scope: "diff",
      described: "the mutants that span a line of src/ changed since origin/main",
      base: "origin/main",
      head: "0123456789abcdef0123456789abcdef01234567",
      shards: mutants.length === 0 ? 0 : 1,
      mutants,
      ignored,
      equivalent,
    }),
  );
  if (mutants.length > 0) {
    fs.mkdirSync(path.join(reports, "mutation-shard-0"), { recursive: true });
    const listed = pairs.filter(([, status]) => status !== null).map(([m, status], n) => reported(m, status, n));
    const report = { files: { "src/a.ts": { language: "typescript", source: "", mutants: listed } } };
    fs.writeFileSync(path.join(reports, "mutation-shard-0", "mutation.json"), JSON.stringify(report));
  }
  const args = [REPORT, "--plan", plan, "--reports", reports, "--out", out, "--plan-result", planResult];
  args.push("--shards-result", shardsResult ?? (mutants.length === 0 ? "skipped" : "success"));
  if (strykerResult !== undefined) args.push("--stryker-result", strykerResult);
  if (gate) args.push("--gate");
  const result = spawnSync(process.execPath, args, { encoding: "utf8" });
  return { status: result.status, summary: fs.readFileSync(path.join(out, "summary.md"), "utf8"), stderr: result.stderr };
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
