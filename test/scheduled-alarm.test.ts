// Tests of scripts/scheduled-alarm.ts, the decision of the alarm of the scheduled checks
// (.github/workflows/scheduled.yml): the checks stand only when every condition is shown, and a
// result, a summary or an argument the script cannot read raises the alarm or exits 2.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import {
  ALARM_AUTHOR,
  ALARM_TITLE,
  ERRORS,
  FORGE_CALL_NAMES,
  PIN_PATH,
  PLACES_CAP,
  FULL_RUN_LIMIT,
  RERUN_ALARM,
  LIST_CAP,
  STATUSES,
  TEXT_CAP,
  WORKFLOW_PATH,
  alarmIssues,
  alarmText,
  checkFullRuns,
  code,
  decide,
  forgeReasons,
  main,
  parseJobList,
  parseRunList,
  parseSummary,
  readForge,
  readRuns,
  readText,
  standText,
  type ForgeAnswers,
  type Inputs,
  type JobResult,
  type Mutant,
  type Read,
  type RunJob,
  type WorkflowRun,
} from "../scripts/scheduled-alarm.ts";
import { canonical, FORGE, FORGE_CALLS, pinFindings, restingOn, type ForgeCall } from "../scripts/check-lines.ts";

/** The pin of the forge's answers as this checkout holds it, and the pinned answer of each call. */
const PIN_TEXT = fs.readFileSync(new URL("../scripts/forge-answers.json", import.meta.url), "utf8");
const PINNED = Object.fromEntries(Object.entries(JSON.parse(PIN_TEXT) as Record<string, { answer: unknown }>).map(([call, pin]) => [call, pin.answer])) as Record<ForgeCall, unknown>;
/** The directory, an absolute path, where the workflow saves the forge's answers. */
const FORGE_DIR = path.resolve("/forge");

const RUN = "https://github.com/unbound-logic/logic-spec/actions/runs/1";
const OUTCOMES = Object.fromEntries(STATUSES.map((status) => [status, 0]));

function mutant(line: number, status = "Survived"): Mutant {
  return { status, file: "src/a.ts", line, column: 5, mutator: "BooleanLiteral", replacement: "false" };
}

/** The reruns of a full run that stands: 77 kills rerun, each confirmed. */
const CONFIRMATION = { scale: 4, limit: 64, rerun: 77, assertion: 5, heap: 2, time: 70, survived: 0, timeouts: 0, errors: 0, unconfirmed: 0, over: 0 };

/** A summary of a full run that stands, with `changes` laid over it. */
function summary(changes: Record<string, unknown> = {}): Record<string, unknown> {
  return {
    format: 2,
    gate: false,
    scope: "full",
    base: null,
    commit: "0123456789abcdef0123456789abcdef01234567",
    boundScale: 1,
    stands: true,
    problems: [],
    planned: 4000,
    outcomes: { ...OUTCOMES, Killed: 3603, Ignored: 397 },
    unexplained: [],
    timeouts: [],
    refuted: [],
    unconfirmed: [],
    heap: 3,
    confirmation: CONFIRMATION,
    statusDigest: "0123456789abcdef".repeat(4),
    ...changes,
  };
}

const text = (value: unknown): Read<string> => ({ ok: true, value: JSON.stringify(value) });

/** The time of the decisions below: a daily run on Tuesday 2026-12-15. */
const NOW = Date.parse("2026-12-15T00:17:00Z");
const DAY = 24 * 60 * 60 * 1000;
const RUNS = "https://github.com/unbound-logic/logic-spec/actions/runs";

const job = (name: string, conclusion: string | null = "success", status = conclusion === null ? "in_progress" : "completed"): RunJob => ({ name, status, conclusion });

/** The jobs of a full run that stood, each named in `changes` replaced by its conclusion, or left out when undefined. */
function fullJobs(changes: Record<string, string | null | undefined> = {}): RunJob[] {
  const names = ["todos", "mutation / plan", "mutation / shard 0", "mutation / shard 1", "mutation / report", "alarm"];
  return names.filter((name) => !(name in changes) || changes[name] !== undefined).map((name) => job(name, name in changes ? changes[name]! : "success"));
}

/** The jobs of a daily run: its call of mutation.yml skipped. */
const DAILY_JOBS = [job("todos"), job("mutation", "skipped"), job("alarm")];

/** A scheduled full run on `main` that stood, a day before NOW, with `changes` laid over it. */
function run(id: number, changes: Partial<WorkflowRun> = {}): WorkflowRun {
  return { id, path: WORKFLOW_PATH, branch: "main", event: "schedule", status: "completed", conclusion: "success", created: NOW - DAY, url: `${RUNS}/${id}`, jobs: fullJobs(), ...changes };
}

/** The answers of the forge's calls as pinned, with `changes` laid over them. */
const forgeAnswers = (changes: Partial<Record<ForgeCall, Read<string>>> = {}): ForgeAnswers => {
  const answers = {} as Record<ForgeCall, Read<string>>;
  for (const call of FORGE_CALL_NAMES) answers[call] = changes[call] ?? { ok: true, value: JSON.stringify(PINNED[call]) };
  return answers;
};

/** The files of the forge's answers as pinned, under FORGE_DIR, as the workflow saves them. */
const forgeFiles = (): Record<string, string> => Object.fromEntries(FORGE_CALL_NAMES.map((call) => [path.join(FORGE_DIR, `${call}.json`), JSON.stringify(PINNED[call])]));

function inputs(changes: Partial<Inputs> = {}): Inputs {
  return { todos: "success", mutation: "success", expectMutation: true, summary: text(summary()), runs: { ok: true, value: [run(10)] }, forge: forgeAnswers(), pins: { ok: true, value: PIN_TEXT }, now: NOW, ...changes };
}

/** A daily run's inputs, with `runs` as the runs of the workflow it reads. */
const daily = (runs: readonly WorkflowRun[]): Inputs => inputs({ mutation: "skipped", expectMutation: false, summary: { ok: false, why: "not due" }, runs: { ok: true, value: runs } });

/** GitHub's listing of the runs, as the workflow saves it in runs.json. */
function runsJson(runs: readonly WorkflowRun[], total = runs.length): string {
  return JSON.stringify({
    total_count: total,
    workflow_runs: runs.map((r) => ({ id: r.id, name: "scheduled", path: r.path, head_branch: r.branch, event: r.event, status: r.status, conclusion: r.conclusion, created_at: new Date(r.created).toISOString().replace(/\.\d{3}Z$/, "Z"), html_url: r.url, run_attempt: 1 })),
  });
}

const jobsJson = (jobs: readonly RunJob[], total = jobs.length): string => JSON.stringify({ total_count: total, jobs: jobs.map((j) => ({ ...j, id: 1, started_at: null })) });

/** The files the workflow saves for these runs, under the directory `runs`. */
function runFiles(runs: readonly WorkflowRun[]): Record<string, string> {
  return Object.fromEntries([[path.join("runs", "runs.json"), runsJson(runs)], ...runs.map((r) => [path.join("runs", "jobs", `${r.id}.json`), jobsJson(r.jobs)])]);
}

const root = fs.mkdtempSync(path.join(os.tmpdir(), "scheduled-alarm-"));
after(() => fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 }));

/** Runs the command line; `files`, over the pin and the forge's answers as pinned, stands in for the disk it reads, and what it writes is returned. */
function cli(argv: readonly string[], given: Record<string, string> = {}) {
  const out: string[] = [];
  const err: string[] = [];
  const written = new Map<string, string>();
  const files = { [PIN_PATH]: PIN_TEXT, ...forgeFiles(), ...given };
  const read = (file: string): Read<string> => (file in files ? { ok: true, value: files[file]! } : { ok: false, why: `${file} is missing` });
  const code = main(argv, { out: (line) => out.push(line), err: (line) => err.push(line) }, read, (file, value) => written.set(file, value), () => NOW);
  return { code, out, err, written };
}

const args = (todos: string, mutation: string, expect: string) => ["--todos", todos, "--mutation", mutation, "--expect-mutation", expect, "--summary", "report/summary.json", "--runs", "runs", "--forge", FORGE_DIR, "--run-url", RUN, "--out", "alarm.md"];

test("a weekly run whose todos and full mutation run pass, with no unexplained survivor or Timeout, raises no alarm", () => {
  const decision = decide(inputs());
  assert.equal(decision.alarm, false);
  assert.deepEqual(decision.reasons, []);
  const run = cli(args("success", "success", "true"), { "report/summary.json": JSON.stringify(summary()) });
  assert.equal(run.code, 0);
  assert.deepEqual(run.out, ["alarm=false", `full_run=${RUN}`], "a full run stands on itself");
  assert.deepEqual([...run.written], [["alarm.md", standText(RUN, RUN)]], "it writes the comment that closes the alarm issue, not the alarm");
});

test("a daily run, with no mutation run due, stands on its todos, the newest full run and the forge settings, and reads no summary", () => {
  const files = { ...runFiles([run(10)]), ...forgeFiles(), [PIN_PATH]: PIN_TEXT };
  const reads: string[] = [];
  const out: string[] = [];
  const written = new Map<string, string>();
  const code = main(args("success", "skipped", "false"), { out: (line) => out.push(line), err: () => {} }, (file) => {
    reads.push(file);
    return file in files ? { ok: true, value: files[file]! } : { ok: false, why: "unread" };
  }, (file, value) => written.set(file, value), () => NOW);
  assert.equal(code, 0);
  assert.deepEqual(out, ["alarm=false", `full_run=${RUNS}/10`], "it names the full run it stands on");
  assert.deepEqual([...written], [["alarm.md", standText(RUN, `${RUNS}/10`)]], "the closing comment names this run and the full run");
  assert.deepEqual(reads, [path.join("runs", "runs.json"), path.join("runs", "jobs", "10.json"), ...Object.keys(forgeFiles()), PIN_PATH], "it reads the runs, the forge answers and their pin, never the summary");
  const decision = decide(daily([run(10)]));
  assert.equal(decision.alarm, false);
  assert.equal(decision.fullRun?.id, 10);
});

test("a full run reads no listing of runs: its own summary and the forge settings judge it", () => {
  const reads: string[] = [];
  const out: string[] = [];
  const files: Record<string, string> = { "report/summary.json": JSON.stringify(summary()), ...forgeFiles(), [PIN_PATH]: PIN_TEXT };
  main(args("success", "success", "true"), { out: (line) => out.push(line), err: () => {} }, (file) => {
    reads.push(file);
    return file in files ? { ok: true, value: files[file]! } : { ok: false, why: "unread" };
  }, () => {}, () => NOW);
  assert.deepEqual(reads, ["report/summary.json", ...Object.keys(forgeFiles()), PIN_PATH]);
  assert.deepEqual(out, ["alarm=false", `full_run=${RUN}`]);
  assert.equal(decide(inputs({ runs: { ok: false, why: "unread" } })).alarm, false);
});

test("the newest completed full run on main must have stood: a failure or a cancel keeps the alarm up until a newer one stands", () => {
  const older = run(10, { created: NOW - 7 * DAY });
  const failed = run(11, { conclusion: "failure", jobs: fullJobs({ "mutation / report": "failure", alarm: "failure" }) });
  const failedAfterSuccess = decide(daily([failed, older]));
  assert.equal(failedAfterSuccess.alarm, true, "the newest failed after an older success");
  assert.match(failedAfterSuccess.reasons.join("\n"), new RegExp(`newest full run .*${RUNS}/11.*did not stand: its job \`mutation / report\` ended \`failure\`, its job \`alarm\` ended \`failure\``));
  const stoodAfterFailure = decide(daily([run(12), run(11, { created: NOW - 3 * DAY, conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) })]));
  assert.equal(stoodAfterFailure.alarm, false, "the newest stood after an older failure");
  assert.equal(stoodAfterFailure.fullRun?.id, 12);
  const running = run(13, { created: NOW - DAY / 2, status: "in_progress", conclusion: null, jobs: fullJobs({ "mutation / report": null, alarm: null }) });
  assert.equal(decide(daily([running, older])).fullRun?.id, 10, "a run in progress leaves the newest completed one to judge");
  assert.equal(decide(daily([running, failed])).alarm, true, "and so does it when that one failed");
  const cancelled = run(14, { conclusion: "cancelled", jobs: fullJobs({ "mutation / report": "cancelled", alarm: "success" }) });
  const afterCancel = decide(daily([cancelled, older]));
  assert.equal(afterCancel.alarm, true, "the newest cancelled");
  assert.match(afterCancel.reasons.join("\n"), /ended `cancelled`/);
  const order = decide(daily([older, run(15, { created: NOW - 2 * DAY, conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) })]));
  assert.equal(order.alarm, true, "the newest is found by its time, not by its place in the listing");
  const tie = decide(daily([run(16, { created: NOW - DAY }), run(17, { created: NOW - DAY, conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) })]));
  assert.equal(tie.alarm, true, "of two created at once, the higher id is the newer");
});

test("a full run must have its mutation report and its alarm each a success, whatever the run's own conclusion", () => {
  for (const [jobs, why] of [
    [fullJobs({ "mutation / report": "failure" }), /its job `mutation \/ report` ended `failure`/],
    [fullJobs({ "mutation / report": "skipped" }), /its job `mutation \/ report` ended `skipped`/],
    [fullJobs({ alarm: "failure" }), /its job `alarm` ended `failure`/],
    [fullJobs({ alarm: undefined }), /it has no job `alarm`/],
    [fullJobs({ "mutation / report": undefined }), /it has no job `mutation \/ report`/],
  ] as const) {
    const decision = decide(daily([run(20, { jobs })]));
    assert.equal(decision.alarm, true, String(why));
    assert.match(decision.reasons.join("\n"), why);
  }
  const issueFailed = decide(daily([run(21, { conclusion: "failure", jobs: [...fullJobs(), job("issue", "failure")] })]));
  assert.equal(issueFailed.alarm, false, "a run whose issue job failed, its alarm job a success, stood");
  assert.equal(issueFailed.fullRun?.id, 21);
  assert.equal(decide(daily([run(22, { conclusion: "success", jobs: fullJobs({ alarm: "failure" }) })])).alarm, true, "a run whose alarm job failed did not stand, whatever its conclusion");
});

test("a full run whose job alarm failed names the way out: re-run that job once GitHub gives the pinned answers again, or start a new full run once the pin moved", () => {
  for (const jobs of [fullJobs({ alarm: "failure" }), fullJobs({ alarm: "cancelled", "mutation / report": "failure" })]) {
    const [reason = "", ...rest] = decide(daily([run(23, { conclusion: "failure", jobs })])).reasons;
    assert.deepEqual(rest, []);
    assert.ok(reason.endsWith(` ${RERUN_ALARM} ${FULL_RUN_LIMIT}`), reason);
  }
  for (const jobs of [fullJobs({ "mutation / report": "failure" }), fullJobs({ alarm: undefined })]) {
    const [reason = ""] = decide(daily([run(24, { conclusion: "failure", jobs })])).reasons;
    assert.match(reason, /did not stand/);
    assert.ok(!reason.includes(RERUN_ALARM), reason);
  }
  assert.match(RERUN_ALARM, /once GitHub gives the pinned answers again, as after a call it left unanswered, re-run that job/);
  assert.match(RERUN_ALARM, /once a pull request has moved the pin on `main` instead, start a new full run on `main` by hand, with the mutation run, since a re-run compares with the pin of its own commit/);
});

test("only a run of the workflow on main, scheduled or started by hand, that ran the mutation run and is at most 8 days old is a full run", () => {
  const stood = run(30, { created: NOW - 6 * DAY });
  for (const other of [
    run(31, { jobs: [job("todos", "failure"), job("mutation", "skipped"), job("alarm", "failure")], conclusion: "failure" }),
    run(32, { jobs: [job("todos"), job("alarm", "failure")], conclusion: "failure" }),
    run(33, { branch: "todos-ci", conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) }),
    run(34, { branch: null, conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) }),
    run(35, { event: "push", conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) }),
    run(36, { event: "pull_request", conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) }),
    run(37, { path: ".github/workflows/mutation.yml", conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) }),
    run(38, { jobs: fullJobs({ "mutation / plan": "skipped", "mutation / shard 0": "skipped", "mutation / shard 1": "skipped", "mutation / report": "skipped" }).map((j) => (j.name === "alarm" ? job("alarm", "failure") : j)), conclusion: "failure" }),
  ]) {
    assert.equal(decide(daily([other, stood])).alarm, false, `run ${other.id} is not judged`);
  }
  assert.equal(decide(daily([run(39, { event: "workflow_dispatch" })])).alarm, false, "a full run started by hand on main counts");
  assert.equal(decide(daily([run(40, { jobs: [job("todos"), job("mutation", "failure"), job("alarm", "failure")], conclusion: "failure" }), stood])).alarm, true, "a call of mutation.yml that failed to start is a full run that did not stand");
  assert.equal(decide(daily([run(41, { created: NOW - 8 * DAY })])).alarm, false, "a run exactly 8 days old counts");
  for (const runs of [[], [run(42, { created: NOW - 8 * DAY - 1 })], [run(43, { event: "workflow_dispatch", jobs: DAILY_JOBS })]]) {
    const decision = decide(daily(runs));
    assert.equal(decision.alarm, true, JSON.stringify(runs.map((r) => r.id)));
    assert.match(decision.reasons.join("\n"), /No full run of the scheduled checks on `main` has completed since 2026-12-07T00:17:00Z, 8 days ago/);
  }
});

test("every alarm of the full-run check names what it cannot see, a schedule GitHub switched off", () => {
  assert.match(FULL_RUN_LIMIT, /switched off/);
  const unread = decide({ ...daily([]), runs: { ok: false, why: "unread" } });
  assert.equal(unread.alarm, true);
  assert.ok(unread.reasons.some((reason) => reason.endsWith(FULL_RUN_LIMIT)), "a listing it cannot read names it too");
  for (const runs of [[], [run(50, { conclusion: "failure", jobs: fullJobs({ alarm: "failure" }) })]]) {
    const check = checkFullRuns(runs, NOW);
    assert.equal(check.reasons.length, 1);
    assert.ok(check.reasons[0]!.endsWith(FULL_RUN_LIMIT));
    assert.ok(alarmText(decide(daily(runs)), RUN).includes(FULL_RUN_LIMIT));
  }
});

test("a listing of runs or jobs that cannot be read raises the alarm and says why", () => {
  const good = run(60);
  const listing = JSON.parse(runsJson([good]));
  const entry = listing.workflow_runs[0];
  const variants: readonly [unknown, RegExp][] = [
    ["{", /not JSON/],
    [[], /no total_count and workflow_runs/],
    [{ ...listing, total_count: 2 }, /counts 2 run\(s\) but holds 1/],
    [{ ...listing, workflow_runs: [7] }, /workflow_runs\[0\] is not an object/],
    [{ ...listing, workflow_runs: [{ ...entry, id: 0 }] }, /id is not a whole number from 1/],
    [{ ...listing, workflow_runs: [{ ...entry, path: 1 }] }, /path is not a string/],
    [{ ...listing, workflow_runs: [{ ...entry, conclusion: undefined }] }, /conclusion is neither a string nor null/],
    [{ ...listing, workflow_runs: [{ ...entry, head_branch: 3 }] }, /head_branch is neither a string nor null/],
    [{ ...listing, workflow_runs: [{ ...entry, created_at: "2026-12-14T00:17:00+08:00" }] }, /created_at is no time in UTC/],
    [{ ...listing, workflow_runs: [{ ...entry, html_url: `${RUNS}/61` }] }, /html_url is not the address of run 60/],
    [{ ...listing, workflow_runs: [{ ...entry, html_url: "https://example.com/actions/runs/60" }] }, /html_url is not the address of run 60/],
  ];
  for (const [value, why] of variants) {
    const parsed = parseRunList(typeof value === "string" ? value : JSON.stringify(value));
    assert.equal(parsed.ok, false, JSON.stringify(value));
    if (!parsed.ok) assert.match(parsed.why, why);
  }
  assert.deepEqual(parseRunList(runsJson([good])), { ok: true, value: [{ id: 60, path: WORKFLOW_PATH, branch: "main", event: "schedule", status: "completed", conclusion: "success", created: NOW - DAY, url: `${RUNS}/60` }] });
  for (const [value, why] of [
    ["[", /not JSON/],
    [{ jobs: [] }, /no total_count and jobs/],
    [{ total_count: 30, jobs: [job("alarm")] }, /counts 30 job\(s\) but holds 1/],
    [{ total_count: 1, jobs: [{ name: "alarm", status: "completed" }] }, /jobs\[0\] has no name, status and conclusion/],
  ] as const) {
    const parsed = parseJobList(typeof value === "string" ? value : JSON.stringify(value));
    assert.equal(parsed.ok, false, JSON.stringify(value));
    if (!parsed.ok) assert.match(parsed.why, why);
  }
  const files = runFiles([good]);
  const reader = (present: Record<string, string>) => (file: string): Read<string> => (file in present ? { ok: true, value: present[file]! } : { ok: false, why: `${file} is missing` });
  assert.equal(readRuns("runs", reader(files)).ok, true);
  const noJobs = readRuns("runs", reader({ [path.join("runs", "runs.json")]: files[path.join("runs", "runs.json")]! }));
  assert.equal(noJobs.ok, false);
  assert.match(noJobs.ok ? "" : noJobs.why, /60\.json is missing/);
  const badJobs = readRuns("runs", reader({ ...files, [path.join("runs", "jobs", "60.json")]: "{}" }));
  assert.match(badJobs.ok ? "" : badJobs.why, /^run 60: the listing of jobs has no total_count and jobs/);
  const unread = decide(inputs({ mutation: "skipped", expectMutation: false, runs: { ok: false, why: "runs/runs.json is missing" } }));
  assert.equal(unread.alarm, true);
  assert.match(unread.reasons.join("\n"), /runs of the scheduled checks on `main` cannot be read, .*`runs\/runs\.json is missing`/);
  const run2 = cli(args("success", "skipped", "false"));
  assert.deepEqual(run2.out, ["alarm=true"]);
  assert.match(run2.written.get("alarm.md")!, /cannot be read/);
});

test("a todo whose trigger has come, or any failure of the todos job, raises the alarm", () => {
  for (const todos of ["failure", "cancelled", "skipped"] as const satisfies readonly JobResult[]) {
    for (const expectMutation of [true, false]) {
      const decision = decide(inputs({ todos, expectMutation, mutation: expectMutation ? "success" : "skipped" }));
      assert.equal(decision.alarm, true, `todos ${todos}, mutation due: ${expectMutation}`);
      assert.match(decision.reasons[0]!, new RegExp(`\`todos\`.*ended \`${todos}\``));
    }
  }
});

test("a mutation run that was due and did not succeed raises the alarm, even when its summary is clean", () => {
  for (const mutation of ["failure", "cancelled", "skipped"] as const satisfies readonly JobResult[]) {
    const decision = decide(inputs({ mutation }));
    assert.equal(decision.alarm, true, mutation);
    assert.match(decision.reasons.join("\n"), new RegExp(`full mutation run ended \`${mutation}\``));
  }
});

test("a mutation run that was not due and did not skip raises the alarm", () => {
  for (const mutation of ["success", "failure", "cancelled"] as const satisfies readonly JobResult[]) {
    const decision = decide(inputs({ mutation, expectMutation: false }));
    assert.equal(decision.alarm, true, mutation);
    assert.match(decision.reasons[0]!, /was not due/);
  }
});

test("a missing summary.json raises the alarm and says it is missing", () => {
  const missing = path.join(root, "report", "summary.json");
  const read = readText(missing);
  assert.equal(read.ok, false);
  const decision = decide(inputs({ summary: read }));
  assert.equal(decision.alarm, true);
  assert.match(decision.reasons.join("\n"), /summary\.json cannot be read: .*summary\.json is missing/);
  const run = cli(args("success", "success", "true"));
  assert.equal(run.code, 0);
  assert.deepEqual(run.out, ["alarm=true"]);
  assert.match(run.written.get("alarm.md")!, /summary\.json cannot be read: `report\/summary\.json is missing`/);
  assert.ok(run.written.get("alarm.md")!.includes(`Run: ${RUN}`));
  assert.ok(run.err.some((line) => line.startsWith("::error::")), "each reason is an error annotation");
});

test("readText reads a file that is there", () => {
  const file = path.join(root, "summary.json");
  fs.writeFileSync(file, JSON.stringify(summary()));
  const read = readText(file);
  assert.ok(read.ok);
  assert.equal(decide(inputs({ summary: read })).alarm, false);
});

test("a malformed summary.json raises the alarm and says what is wrong with it", () => {
  const noUnexplained = summary();
  delete noUnexplained["unexplained"];
  const cases: readonly [string, string, RegExp][] = [
    ["empty", "", /is not JSON/],
    ["truncated", '{"format": 2, "gate": fal', /is not JSON/],
    ["an array", "[]", /is not a JSON object/],
    ["null", "null", /is not a JSON object/],
    ["the format before reruns", JSON.stringify(summary({ format: 1 })), /format is 1, not 2/],
    ["no format", JSON.stringify(summary({ format: undefined })), /format is undefined, not 2/],
    ["gate as text", JSON.stringify(summary({ gate: "false" })), /gate is not a boolean/],
    ["scope as a number", JSON.stringify(summary({ scope: 1 })), /scope is neither a string nor null/],
    ["boundScale as text", JSON.stringify(summary({ boundScale: "1" })), /boundScale is neither a number above 0 nor null/],
    ["boundScale 0", JSON.stringify(summary({ boundScale: 0 })), /boundScale is neither a number above 0 nor null/],
    ["no boundScale", JSON.stringify(summary({ boundScale: undefined })), /boundScale is neither a number above 0 nor null/],
    ["no stands", JSON.stringify(summary({ stands: undefined })), /stands is not a boolean/],
    ["problems as text", JSON.stringify(summary({ problems: "none" })), /problems is not an array of strings/],
    ["a problem as a number", JSON.stringify(summary({ stands: false, problems: [1] })), /problems is not an array of strings/],
    ["planned negative", JSON.stringify(summary({ planned: -1 })), /planned is not a whole number from 0/],
    ["planned fractional", JSON.stringify(summary({ planned: 1.5 })), /planned is not a whole number from 0/],
    ["outcomes as a list", JSON.stringify(summary({ outcomes: [] })), /outcomes is not an object/],
    ["a status missing", JSON.stringify(summary({ outcomes: { ...OUTCOMES, Timeout: undefined } })), /outcomes\.Timeout is missing/],
    ["a count as text", JSON.stringify(summary({ outcomes: { ...OUTCOMES, Killed: "3" } })), /outcomes\.Killed is not a whole number from 0/],
    ["a status the report does not count, even at 0", JSON.stringify(summary({ outcomes: { ...OUTCOMES, Errored: 0 } })), /outcomes counts a status the report does not count: Errored/],
    ["no unexplained", JSON.stringify(noUnexplained), /unexplained is not an array/],
    ["a survivor without a line", JSON.stringify(summary({ outcomes: { ...OUTCOMES, Survived: 1 }, unexplained: [{ ...mutant(1), line: undefined }] })), /unexplained\[0\]\.line is not a whole number from 1/],
    ["a Timeout without a file", JSON.stringify(summary({ outcomes: { ...OUTCOMES, Timeout: 1 }, timeouts: [{ ...mutant(1, "Timeout"), file: null }] })), /timeouts\[0\]\.file is not a string/],
    ["a refuted comment without its place", JSON.stringify(summary({ stands: false, problems: ["p"], refuted: [mutant(1, "Killed")] })), /refuted\[0\]\.comment is not a string/],
    ["no unconfirmed", JSON.stringify(summary({ unconfirmed: undefined })), /unconfirmed is not an array/],
    ["an unconfirmed kill without its reason", JSON.stringify(summary({ stands: false, problems: ["p"], outcomes: { ...OUTCOMES, Unconfirmed: 1 }, unconfirmed: [mutant(1, "Unconfirmed")] })), /unconfirmed\[0\]\.why is not a string/],
    ["counts that disagree with the unconfirmed kills listed", JSON.stringify(summary({ stands: false, problems: ["p"], outcomes: { ...OUTCOMES, Unconfirmed: 2 }, unconfirmed: [{ ...mutant(1, "Unconfirmed"), why: "w" }] })), /count 2 unconfirmed kill\(s\), but unconfirmed lists 1/],
    ["no confirmation", JSON.stringify(summary({ confirmation: undefined })), /confirmation is not an object/],
    ["a confirmation scale of 0", JSON.stringify(summary({ confirmation: { ...CONFIRMATION, scale: 0 } })), /confirmation\.scale is neither a number above 0 nor null/],
    ["a fractional limit", JSON.stringify(summary({ confirmation: { ...CONFIRMATION, limit: 6.4 } })), /confirmation\.limit is not a whole number from 0/],
    ["no count of kills past the limit", JSON.stringify(summary({ confirmation: { ...CONFIRMATION, over: undefined } })), /confirmation\.over is not a whole number from 0/],
    ["rerun outcomes that do not sum to the reruns", JSON.stringify(summary({ confirmation: { ...CONFIRMATION, time: 69 } })), /confirmation counts 76 rerun outcome\(s\), but 77 rerun\(s\)/],
    ["no count of reruns an exhausted heap confirmed", JSON.stringify(summary({ confirmation: { ...CONFIRMATION, heap: undefined } })), /confirmation\.heap is not a whole number from 0/],
    ["no count of heap kills", JSON.stringify(summary({ heap: undefined })), /heap is not a whole number from 0/],
    ["a count of heap kills below 0", JSON.stringify(summary({ heap: -1 })), /heap is not a whole number from 0/],
    ["a statusDigest cut short", JSON.stringify(summary({ statusDigest: "0123" })), /statusDigest is neither a SHA-256 in hex nor null/],
    ["a statusDigest in capitals", JSON.stringify(summary({ statusDigest: "0123456789ABCDEF".repeat(4) })), /statusDigest is neither a SHA-256 in hex nor null/],
    ["counts that disagree with the survivors listed", JSON.stringify(summary({ outcomes: { ...OUTCOMES, NoCoverage: 2 }, unexplained: [mutant(1, "NoCoverage")] })), /count 2 unexplained survivor\(s\), but unexplained lists 1/],
    ["counts that disagree with the Timeouts listed", JSON.stringify(summary({ timeouts: [mutant(1, "Timeout")] })), /count 0 Timeout\(s\), but timeouts lists 1/],
    ["stands with a problem", JSON.stringify(summary({ problems: ["a shard failed"] })), /stands is true, but problems lists 1/],
    ["does not stand with no problem", JSON.stringify(summary({ stands: false })), /stands is false, but problems lists 0/],
  ];
  for (const [name, value, why] of cases) {
    const parsed = parseSummary(value);
    assert.equal(parsed.ok, false, name);
    if (!parsed.ok) assert.match(parsed.why, why, name);
    const decision = decide(inputs({ summary: { ok: true, value } }));
    assert.equal(decision.alarm, true, name);
    assert.match(decision.reasons.join("\n"), /summary\.json is malformed/, name);
    const run = cli(args("success", "success", "true"), { "report/summary.json": value });
    assert.deepEqual(run.out, ["alarm=true"], name);
    assert.match(run.written.get("alarm.md")!, /summary\.json is malformed/, name);
  }
});

test("a summary that stands but holds an unexplained survivor, a Timeout or a refuted comment raises the alarm and lists each", () => {
  const survivors = summary({ outcomes: { ...OUTCOMES, Survived: 1, NoCoverage: 1 }, unexplained: [mutant(10), mutant(20, "NoCoverage")] });
  const timeouts = summary({ outcomes: { ...OUTCOMES, Timeout: 1 }, timeouts: [mutant(30, "Timeout")] });
  const refuted = summary({ stands: false, problems: ["src/a.ts:40:5 is named by the precise equivalence comment at src/a.ts:39"], refuted: [{ ...mutant(40, "Killed"), comment: "src/a.ts:39" }] });
  const cases: readonly [Record<string, unknown>, RegExp, RegExp][] = [
    [survivors, /2 unexplained survivor\(s\)/, /### Unexplained survivors\n\n- `src\/a\.ts:10:5` `BooleanLiteral` → `false`\n- `src\/a\.ts:20:5` `BooleanLiteral` → `false`\n/],
    [timeouts, /1 Timeout\(s\)/, /### Timeouts\n\n- `src\/a\.ts:30:5` `BooleanLiteral` → `false`\n/],
    [refuted, /1 refuted equivalence comment\(s\)/, /### Refuted equivalence comments\n\n- `src\/a\.ts:40:5` `BooleanLiteral` → `false`, named at `src\/a\.ts:39`\n/],
  ];
  for (const [value, reason, list] of cases) {
    const decision = decide(inputs({ summary: text(value) }));
    assert.equal(decision.alarm, true);
    assert.match(decision.reasons.join("\n"), reason);
    assert.match(alarmText(decision, RUN), list);
  }
  assert.match(alarmText(decide(inputs({ summary: text(refuted) })), RUN), /does not stand: 1 problem\(s\)[\s\S]*### Problems\n\n- `src\/a\.ts:40:5 is named/);
});

test("a mutant in error, CompileError, RuntimeError or Pending, raises the alarm, which the command runner never gives", () => {
  for (const status of ERRORS) {
    const decision = decide(inputs({ summary: text(summary({ outcomes: { ...OUTCOMES, Killed: 10, [status]: 2 } })) }));
    assert.equal(decision.alarm, true, status);
    assert.match(decision.reasons.join("\n"), new RegExp(`2 mutant\\(s\\) in error, neither caught nor survived: .*${status} 2`), status);
  }
});

test("text from the run stands in code in the alarm's text, where it neither mentions nor links, and the whole is cut to fit an issue", () => {
  assert.equal(code("false"), "`false`");
  assert.equal(code("a `b` c"), "``a `b` c``");
  assert.equal(code("`x`"), "`` `x` ``");
  assert.equal(code(""), "` `");
  assert.equal(code("line one\nline two"), "`line one\\nline two`");
  assert.equal(code("abcdef", 3), "`abc…`");
  const loud = { ...mutant(5), replacement: "@someone see #12\n{ `x` }" };
  const body = alarmText(decide(inputs({ summary: text(summary({ outcomes: { ...OUTCOMES, Survived: 1 }, unexplained: [loud], stands: false, problems: ["ping @someone about #12"] })) })), RUN);
  assert.match(body, /→ ``@someone see #12\\n\{ `x` \}``\n/);
  assert.match(body, /- `ping @someone about #12`\n/);
  for (const line of body.split("\n")) {
    assert.doesNotMatch(line.replace(/(`+)[\s\S]*?\1/g, ""), /@someone|#12/, `outside code: ${line}`);
  }
  const huge = Array.from({ length: LIST_CAP }, (_, i) => `problem ${i}: ${"x".repeat(2000)}`);
  const many = Array.from({ length: LIST_CAP }, (_, i) => ({ ...mutant(i + 1), replacement: "y".repeat(2000) }));
  const refuted = many.map((m) => ({ ...m, status: "Killed", comment: "c".repeat(2000) }));
  const full = summary({ stands: false, problems: huge, outcomes: { ...OUTCOMES, Survived: many.length, Timeout: many.length }, unexplained: many, timeouts: many.map((m) => ({ ...m, status: "Timeout" })), refuted });
  const big = alarmText(decide(inputs({ summary: text(full) })), RUN);
  assert.ok(Buffer.byteLength(big, "utf8") <= TEXT_CAP, `${Buffer.byteLength(big, "utf8")} bytes`);
  assert.match(big, /^The scheduled checks do not stand\.\n/);
  assert.match(big, /\n… The text was cut to fit an issue: the run's summary and the artifact `mutation-report` hold all of it\.\n$/);
  // Three bytes for one UTF-16 unit, and four for two: uncut, each text is under TEXT_CAP UTF-16 units
  // (50 problems of at most 500 characters) and over TEXT_CAP bytes, so only a cap by bytes cuts it.
  for (const wide of ["€", "😀"]) {
    const problems = Array.from({ length: LIST_CAP }, (_, i) => `problem ${i}: ${wide.repeat(2000)}`);
    const cut = alarmText(decide(inputs({ summary: text(summary({ stands: false, problems })) })), RUN);
    assert.ok(Buffer.byteLength(cut, "utf8") <= TEXT_CAP, `${Buffer.byteLength(cut, "utf8")} bytes of ${wide}`);
    assert.match(cut, /The text was cut to fit an issue/, wide);
  }
  const short = alarmText(decide(inputs({ todos: "failure" })), RUN);
  assert.ok(!short.includes("The text was cut"));
});

test("the workflow hands the job issue no text over TEXT_CAP bytes, and only the two steps that write it receive it", () => {
  const lines = fs.readFileSync(new URL("../.github/workflows/scheduled.yml", import.meta.url), "utf8").split(/\r?\n/);
  // The alarm job's step that writes the job output replaces a longer text before it hands it over.
  assert.equal(lines.filter((line) => line === `          if [ "$(wc -c < "$body")" -gt ${TEXT_CAP} ]; then`).length, 1);
  // TEXT is set in the env of a step, ten columns in, and nowhere else: a job's env reaches every step.
  const text = lines.flatMap((line, i) => (/^\s*TEXT:/.test(line) ? [{ line, i }] : []));
  assert.deepEqual(text.map(({ line }) => line), Array(2).fill("          TEXT: ${{ needs.alarm.outputs.text }}"));
  for (const { i } of text) {
    const parent = lines.slice(0, i).reverse().find((line) => line.trim() !== "" && !/^ {10}/.test(line));
    assert.equal(parent, "        env:", `line ${i + 1} sits in a step's env`);
  }
  // Those two lines are the only places that read the text, so no other variable carries it.
  assert.equal(lines.filter((line) => line.includes("needs.alarm.outputs.text")).length, 2);

  // The step itself, run as GitHub runs it, hands over a text of up to TEXT_CAP bytes unchanged and
  // replaces a longer one, whatever its characters.
  const step = lines.indexOf("      - name: Write the text for the issue");
  const start = lines.indexOf("        run: |", step) + 1;
  assert.ok(step >= 0 && start > step, "the step and its script are found");
  const end = lines.findIndex((line, i) => i >= start && line.trim() !== "" && !line.startsWith("          "));
  const script = lines.slice(start, end).map((line) => line.slice(10)).join("\n");
  // On Windows `bash` may be WSL's, with no distribution; CI's Linux jobs run the step (as bounds.test.mjs does).
  if (process.platform === "win32") return;
  const handedOver = (body: string): string => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "alarm-step-"));
    try {
      fs.writeFileSync(path.join(dir, "step.sh"), script);
      fs.writeFileSync(path.join(dir, "issue.md"), body);
      for (const file of ["output", "summary"]) fs.writeFileSync(path.join(dir, file), "");
      const env = { ...process.env, RUNNER_TEMP: dir, GITHUB_OUTPUT: path.join(dir, "output"), GITHUB_STEP_SUMMARY: path.join(dir, "summary"), RUN_URL: RUN, DECIDE: "success", ALARM: "true", ISSUES: "false" };
      const run = spawnSync("bash", ["--noprofile", "--norc", "-eo", "pipefail", path.join(dir, "step.sh")], { env, encoding: "utf8" });
      assert.equal(run.status, 0, run.stderr);
      const output = fs.readFileSync(path.join(dir, "output"), "utf8").split("\n");
      const delimiter = output[0]!.replace(/^text<</, "");
      assert.ok(delimiter.startsWith("EOF_"), output[0]);
      return output.slice(1, output.lastIndexOf(delimiter)).join("\n");
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  };
  const atCap = `${"a".repeat(TEXT_CAP - 5)}😀\n`;
  assert.equal(Buffer.byteLength(atCap, "utf8"), TEXT_CAP);
  assert.equal(`${handedOver(atCap)}\n`, atCap);
  for (const over of [`${"a".repeat(TEXT_CAP - 4)}😀\n`, `${"😀".repeat(17_500)}\n`]) {
    const text = handedOver(over);
    assert.match(text, /^The text for this issue was over 60000 bytes, too long to hand over: the summary of the run holds it\.\n\nRun: /);
    assert.ok(Buffer.byteLength(text, "utf8") <= TEXT_CAP);
  }
});

test("a summary of another run than the scheduled full one, or of a full run that planned nothing, raises the alarm", () => {
  const cases: readonly [Record<string, unknown>, RegExp][] = [
    [summary({ boundScale: 0.1 }), /of a run at bound scale `0\.1`, not 1/],
    [summary({ boundScale: null }), /of a run at bound scale `null`, not 1/],
    [summary({ scope: "diff" }), /of a `"diff"` run, not a full one/],
    [summary({ scope: null, planned: 0 }), /of a `null` run, not a full one/],
    [summary({ gate: true }), /of a gate run/],
    [summary({ planned: 0 }), /planned no mutant/],
  ];
  for (const [value, reason] of cases) {
    const decision = decide(inputs({ summary: text(value) }));
    assert.equal(decision.alarm, true);
    assert.match(decision.reasons.join("\n"), reason);
  }
});

test("an unconfirmed kill raises the alarm, and the alarm lists each with why its rerun did not confirm it", () => {
  const unconfirmed = [
    { ...mutant(50, "Unconfirmed"), why: "not rerun: past its shard's limit of 64 reruns" },
    { ...mutant(60, "Unconfirmed"), why: "the rerun stopped unclassified too" },
  ];
  const value = summary({ stands: false, problems: ["2 kill(s) stay unconfirmed"], outcomes: { ...OUTCOMES, Killed: 10, Unconfirmed: 2 }, unconfirmed });
  const decision = decide(inputs({ summary: text(value) }));
  assert.equal(decision.alarm, true);
  assert.match(decision.reasons.join("\n"), /2 unconfirmed kill\(s\), each listed below/);
  assert.match(alarmText(decision, RUN), /### Unconfirmed kills\n\n- `src\/a\.ts:50:5` `BooleanLiteral` → `false`: `not rerun: past its shard's limit of 64 reruns`\n- `src\/a\.ts:60:5` `BooleanLiteral` → `false`: `the rerun stopped unclassified too`\n/);
  // Even a summary that claims to stand alarms on one.
  const standing = summary({ outcomes: { ...OUTCOMES, Killed: 10, Unconfirmed: 1 }, unconfirmed: unconfirmed.slice(0, 1) });
  assert.equal(decide(inputs({ summary: text(standing) })).alarm, true);
});

test("the alarm's text shows at most LIST_CAP entries of a list and leaves the rest to the report artifact", () => {
  const many = Array.from({ length: LIST_CAP + 10 }, (_, i) => mutant(i + 1));
  const decision = decide(inputs({ summary: text(summary({ outcomes: { ...OUTCOMES, Survived: many.length }, unexplained: many })) }));
  const body = alarmText(decision, RUN);
  assert.equal(body.match(/^- `src\/a\.ts:/gm)?.length, LIST_CAP);
  assert.match(body, /- … and 10 more, in the artifact `mutation-report` of the run\./);
  assert.match(body, /Survived 60/);
});

test("an argument the script cannot read exits 2 and prints nothing on stdout", () => {
  const good = args("success", "success", "true");
  const cases: readonly (readonly string[])[] = [
    [],
    good.slice(0, -2),
    [...good, "--todos", "success"],
    [...good, "--extra", "x"],
    [...good.slice(0, -1)],
    args("succeeded", "success", "true"),
    args("success", "", "true"),
    args("success", "success", "yes"),
    args("success", "success", "True"),
  ];
  for (const argv of cases) {
    const run = cli(argv, { "report/summary.json": JSON.stringify(summary()) });
    assert.equal(run.code, 2, argv.join(" "));
    assert.deepEqual(run.out, [], argv.join(" "));
    assert.equal(run.written.size, 0, argv.join(" "));
    assert.ok(run.err.length > 0, argv.join(" "));
  }
});

const BOT = { login: ALARM_AUTHOR.login, id: ALARM_AUTHOR.id, type: ALARM_AUTHOR.type };
const issue = (number: number, changes: Record<string, unknown> = {}) => ({ number, title: ALARM_TITLE, state: "open", user: BOT, ...changes });

test("the open alarm issues are the open issues of the workflow's bot with the alarm's exact title, oldest first", () => {
  const pages = [
    [
      issue(30),
      issue(31, { user: { login: "someone", id: 1234, type: "User" } }),
      issue(32, { title: ALARM_TITLE.toLowerCase() }),
      issue(33, { title: `${ALARM_TITLE} ` }),
      issue(34, { title: `Re: ${ALARM_TITLE}` }),
      issue(35, { pull_request: { url: "https://api.github.com/repos/o/r/pulls/35" } }),
    ],
    [
      issue(36, { user: { ...BOT, id: 1 } }),
      issue(37, { user: { ...BOT, login: "github-actions" } }),
      issue(38, { user: { ...BOT, type: "User" } }),
      issue(39, { state: "closed" }),
      issue(12),
      issue(12),
    ],
    [],
  ];
  assert.deepEqual(alarmIssues(JSON.stringify(pages)), { ok: true, value: [12, 30] });
  assert.deepEqual(alarmIssues("[]"), { ok: true, value: [] }, "no page: no alarm issue");
  assert.deepEqual(alarmIssues("[[]]"), { ok: true, value: [] }, "one empty page: no alarm issue");
});

test("pages of issues it cannot read, or an issue without a field it reads, say why", () => {
  const cases: Record<string, string> = {
    "not JSON": "[[",
    "not an array of pages": JSON.stringify({ items: [] }),
    "a page that is not an array": JSON.stringify([issue(1)]),
    "an issue that is not an object": JSON.stringify([[7]]),
    "a number that is a string": JSON.stringify([[issue(1, { number: "1" })]]),
    "a number of 0": JSON.stringify([[issue(0)]]),
    "a fractional number": JSON.stringify([[issue(1.5)]]),
    "no title": JSON.stringify([[{ number: 1, state: "open", user: BOT }]]),
    "a state that is not a string": JSON.stringify([[issue(1, { state: true })]]),
    "no user": JSON.stringify([[issue(1, { user: null })]]),
    "a user without an id": JSON.stringify([[issue(1, { user: { login: BOT.login, type: BOT.type } })]]),
    "a user id that is a string": JSON.stringify([[issue(1, { user: { ...BOT, id: String(BOT.id) } })]]),
    "a user without a type": JSON.stringify([[issue(1, { user: { login: BOT.login, id: BOT.id } })]]),
    "a pull_request that is null": JSON.stringify([[issue(1, { pull_request: null })]]),
    "a pull_request that is a string": JSON.stringify([[issue(1, { pull_request: "yes" })]]),
  };
  for (const [name, text] of Object.entries(cases)) {
    const read = alarmIssues(text);
    assert.equal(read.ok, false, name);
    if (!read.ok) assert.ok(read.why.length > 0, name);
  }
});

test("the closing comment names the run whose checks stand, and the full run they stand on", () => {
  assert.equal(standText(RUN, `${RUNS}/10`), `The scheduled checks stand again, so this issue is closed.\n\nRun: ${RUN}\n\nThe newest full run, which stood: ${RUNS}/10\n\nGitHub's answer to each of the 4 forge calls equals its pin in scripts/forge-answers.json, which check-lines holds to show each of the 11 forge settings.\n`);
  assert.equal(standText(RUN, RUN), `The scheduled checks stand again, so this issue is closed.\n\nRun: ${RUN}\n\nThis run is the full run, and it stood.\n\nGitHub's answer to each of the 4 forge calls equals its pin in scripts/forge-answers.json, which check-lines holds to show each of the 11 forge settings.\n`);
  assert.equal(FORGE.size, 11);
});

test("--alarm-issues prints the open alarm issues one a line, and exits 2 with nothing on stdout on pages it cannot read", () => {
  const listed = cli(["--alarm-issues", "issues.json"], { "issues.json": JSON.stringify([[issue(40), issue(41, { state: "closed" })], [issue(9)]]) });
  assert.equal(listed.code, 0);
  assert.deepEqual(listed.out, ["9", "40"]);
  assert.equal(listed.written.size, 0);
  const none = cli(["--alarm-issues", "issues.json"], { "issues.json": "[[]]" });
  assert.equal(none.code, 0);
  assert.deepEqual(none.out, []);
  const cases: [string, readonly string[], Record<string, string>][] = [
    ["a malformed page", ["--alarm-issues", "issues.json"], { "issues.json": JSON.stringify([[issue(1, { user: null })]]) }],
    ["a missing file", ["--alarm-issues", "issues.json"], {}],
    ["no path", ["--alarm-issues"], {}],
    ["a second path", ["--alarm-issues", "issues.json", "more.json"], { "issues.json": "[[]]" }],
  ];
  for (const [name, argv, files] of cases) {
    const run = cli(argv, files);
    assert.equal(run.code, 2, name);
    assert.deepEqual(run.out, [], name);
    assert.equal(run.written.size, 0, name);
    assert.ok(run.err.length > 0, name);
  }
});

const PINS: Read<string> = { ok: true, value: PIN_TEXT };
const MAIN_RULES = "`GET repos/unbound-logic/logic-spec/rules/branches/main?per_page=100`";
const named = (call: ForgeCall): string => restingOn(call).map((name) => `\`${name}\``).join(", ");
/** A copy of a pinned answer with `edit` applied to it. */
const edited = (call: ForgeCall, edit: (answer: unknown) => void): unknown => {
  const answer = structuredClone(PINNED[call]);
  edit(answer);
  return answer;
};
const obj = (value: unknown): Record<string, unknown> => value as Record<string, unknown>;
const list = (value: unknown): unknown[] => value as unknown[];
/** The same JSON with the keys of every object in reverse order. */
const reorder = (value: unknown): unknown =>
  Array.isArray(value) ? value.map(reorder) : typeof value === "object" && value !== null ? Object.fromEntries(Object.entries(value).reverse().map(([key, each]) => [key, reorder(each)])) : value;

test("the forge's answers stand when each equals its pin, whatever its key order or white space, and a call that differs names the settings resting on it, then each place", () => {
  assert.deepEqual(forgeReasons(forgeAnswers(), PINS), []);
  const respaced = Object.fromEntries(FORGE_CALL_NAMES.map((call) => [call, { ok: true, value: JSON.stringify(reorder(PINNED[call]), null, 4) }]));
  assert.deepEqual(forgeReasons(forgeAnswers(respaced), PINS), []);
  const rules = edited("rules-of-main", (answer) => {
    assert.equal(obj(list(answer)[2])["type"], "pull_request");
    obj(obj(list(answer)[2])["parameters"])["dismiss_stale_reviews_on_push"] = false;
    list(answer).push({ type: "merge_queue", parameters: { merge_method: "SQUASH" } });
  });
  assert.deepEqual(forgeReasons(forgeAnswers({ "rules-of-main": { ok: true, value: JSON.stringify(rules) } }), PINS), [
    `The answer of ${MAIN_RULES} differs from its pin in scripts/forge-answers.json at 2 place(s), so whether GitHub still has the forge setting(s) ${named("rules-of-main")} is not known. If GitHub changed on purpose, a pull request moves the pin.`,
    `In the answer of ${MAIN_RULES}, \`/2/parameters/dismiss_stale_reviews_on_push\` was \`true\` in the pin and is \`false\`.`,
    `In the answer of ${MAIN_RULES}, \`/5\` was absent in the pin and is \`{"type":"merge_queue","parameters":{"merge_method":"SQUASH"}}\`.`,
  ]);
  // The settings of main rest on the ruleset main's own answer as well.
  assert.deepEqual(restingOn("ruleset-main"), restingOn("rules-of-main"));
  assert.equal(restingOn("rules-of-main").length, 9);
  assert.deepEqual(restingOn("release-tags-create"), ["release-tags-restricted"]);
});

test("each change the final review of the hand-picked comparison found unseen raises the alarm, naming its place", () => {
  const probes: readonly (readonly [ForgeCall, string, (answer: unknown) => void])[] = [
    ["rules-of-main", "/2/parameters/dismiss_stale_reviews_on_push", (a) => (obj(obj(list(a)[2])["parameters"])["dismiss_stale_reviews_on_push"] = false)],
    ["rules-of-main", "/2/parameters/require_extra_approval_for_unattributed_changes", (a) => (obj(obj(list(a)[2])["parameters"])["require_extra_approval_for_unattributed_changes"] = false)],
    ["rules-of-main", "/3/parameters/do_not_enforce_on_create", (a) => (obj(obj(list(a)[3])["parameters"])["do_not_enforce_on_create"] = true)],
    ["rules-of-main", "/0/ruleset_id", (a) => list(a).forEach((rule) => (obj(rule)["ruleset_id"] = 1))],
    ["rules-of-main", "/0/ruleset_source_type", (a) => list(a).forEach((rule) => (obj(rule)["ruleset_source_type"] = "Organization"))],
    ["rules-of-main", "/5", (a) => list(a).push({ type: "merge_queue", parameters: { merge_method: "SQUASH" } })],
    ["release-tags-create", "/updated_at", (a) => (obj(a)["updated_at"] = "2026-12-14T00:00:00.000Z")],
    ["release-tags-immutable", "/updated_at", (a) => (obj(a)["updated_at"] = "2026-12-14T00:00:00.000Z")],
    ["release-tags-immutable", "/current_user_can_bypass", (a) => (obj(a)["current_user_can_bypass"] = "always")],
    ["release-tags-create", "/current_user_can_bypass", (a) => (obj(a)["current_user_can_bypass"] = "always")],
    ["ruleset-main", "/current_user_can_bypass", (a) => (obj(a)["current_user_can_bypass"] = "always")],
    ["release-tags-immutable", "/rules/2/parameters", (a) => (obj(list(obj(a)["rules"])[2])["parameters"] = { update_allows_fetch_and_merge: true })],
    ["ruleset-main", "/brand_new", (a) => (obj(a)["brand_new"] = 1)],
    ["ruleset-main", "/created_at", (a) => (obj(a)["created_at"] = "2026-11-28T16:39:02.000Z")],
    ["ruleset-main", "/node_id", (a) => (obj(a)["node_id"] = "RRS_other")],
  ];
  for (const [call, place, edit] of probes) {
    const reasons = forgeReasons(forgeAnswers({ [call]: { ok: true, value: JSON.stringify(edited(call, edit)) } }), PINS);
    assert.ok(reasons[0]?.startsWith(`The answer of \`GET ${FORGE_CALLS[call]}\` differs from its pin`), `${call} ${place}: ${reasons.join("\n")}`);
    assert.ok(reasons.some((reason) => reason.startsWith(`In the answer of \`GET ${FORGE_CALLS[call]}\`, ${code(place)} was `)), `${call} ${place}: ${reasons.join("\n")}`);
  }
});

/** Each place of a JSON value, the value itself first, with the value at it. */
function* places(value: unknown, at: readonly (string | number)[] = []): Generator<readonly [readonly (string | number)[], unknown]> {
  yield [at, value];
  if (Array.isArray(value)) for (const [i, each] of value.entries()) yield* places(each, [...at, i]);
  else if (typeof value === "object" && value !== null) for (const [key, each] of Object.entries(value)) yield* places(each, [...at, key]);
}

const pointerOf = (at: readonly (string | number)[]): string => at.map((segment) => `/${String(segment).replaceAll("~", "~0").replaceAll("/", "~1")}`).join("");
const kindOf = (value: unknown): string => (value === null ? "null" : Array.isArray(value) ? "list" : typeof value);
/** A value of the same type as `value` that differs from it, and one of each other JSON type. */
const others = (value: unknown): readonly unknown[] => [
  ...(typeof value === "string" ? [`${value}x`] : typeof value === "number" ? [value + 1] : typeof value === "boolean" ? [!value] : []),
  ...[null, "x", 1, true, {}, []].filter((each) => kindOf(each) !== kindOf(value)),
];
/** Sets a key as an own, enumerable property, `__proto__` included. */
const own = (target: Record<string, unknown>, key: string, value: unknown): void => {
  Object.defineProperty(target, key, { value, enumerable: true, writable: true, configurable: true });
};

test("every place of every pinned answer is compared: a value or type changed, a key removed or added beside it, or a list element appended or removed gives a reason naming that place", () => {
  const missed: string[] = [];
  let variants = 0;
  for (const call of FORGE_CALL_NAMES) {
    const get = `\`GET ${FORGE_CALLS[call]}\``;
    const expect = (answer: unknown, at: string, what: string): void => {
      variants++;
      const reasons = forgeReasons(forgeAnswers({ [call]: { ok: true, value: JSON.stringify(answer) } }), PINS);
      const place = at === "" ? "the whole answer" : code(at);
      // Every variant is a change, so its canonical text differs and it raises the alarm at its place.
      if (canonical(answer) === canonical(PINNED[call]) || !reasons.some((reason) => reason.startsWith(`In the answer of ${get}, ${place} was `))) missed.push(`${call} ${what} at ${at || "the answer"}`);
    };
    for (const [at, value] of places(PINNED[call])) {
      const pointer = pointerOf(at);
      const set = (replacement: unknown): unknown => {
        if (at.length === 0) return replacement;
        const answer = structuredClone(PINNED[call]);
        const parent = at.slice(0, -1).reduce<unknown>((node, segment) => obj(node)[segment], answer);
        obj(parent)[at.at(-1) ?? ""] = replacement;
        return answer;
      };
      for (const replacement of others(value)) expect(set(replacement), pointer, `${JSON.stringify(replacement)} for ${JSON.stringify(value)}`);
      if (at.length > 0 && !Array.isArray(at.slice(0, -1).reduce<unknown>((node, segment) => obj(node)[segment], PINNED[call]))) {
        const answer = structuredClone(PINNED[call]);
        delete obj(at.slice(0, -1).reduce<unknown>((node, segment) => obj(node)[segment], answer))[at.at(-1) ?? ""];
        expect(answer, pointer, "the key removed");
      }
      if (typeof value === "object" && value !== null && !Array.isArray(value)) {
        for (const key of ["__proto__", "added~/key"]) {
          const answer = structuredClone(PINNED[call]);
          own(obj(at.reduce<unknown>((node, segment) => obj(node)[segment], answer)), key, {});
          expect(answer, `${pointer}${pointerOf([key])}`, `the key ${key} added`);
        }
      }
      if (Array.isArray(value)) {
        const appended = structuredClone(PINNED[call]);
        list(at.reduce<unknown>((node, segment) => obj(node)[segment], appended)).push("added");
        expect(appended, `${pointer}/${value.length}`, "an element appended");
        if (value.length > 0) {
          const removed = structuredClone(PINNED[call]);
          list(at.reduce<unknown>((node, segment) => obj(node)[segment], removed)).pop();
          expect(removed, `${pointer}/${value.length - 1}`, "the last element removed");
        }
      }
    }
  }
  assert.deepEqual(missed, []);
  assert.ok(variants > 400, `${variants} variants`);
});

test("a place's key holding ~ or / is escaped in its JSON Pointer, and a place stands in code", () => {
  const answer = edited("ruleset-main", (a) => {
    own(obj(a), "a/b~c", "`@someone`");
  });
  const reasons = forgeReasons(forgeAnswers({ "ruleset-main": { ok: true, value: JSON.stringify(answer) } }), PINS);
  assert.ok(reasons.includes("In the answer of `GET repos/unbound-logic/logic-spec/rulesets/28298472`, `/a~1b~0c` was absent in the pin and is ``\"`@someone`\"``."), reasons.join("\n"));
});

test("an answer of a ruleset that differs at its version says that its bypass list must be read again, and no other answer does", () => {
  const READ_AGAIN = /The version of the ruleset `([a-z-]+)`, its `updated_at`, moved, so its bypass list must be read again: that pull request also gives Norman's reading of the new version's list, which every Check line citing the list restates\.$/;
  for (const call of ["ruleset-main", "release-tags-create", "release-tags-immutable"] as const) {
    const moved = edited(call, (answer) => void (obj(answer)["updated_at"] = "2027-01-05T09:00:00.000Z"));
    const reasons = forgeReasons(forgeAnswers({ [call]: { ok: true, value: JSON.stringify(moved) } }), PINS);
    assert.equal(READ_AGAIN.exec(reasons[0] ?? "")?.[1], obj(PINNED[call])["name"], reasons.join("\n"));
    assert.equal(reasons.filter((reason) => READ_AGAIN.test(reason)).length, 1);
    // Another place of the same answer says nothing of the list.
    const other = edited(call, (answer) => void (obj(answer)["enforcement"] = "disabled"));
    assert.ok(!forgeReasons(forgeAnswers({ [call]: { ok: true, value: JSON.stringify(other) } }), PINS).some((reason) => READ_AGAIN.test(reason)));
  }
  // A list of rules has no version of its own, whatever its entries hold.
  const rules = list(PINNED["rules-of-main"]).map((rule) => ({ ...obj(rule), updated_at: "2027-01-05T09:00:00.000Z" }));
  assert.ok(!forgeReasons(forgeAnswers({ "rules-of-main": { ok: true, value: JSON.stringify(rules) } }), PINS).some((reason) => READ_AGAIN.test(reason)));
});

test("an answer that differs at more than PLACES_CAP places lists PLACES_CAP of them and counts the rest", () => {
  const rules = edited("rules-of-main", (answer) => {
    for (let i = 0; i < PLACES_CAP + 10; i++) list(answer).push({ type: "deletion" });
  });
  const reasons = forgeReasons(forgeAnswers({ "rules-of-main": { ok: true, value: JSON.stringify(rules) } }), PINS);
  assert.equal(reasons.length, 1 + PLACES_CAP + 1);
  assert.match(reasons[0]!, new RegExp(`at ${PLACES_CAP + 10} place\\(s\\)`));
  assert.equal(reasons.at(-1), `In the answer of ${MAIN_RULES}, 10 more place(s) differ from the pin.`);
});

test("a pin that cannot be read is one reason for each call it fails, which is then not compared", () => {
  const all = (why: string): string[] =>
    FORGE_CALL_NAMES.map((call) => `The pin of \`GET ${FORGE_CALLS[call]}\` in scripts/forge-answers.json cannot be read, so whether GitHub still has the forge setting(s) ${named(call)} is not known: ${code(why)}.`);
  assert.deepEqual(forgeReasons(forgeAnswers(), { ok: false, why: "scripts/forge-answers.json is missing" }), all("scripts/forge-answers.json is missing"));
  const notJson = forgeReasons(forgeAnswers(), { ok: true, value: "{" });
  assert.equal(notJson.length, FORGE_CALL_NAMES.length);
  assert.ok(notJson.every((reason) => reason.includes("cannot be read") && reason.includes("it is not JSON")), notJson.join("\n"));
  const compact = forgeReasons(forgeAnswers(), { ok: true, value: JSON.stringify(JSON.parse(PIN_TEXT)) });
  assert.ok(compact.length === FORGE_CALL_NAMES.length && compact.every((reason) => reason.includes("not in canonical form")), compact.join("\n"));
  // An entry that cannot be read fails only its own call.
  const pin = JSON.parse(PIN_TEXT) as Record<string, Record<string, unknown>>;
  pin["ruleset-main"]!["read"] = "the App";
  const one = forgeReasons(forgeAnswers(), { ok: true, value: `${canonical(pin)}\n` });
  assert.equal(one.length, 1, one.join("\n"));
  assert.match(one[0]!, /^The pin of `GET repos\/unbound-logic\/logic-spec\/rulesets\/28298472` in scripts\/forge-answers\.json cannot be read, .*the pin of ruleset-main says who read it other than as read/);
});

test("the alarm never runs a setting's lacks: an answer equal to a pin that lacks a setting stands, and check-lines refuses that pin", () => {
  const pin = JSON.parse(PIN_TEXT) as Record<string, { answer: unknown }>;
  pin["rules-of-main"]!.answer = list(pin["rules-of-main"]!.answer).filter((rule) => obj(rule)["type"] !== "deletion");
  const text = `${canonical(pin)}\n`;
  const answers = forgeAnswers({ "rules-of-main": { ok: true, value: JSON.stringify(pin["rules-of-main"]!.answer) } });
  assert.deepEqual(forgeReasons(answers, { ok: true, value: text }), []);
  assert.ok(pinFindings(text).some((finding) => finding.includes("does not show the forge setting `main-blocks-deletion`")), pinFindings(text).join("\n"));
});

test("the alarm reads the pin from its own checkout, scripts/forge-answers.json, and from no argument", () => {
  assert.equal(PIN_PATH, fileURLToPath(new URL("../scripts/forge-answers.json", import.meta.url)));
  const broken = cli(args("success", "skipped", "false"), { ...runFiles([run(10)]), [PIN_PATH]: "{" });
  assert.deepEqual(broken.out, ["alarm=true"]);
  assert.match(broken.written.get("alarm.md") ?? "", /- The pin of `GET repos\/unbound-logic\/logic-spec\/rulesets\/28298545` in scripts\/forge-answers\.json cannot be read/);
});

test("readForge reads <dir>/<call>.json for each call of FORGE_CALLS", () => {
  const file = (call: string): string => path.join(FORGE_DIR, `${call}.json`);
  const read = (name: string): Read<string> => (name === file("rules-of-main") ? { ok: true, value: "[]" } : { ok: false, why: `${name} is missing` });
  assert.deepEqual(readForge(FORGE_DIR, read), {
    "rules-of-main": { ok: true, value: "[]" },
    "ruleset-main": { ok: false, why: `${file("ruleset-main")} is missing` },
    "release-tags-create": { ok: false, why: `${file("release-tags-create")} is missing` },
    "release-tags-immutable": { ok: false, why: `${file("release-tags-immutable")} is missing` },
  });
  assert.deepEqual(FORGE_CALL_NAMES, Object.keys(FORGE_CALLS));
});

/** The script of a step of .github/workflows/scheduled.yml, named `name`, as GitHub runs it. */
function stepScript(name: string): string {
  const lines = fs.readFileSync(new URL("../.github/workflows/scheduled.yml", import.meta.url), "utf8").split(/\r?\n/);
  const step = lines.indexOf(`      - name: ${name}`);
  const start = lines.indexOf("        run: |", step) + 1;
  assert.ok(step >= 0 && start > step, `the step ${name} and its script are found`);
  const end = lines.findIndex((line, i) => i >= start && line.trim() !== "" && !line.startsWith("          "));
  return lines.slice(start, end).map((line) => line.slice(10)).join("\n");
}

const FORGE_STEP = "Read the forge settings that rules name";

test("--forge-calls prints each call of FORGE_CALLS as its name and its path, one a line, which the workflow's step accepts", () => {
  const listed = cli(["--forge-calls"]);
  assert.equal(listed.code, 0);
  assert.deepEqual(listed.out, Object.entries(FORGE_CALLS).map(([call, path]) => `${call} ${path}`));
  // The characters the step accepts in a name and in a path, read from its `case` patterns.
  const script = stepScript(FORGE_STEP);
  assert.match(script, /^while read -r name call; do$/m);
  const accepts = (variable: string): RegExp => {
    const pattern = new RegExp(String.raw`^  case "\$${variable}" in ''\|\*\[!([^\]]+)\]\*\) echo "::error::[^"]*"; exit 1 ;; esac$`, "m").exec(script);
    assert.ok(pattern?.[1] !== undefined, `the step checks ${variable}`);
    return new RegExp(`^[${pattern[1].replace(/[\\\]^]/g, "\\$&")}]+$`);
  };
  for (const line of listed.out) {
    const [name = "", ...call] = line.split(" ");
    assert.match(name, accepts("name"), line);
    assert.equal(call.length, 1, line);
    assert.match(call[0] ?? "", accepts("call"), line);
  }
  const extra = cli(["--forge-calls", "more"]);
  assert.equal(extra.code, 2);
  assert.deepEqual(extra.out, []);
});

test("the forge step tries a call again unless GitHub refused it (4xx), three times in all, and keeps its own files in the directory it made", () => {
  // On Windows `bash` may be WSL's, with no distribution; CI's Linux jobs run the step.
  if (process.platform === "win32") return;
  const script = stepScript(FORGE_STEP);
  const key = (call: string): string => FORGE_CALLS[call as ForgeCall].replace(/[^A-Za-z0-9]/g, "_");
  // Each call answers by its plan, one outcome an attempt: ok, net (no answer), or an HTTP status.
  // The stubs and the runner's temporary directory are one directory, which the step may run in more than once.
  const stub = (dir: string): void => {
      const bin = path.join(dir, "bin");
      fs.mkdirSync(bin);
      const gh = [
        "#!/bin/bash",
        'key=$(printf %s "$2" | tr -c A-Za-z0-9 _)',
        'n=$(( $(cat "$STUB/$key.tries" 2>/dev/null || echo 0) + 1 ))',
        'echo "$n" > "$STUB/$key.tries"',
        'outcome=$(sed -n "${n}p" "$STUB/$key.plan" 2>/dev/null)',
        'case "$outcome" in',
        "  ''|ok) echo '{\"answer\":true}' ;;",
        "  net) echo 'error connecting to api.github.com' >&2; exit 1 ;;",
        "  *) echo '{\"message\":\"no\"}'; echo \"gh: no (HTTP $outcome)\" >&2; exit 1 ;;",
        "esac",
      ];
      fs.writeFileSync(path.join(bin, "gh"), `${gh.join("\n")}\n`, { mode: 0o755 });
      fs.writeFileSync(path.join(bin, "sleep"), '#!/bin/sh\nprintf "%s " "$1" >> "$STUB/sleeps"\n', { mode: 0o755 });
      fs.writeFileSync(path.join(dir, "step.sh"), script);
  };
  // One run of the step: the directory it named as its output `dir`, the answers it saved there, the tries of each call and the sleeps.
  const runStep = (dir: string, plans: Readonly<Record<string, readonly string[]>>): { forge: string; files: string[]; tries: Record<string, number>; sleeps: string } => {
      for (const file of fs.readdirSync(dir)) if (/\.(plan|tries)$/.test(file) || file === "sleeps" || file === "output") fs.rmSync(path.join(dir, file));
      for (const [call, plan] of Object.entries(plans)) fs.writeFileSync(path.join(dir, `${key(call)}.plan`), `${plan.join("\n")}\n`);
      fs.writeFileSync(path.join(dir, "output"), "");
      const before = fs.readdirSync(dir);
      const bin = path.join(dir, "bin");
      const env = { ...process.env, PATH: `${bin}${path.delimiter}${process.env["PATH"] ?? ""}`, RUNNER_TEMP: dir, STUB: dir, GITHUB_OUTPUT: path.join(dir, "output") };
      const run = spawnSync("bash", ["--noprofile", "--norc", "-eo", "pipefail", path.join(dir, "step.sh")], { env, encoding: "utf8", cwd: fileURLToPath(new URL("..", import.meta.url)) });
      assert.equal(run.status, 0, run.stderr);
      const output = fs.readFileSync(path.join(dir, "output"), "utf8").split("\n").filter((line) => line !== "");
      assert.equal(output.length, 1, output.join("\n"));
      assert.match(output[0] ?? "", /^dir=./);
      const forge = (output[0] ?? "").slice("dir=".length);
      assert.equal(path.resolve(path.dirname(forge)), path.resolve(dir), forge);
      assert.match(path.basename(forge), /^forge\.[A-Za-z0-9]{6}$/);
      const tries = Object.fromEntries(FORGE_CALL_NAMES.map((call) => [call, Number(fs.readFileSync(path.join(dir, `${key(call)}.tries`), "utf8"))]));
      const sleeps = fs.existsSync(path.join(dir, "sleeps")) ? fs.readFileSync(path.join(dir, "sleeps"), "utf8").trim() : "";
      // Nothing of the step is left outside the directory it made: what is new in RUNNER_TEMP is that
      // directory and what the stubs of gh and sleep wrote.
      const made = fs.readdirSync(dir).filter((file) => !before.includes(file));
      assert.deepEqual(made.filter((file) => file !== path.basename(forge) && !/\.tries$/.test(file) && file !== "sleeps"), []);
      assert.ok(made.includes(path.basename(forge)), forge);
      return { forge, files: fs.readdirSync(forge).filter((file) => file.endsWith(".json")).sort(), tries, sleeps };
  };
  const inTemp = <T>(body: (dir: string) => T): T => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "forge-step-"));
    try {
      stub(dir);
      return body(dir);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  };
  const read = (plans: Readonly<Record<string, readonly string[]>>): { files: string[]; tries: Record<string, number>; sleeps: string } =>
    inTemp((dir) => {
      const { files, tries, sleeps } = runStep(dir, plans);
      return { files, tries, sleeps };
    });
  assert.deepEqual(read({}), {
    files: FORGE_CALL_NAMES.map((call) => `${call}.json`).sort(),
    tries: { "rules-of-main": 1, "ruleset-main": 1, "release-tags-create": 1, "release-tags-immutable": 1 },
    sleeps: "",
  });
  assert.deepEqual(read({ "rules-of-main": ["502", "net", "ok"], "ruleset-main": ["401"], "release-tags-create": ["404", "ok"], "release-tags-immutable": ["net", "500", "503", "ok"] }), {
    files: ["rules-of-main.json"],
    tries: { "rules-of-main": 3, "ruleset-main": 1, "release-tags-create": 1, "release-tags-immutable": 3 },
    sleeps: "15 30 15 30",
  });
  assert.deepEqual(read({ "rules-of-main": ["403"], "ruleset-main": ["net", "502", "ok"], "release-tags-create": ["429", "ok"], "release-tags-immutable": ["net", "ok"] }), {
    files: ["release-tags-immutable.json", "ruleset-main.json"],
    tries: { "rules-of-main": 1, "ruleset-main": 3, "release-tags-create": 1, "release-tags-immutable": 2 },
    sleeps: "15 30 15",
  });
  // A second run in the same RUNNER_TEMP, as a re-run on one runner would be, writes to a directory of
  // its own: the answer GitHub refuses it is missing there, though the first run saved one.
  inTemp((dir) => {
    const first = runStep(dir, {});
    const second = runStep(dir, { "ruleset-main": ["403"] });
    assert.notEqual(path.resolve(second.forge), path.resolve(first.forge));
    assert.deepEqual(first.files, FORGE_CALL_NAMES.map((call) => `${call}.json`).sort());
    assert.deepEqual(second.files, FORGE_CALL_NAMES.filter((call) => call !== "ruleset-main").map((call) => `${call}.json`).sort());
    assert.deepEqual(fs.readdirSync(first.forge).filter((file) => file.endsWith(".json")).sort(), first.files, "the first run's answers stay where it saved them");
  });
});

/** The lines of a step of .github/workflows/scheduled.yml, named `name`, up to the next step or the end of its job. */
function stepLines(name: string): string[] {
  const lines = fs.readFileSync(new URL("../.github/workflows/scheduled.yml", import.meta.url), "utf8").split(/\r?\n/);
  const step = lines.indexOf(`      - name: ${name}`);
  assert.ok(step >= 0, `the step ${name} is found`);
  const end = lines.findIndex((line, i) => i > step && (line.startsWith("      - ") || (line.trim() !== "" && !line.startsWith("       "))));
  return lines.slice(step, end < 0 ? undefined : end);
}

test("the forge step hands Decide the directory it made for this run, and Decide reads the forge answers from it alone", () => {
  const forge = stepLines(FORGE_STEP);
  assert.equal(forge[1], "        id: forge");
  const script = stepScript(FORGE_STEP).split("\n");
  const made = script.indexOf('dir="$(mktemp -d "$RUNNER_TEMP/forge.XXXXXX")"');
  assert.ok(made > script.indexOf("set -euo pipefail") && script.indexOf("set -euo pipefail") >= 0, "the directory is made under set -e");
  assert.equal(script[made + 1], 'echo "dir=$dir" >> "$GITHUB_OUTPUT"');
  assert.ok(script.slice(0, made).every((line) => !line.includes("$dir")), "nothing uses the directory before it is made");
  assert.equal(script.filter((line) => /\bdir=/.test(line)).length, 2, "the directory is set once and handed over once");
  const decide = stepLines("Decide");
  assert.ok(decide.includes("          FORGE_DIR: ${{ steps.forge.outputs.dir }}"), decide.join("\n"));
  const run = stepScript("Decide");
  assert.equal(run.match(/--forge /g)?.length, 1, run);
  assert.match(run, / --forge "\$FORGE_DIR" /);
  assert.doesNotMatch(fs.readFileSync(new URL("../.github/workflows/scheduled.yml", import.meta.url), "utf8"), /\$RUNNER_TEMP\/forge"/);
});

test("a forge answer that is missing or not JSON is one reason that names the settings resting on it, which is then not compared", () => {
  assert.deepEqual(forgeReasons(forgeAnswers({ "release-tags-create": { ok: false, why: "forge/release-tags-create.json is missing" } }), PINS), [
    "The answer of `GET repos/unbound-logic/logic-spec/rulesets/28298545` cannot be read, so whether GitHub still has the forge setting(s) `release-tags-restricted` is not known: `forge/release-tags-create.json is missing`.",
  ]);
  const notJson = forgeReasons(forgeAnswers({ "rules-of-main": { ok: true, value: "<html>" } }), PINS);
  assert.equal(notJson.length, 1, notJson.join("\n"));
  assert.ok(notJson[0]!.startsWith(`The answer of ${MAIN_RULES} cannot be read, so whether GitHub still has the forge setting(s) ${named("rules-of-main")} is not known: \`it is not JSON: `), notJson[0]);
});

test("an answer that differs from its pin, or one the run could not save, raises the alarm on every run, weekly or daily", () => {
  const rules = list(PINNED["rules-of-main"]).filter((rule) => obj(rule)["type"] !== "non_fast_forward");
  const differs = forgeAnswers({ "rules-of-main": { ok: true, value: JSON.stringify(rules) } });
  for (const decision of [decide(inputs({ forge: differs })), decide({ ...daily([run(10)]), forge: differs })]) {
    assert.equal(decision.alarm, true);
    assert.deepEqual(decision.reasons, forgeReasons(differs, PINS));
    assert.ok(decision.reasons[0]!.startsWith(`The answer of ${MAIN_RULES} differs from its pin`), decision.reasons[0]);
  }
  const both = decide(inputs({ todos: "failure", forge: differs }));
  assert.equal(both.reasons.length, 1 + forgeReasons(differs, PINS).length);
  assert.match(both.reasons[0]!, /^The job `todos`/);
  assert.deepEqual(cli(args("success", "skipped", "false"), runFiles([run(10)])).out, ["alarm=false", `full_run=${RUNS}/10`], "the pinned answers stand");
  const unsaved: Record<string, string> = { [PIN_PATH]: PIN_TEXT, ...runFiles([run(10)]), ...forgeFiles() };
  const lost = path.join(FORGE_DIR, "release-tags-immutable.json");
  delete unsaved[lost];
  const out: string[] = [];
  const written = new Map<string, string>();
  const missing = main(args("success", "skipped", "false"), { out: (line) => out.push(line), err: () => {} }, (file) => (file in unsaved ? { ok: true, value: unsaved[file]! } : { ok: false, why: `${file} is missing` }), (file, value) => written.set(file, value), () => NOW);
  assert.equal(missing, 0);
  assert.deepEqual(out, ["alarm=true"]);
  assert.ok((written.get("alarm.md") ?? "").includes(`whether GitHub still has the forge setting(s) \`release-tags-immutable\` is not known: ${code(`${lost} is missing`)}.`), written.get("alarm.md"));
  const alarm = cli(args("success", "skipped", "false"), { ...runFiles([run(10)]), [path.join(FORGE_DIR, "release-tags-immutable.json")]: "{" });
  assert.deepEqual(alarm.out, ["alarm=true"]);
  const text = alarm.written.get("alarm.md") ?? "";
  assert.match(text, /- The answer of `GET repos\/unbound-logic\/logic-spec\/rulesets\/28298503` cannot be read, so whether GitHub still has the forge setting\(s\) `release-tags-immutable` is not known: `it is not JSON: /);
});

test("the decision cannot run without the forge answers: --forge is required, as an absolute path", () => {
  const argv = args("success", "success", "true");
  const at = argv.indexOf("--forge");
  const run2 = cli([...argv.slice(0, at), ...argv.slice(at + 2)], { "report/summary.json": JSON.stringify(summary()) });
  assert.equal(run2.code, 2);
  assert.deepEqual(run2.out, []);
  assert.match(run2.err.join("\n"), /missing --forge/);
  for (const dir of ["", ".", "forge", path.join("..", "forge")]) {
    const relative = cli([...argv.slice(0, at + 1), dir, ...argv.slice(at + 2)], { "report/summary.json": JSON.stringify(summary()) });
    assert.equal(relative.code, 2, dir);
    assert.deepEqual(relative.out, [], dir);
    assert.match(relative.err.join("\n"), /is not an absolute path/, dir);
  }
});

test("the alarm job runs no npm ci, so scripts/scheduled-alarm.ts and each file it imports import only node: built-ins and files of this repository", () => {
  const repo = fileURLToPath(new URL("..", import.meta.url));
  const seen = new Set<string>();
  const wrong: string[] = [];
  const visit = (file: string): void => {
    if (seen.has(file)) return;
    seen.add(file);
    const source = ts.createSourceFile(file, fs.readFileSync(file, "utf8"), ts.ScriptTarget.Latest, true, ts.ScriptKind.TS);
    const imports = (node: ts.Node, specifier: ts.Node | undefined): void => {
      const at = `${path.relative(repo, file).replace(/\\/g, "/")}:${source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1}`;
      if (specifier === undefined || !ts.isStringLiteral(specifier)) return void wrong.push(`${at} imports a module it names only when it runs`);
      const name = specifier.text;
      // node:module could require a package, by createRequire.
      if (name.startsWith("node:") && name !== "node:module") return;
      if (!name.startsWith("./") && !name.startsWith("../")) return void wrong.push(`${at} imports ${name}`);
      const target = path.resolve(path.dirname(file), name);
      if (path.relative(repo, target).startsWith("..") || !fs.statSync(target, { throwIfNoEntry: false })?.isFile()) return void wrong.push(`${at} imports ${name}, not a file of this repository`);
      visit(target);
    };
    const walk = (node: ts.Node): void => {
      if (ts.isImportDeclaration(node) || (ts.isExportDeclaration(node) && node.moduleSpecifier !== undefined)) imports(node, node.moduleSpecifier);
      else if (ts.isImportEqualsDeclaration(node) && ts.isExternalModuleReference(node.moduleReference)) imports(node, node.moduleReference.expression);
      else if (ts.isImportTypeNode(node)) imports(node, ts.isLiteralTypeNode(node.argument) ? node.argument.literal : undefined);
      else if (ts.isCallExpression(node) && (node.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(node.expression) && node.expression.text === "require"))) imports(node, node.arguments[0]);
      ts.forEachChild(node, walk);
    };
    walk(source);
  };
  visit(path.join(repo, "scripts", "scheduled-alarm.ts"));
  assert.deepEqual(wrong, []);
  assert.deepEqual([...seen].map((file) => path.relative(repo, file).replace(/\\/g, "/")).sort(), ["scripts/check-lines.ts", "scripts/scheduled-alarm.ts"]);
});
