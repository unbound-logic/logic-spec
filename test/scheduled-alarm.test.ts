// Tests of scripts/scheduled-alarm.ts, the decision of the alarm of the scheduled checks
// (.github/workflows/scheduled.yml): the checks stand only when every condition is shown, and a
// result, a summary or an argument the script cannot read raises the alarm or exits 2.

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { ERRORS, LIST_CAP, STATUSES, TEXT_CAP, alarmText, code, decide, main, parseSummary, readText, type Inputs, type JobResult, type Mutant, type Read } from "../scripts/scheduled-alarm.ts";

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

function inputs(changes: Partial<Inputs> = {}): Inputs {
  return { todos: "success", mutation: "success", expectMutation: true, summary: text(summary()), ...changes };
}

const root = fs.mkdtempSync(path.join(os.tmpdir(), "scheduled-alarm-"));
after(() => fs.rmSync(root, { recursive: true, force: true, maxRetries: 5 }));

/** Runs the command line; `files` stands in for the disk it reads, and what it writes is returned. */
function cli(argv: readonly string[], files: Record<string, string> = {}) {
  const out: string[] = [];
  const err: string[] = [];
  const written = new Map<string, string>();
  const read = (file: string): Read<string> => (file in files ? { ok: true, value: files[file]! } : { ok: false, why: `${file} is missing` });
  const code = main(argv, { out: (line) => out.push(line), err: (line) => err.push(line) }, read, (file, value) => written.set(file, value));
  return { code, out, err, written };
}

const args = (todos: string, mutation: string, expect: string) => ["--todos", todos, "--mutation", mutation, "--expect-mutation", expect, "--summary", "report/summary.json", "--run-url", RUN, "--out", "alarm.md"];

test("a weekly run whose todos and full mutation run pass, with no unexplained survivor or Timeout, raises no alarm", () => {
  const decision = decide(inputs());
  assert.equal(decision.alarm, false);
  assert.deepEqual(decision.reasons, []);
  const run = cli(args("success", "success", "true"), { "report/summary.json": JSON.stringify(summary()) });
  assert.equal(run.code, 0);
  assert.deepEqual(run.out, ["alarm=false"]);
  assert.equal(run.written.size, 0, "no alarm text is written");
});

test("a daily run, with no mutation run due, stands on its todos alone and reads no summary", () => {
  let reads = 0;
  const code = main(args("success", "skipped", "false"), { out: () => {}, err: () => {} }, () => {
    reads += 1;
    return { ok: false, why: "unread" };
  });
  assert.equal(code, 0);
  assert.equal(reads, 0);
  assert.equal(decide(inputs({ mutation: "skipped", expectMutation: false, summary: { ok: false, why: "unread" } })).alarm, false);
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
  assert.ok(big.length <= TEXT_CAP, `${big.length} characters`);
  assert.match(big, /^The scheduled checks do not stand\.\n/);
  assert.match(big, /\n… The text was cut to fit an issue: the run's summary and the artifact `mutation-report` hold all of it\.\n$/);
  const short = alarmText(decide(inputs({ todos: "failure" })), RUN);
  assert.ok(!short.includes("The text was cut"));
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
