// The report of a kernel mutation run (.github/workflows/mutation.yml). It merges the shards'
// Stryker reports, checks that together they hold every mutant of the plan exactly once, each from
// the shard the plan dealt it to, and prints the outcomes by file. A Timeout is counted apart and
// never as caught. "Unexplained survivors" are the Survived and NoCoverage mutants: a mutant that a
// precise equivalence comment names and that survives, which the shards ran as any other, carries
// its reason and is counted as Ignored; such a mutant that a test catches, or that times out, fails
// the report, since the comment's reason then does not hold. The plan fails on a mutant a Stryker
// comment ignores. A mutant Stryker reports Killed counts as killed when the stop verdict its test
// command printed (scripts/mutation/run-tests.mjs) says a failure that counts as evidence stopped
// it, or that its test file's process exhausted its capped heap, which no runner's speed brings
// about; those heap kills are listed apart for review. A kill on a time bound, or on a failure that
// counts as neither, rests on elapsed time alone:
// its shard reran it right after its own run, with four times the room, in a run that placed only
// such kills (scripts/mutation/lib.mjs, "confirmation"). The report recomputes each shard's
// selection, checks that the rerun's report holds exactly the selected mutants and the extras
// placed with them, and takes each selected mutant's outcome from it by a closed table (`outcome`
// below): a failure that counts as evidence, an exhausted heap, or a second stop on time after a
// first, counts as caught; a rerun that survives makes a survivor, and one that times out a
// Timeout; any other rerun, a kill past the shard's limit and a kill without a verdict leave the
// mutant Unconfirmed, which fails the report, since the run then cannot say whether a test catches
// it. So does a mutant run that its shard's deadline left unstarted, the `budget` verdict, in either
// pass, and each shard whose deadline did so is a problem of its own, with the count
// (scripts/mutation/lib.mjs, "shard deadline"); each shard's time left before its job's limit is
// printed with its margins, warned of under half its reserve. A diff run lists
// each unexplained survivor and each Timeout, which the release rule needs at none. The score is
// reported, not a gate: survivors and timeouts never fail the job; a shard that failed, a report
// that does not match the plan, or an unconfirmed kill does. With --gate, the report is the diff
// gate of a pull request (.github/workflows/mutation-gate.yml): it also fails when the scope holds
// an unexplained survivor or a Timeout, and lists them beside the mutants of the scope that a
// comment ignores, with each comment's reason. Every run lists the kills that time alone confirmed,
// and those an exhausted heap stopped.
// Rules: `mutation-triage-and-sharding` and `governance-pr-flow` in docs/design-review.md.
//
//   node scripts/mutation/report.mjs --plan DIR --reports DIR --out DIR
//        [--plan-result R] [--shards-result R] [--stryker-result R] [--gate]
//
// --plan is the plan's directory (plan.json); --reports holds one directory a shard,
// mutation-shard-K, with Stryker's mutation.json, the records its test command left, dry-run.json,
// ratios.jsonl and verdicts.jsonl, and time-left.json, which its keep step wrote, and, when the
// shard reran kills, the first four of its rerun in confirm/. A Killed mutant's stop verdict is read from its run's verdict record when the record
// holds its id, and from its output otherwise (scripts/mutation/lib.mjs, "verdict record"); a
// record missing from a run that was to place kills, a line of one that does not read, and an id
// that names no mutant of its run's report are problems. From the records the report prints each
// Stryker run's margins, warning when one is below 2. --out
// receives summary.md, stops.json (the Killed mutants of the first pass by stop verdict and shard,
// each rerun with its outcome, each unconfirmed kill with the reason, and each run's margins; empty
// when the plan failed or holds no mutant) and summary.json on every run it judges, a failed plan
// or shard included, and survivors.txt and merged.json when the plan holds a mutant. A report that
// throws, as on a malformed plan.json or mutation.json, writes none of them, which the alarm of the
// scheduled full run reads as a missing summary. The results are those of the workflow's plan and
// shard jobs. --stryker-result is the outcome of the plan job's dry run, which starts Stryker once
// whatever the scope holds: `failed` makes Stryker's failure to start a problem of its own, named
// first.
//
// summary.json is the run in a form a program reads, such as the alarm of the scheduled full run
// (.github/workflows/scheduled.yml). Its digest is the last line the report writes to stderr,
// which the workflow's log keeps while it sends stdout, the summary's text, elsewhere, so a log
// alone says what it holds; before it, the log names each problem, up to 20, and each unconfirmed
// kill, up to 50, with the reason, so that a run that does not stand says why without its
// artifact, and each kill by an exhausted heap, up to 50, which counts on resource evidence and
// is listed for review. Its baseline of known survivors is the precise equivalence comments in
// src/: a mutant one names that survives is known, and the plan refuses every mutant a Stryker
// comment ignores, so every unexplained survivor is new; a comment that a test refutes, or whose
// mutant times out, is listed under `refuted` and is also a problem of the run. Its keys:
//   format       2, the version of this shape
//   gate         whether the run was the gate of a pull request (--gate)
//   scope, base, commit   the plan's scope, base and commit; null when the plan did not succeed
//   boundScale   the scale of the first pass's bounds, 1 unless a test dispatch set it; null when
//                the plan did not succeed or did not record it
//   stands       false when the run has a problem, an unconfirmed kill included: then it shows
//                nothing about the tests
//   problems     why the run does not stand, each as summary.md lists it
//   planned      the mutants the plan dealt to the shards
//   outcomes     the count of each status, as summary.md's row All counts them
//   unexplained  each Survived and NoCoverage mutant, new against the baseline
//   timeouts     each Timeout, never counted as caught
//   refuted      each mutant a precise equivalence comment names that a test caught or that timed
//                out, with the comment's place
//   unconfirmed  each Unconfirmed mutant, with `why` it stays so
//   heap         the kills of the first pass that stopped on an exhausted heap, caught at once
//   confirmation the reruns: { scale, limit, rerun, assertion, heap, time, survived, timeouts,
//                errors, unconfirmed, over }: the rerun's scale (null when the plan did not record it) and
//                each shard's limit; the kills rerun and, summing to them, how each rerun ended; and
//                the kills past a shard's limit, which were not rerun
//   statusDigest the SHA-256, in hex, of the sorted lines `<mutant key>\t<status>` of the planned
//                mutants, which two runs of one commit and scope share when their outcomes agree,
//                whatever their bound scale; null when the plan did not succeed
// A mutant is { status, file, line, column, mutator, replacement }, its line and column from 1.

import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import {
  CAUGHT_KINDS,
  CONFIRM_FACTOR,
  CONFIRM_LIMIT,
  EQUIVALENT_REASON_PREFIX,
  SHARD_IGNORE_REASON,
  STOP_KINDS,
  UNRUN_KINDS,
  confirmationShare,
  countProblems,
  formatMargins,
  fromReport,
  margins,
  mutantKey,
  parseTimeLeft,
  readTimeouts,
  readVerdictRecord,
  rerunRoomProblem,
  stopOf,
  tally,
} from "./lib.mjs";

const { values: args } = parseArgs({
  options: {
    plan: { type: "string" },
    reports: { type: "string" },
    out: { type: "string" },
    "plan-result": { type: "string", default: "success" },
    "shards-result": { type: "string", default: "success" },
    "stryker-result": { type: "string", default: "" },
    gate: { type: "boolean", default: false },
  },
});

const problems = [];
// With --gate: what the scope holds that the gate refuses, apart from a run that does not stand.
const refused = [];
// Lines for the log alone, before its last line, the digest: the shards' margins and the unconfirmed
// kills; finish() adds the problems.
const logged = [];
// Workflow warnings of every run, which never fail it: margins below 2 and unreadable ratio lines.
const notices = [];
const out = args.out;
fs.mkdirSync(out, { recursive: true });
const lines = [args.gate ? "## Kernel mutation gate" : "## Kernel mutation report", ""];
// The kinds of stop stops.json counts, and the outcomes of a rerun it counts.
const kinds = [...STOP_KINDS, "no-verdict"];
const RERUN_OUTCOMES = ["assertion", "heap", "time", "survived", "timeouts", "errors", "unconfirmed"];
const noReruns = () => ({ rerun: 0, ...Object.fromEntries(RERUN_OUTCOMES.map((k) => [k, 0])), over: 0 });
// stops.json, which every run writes: empty until the plan's mutants are judged.
let stops = { kinds, all: Object.fromEntries(kinds.map((k) => [k, 0])), shards: [], rerunShards: [], reruns: [], unconfirmed: [], heapKills: [], margins: [] };
// summary.json, which every run writes: filled in as the run is judged, and with no mutant until then.
const summary = {
  format: 2,
  gate: args.gate,
  scope: null,
  base: null,
  commit: null,
  boundScale: null,
  stands: true,
  problems: [],
  planned: 0,
  outcomes: tally([]),
  unexplained: [],
  timeouts: [],
  refuted: [],
  unconfirmed: [],
  heap: 0,
  confirmation: { scale: null, limit: CONFIRM_LIMIT, ...noReruns() },
  statusDigest: null,
};
/** A mutant as summary.json lists it. */
const entry = (m) => ({ status: m.status, file: m.file, line: m.sl, column: m.sc + 1, mutator: m.mutator, replacement: String(m.replacement) });
/** The SHA-256 of the sorted lines `<mutant key>\t<status>` of a list of mutants. */
const statusDigest = (list) =>
  crypto
    .createHash("sha256")
    .update(list.map((m) => `${mutantKey(m)}\t${m.status}`).sort().join("\n"))
    .digest("hex");
const finish = () => {
  fs.writeFileSync(path.join(out, "stops.json"), `${JSON.stringify(stops, null, 2)}\n`);
  summary.stands = problems.length === 0;
  summary.problems = [...problems];
  fs.writeFileSync(path.join(out, "summary.json"), `${JSON.stringify(summary, null, 2)}\n`);
  if (problems.length > 0) {
    lines.push("### Problems", "", ...problems.slice(0, 100).map((p) => `- ${p}`), "");
    if (problems.length > 100) lines.push(`- … and ${problems.length - 100} more`, "");
  }
  if (args.gate) {
    const verdict = problems.length > 0 ? "fails: the run does not stand" : refused.length > 0 ? `fails: ${refused.join(" and ")}` : "passes";
    lines.push(`**The gate ${verdict}.**`, "");
  }
  const text = `${lines.join("\n")}\n`;
  fs.writeFileSync(path.join(out, "summary.md"), text);
  console.log(text);
  for (const l of logged) console.error(l);
  for (const p of problems.slice(0, 20)) console.error(`problem: ${p}`);
  if (problems.length > 20) console.error(`problem: … and ${problems.length - 20} more, in summary.json`);
  for (const w of notices) console.error(w);
  if (problems.length > 0) console.error(`::error::the mutation run does not stand: ${problems.length} problem(s), listed in the summary`);
  if (refused.length > 0) console.error(`::error::the mutation gate fails: ${refused.join(" and ")}, listed in the summary`);
  const digest = {
    stands: summary.stands,
    scope: summary.scope,
    planned: summary.planned,
    outcomes: summary.outcomes,
    unexplained: summary.unexplained.length,
    timeouts: summary.timeouts.length,
    refuted: summary.refuted.length,
    unconfirmed: summary.unconfirmed.length,
    rerun: summary.confirmation.rerun,
    confirmedTime: summary.confirmation.time,
    heapKills: summary.heap + summary.confirmation.heap,
    statusDigest: summary.statusDigest,
  };
  console.error(`summary.json: ${JSON.stringify(digest)}`);
  process.exit(problems.length + refused.length > 0 ? 1 : 0);
};

if (args["stryker-result"] === "failed") {
  problems.push("Stryker itself cannot start: the plan job's dry run, which runs no mutant, failed, so no shard could run either; that job's log says why");
}
const planFile = path.join(args.plan ?? "", "plan.json");
if (args["plan-result"] !== "success" || !fs.existsSync(planFile)) {
  problems.push(`the plan did not succeed (${args["plan-result"]}), so no shard stands for the scope`);
  finish();
}
const plan = JSON.parse(fs.readFileSync(planFile, "utf8"));
lines.push(`Scope: ${plan.scope}, ${plan.described}. Commit ${plan.head.slice(0, 7)}.`, "");
summary.scope = plan.scope;
summary.base = plan.base ?? null;
summary.commit = plan.head;
summary.boundScale = typeof plan.boundScale === "number" ? plan.boundScale : null;
summary.confirmation.scale = typeof plan.confirmScale === "number" ? plan.confirmScale : null;
summary.planned = plan.mutants.length;
summary.outcomes = tally(plan.ignored.map((m) => ({ ...m, status: "Ignored" })));
summary.statusDigest = statusDigest([]);

if (plan.mutants.length === 0) {
  if (!["skipped", "success"].includes(args["shards-result"])) problems.push(`the plan made no shard, and the shards' result is ${args["shards-result"]}`);
  lines.push(`Nothing to mutate: the scope holds no mutant${plan.ignored.length > 0 ? ` (${plan.ignored.length} ignored by a comment)` : ""}.`, "");
  finish();
}
if (args["shards-result"] !== "success") problems.push(`the plan made ${plan.shards} shard(s), and their result is ${args["shards-result"]}`);

// The verdict record of a Stryker run, beside its report: a Map from each mutant id to its distinct
// verdict lines. A record missing from a run that `required` it, a line that does not read and an id
// that names no mutant of `report` are problems, and the stops of a run without a record rest on
// their output alone.
const verdictRecord = (file, label, report, required) => {
  if (!fs.existsSync(file)) {
    if (required) problems.push(`${label} left no verdict record, so the stops of its kills rest on their output alone`);
    return new Map();
  }
  const { verdicts, problems: unread } = readVerdictRecord(fs.readFileSync(file, "utf8"));
  for (const p of unread) problems.push(`the verdict record of ${label}: ${p}`);
  const ids = new Set(Object.values(report.files ?? {}).flatMap((each) => (each.mutants ?? []).map((m) => m.id)));
  const strangers = [...verdicts.keys()].filter((id) => !ids.has(id));
  if (strangers.length > 0) {
    problems.push(`the verdict record of ${label} names ${strangers.length} mutant id(s) that its report does not hold: ${strangers.slice(0, 5).map((id) => JSON.stringify(id)).join(", ")}${strangers.length > 5 ? ", …" : ""}`);
  }
  return verdicts;
};

// Each shard's results: the mutants it ran, without those its ignorer left to other shards, each
// Killed one with its stop as its verdict record or its output gives it.
const results = [];
const sources = new Map();
const rawByKey = new Map();
const ignoredRaw = new Map();
for (let k = 0; k < plan.shards; k += 1) {
  const file = path.join(args.reports ?? "", `mutation-shard-${k}`, "mutation.json");
  if (!fs.existsSync(file)) {
    problems.push(`shard ${k} left no report`);
    continue;
  }
  const report = JSON.parse(fs.readFileSync(file, "utf8"));
  const verdicts = verdictRecord(path.join(args.reports ?? "", `mutation-shard-${k}`, "verdicts.jsonl"), `the first pass of shard ${k}`, report, true);
  for (const [name, entry] of Object.entries(report.files ?? {})) {
    if (!sources.has(name)) sources.set(name, { language: entry.language, source: entry.source });
    for (const raw of entry.mutants) {
      const m = fromReport(name, raw);
      if (m.status === "Ignored") {
        // A mutant a Stryker comment ignores, which the plan refuses, is Ignored in each shard holding it.
        if (m.reason !== SHARD_IGNORE_REASON && !ignoredRaw.has(mutantKey(m))) ignoredRaw.set(mutantKey(m), { ...raw, id: `${k}-${raw.id}` });
        continue;
      }
      results.push({ ...m, shard: k, stop: m.status === "Killed" ? stopOf(m, verdicts) : null });
      rawByKey.set(mutantKey(m), { ...raw, id: `${k}-${raw.id}` });
    }
  }
}

// Every planned mutant once, from the shard the plan dealt it to, and nothing beside them.
const where = (list) => list.map((m) => `${mutantKey(m)} in shard ${m.shard}`);
for (const p of countProblems(where(plan.mutants), where(results))) problems.push(p);

// Each shard's rerun: the report recomputes its selection from the plan and the shard's own report,
// and checks that the rerun's report holds exactly the selected mutants and the extras placed with
// them; the rerun's ignorer leaves every other mutant of its locations Ignored, as a Stryker
// comment would, and the report skips those. It also checks that the rerun's own dry-run record
// names the plan's rerun scale and the configured timeout factor, the room a second stop on time
// rests on (lib.mjs, rerunRoomProblem), whatever the workflow handed the rerun.
let configuredFactor = null;
try {
  configuredFactor = readTimeouts(fs.readFileSync(new URL("../../stryker.config.json", import.meta.url), "utf8")).factor;
} catch (error) {
  problems.push(`stryker.config.json gives no timeout factor to check each rerun's room against: ${error.message}`);
}
const firstPass = Array.from({ length: plan.shards }, () => new Map());
for (const m of results) firstPass[m.shard].set(mutantKey(m), { status: m.status, stop: m.stop });
// The rerun's result of each selected mutant, or null when the rerun's report does not hold it.
const rerunOf = new Map();
// The kills past a shard's limit, which it did not rerun.
const pastLimit = new Set();
const selectedIn = [];
// The mutant runs of each shard's rerun that its deadline left unstarted.
const rerunUnstarted = Array.from({ length: plan.shards }, () => 0);
for (let k = 0; k < plan.shards; k += 1) {
  const { selected, over, extras } = confirmationShare(plan, k, firstPass[k]);
  selectedIn.push(selected.length);
  for (const m of over) pastLimit.add(mutantKey(m));
  const file = path.join(args.reports ?? "", `mutation-shard-${k}`, "confirm", "mutation.json");
  const found = new Map();
  if (fs.existsSync(file)) {
    const report = JSON.parse(fs.readFileSync(file, "utf8"));
    // A rerun that had kills to confirm placed them, so it was to leave a verdict record.
    const verdicts = verdictRecord(path.join(args.reports ?? "", `mutation-shard-${k}`, "confirm", "verdicts.jsonl"), `the rerun of shard ${k}`, report, selected.length > 0);
    const listed = [];
    for (const [name, each] of Object.entries(report.files ?? {})) {
      for (const raw of each.mutants ?? []) {
        const m = fromReport(name, raw);
        if (m.status === "Ignored") continue;
        listed.push(mutantKey(m));
        found.set(mutantKey(m), { status: m.status, reason: m.reason, stop: m.status === "Killed" ? stopOf(m, verdicts) : null });
      }
    }
    const label = (key) => `${key} in the rerun of shard ${k}`;
    for (const p of countProblems([...selected, ...extras].map((m) => label(mutantKey(m))), listed.map(label))) problems.push(p);
    const record = path.join(args.reports ?? "", `mutation-shard-${k}`, "confirm", "dry-run.json");
    const room = rerunRoomProblem(fs.existsSync(record) ? fs.readFileSync(record, "utf8") : undefined, { scale: plan.confirmScale, factor: configuredFactor });
    if (room !== null) problems.push(`the rerun of shard ${k} ${room}, so its stops on time do not show the room a second stop needs`);
  } else if (selected.length > 0) {
    problems.push(`shard ${k} left no report of its rerun, which was to confirm ${selected.length} kill(s) that rest on elapsed time alone`);
  }
  for (const m of selected) rerunOf.set(mutantKey(m), found.get(mutantKey(m)) ?? null);
  rerunUnstarted[k] = [...found.values()].filter((r) => r.stop?.kind === "budget").length;
}

// Each shard whose deadline left mutant runs unstarted, in either pass, is a problem of the run, with
// the count; each of their mutants stays Unconfirmed and is listed with why.
for (let k = 0; k < plan.shards; k += 1) {
  const first = results.filter((m) => m.shard === k && m.stop?.kind === "budget").length;
  if (first + rerunUnstarted[k] > 0) {
    problems.push(`shard ${k}'s deadline left ${first + rerunUnstarted[k]} mutant run(s) unstarted (first pass ${first}, rerun ${rerunUnstarted[k]}): its mutant runs did not fit in the shard job's time limit less its reserve`);
  }
}

// The outcomes of the planned mutants, by file.
const describe = (m) => `${m.file}:${m.sl}:${m.sc + 1} ${m.mutator} → ${String(m.replacement).replace(/\s+/g, " ").slice(0, 160)}`;
const output = (r) => JSON.stringify(String(r.reason ?? "").slice(-300));
const ran = new Map(results.map((m) => [`${mutantKey(m)} in shard ${m.shard}`, m]));
// The first pass: a Killed mutant is killed on an `assertion` verdict, a stop that shows a test told
// it apart, or on a `heap` verdict, an exhausted heap that the mutant's own allocation brought
// about; one whose run ran no test takes its row from UNRUN_ROWS; any other kill is Unconfirmed
// until its rerun, with its stop, and one without a verdict is a problem, which no rerun repairs.
/**
 * The closed table of a first-pass kill whose run ran no test, one row for each kind of
 * UNRUN_KINDS: a kind without one stops the report before it judges anything. Such a mutant is
 * never rerun, since its kind is not one of RERUN_KINDS.
 */
const UNRUN_ROWS = {
  budget: () => ({ status: "Unconfirmed", unrun: true, why: "not run: its shard's deadline came before this mutant run could end" }),
};
const unrowed = UNRUN_KINDS.filter((k) => typeof UNRUN_ROWS[k] !== "function");
if (unrowed.length > 0 || Object.keys(UNRUN_ROWS).length !== UNRUN_KINDS.length) throw new Error(`the first pass's table of runs that ran no test has no row for ${JSON.stringify(unrowed)}, or a row for no kind`);
const judged = (p) => {
  const r = ran.get(`${mutantKey(p)} in shard ${p.shard}`);
  const m = { ...p, status: r?.status ?? "Pending" };
  if (m.status !== "Killed") return m;
  const stop = r.stop;
  if (CAUGHT_KINDS.includes(stop.kind)) return { ...m, stop };
  if (UNRUN_KINDS.includes(stop.kind)) return { ...m, stop, ...UNRUN_ROWS[stop.kind]() };
  if (!stop.problem) return { ...m, status: "Unconfirmed", stop };
  problems.push(`${describe(m)} in shard ${m.shard} is Killed, but its test command left ${stop.problem}: run-tests did not stop as designed, so the kill is not counted. Its output ends: ${output(r)}`);
  return { ...m, status: "Unconfirmed", stop: { kind: "no-verdict", file: null, test: null, problem: stop.problem }, why: `its test command left ${stop.problem}` };
};
const TIME_KINDS = ["test-time", "file-time"];
// The statuses a rerun passes on as they are: a survivor, a Timeout, a mutant in error.
const CARRIED = ["Survived", "NoCoverage", "Timeout", "CompileError", "RuntimeError", "Pending"];
/**
 * The closed table of a mutant's outcome after its shard's rerun, from its first-pass stop and the
 * rerun's result. A mutant its shard did not select is as the first pass judged it, unless it is a
 * kill past the shard's limit, which stays Unconfirmed. A selected one, whose first stop is one of
 * RERUN_KINDS:
 *   rerun Killed on `assertion`                        Killed, confirmed by a failure
 *   rerun Killed on `heap`                             Killed, confirmed by an exhausted heap
 *   rerun Killed on a time bound, after one             Killed, confirmed by time
 *   rerun Killed on a time bound, after `unclassified`  Unconfirmed: one stop on time is not two
 *   rerun Killed `unclassified`                         Unconfirmed
 *   rerun Killed `budget`, which ran no test            Unconfirmed: not rerun
 *   rerun Killed without a verdict                      Unconfirmed, and a problem of its own
 *   rerun Survived, NoCoverage, Timeout or in error     that status
 *   any other status, or no rerun result                Unconfirmed
 * A rerun Killed with a verdict takes its row from RERUN_ROWS, which holds one for each kind of
 * STOP_KINDS: a kind without one stops the report before it judges anything.
 */
const RERUN_ROWS = {
  assertion: () => ({ status: "Killed", confirmed: "assertion" }),
  heap: () => ({ status: "Killed", confirmed: "heap" }),
  "test-time": (first) => afterTime(first, "test-time"),
  "file-time": (first) => afterTime(first, "file-time"),
  unclassified: (first) => ({ status: "Unconfirmed", why: first === "unclassified" ? "the rerun stopped unclassified too" : `the rerun stopped unclassified, after a stop on ${first}` }),
  budget: () => ({ status: "Unconfirmed", unrun: true, why: "not rerun: its shard's deadline came before this rerun could end" }),
};
/** A rerun's stop on a time bound: a second after a first confirms; after `unclassified`, it is one. */
const afterTime = (first, kind) =>
  TIME_KINDS.includes(first) ? { status: "Killed", confirmed: "time" } : { status: "Unconfirmed", why: `stopped ${first}, then on ${kind} in the rerun: one stop on time is not two` };
const rowless = STOP_KINDS.filter((k) => typeof RERUN_ROWS[k] !== "function");
if (rowless.length > 0 || Object.keys(RERUN_ROWS).length !== STOP_KINDS.length) throw new Error(`the rerun's table has no row for ${JSON.stringify(rowless)}, or a row for no kind`);
const outcome = (m) => {
  const key = mutantKey(m);
  if (pastLimit.has(key)) return { ...m, status: "Unconfirmed", over: true, why: `not rerun: past its shard's limit of ${CONFIRM_LIMIT} reruns` };
  if (!rerunOf.has(key)) return m;
  const r = rerunOf.get(key);
  if (r === null) return { ...m, status: "Unconfirmed", rerun: null, why: "not rerun: its shard's rerun report does not hold it" };
  const rerun = { status: r.status, stop: r.status === "Killed" ? r.stop : null };
  const at = { ...m, rerun };
  if (r.status === "Killed") {
    const s = rerun.stop;
    if (!s.problem) return { ...at, ...RERUN_ROWS[s.kind](m.stop.kind) };
    problems.push(`${describe(m)} in shard ${m.shard} is Killed in its rerun, but its test command left ${s.problem}: run-tests did not stop as designed. Its output ends: ${output(r)}`);
    return { ...at, rerun: { ...rerun, stop: { kind: "no-verdict", file: null, test: null, problem: s.problem } }, status: "Unconfirmed", why: `the rerun left ${s.problem}` };
  }
  if (CARRIED.includes(r.status)) return { ...at, status: r.status };
  return { ...at, status: "Unconfirmed", why: `the rerun reports it ${JSON.stringify(r.status)}` };
};
const stopText = (s) => (s.kind === "no-verdict" ? "no verdict" : `${s.kind}, ${s.file}${s.test === null ? "" : `, ${JSON.stringify(s.test)}`}`);
// A mutant a precise equivalence comment names ran as any other: while it survives it counts as
// Ignored, with the comment's reason; a test that catches it, a loop its rerun confirms, or a
// timeout refutes the comment. One left Unconfirmed neither refutes nor confirms it, and is listed
// with the comment: a shard whose placed mutants slow its tests stops the named mutants it holds,
// which survive elsewhere (runs 47721753364, 47761414203 and 47767931474 in docs/design-review.md).
const equivalent = new Map((plan.equivalent ?? []).map((m) => [mutantKey(m), m]));
const outcomes = plan.mutants.map((p) => {
  const m = outcome(judged(p));
  const named = equivalent.get(mutantKey(m));
  if (!named) return m;
  if (m.status === "Survived" || m.status === "NoCoverage") return { ...m, status: "Ignored", reason: `${EQUIVALENT_REASON_PREFIX}${named.reason}`, equivalent: true };
  if (m.status === "Killed" || m.status === "Timeout") {
    problems.push(`${describe(m)} is named by the precise equivalence comment at ${named.comment}, and the run reports it ${m.status}${m.confirmed === "time" ? ", by time confirmed in its rerun" : m.confirmed === "heap" || m.stop?.kind === "heap" ? ", by an exhausted heap" : ""}: the comment's reason does not hold`);
    summary.refuted.push({ ...entry(m), comment: named.comment });
  }
  return { ...m, comment: named.comment };
});
const unconfirmed = outcomes.filter((m) => m.status === "Unconfirmed");
if (unconfirmed.length > 0) {
  problems.push(
    `${unconfirmed.length} kill(s) stay unconfirmed: Stryker reports them Killed, but neither a failure that counts as evidence, nor an exhausted heap, nor a second stop on time shows that a test catches them, or their run started no test before its shard's deadline, so the run cannot say whether one does; each is listed with the reason under "Unconfirmed kills"`,
  );
}
const equivalentCount = outcomes.filter((m) => m.equivalent).length;
const ignored = plan.ignored.map((m) => ({ ...m, status: "Ignored" }));
const files = [...new Set([...outcomes, ...ignored].map((m) => m.file))].sort();
const percent = (n, d) => (d === 0 ? "n/a" : `${((100 * n) / d).toFixed(2)}%`);
const row = (name, list) => {
  const t = tally(list);
  const valid = t.Killed + t.Unconfirmed + t.Timeout + t.Survived + t.NoCoverage;
  const errors = t.CompileError + t.RuntimeError + t.Pending;
  return `| ${name} | ${percent(t.Killed + t.Unconfirmed + t.Timeout, valid)} | ${percent(t.Killed, valid)} | ${t.Killed} | ${t.Unconfirmed} | ${t.Timeout} | ${t.Survived} | ${t.NoCoverage} | ${t.Ignored} | ${errors} | ${t.Survived + t.NoCoverage} |`;
};
lines.push(
  "| File | Stryker score | Killed only | Killed | Unconfirmed | Timeout | Survived | NoCoverage | Ignored | Errors | Unexplained |",
  "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ...files.map((f) => row(f, [...outcomes, ...ignored].filter((m) => m.file === f))),
  row("**All**", [...outcomes, ...ignored]),
  "",
  "The columns count each mutant's outcome after its shard's rerun. Stryker score counts as Stryker does, every mutant counted Killed or Unconfirmed and every Timeout as caught, but after the rerun, so a kill that survived its rerun counts against it. Killed only counts only Killed: the mutants whose test command stopped on a failure that counts as evidence, its `assertion` stop verdict, or on an exhausted heap, its `heap` verdict, in the first pass or the rerun, and those that stopped on a time bound in both. Unconfirmed counts the other kills, which the rerun did not confirm, and which fail the run; like a Timeout, a mutant whose tests ran past the timeout, such a mutant is not shown to be caught. Unexplained is Survived plus NoCoverage, a mutant that survived its rerun included. Each unexplained survivor and each Timeout is to be killed by a test or, where no test can tell it from the original, recorded by a precise equivalence comment (`// mutation-equivalent next-line`) that gives its reason. Errors are CompileError, RuntimeError and mutants left without an outcome.",
  "",
  `Ignored counts the ${equivalentCount} mutant(s) that a precise equivalence comment names and that survived; the plan refuses every mutant a Stryker comment ignores. Stryker itself runs these and reports them as Survived, so its own score counts them against the tests; this table counts them as Ignored, with the comment's reason, and neither score here counts them. The run fails when a test catches one of them, its rerun confirms a stop on time, or one times out, since the comment's reason then does not hold. One that is Unconfirmed is neither: it is listed with its comment, not counted as Ignored.`,
  "",
);
// Every mutant Stryker reports Killed in the first pass, by its stop verdict and shard.
const killed = outcomes.filter((m) => m.stop);
const byKind = (list) => Object.fromEntries(kinds.map((k) => [k, list.filter((m) => m.stop.kind === k).length]));
const shardStops = Array.from({ length: plan.shards }, (_, k) => ({ shard: k, ...byKind(killed.filter((m) => m.shard === k)) }));
const stopRow = (name, counts) => `| ${name} | ${kinds.map((k) => counts[k]).join(" | ")} |`;
lines.push(
  "### Kills by stop verdict",
  "",
  `| Shard | ${kinds.map((k) => (k === "no-verdict" ? "no verdict" : k)).join(" | ")} |`,
  `| ---: | ${kinds.map(() => "---:").join(" | ")} |`,
  ...shardStops.map((s) => stopRow(s.shard, s)),
  stopRow("**All**", byKind(killed)),
  "",
  "Each mutant Stryker reports Killed in its shard's first pass, by why its test command stopped (scripts/mutation/run-tests.mjs): `assertion`, a failure that counts as evidence before any time bound, which counts as caught at once; `heap`, the test file's process exhausted its heap, capped at the same size in every run, which counts as caught at once too and is listed below; `test-time` and `file-time`, the test or file bound, which a slow runner reaches as surely as a loop; `unclassified`, a failure that counts as neither; `budget`, a run that started no test, since Stryker's timeout for it would have ended after its shard's deadline, which leaves the mutant Unconfirmed and fails the run; `no verdict`, a test command that stated none, which fails the run. Those stopped on a bound or unclassified are rerun, below. merged.json, which Stryker's report viewer reads, keeps the first pass's own statuses, so it shows each of these mutants as `Killed`; stops.json holds their verdicts and reruns.",
  "",
);
// How each rerun ended, by shard: the outcomes of the mutants selected, and the kills past the limit.
const rerunOutcome = (m) => {
  if (m.confirmed) return m.confirmed;
  const s = m.rerun?.status;
  if (s === "Survived" || s === "NoCoverage") return "survived";
  if (s === "Timeout") return "timeouts";
  if (s === "CompileError" || s === "RuntimeError" || s === "Pending") return "errors";
  return "unconfirmed";
};
const inRerun = (m) => m.rerun !== undefined || m.over === true;
const countReruns = (list) => {
  const c = noReruns();
  for (const m of list) {
    if (m.over) c.over += 1;
    else {
      c.rerun += 1;
      c[rerunOutcome(m)] += 1;
    }
  }
  return c;
};
const reran = outcomes.filter(inRerun);
const rerunShards = Array.from({ length: plan.shards }, (_, k) => ({ shard: k, ...countReruns(reran.filter((m) => m.shard === k)) }));
const rerunAll = countReruns(reran);
const rerunRow = (name, c) => `| ${name} | ${c.rerun} | ${c.assertion} | ${c.heap} | ${c.time} | ${c.survived} | ${c.timeouts} | ${c.errors} | ${c.unconfirmed} | ${c.over} |`;
lines.push(
  "### Reruns of the kills that rest on elapsed time alone",
  "",
  "| Shard | Rerun | assertion | heap | time | survived | Timeout | errors | unconfirmed | past the limit |",
  "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ...rerunShards.map((c) => rerunRow(c.shard, c)),
  rerunRow("**All**", rerunAll),
  "",
  `Right after its own Stryker run, each shard reran the kills of its first pass that stopped on a time bound or unclassified, at most ${CONFIRM_LIMIT}, in a Stryker run that placed only them, with run-tests' bounds and Stryker's timeout ${CONFIRM_FACTOR} times wider${summary.confirmation.scale === null ? "" : `, at scale ${summary.confirmation.scale}`}: \`assertion\`, a failure that counts as evidence, \`heap\`, an exhausted heap, and \`time\`, a second stop on a time bound after a first, count as caught; a mutant that survived the rerun is a survivor, one that timed out a Timeout, and one in error is counted so. The rest, \`unconfirmed\`, a rerun its shard's deadline left unstarted among them, and those past the limit, which were not rerun, stay Unconfirmed and fail the run.`,
  "",
);
// How close each Stryker run came to its bounds, from the records its test command left
// (scripts/mutation/lib.mjs, "margins"): a warning when a ratio passes half the room, never a
// failure, and a record that cannot be read leaves its row empty.
const readOptional = (file) => {
  try {
    return fs.readFileSync(file, "utf8");
  } catch {
    return undefined;
  }
};
const marginRows = [];
for (let k = 0; k < plan.shards; k += 1) {
  const dir = path.join(args.reports ?? "", `mutation-shard-${k}`);
  // The time the shard had left before its job's time limit when its mutant runs ended, which its
  // keep step records (lib.mjs, "shard deadline"), on the first pass's row.
  const timeLeft = parseTimeLeft(readOptional(path.join(dir, "time-left.json")));
  marginRows.push({ shard: k, pass: "first", ...margins(readOptional(path.join(dir, "dry-run.json")), readOptional(path.join(dir, "ratios.jsonl"))), timeLeft });
  if (selectedIn[k] > 0) {
    marginRows.push({ shard: k, pass: "rerun", ...margins(readOptional(path.join(dir, "confirm", "dry-run.json")), readOptional(path.join(dir, "confirm", "ratios.jsonl"))) });
  }
}
const passName = (m) => (m.pass === "first" ? "first pass" : "rerun");
const marginLines = marginRows.map((m) => formatMargins(`shard ${m.shard} ${passName(m)}`, m));
for (const m of marginRows.filter((row) => row.timeLeft)) marginLines.push(`shard ${m.shard} time left: ${m.timeLeft.left} s before the job's time limit, reserve ${m.timeLeft.reserve} s`);
for (const m of marginRows) {
  const label = `shard ${m.shard}, ${passName(m)}`;
  if (m.tight) {
    notices.push(
      `::warning title=Mutation margin::${label}: a mutant run took ${Math.max(m.max?.ratio ?? 0, m.maxElapsed ?? 0)} times its dry run, more than half the room of its bounds, ${m.room} times (factor ${m.factor} at scale ${m.scale ?? 1}), a margin below 2`,
    );
  }
  if (m.timeLeft && 2 * m.timeLeft.left < m.timeLeft.reserve) {
    notices.push(
      `::warning title=Shard reserve::shard ${m.shard} had ${m.timeLeft.left} s left before its job's time limit when its mutant runs ended, under half its reserve of ${m.timeLeft.reserve} s: the reserve may not cover what follows the last mutant run`,
    );
  }
  if (m.skipped > 0) notices.push(`::warning title=Ratio record::${label}: ${m.skipped} line(s) of the ratio record could not be read and were skipped`);
}
logged.push(...marginLines.map((l) => `margins: ${l}`));
lines.push(
  "### Margins",
  "",
  "```text",
  ...marginLines,
  "```",
  "",
  "Each Stryker run of a shard, its first pass and its rerun, from the records its test command left: D, the dry run's time, which runs no mutant on the run's instrumented code; the slowest file in it and that file's bound; the largest ratio of a file's time in a mutant run to its dry-run time, among the files that passed whose bound is relative, the factor times their dry-run time above the test floor; the largest ratio of a mutant run's time to D; and heap, the largest peak of a file's old generation in the dry run, against the peak above which the dry run refuses to run, the heap cap over its room (scripts/mutation/lib.mjs, \"heap cap\"). A shard's time left is the time before its job's time limit when its keep step ran, after its mutant runs, against the reserve its deadline kept back for what follows them (scripts/mutation/lib.mjs, \"shard deadline\"); under half the reserve, the run warns of it and does not fail. A file's bound is the scale times the larger of its floor and the factor times its dry-run time, so a ratio past half the factor times the scale, the room of the bounds, leaves a margin below 2, which the run warns of and does not fail on.",
  "",
);

const all = tally([...outcomes, ...ignored]);
const unexplained = all.Survived + all.NoCoverage;
lines.push(
  `**Unexplained survivors: ${unexplained}. Timeouts: ${all.Timeout}. Unconfirmed kills: ${all.Unconfirmed}.** ${
    args.gate ? "This run is a gate: it fails unless all three are 0." : "Before a v* tag, a diff run since the previous tag and a full run on the commit to be tagged must each report all three at 0 (mutation-triage-and-sharding in docs/design-review.md)."
  }`,
  "",
  "An unconfirmed kill fails the run, whether or not a precise equivalence comment names it: its first pass stopped without a failure that counts as evidence, and its rerun neither showed one, nor exhausted its heap, nor stopped on time a second time, or did not run, so the run cannot say whether a test catches it.",
  "",
);
if (args.gate) {
  if (unexplained > 0) refused.push(`${unexplained} unexplained survivor(s)`);
  if (all.Timeout > 0) refused.push(`${all.Timeout} Timeout(s)`);
}

const survivors = outcomes.filter((m) => m.status === "Survived" || m.status === "NoCoverage");
const timeouts = outcomes.filter((m) => m.status === "Timeout");
summary.outcomes = all;
summary.unexplained = survivors.map(entry);
summary.timeouts = timeouts.map(entry);
summary.unconfirmed = unconfirmed.map((m) => ({ ...entry(m), why: m.why ?? "not rerun" }));
summary.heap = outcomes.filter((m) => m.stop?.kind === "heap").length;
summary.confirmation = { ...summary.confirmation, ...rerunAll };
summary.statusDigest = statusDigest(outcomes);
fs.writeFileSync(
  path.join(out, "survivors.txt"),
  [...survivors.map((m) => `${m.status}\t${describe(m)}`), ...timeouts.map((m) => `Timeout\t${describe(m)}`)].join("\n") + "\n",
);
const scoped = plan.scope === "diff" ? `the diff since ${plan.base}` : "the scope";
const inScope = plan.scope === "diff" ? ` in the diff since ${plan.base}` : args.gate ? " in the scope" : "";
if (plan.scope === "diff" || args.gate) {
  lines.push(`### Unexplained survivors in ${scoped}`, "");
  lines.push(...(survivors.length === 0 ? ["None."] : ["```text", ...survivors.map((m) => `${m.status === "NoCoverage" ? "NoCoverage " : ""}${describe(m)}`), "```"]), "");
  lines.push(`### Timeouts in ${scoped}, not counted as caught`, "");
  lines.push(...(timeouts.length === 0 ? ["None."] : ["```text", ...timeouts.map(describe), "```"]), "");
  if (args.gate) {
    // What the gate lets pass on a written reason alone, for the pull request's reviewer to read.
    const excused = [...ignored, ...outcomes.filter((m) => m.equivalent)];
    lines.push(`### Mutants in ${scoped} that a comment ignores, with its reason`, "");
    lines.push(
      ...(excused.length === 0
        ? ["None."]
        : ["```text", ...excused.slice(0, 100).map((m) => `${describe(m)}\n    ${m.reason}`), ...(excused.length > 100 ? [`… and ${excused.length - 100} more, in merged.json`] : []), "```"]),
      "",
    );
  }
} else {
  lines.push("Each survivor and timeout is listed in survivors.txt, in the run's report artifact.", "");
}
const listedUpTo100 = (list, show) => (list.length === 0 ? ["None."] : ["```text", ...list.slice(0, 100).map(show), ...(list.length > 100 ? [`… and ${list.length - 100} more, in stops.json`] : []), "```"]);
const namedAt = (m) => (m.comment ? `; named at ${m.comment}` : "");
// The kills that time alone confirmed, a loop as far as the run can tell: counted as caught, and
// listed for review.
const timeKills = outcomes.filter((m) => m.confirmed === "time");
lines.push(`### Kills confirmed by time alone${inScope}`, "");
lines.push(...listedUpTo100(timeKills, (m) => `${describe(m)}  [${stopText(m.stop)}; then ${stopText(m.rerun.stop)} in the rerun; shard ${m.shard}${namedAt(m)}]`), "");
// The kills an exhausted heap stopped, in the first pass or the rerun: counted as caught, and listed
// for review, since a mutant that only holds more memory than its original would be among them.
const heapKills = outcomes.filter((m) => m.stop?.kind === "heap" || m.confirmed === "heap");
const heapLine = (m) => `${describe(m)}  [${m.confirmed === "heap" ? `${stopText(m.stop)}; then ${stopText(m.rerun.stop)} in the rerun` : stopText(m.stop)}; shard ${m.shard}${namedAt(m)}]`;
lines.push(`### Kills by an exhausted heap${inScope}`, "");
lines.push(...listedUpTo100(heapKills, heapLine), "");
lines.push(`### Unconfirmed kills${inScope}, which fail the run`, "");
const unconfirmedLine = (m) => `${describe(m)}  [${stopText(m.stop)}; ${m.why ?? "not rerun"}; shard ${m.shard}${namedAt(m)}]`;
lines.push(...listedUpTo100(unconfirmed, unconfirmedLine), "");
logged.push(...unconfirmed.slice(0, 50).map((m) => `unconfirmed: ${unconfirmedLine(m)}`));
if (unconfirmed.length > 50) logged.push(`unconfirmed: … and ${unconfirmed.length - 50} more, in stops.json`);
logged.push(...heapKills.slice(0, 50).map((m) => `heap kill: ${heapLine(m)}`));
if (heapKills.length > 50) logged.push(`heap kill: … and ${heapKills.length - 50} more, in stops.json`);
const verdictOf = (s) => (s ? { kind: s.kind, file: s.file, test: s.test } : null);
stops = {
  kinds,
  all: byKind(killed),
  shards: shardStops,
  rerunShards,
  reruns: reran.map((m) => ({
    mutant: describe(m),
    key: mutantKey(m),
    shard: m.shard,
    first: verdictOf(m.stop),
    rerun: m.over || m.rerun === null ? null : { status: m.rerun.status, stop: verdictOf(m.rerun.stop) },
    outcome: m.over ? "over" : rerunOutcome(m),
    status: m.status,
  })),
  unconfirmed: unconfirmed.map((m) => ({
    mutant: describe(m),
    key: mutantKey(m),
    shard: m.shard,
    kind: m.stop.kind,
    file: m.stop.file,
    test: m.stop.test,
    named: equivalent.has(mutantKey(m)),
    problem: m.stop.problem ?? null,
    why: m.why ?? "not rerun",
  })),
  heapKills: heapKills.map((m) => ({ mutant: describe(m), key: mutantKey(m), shard: m.shard, pass: m.confirmed === "heap" ? "rerun" : "first", file: (m.confirmed === "heap" ? m.rerun.stop : m.stop).file })),
  margins: marginRows,
};

// The shards' reports as one, which Stryker's report viewer reads. A mutant a Stryker comment
// ignores that no shard's ranges held, and so no shard reported, comes from the plan, which
// refuses one.
const merged = { schemaVersion: "1.0", thresholds: { high: 80, low: 60 }, files: {} };
const fromPlan = (m, n) => ({
  id: `plan-${n}`,
  mutatorName: m.mutator,
  replacement: m.replacement,
  location: { start: { line: m.sl, column: m.sc + 1 }, end: { line: m.el, column: m.ec + 1 } },
  status: "Ignored",
  statusReason: m.reason,
});
for (const f of files) {
  const mutants = [
    ...outcomes
      .filter((m) => m.file === f)
      .map((m) => {
        const raw = rawByKey.get(mutantKey(m));
        return raw && m.equivalent ? { ...raw, status: "Ignored", statusReason: m.reason } : raw;
      }),
    ...ignored.filter((m) => m.file === f).map((m, n) => ignoredRaw.get(mutantKey(m)) ?? fromPlan(m, `${f}-${n}`)),
  ].filter(Boolean);
  merged.files[f] = { ...(sources.get(f) ?? { language: "typescript", source: "" }), mutants };
}
fs.writeFileSync(path.join(out, "merged.json"), JSON.stringify(merged));

finish();
