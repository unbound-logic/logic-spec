// The report of a kernel mutation run (.github/workflows/mutation.yml). It merges the shards'
// Stryker reports, checks that together they hold every mutant of the plan exactly once, each from
// the shard the plan dealt it to, and prints the outcomes by file. A Timeout is counted apart and
// never as caught. "Unexplained survivors" are the Survived and NoCoverage mutants: a mutant ignored
// by a disable comment carries its reason and is counted as Ignored, and so is a mutant that a
// precise equivalence comment names and that survives, which the shards ran as any other; such a
// mutant that a test catches, or that times out, fails the report, since the comment's reason then
// does not hold. A mutant Stryker reports Killed counts as killed only when the stop verdict its
// test command printed (scripts/mutation/run-tests.mjs) says a failure that counts as evidence
// stopped it. A kill on a time bound, or with no such failure, is Unconfirmed: counted apart,
// listed, never counted as caught, and not refused by the gate until a later run confirms it, also
// when a precise equivalence comment names the mutant, since such a run neither refutes nor
// confirms the comment; a kill without a verdict fails the report, since the test command did not
// stop as designed. A diff run lists each unexplained survivor and each Timeout, which the release
// rule needs at none. The score is reported, not a gate: survivors and timeouts never fail the job;
// a shard that failed or a report that does not match the plan does. With --gate, the report is
// the diff gate of a pull request (.github/workflows/mutation-gate.yml): it also fails when the
// scope holds an unexplained survivor or a Timeout, lists them beside the mutants of the scope that
// a comment ignores, with each comment's reason, and annotates each unconfirmed kill it lets pass.
// Rules: `mutation-triage-and-sharding` and `governance-pr-flow` in docs/design-review.md.
//
//   node scripts/mutation/report.mjs --plan DIR --reports DIR --out DIR
//        [--plan-result R] [--shards-result R] [--stryker-result R] [--gate]
//
// --plan is the plan's directory (plan.json); --reports holds one directory a shard,
// mutation-shard-K, with Stryker's mutation.json and the records its test command left, dry-run.json
// and ratios.jsonl, from which the report prints the shard's margins, warning when one is below 2;
// --out receives summary.md, stops.json (the Killed mutants by stop verdict and shard, each
// unconfirmed kill, and each shard's margins; empty when the plan failed or holds no mutant) and summary.json on every run it judges, a failed plan or shard included,
// and survivors.txt and merged.json when the plan holds a mutant. A report that throws, as on a
// malformed plan.json or mutation.json, writes none of them, which the alarm of the scheduled full
// run reads as a missing summary. The results are those of the workflow's plan and shard jobs.
// --stryker-result is the outcome of the plan job's dry run, which starts Stryker once whatever
// the scope holds: `failed` makes Stryker's failure to start a problem of its own, named first.
//
// summary.json is the run in a form a program reads, such as the alarm of the scheduled full run
// (.github/workflows/scheduled.yml). Its digest is the last line the report writes to stderr,
// which the workflow's log keeps while it sends stdout, the summary's text, elsewhere, so a log
// alone says what it holds. Its baseline of known survivors is the comments in src/: a mutant a
// disable comment ignores, or that a precise equivalence comment names and that survives, is
// known, so every unexplained survivor is new; a comment that a test refutes, or whose mutant
// times out, is listed under `refuted` and is also a problem of the run. Its keys:
//   format       1, the version of this shape
//   gate         whether the run was the gate of a pull request (--gate)
//   scope, base, commit   the plan's scope, base and commit; null when the plan did not succeed
//   stands       false when the run has a problem: then it shows nothing about the tests
//   problems     why the run does not stand, each as summary.md lists it
//   planned      the mutants the plan dealt to the shards
//   outcomes     the count of each status, as summary.md's row All counts them
//   unexplained  each Survived and NoCoverage mutant, new against the baseline
//   timeouts     each Timeout, never counted as caught
//   refuted      each mutant a precise equivalence comment names that a test caught or that timed
//                out, with the comment's place
// A mutant is { status, file, line, column, mutator, replacement }, its line and column from 1.

import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { EQUIVALENT_REASON_PREFIX, SHARD_IGNORE_REASON, STOP_KINDS, countProblems, formatMargins, fromReport, margins, mutantKey, parseStopVerdict, tally } from "./lib.mjs";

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
// With --gate: the workflow annotations of what the gate lets pass for now.
const warnings = [];
// Lines for the log alone, before its last line, the digest: the shards' margins.
const logged = [];
// Workflow warnings of every run, which never fail it: margins below 2 and unreadable ratio lines.
const notices = [];
const out = args.out;
fs.mkdirSync(out, { recursive: true });
const lines = [args.gate ? "## Kernel mutation gate" : "## Kernel mutation report", ""];
// The kinds of stop stops.json counts, and its content, which every run writes: empty until the
// plan's mutants are judged.
const kinds = [...STOP_KINDS, "no-verdict"];
let stops = { kinds, all: Object.fromEntries(kinds.map((k) => [k, 0])), shards: [], unconfirmed: [], margins: [] };
// summary.json, which every run writes: filled in as the run is judged, and with no mutant until then.
const summary = { format: 1, gate: args.gate, scope: null, base: null, commit: null, stands: true, problems: [], planned: 0, outcomes: tally([]), unexplained: [], timeouts: [], refuted: [] };
/** A mutant as summary.json lists it. */
const entry = (m) => ({ status: m.status, file: m.file, line: m.sl, column: m.sc + 1, mutator: m.mutator, replacement: String(m.replacement) });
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
  for (const w of [...notices, ...warnings]) console.error(w);
  if (problems.length > 0) console.error(`::error::the mutation run does not stand: ${problems.length} problem(s), listed in the summary`);
  if (refused.length > 0) console.error(`::error::the mutation gate fails: ${refused.join(" and ")}, listed in the summary`);
  const digest = { stands: summary.stands, scope: summary.scope, planned: summary.planned, unexplained: summary.unexplained.length, timeouts: summary.timeouts.length, refuted: summary.refuted.length, unconfirmed: summary.outcomes.Unconfirmed };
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
summary.planned = plan.mutants.length;
summary.outcomes = tally(plan.ignored.map((m) => ({ ...m, status: "Ignored" })));

if (plan.mutants.length === 0) {
  if (!["skipped", "success"].includes(args["shards-result"])) problems.push(`the plan made no shard, and the shards' result is ${args["shards-result"]}`);
  lines.push(`Nothing to mutate: the scope holds no mutant${plan.ignored.length > 0 ? ` (${plan.ignored.length} ignored by a comment)` : ""}.`, "");
  finish();
}
if (args["shards-result"] !== "success") problems.push(`the plan made ${plan.shards} shard(s), and their result is ${args["shards-result"]}`);

// Each shard's results: the mutants it ran, without those its ignorer left to other shards.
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
  for (const [name, entry] of Object.entries(report.files ?? {})) {
    if (!sources.has(name)) sources.set(name, { language: entry.language, source: entry.source });
    for (const raw of entry.mutants) {
      const m = fromReport(name, raw);
      if (m.status === "Ignored") {
        // A mutant a disable comment ignores is ignored in every shard whose ranges hold it.
        if (m.reason !== SHARD_IGNORE_REASON && !ignoredRaw.has(mutantKey(m))) ignoredRaw.set(mutantKey(m), { ...raw, id: `${k}-${raw.id}` });
        continue;
      }
      results.push({ ...m, shard: k });
      rawByKey.set(mutantKey(m), { ...raw, id: `${k}-${raw.id}` });
    }
  }
}

// Every planned mutant once, from the shard the plan dealt it to, and nothing beside them.
const where = (list) => list.map((m) => `${mutantKey(m)} in shard ${m.shard}`);
for (const p of countProblems(where(plan.mutants), where(results))) problems.push(p);

// The outcomes of the planned mutants, by file.
const describe = (m) => `${m.file}:${m.sl}:${m.sc + 1} ${m.mutator} → ${String(m.replacement).replace(/\s+/g, " ").slice(0, 160)}`;
const ran = new Map(results.map((m) => [`${mutantKey(m)} in shard ${m.shard}`, m]));
// A Killed mutant is killed only on an `assertion` verdict, the one stop that shows a test told it
// apart; any other kill is Unconfirmed, with its stop, and one without a verdict is a problem.
const judged = (p) => {
  const r = ran.get(`${mutantKey(p)} in shard ${p.shard}`);
  const m = { ...p, status: r?.status ?? "Pending" };
  if (m.status !== "Killed") return m;
  const stop = parseStopVerdict(r.reason);
  if (stop.kind === "assertion") return { ...m, stop };
  if (!stop.problem) return { ...m, status: "Unconfirmed", stop };
  problems.push(
    `${describe(m)} in shard ${m.shard} is Killed, but its test command left ${stop.problem}: run-tests did not stop as designed, so the kill is not counted. Its output ends: ${JSON.stringify(String(r.reason ?? "").slice(-300))}`,
  );
  return { ...m, status: "Unconfirmed", stop: { kind: "no-verdict", file: null, test: null, problem: stop.problem } };
};
const stopText = (s) => (s.kind === "no-verdict" ? "no verdict" : `${s.kind}, ${s.file}${s.test === null ? "" : `, ${JSON.stringify(s.test)}`}`);
// A mutant a precise equivalence comment names ran as any other: while it survives it counts as
// Ignored, with the comment's reason; a test that catches it, or a timeout, refutes the comment. A
// stop on a time bound, or with no failure that counts as evidence, neither refutes nor confirms
// it, so it is Unconfirmed as any other kill so stopped, listed with the comment: a shard whose
// placed mutants slow its tests stops the named mutants it holds, which survive elsewhere (runs
// 47721753364, 47761414203 and 47767931474 in docs/design-review.md).
const equivalent = new Map((plan.equivalent ?? []).map((m) => [mutantKey(m), m]));
const outcomes = plan.mutants.map((p) => {
  const m = judged(p);
  const named = equivalent.get(mutantKey(m));
  if (!named) return m;
  if (m.status === "Survived" || m.status === "NoCoverage") return { ...m, status: "Ignored", reason: `${EQUIVALENT_REASON_PREFIX}${named.reason}`, equivalent: true };
  if (m.status === "Killed" || m.status === "Timeout") {
    problems.push(`${describe(m)} is named by the precise equivalence comment at ${named.comment}, and the run reports it ${m.status}: the comment's reason does not hold`);
    summary.refuted.push({ ...entry(m), comment: named.comment });
  }
  return { ...m, comment: named.comment };
});
const stopAt = (m) => `${stopText(m.stop)}, shard ${m.shard}${m.comment ? `, named at ${m.comment}` : ""}`;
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
  "Stryker score is Stryker's own: it counts every mutant Stryker reports Killed, and every Timeout, as caught. Killed only counts only Killed: the mutants whose test command stopped on a failure that counts as evidence, its `assertion` stop verdict. Unconfirmed counts the other mutants Stryker reports Killed, whose test command stopped on a time bound, with no failure that counts as evidence, or without a verdict; like a Timeout, a mutant whose tests ran past the timeout, such a mutant is not shown to be caught. Unexplained is Survived plus NoCoverage. Each unexplained survivor and each Timeout is to be killed by a test or, where no test can tell it from the original, ignored by a disable comment that gives its reason. Errors are CompileError, RuntimeError and mutants left without an outcome.",
  "",
  `Ignored counts the mutants a Stryker disable comment ignores and the ${equivalentCount} mutant(s) that a precise equivalence comment (\`// mutation-equivalent next-line\`) names and that survived. Stryker itself runs the latter and reports them as Survived, so its own score counts them against the tests; this table counts them as Ignored, with the comment's reason, and neither score here counts them. The run fails when a test catches one of them or one times out, since the comment's reason then does not hold. One that is Unconfirmed is neither: it is listed with its comment, not counted as Ignored, since the run neither refutes nor confirms the comment.`,
  "",
);
// Every mutant Stryker reports Killed, by its stop verdict and shard.
const killed = outcomes.filter((m) => m.stop);
const byKind = (list) => Object.fromEntries(kinds.map((k) => [k, list.filter((m) => m.stop.kind === k).length]));
const shardStops = Array.from({ length: plan.shards }, (_, k) => ({ shard: k, ...byKind(killed.filter((m) => m.shard === k)) }));
const stopRow = (name, counts) => `| ${name} | ${kinds.map((k) => counts[k]).join(" | ")} |`;
lines.push(
  "### Kills by stop verdict",
  "",
  "| Shard | assertion | test-time | file-time | unclassified | no verdict |",
  "| ---: | ---: | ---: | ---: | ---: | ---: |",
  ...shardStops.map((s) => stopRow(s.shard, s)),
  stopRow("**All**", byKind(killed)),
  "",
  "Each mutant Stryker reports Killed, by why its test command stopped (scripts/mutation/run-tests.mjs): `assertion`, a failure that counts as evidence before any time bound, the one stop counted as caught; `test-time` and `file-time`, the test or file bound, which a slow runner reaches as surely as a loop; `unclassified`, a failure that counts as neither; `no verdict`, a test command that stated none, which fails the run. merged.json, which Stryker's report viewer reads, keeps Stryker's own statuses, so it shows each of these mutants as `Killed`, an unconfirmed kill too; stops.json holds their verdicts.",
  "",
);
// How close each shard's mutant runs came to their bounds, from the records its test command left
// (scripts/mutation/lib.mjs, "margins"): a warning when a ratio passes half the factor, never a
// failure, and a record that cannot be read leaves its row empty.
const readOptional = (file) => {
  try {
    return fs.readFileSync(file, "utf8");
  } catch {
    return undefined;
  }
};
const marginRows = Array.from({ length: plan.shards }, (_, k) => {
  const dir = path.join(args.reports ?? "", `mutation-shard-${k}`);
  return { shard: k, pass: "first", ...margins(readOptional(path.join(dir, "dry-run.json")), readOptional(path.join(dir, "ratios.jsonl"))) };
});
const marginLines = marginRows.map((m) => formatMargins(`shard ${m.shard} ${m.pass} pass`, m));
for (const m of marginRows) {
  const label = `shard ${m.shard}, ${m.pass} pass`;
  if (m.tight) {
    notices.push(`::warning title=Mutation margin::${label}: a mutant run took ${Math.max(m.max?.ratio ?? 0, m.maxElapsed ?? 0)} times its dry run, more than half the factor ${m.factor} of its bounds, a margin below 2`);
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
  "Each shard's Stryker run, from the records its test command left: D, the dry run's time, which runs no mutant on the shard's instrumented code; the slowest file in it and that file's bound; the largest ratio of a file's time in a mutant run to its dry-run time, among the files that passed; and the largest ratio of a mutant run's time to D. A file's bound is the scale times the larger of its floor and the factor times its dry-run time, so a ratio past half the factor leaves a margin below 2, which the run warns of and does not fail on.",
  "",
);

const all = tally([...outcomes, ...ignored]);
const unexplained = all.Survived + all.NoCoverage;
lines.push(
  `**Unexplained survivors: ${unexplained}. Timeouts: ${all.Timeout}. Unconfirmed kills: ${all.Unconfirmed}.** ${
    args.gate ? "This run is a gate: it fails unless the first two are 0." : "Before a v* tag, a diff run since the previous tag and a full run on the commit to be tagged must each report the first two at 0 (mutation-triage-and-sharding in docs/design-review.md)."
  }`,
  "",
  "Unconfirmed kills are counted as neither caught nor survived. One without a verdict fails the run; neither this report nor the gate refuses any other yet, whether or not a precise equivalence comment names it, since a loop is caught by time alone until a second run under other conditions confirms it, so they are listed for review, a named one with its comment.",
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
fs.writeFileSync(
  path.join(out, "survivors.txt"),
  [...survivors.map((m) => `${m.status}\t${describe(m)}`), ...timeouts.map((m) => `Timeout\t${describe(m)}`)].join("\n") + "\n",
);
if (plan.scope === "diff" || args.gate) {
  const scoped = plan.scope === "diff" ? `the diff since ${plan.base}` : "the scope";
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
const unconfirmed = outcomes.filter((m) => m.status === "Unconfirmed");
lines.push(`### Unconfirmed kills${plan.scope === "diff" ? ` in the diff since ${plan.base}` : args.gate ? " in the scope" : ""}, not counted as caught`, "");
lines.push(
  ...(unconfirmed.length === 0
    ? ["None."]
    : [
        "```text",
        ...unconfirmed.slice(0, 100).map((m) => `${describe(m)}  [${stopAt(m)}]`),
        ...(unconfirmed.length > 100 ? [`… and ${unconfirmed.length - 100} more, in stops.json`] : []),
        "```",
      ]),
  "",
);
stops = {
  kinds,
  all: byKind(killed),
  shards: shardStops,
  margins: marginRows,
  unconfirmed: unconfirmed.map((m) => ({
    mutant: describe(m),
    key: mutantKey(m),
    shard: m.shard,
    kind: m.stop.kind,
    file: m.stop.file,
    test: m.stop.test,
    named: equivalent.has(mutantKey(m)),
    problem: m.stop.problem ?? null,
  })),
};
if (args.gate) {
  // The unconfirmed kills the gate lets pass, those with a verdict, annotated where the pull request
  // shows them; GitHub shows at most 10 warnings a step, so past 10, one says how many.
  const passed = unconfirmed.filter((m) => m.stop.kind !== "no-verdict");
  const message = (text) => text.replace(/%/g, "%25").replace(/\r/g, "%0D").replace(/\n/g, "%0A");
  const property = (text) => message(String(text)).replace(/:/g, "%3A").replace(/,/g, "%2C");
  if (passed.length > 10) {
    warnings.push(`::warning title=Unconfirmed kills::${passed.length} unconfirmed kills in the scope, listed in the summary: not counted as caught, and not refused until a later run confirms them`);
  } else {
    for (const m of passed) {
      const text = `${describe(m)} [${stopAt(m)}]: Stryker reports it Killed, but its test command stopped without a failure that counts as evidence, so it is not counted as caught; the gate does not refuse it until a later run confirms it`;
      warnings.push(`::warning file=${property(m.file)},line=${property(m.sl)},title=Unconfirmed kill::${message(text)}`);
    }
  }
}

// The shards' reports as one, which Stryker's report viewer reads. A mutant a disable comment
// ignores that no shard's ranges held, and so no shard reported, comes from the plan.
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
