// The report of a kernel mutation run (.github/workflows/mutation.yml). It merges the shards'
// Stryker reports, checks that together they hold every mutant of the plan exactly once, each from
// the shard the plan dealt it to, and prints the outcomes by file. A Timeout is counted apart and
// never as caught. "Unexplained survivors" are the Survived and NoCoverage mutants: a mutant ignored
// by a disable comment carries its reason and is counted as Ignored, and so is a mutant that a
// precise equivalence comment names and that survives, which the shards ran as any other; such a
// mutant that a test catches, or that times out, fails the report, since the comment's reason then
// does not hold. A diff run lists each
// unexplained survivor and each Timeout, which the release rule needs at none. The score is
// reported, not a gate: survivors and timeouts never fail the job; a shard that failed or a report
// that does not match the plan does. With --gate, the report is the diff gate of a pull request
// (.github/workflows/mutation-gate.yml): it also fails when the scope holds an unexplained
// survivor or a Timeout, and lists them beside the mutants of the scope that a comment ignores,
// with each comment's reason. Rules: `mutation-triage-and-sharding` and `governance-pr-flow` in
// docs/design-review.md.
//
//   node scripts/mutation/report.mjs --plan DIR --reports DIR --out DIR
//        [--plan-result R] [--shards-result R] [--stryker-result R] [--gate]
//
// --plan is the plan's directory (plan.json); --reports holds one directory a shard,
// mutation-shard-K, with Stryker's mutation.json; --out receives summary.md, survivors.txt and
// merged.json. The results are those of the workflow's plan and shard jobs. --stryker-result is
// the outcome of the plan job's dry run, which starts Stryker once whatever the scope holds:
// `failed` makes Stryker's failure to start a problem of its own, named first.

import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { EQUIVALENT_REASON_PREFIX, SHARD_IGNORE_REASON, countProblems, fromReport, mutantKey, tally } from "./lib.mjs";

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
const out = args.out;
fs.mkdirSync(out, { recursive: true });
const lines = [args.gate ? "## Kernel mutation gate" : "## Kernel mutation report", ""];
const finish = () => {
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
  if (problems.length > 0) console.error(`::error::the mutation run does not stand: ${problems.length} problem(s), listed in the summary`);
  if (refused.length > 0) console.error(`::error::the mutation gate fails: ${refused.join(" and ")}, listed in the summary`);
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
const status = new Map(results.map((m) => [`${mutantKey(m)} in shard ${m.shard}`, m.status]));
// A mutant a precise equivalence comment names ran as any other: while it survives it counts as
// Ignored, with the comment's reason; a test that catches it, or a timeout, refutes the comment.
const equivalent = new Map((plan.equivalent ?? []).map((m) => [mutantKey(m), m]));
const outcomes = plan.mutants.map((p) => {
  const m = { ...p, status: status.get(`${mutantKey(p)} in shard ${p.shard}`) ?? "Pending" };
  const named = equivalent.get(mutantKey(m));
  if (!named) return m;
  if (m.status === "Survived" || m.status === "NoCoverage") return { ...m, status: "Ignored", reason: `${EQUIVALENT_REASON_PREFIX}${named.reason}`, equivalent: true };
  if (m.status === "Killed" || m.status === "Timeout") {
    problems.push(`${describe(m)} is named by the precise equivalence comment at ${named.comment}, and the run reports it ${m.status}: the comment's reason does not hold`);
  }
  return m;
});
const equivalentCount = outcomes.filter((m) => m.equivalent).length;
const ignored = plan.ignored.map((m) => ({ ...m, status: "Ignored" }));
const files = [...new Set([...outcomes, ...ignored].map((m) => m.file))].sort();
const percent = (n, d) => (d === 0 ? "n/a" : `${((100 * n) / d).toFixed(2)}%`);
const row = (name, list) => {
  const t = tally(list);
  const valid = t.Killed + t.Timeout + t.Survived + t.NoCoverage;
  const errors = t.CompileError + t.RuntimeError + t.Pending;
  return `| ${name} | ${percent(t.Killed + t.Timeout, valid)} | ${percent(t.Killed, valid)} | ${t.Killed} | ${t.Timeout} | ${t.Survived} | ${t.NoCoverage} | ${t.Ignored} | ${errors} | ${t.Survived + t.NoCoverage} |`;
};
lines.push(
  "| File | Stryker score | Killed only | Killed | Timeout | Survived | NoCoverage | Ignored | Errors | Unexplained |",
  "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
  ...files.map((f) => row(f, [...outcomes, ...ignored].filter((m) => m.file === f))),
  row("**All**", [...outcomes, ...ignored]),
  "",
  "Stryker score counts Timeout as caught; Killed only does not: a mutant whose tests ran past the timeout is not shown to be caught. Unexplained is Survived plus NoCoverage. Each unexplained survivor and each Timeout is to be killed by a test or, where no test can tell it from the original, ignored by a disable comment that gives its reason. Errors are CompileError, RuntimeError and mutants left without an outcome.",
  "",
  `Ignored counts the mutants a Stryker disable comment ignores and the ${equivalentCount} mutant(s) that a precise equivalence comment (\`// mutation-equivalent next-line\`) names and that survived. Stryker itself runs the latter and reports them as Survived, so its own score counts them against the tests; this table counts them as Ignored, with the comment's reason, and neither score here counts them. The run fails when a test catches one of them or one times out, since the comment's reason then does not hold.`,
  "",
);
const all = tally([...outcomes, ...ignored]);
const unexplained = all.Survived + all.NoCoverage;
lines.push(
  `**Unexplained survivors: ${unexplained}. Timeouts: ${all.Timeout}.** ${
    args.gate ? "This run is a gate: it fails unless both are 0." : "Before a v* tag, a diff run since the previous tag must report both at 0."
  }`,
  "",
);
if (args.gate) {
  if (unexplained > 0) refused.push(`${unexplained} unexplained survivor(s)`);
  if (all.Timeout > 0) refused.push(`${all.Timeout} Timeout(s)`);
}

const survivors = outcomes.filter((m) => m.status === "Survived" || m.status === "NoCoverage");
const timeouts = outcomes.filter((m) => m.status === "Timeout");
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
