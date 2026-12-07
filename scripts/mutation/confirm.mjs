// The selection of a shard's rerun in a kernel mutation run (.github/workflows/mutation.yml): after
// the shard's own Stryker run, the mutants Stryker reported Killed with only elapsed time as
// evidence, a stop verdict of `test-time`, `file-time` or `unclassified`, are rerun with wider
// bounds in a Stryker run that places only them (scripts/mutation/lib.mjs, "confirmation"). This
// script writes that run's share for the shard ignorer and its --mutate ranges; the report
// recomputes the selection from the plan and the shard's report, and reads only the rerun's
// outcomes. Rules: `mutation-triage-and-sharding` in docs/design-review.md.
//
//   node scripts/mutation/confirm.mjs --plan DIR --shard K --report FILE --out DIR
//
// --plan is the plan's directory (plan.json), --report the shard's own mutation.json. It writes
// confirm.json (the share, for MUTATION_SHARD_FILE), confirm.mutate (the ranges) and selection.json
// (the keys of the selected mutants, of those past the limit, and of the extras the rerun also
// places) into --out, and prints `count=N`, the number of mutants selected, for the workflow. A plan
// or report it cannot read fails it, and so the shard.

import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { CONFIRM_LIMIT, SHARD_IGNORE_REASON, confirmationShare, fromReport, mutantKey } from "./lib.mjs";

const { values: args } = parseArgs({
  options: {
    plan: { type: "string" },
    shard: { type: "string" },
    report: { type: "string" },
    out: { type: "string" },
  },
});

if (!/^(0|[1-9][0-9]*)$/.test(args.shard ?? "")) {
  console.error(`::error::the shard is no whole number: '${args.shard}'`);
  process.exit(1);
}
if (!args.plan || !args.report || !args.out) {
  console.error("::error::confirm.mjs needs --plan, --report and --out");
  process.exit(1);
}
const shard = Number(args.shard);
const plan = JSON.parse(fs.readFileSync(path.join(args.plan, "plan.json"), "utf8"));
const report = JSON.parse(fs.readFileSync(args.report, "utf8"));

// The shard's first-pass results, by mutant: what its ignorer left to other shards is not its own.
const results = new Map();
for (const [name, entry] of Object.entries(report.files ?? {})) {
  for (const raw of entry.mutants ?? []) {
    const m = fromReport(name, raw);
    if (m.status === "Ignored" && m.reason === SHARD_IGNORE_REASON) continue;
    results.set(mutantKey(m), { status: m.status, reason: m.reason });
  }
}

const { selected, over, extras, share } = confirmationShare(plan, shard, results);
fs.mkdirSync(args.out, { recursive: true });
fs.writeFileSync(path.join(args.out, "confirm.json"), `${JSON.stringify(share, null, 1)}\n`);
fs.writeFileSync(path.join(args.out, "confirm.mutate"), share.mutate.join(","));
fs.writeFileSync(
  path.join(args.out, "selection.json"),
  `${JSON.stringify({ shard, limit: CONFIRM_LIMIT, selected: selected.map(mutantKey), over: over.map(mutantKey), extras: extras.map(mutantKey) }, null, 1)}\n`,
);
console.error(
  `Shard ${shard} reruns ${selected.length} kill(s) that rest on elapsed time alone, at ${share.mutate.length} location(s), with ${extras.length} other mutant(s) placed there${over.length > 0 ? `; ${over.length} past the limit of ${CONFIRM_LIMIT} stay unconfirmed` : ""}.`,
);
console.log(`count=${selected.length}`);
