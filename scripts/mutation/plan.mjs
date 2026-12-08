// The plan of a kernel mutation run (.github/workflows/mutation.yml). It lists every mutant with
// Stryker's own instrumenter, keeps those of the run's scope, sizes the number of shards from the
// time the tests take without a mutant as a shard runs them, deals the mutants to the shards in
// pieces that keep each shard's count near the mean, and checks, by instrumenting each shard's
// share as the shard will, that every mutant of the scope lies in exactly one shard. It fails on a
// Stryker disable or restore comment, on any mutant a Stryker directive ignores, on a precise
// equivalence comment that does not read as one, names no mutant, or whose "…" names mutants with
// different originals, on a mutant whose text such a comment cannot be judged against, and on a
// mutant that two such comments name (scripts/mutation/lib.mjs). Rules:
// `mutation-triage-and-sharding` in docs/design-review.md.
//
//   node scripts/mutation/plan.mjs --scope full|diff|list [--base REF] [--mutate PATTERNS]
//        --seconds N --concurrency N --out DIR [--shards N] [--bound-scale S]
//
// --scope full takes every mutant; diff, the mutants that span a line of src/ changed between
// the merge base of --base (by default the latest v* tag reachable from HEAD) and HEAD, and HEAD;
// a pull request's gate gives the base branch, origin/<branch>; list, the mutants that
// --mutate's Stryker patterns select (a file, or file:startLine[:startColumn]-endLine[:endColumn]).
// --concurrency is the number of mutants a shard runs at once, and --seconds the time the test
// command took without a mutant when run that many times at once, which is what a mutant no test
// catches costs in a shard; --shards overrides the count the time gives. --bound-scale, for a test
// dispatch only, is the scale of the bounds of each shard's first pass (MUTATION_BOUND_SCALE), 1
// when empty; each shard reruns the kills that rest on elapsed time alone at four times it, and
// never below four (scripts/mutation/lib.mjs, "confirmation"), so a scale past 25, whose rerun
// would pass the largest scale run-tests takes, is refused here rather than as a failed rerun. It
// writes plan.json, one shard-K.json and shard-K.mutate a shard, and summary.md into DIR, and prints
// the workflow's outputs.

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import {
  MAX_FIRST_SCALE,
  MAX_SHARDS,
  PIECE_LIMIT,
  SHARD_IGNORE_REASON,
  SHARD_MINUTES,
  changedLines,
  confirmScale,
  countProblems,
  dealPieces,
  directiveProblems,
  equivalentDirectives,
  ignoredProblems,
  inDiff,
  instrument,
  matchEquivalent,
  mutantKey,
  parseFirstScale,
  mutatedFiles,
  parsePatterns,
  pieces,
  readConfig,
  share,
  shardIgnorer,
  shareRanges,
  within,
} from "./lib.mjs";

const { values: args } = parseArgs({
  options: {
    scope: { type: "string" },
    base: { type: "string", default: "" },
    mutate: { type: "string", default: "" },
    seconds: { type: "string" },
    concurrency: { type: "string" },
    out: { type: "string" },
    shards: { type: "string", default: "" },
    "bound-scale": { type: "string", default: "" },
  },
});

const fail = (message) => {
  console.error(`::error::${message}`);
  process.exit(1);
};
const wholeNumber = (text, name) => {
  if (!/^[1-9][0-9]*$/.test(text ?? "")) fail(`${name} is no whole number above 0: '${text}'`);
  return Number(text);
};

const root = process.cwd();
const git = (...a) => execFileSync("git", a, { cwd: root, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });

const scope = args.scope;
if (!["full", "diff", "list"].includes(scope)) fail(`the scope is none of full, diff and list: '${scope}'`);
const seconds = wholeNumber(args.seconds, "--seconds");
const concurrency = wholeNumber(args.concurrency, "--concurrency");
if (!args.out) fail("--out names no directory");
const forced = args.shards === "" ? undefined : wholeNumber(args.shards, "--shards");
const boundScale = parseFirstScale(args["bound-scale"]);
if (boundScale === undefined) {
  fail(`the bound scale must be a number above 0 and at most ${MAX_FIRST_SCALE}, since each shard reruns its kills that rest on elapsed time alone at four times it: '${args["bound-scale"]}'`);
}
const rerunScale = confirmScale(boundScale);

// The rules, before anything is listed: no exclusion in the configuration, no Stryker disable or
// restore comment, and each precise equivalence comment reads as one.
let config;
try {
  config = readConfig(root);
} catch (error) {
  fail(error.message);
}
const files = mutatedFiles(root);
const badDirectives = directiveProblems(root, files);
if (badDirectives.length > 0) {
  for (const p of badDirectives) console.error(p);
  fail(
    `${badDirectives.length} comment(s) are a Stryker disable or restore comment, which keeps its mutants from running, or do not read as "// mutation-equivalent next-line <Mutator> \`<original>\` -> \`<replacement>\`: <reason>" above a line of code`,
  );
}

// Every mutant, as `stryker run` lists it over the whole of src/, with no ignorer, so a mutant is
// Ignored here only by a Stryker directive, as Stryker's own parser reads one. The line check above
// refuses every comment that reads as one; this refuses one in any form it cannot see.
const all = await instrument(root, config, new Map(files.map((f) => [f, true])));
const active = all.filter((m) => m.status !== "Ignored");
const ignored = all.filter((m) => m.status === "Ignored");
const ignoredByDirectives = ignoredProblems(all);
if (ignoredByDirectives.length > 0) {
  for (const p of ignoredByDirectives) console.error(p);
  fail(`${ignoredByDirectives.length} mutant(s) are ignored by a Stryker directive, which keeps them from running`);
}

// The mutants each precise equivalence comment names, over the whole of src/, whatever the scope:
// a comment that names none is stale, one whose "…" names mutants with different originals stands
// for more than one run of tokens, one aimed at a mutant whose text cannot be read cannot be
// judged, and a mutant that two comments name has two reasons; each fails the plan. The shards run
// the mutants named; the report counts them as Ignored.
const { directives } = equivalentDirectives(root, files);
const { named, unmatched, ambiguous, twice, unreadable } = matchEquivalent(root, all, directives);
const at = (d) => `${d.file}:${d.line}`;
for (const d of unmatched) console.error(`${at(d)}: names no mutant: ${d.mutator} \`${d.original}\` -> \`${d.replacement}\` on line ${d.target}`);
for (const { directive: d, mutants } of ambiguous) {
  console.error(`${at(d)}: names ${mutants.length} mutants whose originals differ, so its "…" stands for more than one run of tokens: ${mutants.map((m) => mutantKey(m)).join("; ")}`);
}
for (const { mutant, directives: ds } of twice) console.error(`${mutantKey(mutant)}: named by ${ds.length} comments: ${ds.map(at).join(", ")}`);
for (const { directive: d, mutant, problem } of unreadable) console.error(`${at(d)}: cannot be judged against ${mutantKey(mutant)}: ${problem}`);
if (unmatched.length + ambiguous.length + twice.length + unreadable.length > 0) {
  fail(
    `${unmatched.length} precise equivalence comment(s) name no mutant that no Stryker comment ignores, ${ambiguous.length} name mutants whose originals differ, ${unreadable.length} point at a mutant whose text cannot be read, and ${twice.length} mutant(s) are named by more than one comment`,
  );
}

// The run's scope.
let inScope;
let described;
let base = "";
let baseSha = "";
let mergeBase = "";
if (scope === "full") {
  inScope = () => true;
  described = "every mutant of src/";
} else if (scope === "diff") {
  base = args.base.trim();
  if (base === "") {
    try {
      base = git("describe", "--tags", "--abbrev=0", "--match", "v*", "HEAD").trim();
    } catch {
      fail("no v* tag is reachable from HEAD; give --base");
    }
  }
  if (!/^[A-Za-z0-9._/-]+$/.test(base) || base.startsWith("-")) fail(`the base is no ref this plan reads: '${base}'`);
  try {
    baseSha = git("rev-parse", "--verify", `${base}^{commit}`).trim();
  } catch {
    fail(`the base names no commit: '${base}' (a shallow checkout lacks it; fetch the history and tags)`);
  }
  // The diff runs from the merge base of the base and HEAD. For a pull request's gate the base is
  // the base branch and HEAD the merge commit GitHub made on it, whose first parent is the merge
  // base even when the branch has moved on since.
  try {
    mergeBase = git("merge-base", baseSha, "HEAD").trim();
  } catch {
    fail(`the base and HEAD have no merge base: '${base}'`);
  }
  const diff = git("-c", "core.quotePath=false", "diff", "--no-ext-diff", "--no-textconv", "--text", "--no-renames", "-U0", `${baseSha}...HEAD`, "--", "src");
  const lines = changedLines(diff);
  inScope = (m) => inDiff(lines, m);
  described = `the mutants that span a line of src/ changed since ${base} (${baseSha.slice(0, 7)}${mergeBase === baseSha ? "" : `, from the merge base ${mergeBase.slice(0, 7)}`})`;
} else {
  if (args.mutate.trim() === "") fail("the list scope needs --mutate");
  let patterns;
  try {
    patterns = parsePatterns(args.mutate, files);
  } catch (error) {
    fail(error.message);
  }
  inScope = (m) => {
    const p = patterns.get(m.file);
    return p === true || (Array.isArray(p) && p.some((l) => within(m, l)));
  };
  described = `the mutants within ${[...patterns].map(([f, p]) => (p === true ? f : `${f} (${p.length} range(s))`)).join(", ")}`;
}

const planned = active.filter(inScope);
const plannedIgnored = ignored.filter(inScope);

// The shards the baseline's time needs: each mutant is taken to run every test, as one that no test
// catches does, `concurrency` at once, each taking the time the tests took so.
const needed = planned.length === 0 ? 0 : Math.ceil((planned.length * seconds) / (concurrency * SHARD_MINUTES * 60));
const wanted = planned.length === 0 ? 0 : Math.min(MAX_SHARDS, Math.max(1, forced ?? needed));

// The pieces, dealt in source order to the shards.
const list = wanted > 0 ? pieces(active, inScope, PIECE_LIMIT) : [];
const shards = wanted > 0 ? dealPieces(list, Math.min(wanted, list.length)) : [];
const shares = shards.map((s, k) => share(k, s));

// Every planned mutant in exactly one shard, as the pieces say, and as each shard's own run of the
// instrumenter, with its ranges and its ignorer, lists it.
const problems = countProblems(
  planned.map(mutantKey),
  shards.flatMap((s) => s.pieces.flatMap((p) => p.mutants.map(mutantKey))),
);
const ignoredKeys = new Set(ignored.map(mutantKey));
for (const [k, s] of shares.entries()) {
  const ranges = new Map();
  for (const l of shareRanges(s)) ranges.set(l.file, [...(ranges.get(l.file) ?? []), l]);
  const listed = await instrument(root, config, ranges, [shardIgnorer(root, s)]);
  const run = listed.filter((m) => m.status !== "Ignored").map(mutantKey);
  for (const p of countProblems(shards[k].pieces.flatMap((p) => p.mutants.map(mutantKey)), run)) problems.push(`shard ${k}: ${p}`);
  for (const m of listed) {
    if (m.status === "Ignored" && m.reason !== SHARD_IGNORE_REASON && !ignoredKeys.has(mutantKey(m))) {
      problems.push(`shard ${k}: ${mutantKey(m)} is ignored by a comment in the shard and not in the listing`);
    }
  }
}
if (problems.length > 0) {
  for (const p of problems.slice(0, 50)) console.error(p);
  fail(`the shards do not hold the scope's mutants, each once (${problems.length} problem(s))`);
}

// The plan, as the shards and the report read it.
const out = args.out;
fs.mkdirSync(out, { recursive: true });
for (const name of fs.readdirSync(out)) fail(`${out} is not empty: ${name}`);
const strip = (m) => ({ file: m.file, sl: m.sl, sc: m.sc, el: m.el, ec: m.ec, mutator: m.mutator, replacement: m.replacement });
const shardOf = new Map();
shards.forEach((s, k) => s.pieces.forEach((p) => p.mutants.forEach((m) => shardOf.set(mutantKey(m), k))));
const plan = {
  scope,
  described,
  base,
  baseSha,
  mergeBase,
  head: git("rev-parse", "HEAD").trim(),
  seconds,
  concurrency,
  shardMinutes: SHARD_MINUTES,
  needed,
  shards: shards.length,
  pieceLimit: PIECE_LIMIT,
  // The scale of each shard's first pass, and of its rerun of the kills that rest on time alone.
  boundScale,
  confirmScale: rerunScale,
  mutants: planned.map((m) => ({ ...strip(m), shard: shardOf.get(mutantKey(m)) })),
  ignored: plannedIgnored.map((m) => ({ ...strip(m), reason: m.reason })),
  // The planned mutants a precise equivalence comment names: run as the others, reported as Ignored.
  equivalent: planned
    .filter((m) => named.has(mutantKey(m)))
    .map((m) => {
      const d = named.get(mutantKey(m));
      return { ...strip(m), reason: d.reason, comment: `${d.file}:${d.line}` };
    }),
};
fs.writeFileSync(path.join(out, "plan.json"), `${JSON.stringify(plan, null, 1)}\n`);
for (const s of shares) {
  fs.writeFileSync(path.join(out, `shard-${s.shard}.json`), `${JSON.stringify(s, null, 1)}\n`);
  fs.writeFileSync(path.join(out, `shard-${s.shard}.mutate`), s.mutate.join(","));
}

const sizes = shards.map((s) => s.size);
const trees = list.filter((p) => p.kind === "tree");
const summary = [
  "## Mutation plan",
  "",
  `Scope: ${scope}, ${described}.`,
  "",
  `- Mutants: ${planned.length} to run, ${plan.equivalent.length} of them named by a precise equivalence comment and counted as Ignored unless a test catches them; ${plannedIgnored.length} ignored by a Stryker comment with its reason.`,
  `- Tests without a mutant, ${concurrency} at once as a shard runs them: ${seconds} s.`,
  `- Bounds: each shard's first pass at scale ${boundScale}${boundScale === 1 ? "" : ", asked for"}; its rerun of the kills that rest on elapsed time alone at scale ${rerunScale}.`,
  planned.length === 0
    ? "- Shards: none, since the scope holds no mutant."
    : `- Shards: ${shards.length} (the time needs ${needed} of ${SHARD_MINUTES} minutes at most, if no test caught any mutant; at most ${MAX_SHARDS}${forced ? `; ${forced} asked for` : ""}).`,
  planned.length === 0
    ? ""
    : `- Mutants a shard: ${Math.min(...sizes)} to ${Math.max(...sizes)}, dealt in source order in ${list.length} pieces: ${list.length - trees.length} of at most ${PIECE_LIMIT} mutants within one node, and ${trees.length} holding the own mutants of nodes too large to deal whole (${trees.reduce((n, p) => n + p.mutants.length, 0)} mutant(s)).`,
  "",
].join("\n");
fs.writeFileSync(path.join(out, "summary.md"), summary);
console.error(summary);

const reason = planned.length === 0 ? "no-mutants" : "sharded";
console.log(
  [`reason=${reason}`, `count=${shards.length}`, `mutants=${planned.length}`, `shards=${JSON.stringify(shards.map((_, k) => k))}`, `bound_scale=${boundScale}`, `confirm_scale=${rerunScale}`].join("\n"),
);
