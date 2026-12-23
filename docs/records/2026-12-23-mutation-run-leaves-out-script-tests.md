# Leave the test files that run no code of `src/` out of a mutant's run

**Decided:** 2026-12-23 by Norman, whose two answers the manager session relayed. With 「逐字核准 (Recommended)」 ("ratify word for word") Norman ratified the second paragraph and the Check line of [`mutation-test-bounds`](../rules/mutation-runs.md#mutation-test-bounds), the Planned line of [`vacuous-evidence`](../problem-classes.md#vacuous-evidence), this record's Decision, Consequences, Reopen if and Rules changed, the two sentences that the todo `bottom-parent-order` gains and the new text of the todo `shallow-checkout-guard`. With 「三個都加 (Recommended)」 ("add all three") Norman chose to add the todos `shard-rerun-room-warning`, `named-mutants-in-the-gate` and `src-text-list-by-syntax`, as they stand in `docs/todo.md`. Before that, on the same day, the Homelab Manager approved the design with conditions, after its review: two pull requests, the limit apart from this one, and the marks as the check of what the listed files run.

## Context

A full mutation run stands only if each kill that rests on time is confirmed by a rerun, and a shard starts a rerun only while its deadline leaves room for it ([`shard-deadlines`](../rules/mutation-runs.md#shard-deadlines)). In full run 51215395624, eight of sixteen shards had no such room left, and 46 kills stayed unconfirmed. A mutant that no test catches pays for every test file that its run starts. Twelve of the 62 files that it starts test scripts and documents, run no code of `src/`, and took 26 to 34 per cent of that time. The limit of a shard was raised from 120 to 240 minutes in a change of its own; this record is about the twelve files.

The two test files that check the text of `src/` were left out already, by a list. The todos `scripts-tests-out-of-mutation` and `class-tags-mutation-time` asked which other files a mutant should not run. The class is [`vacuous-evidence`](../problem-classes.md#vacuous-evidence): a file left out by mistake would take its kills out of the evidence.

## Options

Which files a mutant's run leaves out:

**The files that run no code of `src/`, by a list (chosen).** Such a file can kill no mutant, so leaving it out loses no evidence. Full run 51234638461, with the list, took 758 minutes of job time over all shards, where 51215395624 took 1015, and no mutant that was killed before survived.

*Keep every file, and raise the limit alone.* It is rejected as the only step: every mutant that no test catches would keep paying for files that cannot catch it, and each new test of a script would add to that.

*Leave out the files that take longer than some number of seconds*, as `class-tags-mutation-time` proposed. It is rejected: a file that can kill nothing need not run at any speed, and a slow file that runs `src/` must.

*Leave out each file that has killed nothing so far.* It is rejected: such a file may be the only one to catch the next mutant.

*Compute the set at each run.* It is rejected: every mutant would load TypeScript to read the imports, and no reader would see the set change.

How the list is held:

**By the files' imports in `npm test`, and by running each file in the plan job over a copy whose `src/` leaves marks (chosen).** The imports are read by an allowlist of what can be followed, so a test file that is not shown to reach `src/` fails until someone names it on a list. The marks show what the imports cannot: a script, a process or a worker that a listed file starts.

*The imports alone, with review for the rest.* It is rejected: a script that a listed file starts can come to import `src/` in a change that touches no listed file, so review would have nothing to read.

*The marks alone.* It is rejected: they see only what ran that day, and only on a runner, not in `npm test`.

*V8's coverage, by `NODE_V8_COVERAGE`, in place of the marks.* It is rejected: it records nothing of a process that aborts, or of one started without that variable.

## Decision

A mutant's run leaves out the test files that run no code of `src/`, by a list that a test holds to the files' imports and that the plan job checks by running each of them once over a copy whose `src/` leaves marks.

`REACHES_NO_SRC` of `scripts/mutation/run-tests.mjs` is the list. `scripts/mutation/run-tests.test.mjs` holds it to the imports, and `scripts/mutation/src-marks.mjs` runs its files in the plan job of `.github/workflows/mutation.yml`, beside one test file that does run `src/` and must leave a mark. The shards no longer fetch the repository's history, which only the twelve files read.

## Premises

Each premise was checked on 2026-12-23, before Norman was asked, and again by the reviews of the design, the second in their own ways, against `main` at `b568d8b`, the first two and the last with this change's list of the files left out; each was checked once more, by the command its bullet names, on the commits of this change over `main` at `9c03eda`. The scripts named without a path are kept with the design's notes, outside this repository, and the runs' artifacts on GitHub for 90 days.

- The imports of the twelve files lead to no module of `src/`, and those of every other test file that builds no TypeScript program do: checked by `node --test scripts/mutation/run-tests.test.mjs`, whose test of the lists fails otherwise.
- No process that the twelve start evaluates a module of `src/`: checked by `scripts/mutation/src-marks.mjs`, the new step of the plan job, which runs each in a copy of the repository in which every module of `src/` leaves a mark when it is evaluated; the twelve passed and left none, and `test/item-key.test.ts`, the control, left four.
- None of the twelve stopped a mutant in the full runs 50683862068 and 51215395624: checked by `premises.mjs`, which reads the shards' artifacts and finds none of them in 6437 and 6691 stop verdicts.
- The twelve take 26 to 34 per cent of the test command's time in run 51215395624: checked by `premises.mjs`, over the times of each shard's `dry-run.json`.
- All 46 unconfirmed kills of run 51215395624 carry one reason, that the shard's deadline came before the rerun could end: checked by `premises.mjs`, which counts the reasons in its report, 10, 4, 11, 3, 6, 5, 4 and 3 in shards 0, 1, 2, 6, 8, 9, 10 and 11.
- V8's coverage records nothing of a process that aborts, or of one started without `NODE_V8_COVERAGE`, and a mark in the module shows both: checked by `coverage.mjs`, which runs five routes with both on Node v24.22.1.
- No test file that a shard still runs starts git or spec-graph: checked by `git grep -l child_process -- test`, which prints six of the twelve and three helpers of `test/formal/` that start only a built Lean program, and by `git grep -lE 'from "(\.\./)+scripts' -- test`, which prints eleven of the twelve and `test/spec-graph-fake.ts`, which only two of the twelve import.

## Consequences

A test file listed by mistake fails the plan job, which the gate of its own pull request runs, unless it runs code of `src/` where this run shows no mark. Then the mutants that only it kills survive: the weekly full run reports them, so the mistake can stay for up to a week, and a mutant that a precise equivalence comment names stays unseen. A test file whose imports do not visibly lead to `src/` fails `npm test` until it, or the outside module it imports, has an entry in `scripts/mutation/`, which the maintainer approves.

**Reopen if:** a file of `REACHES_NO_SRC` is found to run code of `src/` where the plan job showed none.

## Rules changed

- [`mutation-test-bounds`](../rules/mutation-runs.md#mutation-test-bounds): the test command also leaves out the test files that run no code of `src/`, and the plan job runs each of them once to check that.
