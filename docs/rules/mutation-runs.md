# Mutation runs

How the kernel's mutation testing runs: the plan, the shards and the report, the bounds and the verdicts of the test command, the gate of each pull request, the weekly full run, and the records of equivalent mutants.

This repository lists dev-method's `mutation-testing` module. These rules hold each of its parts:

| Part | Rules |
| :--- | :--- |
| 1 The pull request gate covers the changed lines | [`mutation-diff-gate`](#mutation-diff-gate), [`mutation-stop-verdicts`](#mutation-stop-verdicts), [`mutation-test-bounds`](#mutation-test-bounds), [`verdict-records`](#verdict-records) |
| 2 Each equivalent mutant has its own record and a reason | [`mutation-triage`](#mutation-triage), [`precise-equivalence-comments`](#precise-equivalence-comments), [`records-by-tokens`](#records-by-tokens) |
| 3 A plan that the report must match | [`mutation-sharding`](#mutation-sharding), [`mutation-diff-gate`](#mutation-diff-gate), [`shard-deadlines`](#shard-deadlines) |
| 4 The full run is scheduled, compared with a baseline, and summarised | [`weekly-mutation-run`](#weekly-mutation-run), [`mutation-clean-before-tag`](release-process.md#mutation-clean-before-tag) |
| 5 It runs on CI runners | [`mutation-on-ci-runners`](#mutation-on-ci-runners) |

## mutation-score-not-gated

**The mutation score is reported, not gated.**

**Status:** active
**Check:** `scripts/mutation/report.test.mjs`; unchecked: Stryker's own `thresholds.break` in `stryker.config.json`, which no test reads

This extends [`audit-evidence-label-integrity`](../design-review.md#audit-evidence-label-integrity): the mutation score stays a reported metric, not a gate: a run fails on an unexplained survivor only where [`mutation-diff-gate`](#mutation-diff-gate), [`mutation-clean-before-tag`](release-process.md#mutation-clean-before-tag) and [`weekly-mutation-run`](#weekly-mutation-run) say so, and never on a score below a threshold.

## mutation-sharding

**A plan deals every mutant to exactly one shard.**

**Status:** active
**Check:** `scripts/mutation/lib.test.mjs`; job `plan` of `.github/workflows/mutation.yml`

A plan job lists every mutant with Stryker's own instrumenter, times the test command without a mutant, run four times at once as a shard runs its mutants, and runs as many shards as that time needs if no test caught any mutant, at 30 minutes of mutants each and at most 16 (GitHub's free plan runs 20 jobs at once, and other runs may need some). It deals the mutants in pieces, in source order, each to the shard with the fewest mutants so far, so that each shard's count stays near the mean and every region of the kernel is spread over the shards. A piece is every mutant within one syntax node, at most 16, selected by an exact `line:column` range, or, for a node with more mutants within it, that node's own mutants, with a Stryker ignorer leaving what lies within the node and was dealt to another shard. The plan instruments each shard's share as the shard will and fails unless every mutant of the scope lies in exactly one shard; the report job fails when a shard fails or when the shards' reports do not hold the plan's mutants exactly once.

## mutation-scopes

**A dispatch runs the full, diff or list scope.**

**Status:** active
**Check:** job `plan` of `.github/workflows/mutation.yml`

A dispatch takes `full`, every mutant of `src/`; `diff`, the mutants that span a line of `src/` changed since a base, by default the latest `v*` tag; or `list`, the mutants within Stryker `mutate` patterns, to rerun part of the kernel after a change of tests alone.

## mutation-test-bounds

**Each mutant's tests run one file at a time under time bounds.**

**Status:** active
**Check:** `scripts/mutation/run-tests.test.mjs`; `scripts/mutation/bounds.test.mjs`; job `plan` of `.github/workflows/mutation.yml`; unchecked: that no file of `REACHES_NO_SRC` runs code of `src/` by a route that the run of the plan job did not take, or from a module's text with its mark taken out

Each mutant's test files run one at a time, the slowest last, stopping at the first that fails, each in a `node --test` process whose test runner runs the file itself (`--test-isolation=none`); no fuzz or differential iteration count is lowered for speed. An asynchronous test that runs past its bound fails (`--test-timeout`, which cannot fail a synchronous test, and every kernel test is synchronous), and a file whose process runs past its bound is killed and fails, since `node:test` cannot stop a test stuck in synchronous code; the bounds are ten times the dry run's times, at least 15 s for a test and 30 s for a file ([`mutation-stop-verdicts`](#mutation-stop-verdicts)); so a mutant that loops without end stops with the test or file named, and Stryker reports it `Killed`, which the report counts as caught only under [`mutation-stop-verdicts`](mutation-runs.md#mutation-stop-verdicts).

The test command leaves out two kinds of test files, and a mutant runs the other test files of `test/` in turn until one fails. The first kind checks the text of `src/`, by a TypeScript program built over it: `test/guard-inventory.test.ts` and `test/refusal-brand.test.ts`. In Stryker's sandbox that text is the instrumented copy, the same for every mutant, so these files can kill no mutant, and what they check of it is the instrumentation, on which they fail and would fail the dry run. The second kind runs no code of `src/`, so it can kill no mutant either, and every mutant that no test catches would pay its whole time. Both kinds are listed in one place, `READS_SRC_TEXT` and `REACHES_NO_SRC` of `scripts/mutation/run-tests.mjs`; `npm test` and CI run them as any other, and no test skips by where it runs. The first list is checked to name exactly the test files whose text holds a call of `createProgram`. The second is checked to name exactly the other test files whose imports, followed through every module of the repository, lead to no module of `src/`, but for those that `RUNS_SRC_OTHERWISE` of `scripts/mutation/run-tests.test.mjs` names. A test file that imports what the check cannot follow, and nothing that leads to `src/`, fails it until one of three things is done: the import is written so that the check can follow it; its module, if it is not one of the repository's, is listed as one that imports nothing of `src/`; or the file is listed as one that runs `src/`. `RUNS_SRC_OTHERWISE` holds the test files that run code of `src/` by another route than an import, such as a process of their own or `node:vm`, each with its route, and a mutant runs them. The check of the imports does not see such a route, so the plan job also runs each file of `REACHES_NO_SRC` once in a copy of the repository in which every module of `src/` leaves a mark when it is evaluated. It fails when one of these files fails or leaves a mark, or when a test file that does run `src/` leaves none. A route that this does not show leaves the mutants that only that file kills as survivors, which a full run reports, but for one that a precise equivalence comment names.

The plan job reports the slowest test and file with four at once and warns when either has less than twice its time to spare against the floor of its bound. A mutant's Stryker timeout is ten times the dry run plus 40 s, so that a test stuck in the last file is stopped before it; a `Timeout`, a mutant still running then, is reported apart from `Killed` and never counted as caught.

## mutation-triage

**Every surviving mutant is killed or recorded with a reason.**

**Status:** active
**Check:** `scripts/mutation/report.test.mjs`; `scripts/mutation/lib.test.mjs`

Every surviving mutant is either killed by a test or recorded, one by one, with a written reason, by a precise equivalence comment in `src/` ([`precise-equivalence-comments`](mutation-runs.md#precise-equivalence-comments)), whose mutant the shards still run. A Stryker disable or restore comment, `excludedMutations` and any global ignorer are refused: the plan fails on them ([`records-by-tokens`](mutation-runs.md#records-by-tokens)). These comments land in commits of their own, apart from commits that change code. The report counts `Survived` plus `NoCoverage` as unexplained survivors, `Ignored` excluded, and `Timeout` apart, by file and in all, and a `diff` run lists each unexplained survivor and each `Timeout` with its file, line, mutator and replacement.

## precise-equivalence-comments

**A precise equivalence comment names each equivalent mutant.**

**Status:** active
**Check:** `scripts/mutation/lib.test.mjs`

A `` // mutation-equivalent next-line ‹Mutator› `‹original›` -> `‹replacement›`: ‹reason› `` comment names an equivalent mutant: the mutants of that mutator that start on the first line of code below the comment (such comments stack) and replace the source text `‹original›` with `‹replacement›`, each written as a code span and compared as TypeScript's tokens without comments ([`records-by-tokens`](mutation-runs.md#records-by-tokens)). The original is required: a logical expression and its leftmost operand start at one position and take the same replacement, and one line may hold several string literals that all become `""`.

The plan fails on such a comment that does not read so, and on one that names no mutant, so that a stale comment cannot stay. A Stryker ignorer decides by node, not by mutant, so the plan and the report apply these comments rather than Stryker: the shards run the mutants they name as any other, and the report counts each that survives as `Ignored`, with the reason `mutation-equivalent: ‹reason›`, where Stryker's own report counts it as `Survived`. When a test kills one of them, or it times out, the report fails: the evidence refutes the comment's reason. This does not let a survivor fail a run; what fails is a reason that no longer holds, and every run checks it again.

## redundant-code-removed

**Code that earlier code already guarantees may be removed instead of recorded.**

**Status:** active
**Check:** unchecked: review of the feat commit that removes it

A condition or branch that earlier code of the same function already guarantees may be removed instead of ignored, in a `feat:` commit that says, for each, which earlier line guarantees it and why behavior is unchanged; code that exists only to narrow a type may be rewritten so that it leaves no equivalent mutant, where behavior is unchanged, and otherwise stays with a precise equivalence comment. A guard that rests on another module's behavior stays, with a precise equivalence comment, and so does a check of a proof's runtime shape: a proof is external input, which may come from JSON and need not have its declared types.

## equivalence-over-declared-types

**Equivalence is judged over the inputs the kernel API declares by its types.**

**Status:** active
**Check:** unchecked: review of each comment's reason

Whether a mutant is equivalent is judged over the inputs the kernel API declares by its TypeScript types, the whole of the proof checker's contract (Norman, 2026-11-29): a mutant that only an input outside those types can tell from the original, such as a JSON `null` where a field is optional, still counts as equivalent, provided its comment's reason states that premise. Checking the shape of a proof at the API's entry is a change of its own, for when proofs are read from outside TypeScript.

## mutation-diff-gate

**Every pull request runs the mutation diff gate on the lines it changes.**

**Status:** active
**Check:** job `gate` of `.github/workflows/mutation-gate.yml`; `scripts/mutation/report.test.mjs`

The diff gate runs on every pull request, `.github/workflows/mutation-gate.yml`, and reports the check `mutation gate`, which [`required-checks`](merge-flow.md#required-checks) makes a required check of `main`. It runs the `diff` scope on the lines of `src/` the pull request changes, from the merge base of the base branch and the merge commit GitHub makes of the pull request, which is the base commit the merge was made on; the plan, the shard count and the shards are those of a dispatched run (the workflow calls `.github/workflows/mutation.yml`), and the report, given `--gate`, fails on an unexplained survivor or a `Timeout`, as [`mutation-clean-before-tag`](release-process.md#mutation-clean-before-tag) does for the diff since the previous tag. A dispatched run still only reports them, and the score stays a reported metric: what the gate refuses is a survivor without a written reason and a timeout read as caught, never a score below a threshold. The gate's summary lists each mutant of the diff that a comment ignores, with the comment's reason, since those reasons now pass a pull request that no code owner reviews. A pull request that changes no line of `src/` holds no mutant, and passes once Stryker starts ([`stryker-dry-run-first`](#stryker-dry-run-first)).

It does not exclude a pull request that weakens the tests of code it does not change: the gate then runs no mutant, and only a full run shows the survivors; nor does a code owner read the reason of a precise equivalence comment in `src/`, which the gate lists for the pull request's reviewer.

## stryker-dry-run-first

**Stryker starts on every run, in a dry run.**

**Status:** active
**Check:** job `plan` of `.github/workflows/mutation.yml`; unchecked: the TypeScript hold of `package.json` and Dependabot's ignore of TypeScript 7 in `.github/dependabot.yml`

The plan job starts Stryker once with `--dryRunOnly` after the tests pass without it, whatever the scope holds: the dry run instruments `src/`, builds Stryker's sandbox and runs the tests in it once, and runs no mutant. When it fails, the run fails, and both the step and the report job say that Stryker itself cannot start, so a change that leaves Stryker unable to start, such as a dependency update, fails the gate of its own pull request, one that changes no line of `src/` included. It costs one more run of the tests, in Stryker's sandbox.

*TypeScript version*: `typescript` stays below 7 (`^5.9.3` when this was written, `^6.0.3` from 2026-11-29), and `.github/dependabot.yml` ignores 7 and later until Stryker supports TypeScript 7. Lifting that hold is a change of the gate files like any other, and the dry run shows on its own pull request whether Stryker starts.

## mutation-stop-verdicts

**A kill counts as caught only on a verdict that is evidence.**

**Status:** active
**Check:** `scripts/mutation/stop.test.mjs`; `scripts/mutation/confirm.test.mjs`

A stop on a bound shows only that time ran out, and Stryker's command runner reports every non-zero exit of the test command as `Killed`.

The test command (`scripts/mutation/run-tests.mjs`) records each failure of the file it stops at with a `node:test` reporter and prints one verdict, the last line it writes to stdout, `mutation-stop: ‹kind› ‹file› ‹test›`, of which, when no verdict record decides ([`verdict-records`](#verdict-records)), the report requires exactly one line anywhere in the mutant's output, since Stryker interleaves the command's stdout and stderr: `assertion` when a failure that counts as evidence (the test's code threw, an error escaped the kernel, or a module threw while it loaded) came before any failure of the test bound; `test-time` or `file-time` when a bound stopped it without such evidence; `unclassified` when the file failed with no failure of either kind, as when a hook fails, since Node reports a hook's timeout as a hook failure. Evidence after a failure of the test bound does not count, since the timed-out test goes on running beside the next ones; and a synchronous loop loses the file's records, so a mutant that one test caught before a later test of the same file hung is `file-time`. The report counts a `Killed` mutant as caught on an `assertion` verdict, and otherwise only on a `heap` verdict or on a rerun that confirms it, as below. Any other is `Unconfirmed`: counted apart, in the denominator of the score that leaves out `Timeout` and not in its numerator, and listed by verdict and shard in the summary and in `stops.json`; one that a precise equivalence comment names is listed the same way, with its comment, neither refuted nor counted as `Ignored`, since time neither refutes nor confirms the comment; and a `Killed` mutant without a verdict fails the run, since the command did not stop as designed.

A Stryker `Timeout`, whose limit Stryker derives from the shard's own dry run, keeps its rules. The command refuses, with exit 2 and so a failed dry run, any Node major but 24, the one its failure records were measured on, and a Node without `--test-isolation`, where a killed file reads as a failed test; a new major joins only with a measurement and a `verify` job on it.

A kill that rests on time alone is confirmed by a rerun with more room. Each bound is relative to the file's own time in its shard's dry run, which runs no mutant on the same instrumented code and runner: run-tests records each file's time there, and a mutant run bounds a file at ten times its dry-run time and at least 30 s, and a test at ten times its file's time and at least 15 s, both times the scale `MUTATION_BOUND_SCALE`, under a deadline for the whole command, Stryker's timeout less 5 s, so that a loop stops at a bound of the test command, never at Stryker's timeout; Stryker's `timeoutFactor` is the same factor, 10, so that the bounds and the deadline grow with the dry run alike, and the deadline, which falls before Stryker's timeout, stops a loop first. Each test file's process runs with its old generation capped at 1024 MiB (`--max-old-space-size`), at every scale, and with no core dump, so that a mutant that allocates without end exhausts its own heap within seconds instead of the runner's memory, where the system's OOM killer would end a process by SIGKILL, a stop no verdict tells apart; the dry run records each file's peak and refuses a file whose peak passes a quarter of the cap, or whose peak it cannot read, so that every mutant run has room for four times what the original code held at most, and `npm run verify` checks that the workflow's concurrency times the cap and 512 MiB more stays within half of a runner's 16 GiB. A file whose process ended by SIGABRT, not killed by a bound, with V8's line for a full heap whole at the end of its stderr, stopped on its heap, the verdict `heap`: both parts are required, it ranks after `assertion` and after any stop on a time bound, and anything else stays `unclassified`. A `heap` kill counts as caught in either pass, without a rerun, and is listed apart for review: like a kill confirmed by time, it is resource evidence, not an assertion, so a mutant equivalent to the original except that it holds over four times the original's peak heap on a test file counts as killed, the residual risk accepted for a kill confirmed by time. Right after its own Stryker run, each shard reruns its kills of verdict `test-time`, `file-time` or `unclassified`, at most 64, the groups at a location that a precise equivalence comment names first and then in source order, in a Stryker run that places only them and the planned mutants whose location lies between two of theirs, with every bound and Stryker's timeout four times wider, at four times the larger of the first pass's scale and 1. The report recomputes each shard's selection from the plan and the shard's own report, checks that the rerun's report holds exactly those mutants and that the rerun's own dry-run record names the plan's rerun scale and the configured timeout factor, the room a second stop on time rests on, and takes each selected kill's outcome from it by a closed table: an `assertion` or a `heap` verdict, or a stop on a time bound after a first stop on one, counts as caught, the latter listed as confirmed by time alone; a rerun that survives makes a survivor, so a named mutant counts as `Ignored` again, one that times out a `Timeout`, and one in error that status; any other rerun (`unclassified`, a stop on time after an `unclassified` one, a rerun without a verdict or result), a kill past the limit and a kill without a verdict stay `Unconfirmed`, which is a problem of the run: the gate ([`mutation-diff-gate`](mutation-runs.md#mutation-diff-gate)), the release rule ([`mutation-clean-before-tag`](release-process.md#mutation-clean-before-tag)), which counts only a run that stands, and the alarm ([`weekly-mutation-run`](mutation-runs.md#weekly-mutation-run)) refuse it alike. Each Stryker run's margins, the largest ratio of a file's time in a mutant run to its dry-run time, among the files whose bound is relative, ten times their dry-run time above the test floor, and of a mutant run's time to the dry run's, with the dry run's largest heap peak against a quarter of the cap, go to the log, one line a shard and rerun, and a ratio past half the factor times the scale warns without failing; the log's last line carries every outcome count and a SHA-256 of the sorted lines of each planned mutant's key and final status, which two runs of one commit and scope share when their outcomes agree, whatever their bound scale. A dispatch's `bound_scale`, an input for testing the pipeline, scales the bounds of the first pass's mutant runs, at most 25, so that the rerun's scale stays within the test command's limit of 100; the dry run that records each file's time takes its own bounds at a scale of at least 4, which only a larger `bound_scale` widens, since it measures the original code and its bounds only catch a hang.

## weekly-mutation-run

**A full run every week, with a summary and an alarm.**

**Status:** active
**Check:** job `mutation` of `.github/workflows/scheduled.yml`; `test/scheduled-alarm.test.ts`

Part 4 of dev-method's `mutation-testing` module, which [`governance-dev-method`](../design-review.md#governance-dev-method) takes up before it lists the module, asks that "the whole tree is mutated at least once a week and before each release", off the path of pull requests, against a baseline of the known survivors, with a summary a program reads. The baseline is the comments in `src/`: a mutant that a precise equivalence comment names and that survives is known, so every unexplained survivor is new;

Every run's report writes `summary.json` beside `summary.md`: the plan's scope, base and commit, the count of each status, each unexplained survivor, each `Timeout` and each refuted equivalence comment by file, line, column, mutator and replacement, the problems, and whether the run stands; its digest is the log's last line. `.github/workflows/scheduled.yml` runs the `full` scope every Sunday at 18:17 UTC, beside dev-method's daily clock, and its last job decides with `scripts/scheduled-alarm.ts`, which is default-deny: the scheduled checks stand only when the todos job and the mutation run succeeded, GitHub's answer to each of the forge's calls equals its pin in `scripts/forge-answers.json` ([`forge-settings`](merge-flow.md#forge-settings)), and `summary.json` is a well-formed summary of a `full` run, not a gate, that stands, plans at least one mutant, and holds no unexplained survivor, no `Timeout`, no refuted comment, no unconfirmed kill and no mutant in error (`CompileError`, `RuntimeError` or `Pending`, which the command runner never gives), and counts no status the report does not count. Anything else, a missing or malformed `summary.json` and a failure of the alarm job itself included, turns the run red and, on a run of `main`, scheduled or started by hand, opens the issue "Scheduled checks need attention", or comments on the open one that github-actions opened, with the run's text in code so that it neither mentions nor links; a run of another branch, such as a test of the workflow, touches no issue, and its summary holds the text. The issue is opened, commented on or closed by a job of its own, `issue`, after `alarm`, so that the alarm job's result is its decision alone; a failure of the issue job still turns the run red. It blocks no pull request. The script, its tests and the pin it compares with, `scripts/forge-answers.json`, are code-owner files, since no person reviews a scheduled run. A daily run also checks that the newest full run stood: of the workflow's runs on `main`, scheduled or started by hand, created within the last 8 days, that ran the mutation run, the newest completed one must have had its jobs `mutation / report` and `alarm` each a success, whatever the run's own conclusion, since its issue job may fail where the checks stood, so a weekly run that failed, was cancelled or never started keeps the alarm up until a full run stands again; the check cannot see a schedule that GitHub has switched off, as it does to a public repository's schedules after 60 days without activity, since no daily run then starts, and each alarm it raises says so. Once the checks stand again, a run of `main`, scheduled or started by hand, comments on each open alarm issue with the run that stands and the full run it stands on, and closes it, so that an open alarm issue means checks that do not stand; an alarm issue is one whose title is exactly the alarm's and whose author is github-actions by login, numeric id and type, since anyone may open an issue with that title, and a run that cannot list the issues or close one stays red. Since the confirmation rerun of [`mutation-stop-verdicts`](mutation-runs.md#mutation-stop-verdicts), an unconfirmed kill raises the alarm, and so does a summary at another bound scale than 1, which the scheduled run always takes; `summary.json` is of format 2, which adds the first pass's bound scale, each unconfirmed kill with the reason its rerun did not confirm it, the reruns' counts, the count of heap kills and the status digest; the alarm reads no other format.

## records-by-tokens

**A record matches its mutant by tokens, and no disable comment stands.**

**Status:** active
**Check:** `scripts/mutation/lib.test.mjs`

Dev-method 1.10.0's `mutation-testing` part 2 has a record match its mutant by the mutator, the start line, the original and the replacement, compared as the language's tokens without comments, lets the original of a mutant that spans lines shorten a balanced run of tokens as `…`, and gives a mutant that runs an annotation, never a disable. The plan reads each precise equivalence comment so (`scripts/mutation/lib.mjs`): the mutant's source text as TypeScript's parser reads its file, and the comment's spans and Stryker's printed replacement with TypeScript's scanner; comments and whitespace drop out, a literal keeps its exact text, `…` may stand only in the original, and neither span may hold a comment, which would show text that is not compared. It fails on a comment that names no mutant, on one whose `…` names mutants with different originals, so that it stands for more than one run of tokens, on a mutant a comment points at whose text cannot be read, and on a mutant that two comments name; a comment still names several mutants its text cannot tell apart. Its listing runs with no ignorer, so it fails on every mutant a Stryker directive ignores, in whatever form Stryker reads one, and it also refuses every line of `src/` that reads as a Stryker disable or restore comment. A `{…}` record whose reason rests on what its block does, not on the block never running, quotes the block's statements, so that a change to them stops the record from matching.

## verdict-records

**A killed mutant's verdict is read from its record first.**

**Status:** active
**Check:** `scripts/mutation/run-tests.test.mjs`; `scripts/mutation/report.test.mjs`

Each mutant run also appends its verdict, keyed by Stryker's mutant id, to a record of its pass, created empty before the pass, before it writes the verdict to stdout. A `Killed` mutant's verdict is its record's line when the record holds its id, and its output's only when the record lacks it. Two distinct lines for the id of a `Killed` mutant whose stop the run reads, a line that does not read or names no mutant of its pass, and a record missing from a pass that ran (a rerun runs only when it has kills to confirm) are problems of the run. A record line of a mutant that is not `Killed` is ignored. The rule of exactly one verdict line in the output applies only when the output decides.

## shard-deadlines

**A mutant run starts only when it can end by its shard's deadline.**

**Status:** active
**Check:** `scripts/mutation/run-tests.test.mjs`; `scripts/mutation/bounds.test.mjs`; `scripts/mutation/report.test.mjs`

The shard job records when it started, as its first step. Each mutant run of either pass starts only when its test command's own deadline, counted from its start, plus a margin of 5 s ends by the shard's deadline: the job's limit less a reserve for GitHub's job setup, which comes before the job records its start, and for what follows the last run. That sum is a lower bound of Stryker's timeout for the run, which can exceed it by the timeout factor times the command's start-up; the reserve covers that too. A run that cannot fit runs nothing and stops with the verdict `budget`, a sixth kind, neither caught nor rerun. Its mutant stays `Unconfirmed`, with why, and each shard whose deadline left runs unstarted is a problem of the run, with the count. A deadline that is not a whole number of milliseconds, or lies more than 360 minutes ahead, is refused. Each shard records the time it had left, and the margins warn when that is under half the reserve.

## mutation-on-ci-runners

**Mutation runs on CI runners, never on a laptop.**

**Status:** active
**Check:** unchecked: no check sees a laptop

The mutation gate of each pull request, the full run and any dispatched run go on GitHub's runners, never on a developer's laptop. A local run may test the gate's own scripts, not mutate the tree.
