# Todo

Every todo of `logic-spec` that no row of the [design review ledger](design-review.md) tracks, as dev-method keeps them: one entry per piece of work, a second-level heading that is its slug, a title in bold on the next line, a `**Next:**` line, and what is to be done. The pull request that does the work deletes the entry, and git keeps it. A decision not yet carried out stays a `decided` row of the ledger, where `npm run release-blockers` holds it to its release; it is not copied here.

The first three entries end the exceptions that `dev-method.json` declares; the runner refuses an exception whose todo is missing. A `**Next:**` date is a clock: the daily scheduled run of the method's checks fails once it has come, and opens an alarm issue, but no pull request is blocked by it.

## move-rules-to-topic-documents

**Give each rule of logic-spec a Check line that names the check holding it, or says unchecked.**

**Next:** 2026-12-21, when Norman chooses where the rules in force live

The rules are the governance and mutation rows of the [design review ledger](design-review.md) (such as [`governance-pr-flow`](design-review.md#governance-pr-flow) and [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding)) and the bullets of [AGENTS.md](../AGENTS.md). Each names its mechanism in prose, and none says on a Check line which check holds it. Either the rules in force move into dev-method topic documents under `docs/rules/`, with the `decisions` module listed, or each row gains a Check sentence. Closing this entry removes the exception to `every-obligation-checked`.

## verify-each-tree-once

**Verify each tree once, and run only the documentation checks on a pull request that changes only Markdown.**

**Next:** 2026-12-21

`main` requires a branch to be up to date and merges by rebase, so the tree of a push to `main` is the tree its pull request's head already passed; the push still runs `verify` on both Node versions. A pull request that changes only `docs/` or top-level Markdown files runs the whole `npm run verify` and the mutation plan with Stryker's dry run (159 s of wall time on #72), where the documentation checks would do. The required checks must keep reporting on every pull request. Formal's build on a push to `main` publishes the Lean cache that pull requests read, so it stays. Closing this entry removes the exception to `verify-once`.

## move-wfs-test-to-node

**Compare the output of the Lean `wfs` executable in Node instead of bash.**

**Next:** 2027-01-04

`formal/scripts/test-wfs.sh` runs `wfs` on each `formal/test/*.json`, compares what it prints with the `.out` file beside it, and checks that malformed input fails. It is the one tool of the repository that is not TypeScript or JavaScript on Node (or Lean). The replacement proves that it behaves the same: the same `ok` and `FAIL` lines on the same inputs, and the same failure on malformed input. Closing this entry removes the exception to `one-language`.

## annotate-equivalent-mutants

**Record each runnable equivalent mutant by an annotation the mutation gate still runs, then list the mutation-testing module.**

**Next:** when dev-method 1.8.0 is released

dev-method's mutation-testing module allows a reasoned `// Stryker disable next-line` comment only for a mutant that cannot run. `src/` holds 72 such comments whose reasons say the mutant is equivalent or unreachable, beside 331 precise annotations (`// mutation-equivalent next-line`) that name 333 mutants, which the gate and the full run run and a test may refute; full run 47958988803 ran all 333 and no test caught one. Each mutant of the 72 spans lines, and a one-line precise annotation cannot state it without quoting other comments:
- 58 for `BlockStatement`;
- 9 for `ConditionalExpression` on an emptied switch case, whose replacement Stryker prints with the comments above the case, so that an annotation there would have to quote itself;
- 5 whose source holds comments: the `throw` statement in `boundary.ts`, the object literals of an unreachable return in `deduction.ts` and `specializations.ts`, and the method chains in `engine.ts` and `specializations.ts`.

Each becomes a multi-line annotation once dev-method 1.8.0 gives one; what is left is settled with the method's maintainer. Then `dev-method.json` lists `mutation-testing`.

## cite-sections-by-heading

**Cite a section of a document by a link to its heading, never by its number alone.**

**Next:** when a section of `spec/` is added, removed or renumbered

A section's number moves when a section is added above it, and a citation such as "core.md §5 item 14" then names another section without anything noticing. At `982a17a` the tree holds 484 `§` citations. The change that renumbers a section rewrites the citations of the sections it moves, as links to their headings.

## check-bare-slug-citations

**Check that every slug cited outside Markdown names a reading, a reproduction, a tension or a ledger row.**

**Next:** 2026-12-21

Code, tests, Lean comments and workflows cite about 730 slugs bare, such as `reading-bottom-always-tracked`, and nothing checks that each still names something. dev-method's `[[slug]]` form cannot name them yet, since its `slugs-resolve` check knows only rules, todos, quantities, principles and decision records. The `reading-`, `repro-` and `tension-` prefixes are reserved, so a check can refuse any such token that names no heading; ledger rows have no common prefix, so only the list of rows can hold them. The check's design is reviewed before it is written.

## check-scheduled-runs-ran

**Raise an alarm when a scheduled run that was due never ran.**

**Next:** 2026-12-21

GitHub may delay or drop a scheduled run, and it switches off the schedules of a public repository after 60 days without activity, so a weekly full mutation run that never starts raises nothing. The daily job is to check, with `actions: read`, that a full run of `.github/workflows/scheduled.yml` succeeded within the last 8 days, and to alarm otherwise; a schedule that GitHub has switched off is beyond its reach, and the check names that limit.

## close-the-alarm-issue

**Comment on the alarm issue, and close it, once the scheduled checks stand again.**

**Next:** 2026-12-21

The alarm issue "Scheduled checks need attention" stays open after the checks stand again, and nothing says which run cleared it. The green path of the alarm job is to find the open issue that github-actions opened, comment with the run that stands, and close it, so an open alarm issue always means checks that do not stand.

## bound-the-rerun-time

**Keep a shard's rerun of slow kills within the shard job's time limit, or turn a long rerun into a named problem.**

**Next:** 2027-01-04

Under the relative bounds of Stage 2 ([`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), rule 11), a kill the rerun takes up can run until the rerun's deadline, Stryker's timeout at four times the room less 5 s: about 16 minutes at a dry-run time of 20 s, for a mutant that slows every test 10 to 40 times without looping, or about 4 minutes for a loop in `differential`, whose bound is relative. Sixty-four such kills, four at once, would pass the shard job's `timeout-minutes: 120`. The shard then fails and the run does not stand, so it fails closed, but a pull request whose diff holds many such mutants could not pass the gate. The full runs of Stage 2 reran at most 12 kills a shard, and their slowest shard took about 32 minutes. Either a time budget for the rerun step names the kills it could not rerun as a problem of the run, or the ledger's cost figures state the bound.

## read-verdicts-after-close

**Read a test command's stop verdict even when Stryker's command runner settles before the command's output is drained.**

**Next:** 2027-01-04

Stryker's command runner (`command-test-runner.js` in `@stryker-mutator/core`) settles a mutant run on the child process's `exit` event and then removes its listeners, so output still in the pipe can be lost, the stop verdict of run-tests included ([`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), rule 11). Such a run reads as a kill without a verdict, a problem of the run, so it fails closed, and no run has shown it so far; it is the first suspect if a "no stop verdict" problem appears. Ways out are a command runner that settles on `close`, upstream, or a verdict the test command also leaves where the report can read it apart from Stryker's output.
