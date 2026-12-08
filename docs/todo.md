# Todo

Every todo of `logic-spec` that no row of the [design review ledger](design-review.md) tracks, as dev-method keeps them: one entry per piece of work, a second-level heading that is its slug, a title in bold on the next line, a `**Next:**` line, and what is to be done. The pull request that does the work deletes the entry, and git keeps it. A decision not yet carried out stays a `decided` row of the ledger, where `npm run release-blockers` holds it to its release; it is not copied here.

An entry that ends an exception of `dev-method.json` says so; the runner refuses an exception whose todo is missing. A `**Next:**` date is a clock: the daily scheduled run of the method's checks fails once it has come, and opens an alarm issue, but no pull request is blocked by it.

## move-rules-to-topic-documents

**Move the rules in force into dev-method topic documents under `docs/rules/`, each with a Check line, and record later decisions as dated records under `docs/records/`.**

**Next:** 2027-01-04

The rules are the governance and mutation rows of the [design review ledger](design-review.md) (such as [`governance-pr-flow`](design-review.md#governance-pr-flow) and [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding)) and the bullets of [AGENTS.md](../AGENTS.md). Each names its mechanism in prose, and none says on a Check line which check holds it. Norman chose on 2026-12-08 where they live: the rules in force move into dev-method topic documents under `docs/rules/`, each rule with a Check line that names the check holding it or says unchecked, and `dev-method.json` lists the `decisions` module; decisions taken from then on become dated records under `docs/records/`. The move is a pull request of its own. Closing this entry removes the exception to `every-obligation-checked`.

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

**Next:** when a numbered section of `spec/`, `AGENTS.md` or `docs/design-review.md` is added, removed or renumbered

A section's number moves when a section is added above it, and a citation such as "core.md §5 item 14" or "AGENTS.md §2 item 5" then names another section without anything noticing. At `ffb2d94`, `git grep -o '§' -- . ':!.dev-method'` counts 489: most cite a section of `spec/`, about 35 one of `AGENTS.md`, and a few one of the ledger or of the organization's `CHARTER.md`. The change that renumbers a section rewrites the citations of the sections it moves, as links to their headings, and leaves this entry open. The entry is done when that count is 0, or every `§` left is an example of the form rather than a citation, such as the history of `governance-dev-method`. `dev-method.json` records the section numbers as a part of `names-not-numbers` not met yet, an exception with a `part` that switches no check off. Closing this entry removes that exception.

## check-bare-slug-citations

**Check that every slug cited outside Markdown names a reading, a reproduction, a tension or a ledger row.**

**Next:** 2027-01-04

Code, tests, Lean comments and workflows cite about 730 slugs bare, such as `reading-bottom-always-tracked`, and nothing checks that each still names something. dev-method 1.8.0, which logic-spec follows, reads the slugs a project declares as anchor sources in one namespace with its own, and its `[[slug]]` form can cite them: `dev-method.json` declares the oracle's readings, the audit reproductions and the rows of the table of open tensions, and the ledger's rows join them with `anchor-ledger-rows`. The `reading-`, `repro-` and `tension-` prefixes are reserved, so a check can refuse any such token that names no anchor; ledger rows have no common prefix, so only the list of rows can hold them. The check builds on the declared anchor sources, reading the anchors as the method reads them rather than a second list. Its design is reviewed before any of it is written, the choice between `[[slug]]` citations that the method checks and a check of logic-spec's own that reads the bare slugs among them.

## anchor-ledger-rows

**Give each row of the design review ledger an explicit anchor, and declare the ledger's tables as an anchor source.**

**Next:** when spec-graph 0.28.0 is released

GitHub and Forgejo render no anchor for a table row, so a link to a row of the [design review ledger](design-review.md), such as [`governance-pr-flow`](design-review.md#governance-pr-flow), reaches nothing there, though spec-graph binds it to its row; at `ffb2d94`, 292 Markdown links reach a row. dev-method 1.8.0 reads a declared table's rows as anchors when each first cell is an explicit anchor and its slug, `<a id="governance-pr-flow"></a>` followed by `` `governance-pr-flow` ``. The work: the 86 rows of the ledger's ten tables take that form, and `dev-method.json` declares the anchor source `{ "files": ["docs/design-review.md"], "firstColumn": "Key", … }`. Three keys are longer than the 40 characters a slug may have, and are renamed first, in every file that cites them, `src/engine.ts` included; their names are decided then. Proposed are `layer4-conjunction-disjunction-and-covers` → `layer4-conjunction-disjunction-covers`, `audit-refinement-universal-foreign-handles` → `audit-refine-universal-foreign-handles` and `audit-query-undeclared-boundary-divergence` → `audit-query-undeclared-divergence`.

It waits for spec-graph 0.28.0. Version 0.26.0, like 0.27.0, binds a link `design-review.md#S` to the whole file once the file holds `<a id="S">`, before it looks at the register's rows, and names the row by its whole cell, tag included. At `ffb2d94` that moves all 226 relations that enter a row to the file, 8 of them `depends-on`, `assumes` or `delegates-to`, so `ghost-handover` and `stale-premise` would judge the file instead of the row; every check still passes. The fix is accepted for 0.28.0: an id cell holding `<a id="S"></a>S` names row S, and a link `file#S` binds to that row before the file's own anchors are checked. The pull request that closes this todo bumps the spec-graph pin to 0.28.0 together with the 86 anchors, the `Key` source and the three renames. It is done when `spec-graph diff` between the graphs 0.28.0 builds without and with the anchors shows no document and no relation changed. `dev-method.json` records the rows as a part of `one-source-of-truth` not met yet, an exception with a `part` that switches no check off. Closing this entry removes that exception.

## bound-the-rerun-time

**Keep a shard's rerun of slow kills within the shard job's time limit, or turn a long rerun into a named problem.**

**Next:** 2027-01-04

Under the relative bounds of Stage 2 ([`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), rule 11), a kill the rerun takes up can run until the rerun's deadline, Stryker's timeout at four times the room less 5 s: about 16 minutes at a dry-run time of 20 s, for a mutant that slows every test 10 to 40 times without looping, or about 4 minutes for a loop in `differential`, whose bound is relative. Sixty-four such kills, four at once, would pass the shard job's `timeout-minutes: 120`. The shard then fails and the run does not stand, so it fails closed, but a pull request whose diff holds many such mutants could not pass the gate. The full runs of Stage 2 reran at most 12 kills a shard, and their slowest shard took about 32 minutes. Either a time budget for the rerun step names the kills it could not rerun as a problem of the run, or the ledger's cost figures state the bound.

## read-verdicts-after-close

**Read a test command's stop verdict even when Stryker's command runner settles before the command's output is drained.**

**Next:** 2027-01-04

Stryker's command runner (`command-test-runner.js` in `@stryker-mutator/core`) settles a mutant run on the child process's `exit` event and then removes its listeners, so output still in the pipe can be lost, the stop verdict of run-tests included ([`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), rule 11). Such a run reads as a kill without a verdict, a problem of the run, so it fails closed, and no run has shown it so far; it is the first suspect if a "no stop verdict" problem appears. Ways out are a command runner that settles on `close`, upstream, or a verdict the test command also leaves where the report can read it apart from Stryker's output.
