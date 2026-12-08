# Todo

Every todo of `logic-spec` that no row of the [design review ledger](design-review.md) tracks, as dev-method keeps them: one entry per piece of work, a second-level heading that is its slug, a title in bold on the next line, a `**Next:**` line, and what is to be done. The pull request that does the work deletes the entry, and git keeps it. A decision not yet carried out stays a `decided` row of the ledger, where `npm run release-blockers` holds it to its release; it is not copied here.

An entry that ends an exception of `dev-method.json` says so; the runner refuses an exception whose todo is missing. A `**Next:**` date is a clock: the daily scheduled run of the method's checks fails once it has come, and opens an alarm issue, but no pull request is blocked by it.

## move-rules-to-topic-documents

**Move the rules in force into dev-method topic documents under `docs/rules/`, each with a Check line, and record later decisions as dated records under `docs/records/`.**

**Next:** 2027-01-04

The rules are the governance and mutation rows of the [design review ledger](design-review.md) (such as [`governance-pr-flow`](design-review.md#governance-pr-flow) and [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding)) and the bullets of [AGENTS.md](../AGENTS.md). Each names its mechanism in prose, and none says on a Check line which check holds it. Norman chose on 2026-12-08 where they live: the rules in force move into dev-method topic documents under `docs/rules/`, each rule with a Check line that names the check holding it or says unchecked, and `dev-method.json` lists the `decisions` module; decisions taken from then on become dated records under `docs/records/`. The move is a pull request of its own. Closing this entry removes the exception to `every-obligation-checked`.

## compare-forge-settings

**Compare each forge setting that a rule names with what GitHub shows, on the daily scheduled run.**

**Next:** 2027-01-04

A rule's Check line may name a setting of the forge, such as `forge main-requires-checks`, from the vocabulary `FORGE` in `scripts/check-lines.ts`, where each setting says what it makes true, the read-only call that shows it, and whether the GitHub App can read all of it or only a part, which it names. `test/check-lines.test.ts` holds only that the name is in the vocabulary; nothing yet holds that GitHub still has the setting. Norman chose on 2026-12-08 how that is closed: the scheduled run of `.github/workflows/scheduled.yml` reads each setting the App can read and fails on one that is missing or differs, and a setting or part of one that the App cannot read is confirmed by Norman, or its rule says `unchecked:` for it. The work adds that comparison to the scheduled workflow, with a test of it on recorded answers of each call.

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
