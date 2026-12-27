# Project records

The rules about how this project keeps its rules and its records of decisions. Each topic document of `docs/rules/` holds the rules of one topic, each under a heading that is its slug, with a title, a Status line and a Check line, as dev-method's template of a topic document has them.

## check-lines-name-checks

**Every rule's Check line names checks that CI runs, or says what review looks at.**

**Status:** active
**Check:** `test/check-lines.test.ts`; job `alarm` of `.github/workflows/scheduled.yml`; unchecked: whether each check a Check line names holds its rule, and whether an `if:` of its workflow or a condition or the environment of its shell lets it run, which the review of the rule's pull request reads

Each rule of a topic document in `docs/rules/` names on its Check line the checks that hold it, in the grammar of `scripts/check-lines.ts`, and ends with `unchecked:` and what a reviewer looks at for whatever no check holds. Each check it names exists and runs in CI where its failure fails the run: an npm script or a file that a workflow started by a pull request, a push or the schedule runs, with no `continue-on-error` and no shell form that masks its exit status, a job of such a workflow, a check of dev-method that its runner runs, or a setting of the forge from the vocabulary in that file, each with the call that shows it, which the daily scheduled run compares with what GitHub shows. The check does not evaluate an `if:` or a condition of the shell, nor the environment a command runs in, so review reads those. No rule line is hidden from a reader: `docs/rules/` holds only topic documents, each a regular file named `<slug>.md` that holds only headings, paragraphs, lists, tables and fenced code, with no raw HTML and no character a reader may not see. No Status, Check or Depends on line stands in fenced code or anywhere but together below its rule's title, so a rule's text does not quote one, even in a code span. A pending rule links the todo whose trigger is its clock.

## decision-home

**Each decision and open item is written where its kind belongs.**

**Status:** active
**Check:** `test/rule-homes.test.ts`; dev-method `decision-records`; dev-method `links-resolve` (a renamed key's links); dev-method `slugs-resolve` (a renamed key's `[[slug]]` citations); `npm run spec-graph` (a renamed key's links); unchecked: review of where each new decision is written, a renamed key cited bare, and a renamed key's links in Markdown that neither check reads, such as `formal/README.md` and `test/oracle/AMBIGUITIES.md`

A decision written from 2026-12-13 on, whenever it was taken, is a dated record of `docs/records/`, written as dev-method's template of a decision record has it, and a rule it changes is edited in place in its topic document of `docs/rules/`. The [design review ledger](../design-review.md) takes a new row only for an open specification problem, with the release it must close before when it may block one; once such a row is decided, it closes with a link to the record of its decision. Any other open item is a todo of [`docs/todo.md`](../todo.md). The ledger's rows that recorded a decision before 2026-12-13 stay as the record of their decisions: a later change to one is a dated record, which the row's status cell links. A row of §8–§10 takes no such link, which `test/rule-homes.test.ts` refuses: a change there edits the rule the row became, and its record names that rule under the `## Rules changed` section that dev-method `decision-records` requires of every record. The explicit anchor `<a id="key"></a>` that opens a row's key cell changes no decision, and neither does a key renamed together with every citation of it.

## ledger-statuses

**Each row of the design review ledger carries one of its five statuses, with what that status requires.**

**Status:** active
**Check:** `npm run spec-graph`; unchecked: that a `superseded` row's citation names its successor, and that a row links the record of its decision when it has one

A row of the [design review ledger](../design-review.md) carries one of the statuses its "Status & Entry Rules" define, `open`, `proposed`, `decided`, `done` or `superseded`, with what that list requires of it. `.spec-graph.json` declares them: a `proposed` or `decided` row needs a resolution, a `done` row a specification citation and a commit, and a `superseded` row a citation.

## decisions-state-alternatives

**A decision record states what it permits, what it excludes and what it rejected.**

**Status:** active
**Check:** unchecked: review of each record

A decision record of `docs/records/` states, in its `## Options` and `## Consequences`, what the choice permits, what it excludes, and which alternatives were rejected and why.

## decisions-name-reopen-condition

**A decision record names a concrete condition to reopen it.**

**Status:** active
**Check:** unchecked: review of each record

A decision record's `## Consequences` ends with `**Reopen if:**`, naming a concrete logical, structural or epistemic failure condition (for example a counterexample, a Curry-style triviality derivation, a collapse into an inherited default, or the loss of a declared boundary case), never a vague preference.

## decisions-list-premises

**A decision record lists its factual premises, each checked before the maintainer is asked.**

**Status:** active
**Check:** `test/class-tags.test.ts` (that each record of `docs/records/`, but those listed in `scripts/class-tags.ts` as written before 2026-12-15, has one `## Premises` section that states it rests on no factual premise or lists its premises one bullet each, each naming how it was checked, with no fenced block, HTML comment or HTML block, and that no record holds a carriage return inside a line or a character a reader may not see); unchecked: that the section lists every factual premise its decision rests on, that each was checked as it says before the question reached the maintainer, and that the check shows what the sentence claims, which a fresh reviewer of the record reads

A decision record of `docs/records/` has one `## Premises` section that lists, one sentence each, the facts about the tree, the code, the forge or an earlier decision that its options and its decision rest on, such as that a rule says something, that a case is refused, or that a citation exists. Each sentence is one a command or a reader can check, and it says how it was checked: by a command, named so that it can be run again, or by a fresh reviewer who did not write it. The section holds, after at most a lead of lines that each start with a capital letter, so that no other list, table or quote stands in for the bullets, one bullet per premise, each on one line, and each bullet names its check by the words `checked by` or `checked against`, or by a code span that follows a colon and a space. The check is made before the question goes to the maintainer, not after the decision, since a premise found wrong afterwards reopens a decision already taken ([`wrong-decision-premise`](../problem-classes.md#wrong-decision-premise)). A preference, a cost estimate or a forecast is no premise. A record with no factual premise says so in that section, by the one sentence `This record rests on no factual premise.` No record holds a carriage return inside a line or a character a reader may not see: a control character, a tab included, a format or default-ignorable character, such as a zero-width space, a line or paragraph separator, or the replacement character U+FFFD. A record the check reads holds no fenced block, no HTML comment, not even inside a code span, no HTML block, and no line that starts, after any list or quote markers, with `<` or `[^`, which could open an HTML block or a footnote; any of these could hide the section or fake it. Records written before 2026-12-15 are not edited to add one; `scripts/class-tags.ts` lists by name those that have none, and `test/class-tags.test.ts` holds that every other record has the section in this form.

## records-outlive-todos

**A decision record links an entry of the todo list only at a commit, since the entry is deleted when its work is done.**

**Status:** active
**Check:** `test/record-links.test.ts` (that no record of `docs/records/` holds the name `todo.md` and then an anchor, in a link or out of one, a reference that breaks once `docs/todo.md` has no entry, a character reference, or an HTML attribute `href=` or `src=`, but for the title's anchor and an address at a commit); unchecked: that an address at a commit names a commit of `main` whose list holds the entry, that no address leads to an entry without naming the file, as a redirect or a diff view can, or with a blank between the name and the anchor, that no formula leads to an entry, and that a record says enough of a todo to be read once the entry is gone, which the review of its pull request reads

The pull request that does the work of a todo deletes its entry from [`docs/todo.md`](../todo.md), and a decision record is not edited once merged, so a record's link to an entry would block that pull request. A record names a todo by its slug in backticks and says in its own words what a reader needs of it. Where the entry's own text matters, it links the entry at a commit of `main`, by an address `https://github.com/unbound-logic/logic-spec/blob/<40 hex digits>/docs/todo.md#<slug>`. It may link `docs/todo.md` as a whole.

The check reads the name of the file and not the forms of a link, since a link to an entry of the file has to name the file. So a record writes `todo.md`, then `#` and a slug, in no other place than an address of a `docs/todo.md` at a commit, not even in a code span. Nor does it write what could hide that name: a character reference such as `&amp;`, or an HTML attribute that takes an address, `href=` or `src=`.

## problem-class-tags

**Every new ledger row, todo and review finding names the class of its defect.**

**Status:** active
**Check:** `test/class-tags.test.ts` (that each class of `docs/problem-classes.md` has its definition, its membership test and its coverage, or is split into live classes, that `problemClasses` in `dev-method.json` names each live class once and nothing else, and that each todo of `docs/todo.md` and each row of the design review ledger, but those listed in `scripts/class-tags.ts` as written before the check, carries exactly one `**Class:**` marker in its place, whose value is a link to a live class of the register or the marker of no defect, and that `docs/todo.md` and `docs/problem-classes.md` hold no fenced block, HTML comment or HTML block, no heading outside their form, no carriage return inside a line and no character a reader may not see, and that each todo has one `**Next:**` line); dev-method `links-resolve` (that a class link in the tree leads to a heading of `docs/problem-classes.md`); unchecked: that the shared class an entry of `problemClasses` names is the right one, that each new review finding names a class or carries the marker of no defect, that the heading a finding links is a class rather than a family, and that the class an entry names is the one whose membership test it meets, which the review of its pull request reads

[The register of problem classes](../problem-classes.md) names each class of defect the project has met, by a slug heading under one of its four family sections, with its definition, its membership test and its coverage. Every new row of the [design review ledger](../design-review.md) names its class in its problem cell, by one `**Class:**` marker that starts the cell or follows a space, and whose value the end of the cell, or a full stop or a colon and then a space, follows; every new todo of [`docs/todo.md`](../todo.md) names it on a `**Class:**` line directly after its `**Next:**` line; every finding of a review, fresh or outside, names it beside the finding. Each names it by a link to the class's heading whose text is the class's slug; in `docs/todo.md` and the ledger that link is written `[<slug>](problem-classes.md#<slug>)`, with no other path, no title and no angle brackets, such as `[time-of-check-guard](problem-classes.md#time-of-check-guard)`, so that a link in the tree to a renamed or misspelled class fails a check; a class that was split is not named, but one of the classes it was split into. An entry that records no defect, such as a design question, a capability or a process choice, carries in the same place instead the marker `none (not a defect: <reason>)`, whose reason holds no parenthesis, such as `**Class:** none (not a defect: design question)`, so that a missing class is visibly an omission. A row or a todo carries at most one `**Class:**` marker, whatever the status of the row, and exactly one unless `scripts/class-tags.ts` lists it; a spelling of the marker in `**` bold in any case, with the colon inside or just after the bold, such as `**Class**:`, counts as one and is refused. `docs/todo.md` and the register hold no fenced block, no HTML comment, not even inside a code span, no HTML block, no line that starts, after any list or quote markers, with `<` or `[^`, which could open an HTML block or a footnote, no heading outside their form, no carriage return inside a line and no character a reader may not see, as [`decisions-list-premises`](#decisions-list-premises) lists them, any of which could hide an entry or fake one, and a todo has one `**Next:**` line. A defect that meets no class's membership test adds a class to the register in the same change, with its definition, its membership test and the checks that cover it, and an entry to `problemClasses` in `dev-method.json`, which names the shared class of dev-method whose membership test it meets, or `none`. An outside review that the project commissions is asked to name the classes; where it does not, the session that records its findings tags each finding. Rows already `decided` or `done` are not edited to add a class. Older open rows and todos may gain one, but need not; the rows and todos written before the check, listed in `scripts/class-tags.ts`, are the older ones, and a todo whose title changes is no longer one of them. `test/class-tags.test.ts` holds that each row and todo but those listed carries the marker, and review alone holds that each finding of a review does.

## grow-on-decisions

**The repository grows only as decisions require.**

**Status:** active
**Check:** unchecked: review of each new file and folder

Grow the repository strictly as `[Decided]` (or stronger) decisions require; do not pre-create speculative folders.

## method-pinned-and-run

**The repository follows dev-method, pinned by digest and run in verify.**

**Status:** active
**Check:** `npm run dev-method`; `test/register-headings.test.ts`; dev-method `problem-records` (that the workflow `declaration` is the method's own and that each `**Class:**` line of `docs/todo.md` names a class); job `declaration` of `.github/workflows/declaration.yml` (that a description that owes a Declaration starts with one in the method's form); unchecked: that what a Declaration says is true, which the review reads

logic-spec follows dev-method 1.11.0. `dev-method.json` pins it by version and by the sha256 of its `SHA256SUMS`, the copy in `.dev-method/1.11.0/` is the one its runner checks against those sums, `linkAnchors` is `rendered`, so the anchor of a link between documents the method reads binds only what GitHub and Forgejo render and every anchor the method places in a file renders there and nowhere else in it, and `npm run verify` runs the runner last, so the required checks `verify (22)` and `verify (24)` hold all of it but the Declaration, which the required check `declaration` judges; `dev-method.json` and `.dev-method/` are code-owner files, since an exception can switch a principle's checks off.

The module `problem-records` is on, so the description of every pull request starts with a section `## Declaration`, in the form that `.dev-method/1.11.0/checks/problem-records.md` gives: for a fix the class of the problem, its root cause, what stops it now and where its siblings were looked for, and for any other change a line `Not a fix:` that says what it is. Either ends with a line `Caught before merge:`, which names a class for each problem that a review or a required check stopped in the pull request, or `none`. A class is one of the method's shared classes, one of [the register](../problem-classes.md), or `unlisted` where none fits. The workflow `.github/workflows/declaration.yml`, a copy of the method's own, judges the form at every push and every edit and reports the check `declaration`, which `main` requires ([`required-checks`](merge-flow.md#required-checks)); `automatedAuthors` in `dev-method.json` exempts Dependabot alone. `node .dev-method/1.11.0/checks/run.mjs --description <file>` judges a draft before the pull request is opened. A red run is mended by an edit of the description: a run started again reads the description its event had.

## register-entries-take-slugs

**A new record takes a slug key in its source's form, never a serial number.**

**Status:** active
**Check:** `test/register-headings.test.ts`; dev-method `slugs-resolve`; dev-method `no-serial-ids`

`labels` keeps `MT`, `CORE` and `WE` numbered, as [`claim-identifiers-stable`](claim-status.md#claim-identifiers-stable) gives them; `externalIds` admits `LICENSE-2`, from the address of the license text; `registers` refuses a returning numbered definition of the three forms #73 retired, and `test/register-headings.test.ts` holds the three home files to slug definitions by allowlist: each level-3 heading of `test/oracle/AMBIGUITIES.md` a `reading-` slug, each level-4 heading of the [design review ledger](../design-review.md) a `repro-` slug with one `At commit` line, and each ID of the table of open tensions of `spec/metatheory.md` a `tension-` slug.

1.11.0 reads the slugs a project defines only where `dev-method.json` declares them, `anchorSources`, in one namespace with its own, and checks that each is a slug, named once, and that nothing else in its file can render the same id. Five sources are declared: the level-3 headings of `test/oracle/AMBIGUITIES.md` (the readings), the level-4 headings of the [design review ledger](../design-review.md) (the reproductions), the rows of the ledger's tables by their `Key` column, each opening with an explicit anchor before its key in backticks, the rows of the table of open tensions of `spec/metatheory.md` by its `ID` column, each opening with an explicit anchor before its slug in backticks, which `test/register-headings.test.ts` holds, and the level-3 headings of [the register of problem classes](../problem-classes.md) (the classes), which `test/class-tags.test.ts` holds. dev-method `slugs-resolve` prints how many anchors it reads from each on every run. A declared file holds only Markdown the checks read: 14 placeholders the [design review ledger](../design-review.md) wrote as tags in code spans became `‹name›`, and a heading of `AMBIGUITIES.md` lost a code span that the method read as possibly rendering a reading's id.

A new record takes a slug key, never a serial number: only the claim identifiers that `labels` lists stay numbered. The method's checks also read the slugs that `anchorSources` declares (the oracle's readings, the audit reproductions, the ledger's rows, the rows of the table of open tensions and the problem classes), so a new one takes its source's form: a heading that is its slug, or a row whose first cell is `<a id="slug"></a>` followed by the slug in backticks.

## history-rows-closed

**The ledger's rows of the rules' history are not amended.**

**Status:** active
**Check:** `test/rule-homes.test.ts`; dev-method `slugs-resolve`

The rows of §8–§10 of the [design review ledger](../design-review.md), whose rules moved to `docs/rules/` on 2026-12-13 or which decided no rule, record the decisions of their day and are not amended. The explicit anchor `<a id="key"></a>` that opens a row's key cell, which dev-method `slugs-resolve` requires of every row of a table headed `Key` and which changes nothing a reader sees, is no amendment. Each row's status cell ends with `rules in force since 2026-12-13:` and the rules the row became, or `none`, and `test/rule-homes.test.ts` holds §8–§10 as a whole, apart from those anchors, to the sha256 of its text at the move. The region starts at the line `## 8. Verification Process`, takes in the lines `## 9. Repository Governance` and `## 10. Machine-Checked Metatheory`, each written exactly once and in that order, and ends before the first later line that starts with `## ` and a character other than white space, or at the end of the file. Any change there fails, a line added, removed or moved included, its headings, blank lines and prose too. A change edits the rule and writes a dated record, as [`decision-home`](#decision-home) routes it.

## instruction-load-within-budget

**What every session loads stays within the instruction budget.**

**Status:** active
**Check:** `test/rule-homes.test.ts`

`CLAUDE.md`, with every file it imports by `@path`, recursively, `AGENTS.md` and the topic documents it imports included, holds at most 16,384 characters, counted as dev-method's `instruction-budget` counts them. That check counts `CLAUDE.md`, `AGENTS.md` and `.claude/CLAUDE.md` alone, so `test/rule-homes.test.ts` holds the sum.
