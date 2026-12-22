# Keep decision records from linking a todo's entry

**Decided:** 2026-12-22 by Norman, whose answers the manager session relayed. On the three older links he chose 「改這三個連結一次 (Recommended)」 ("edit these three links once"), on a question that said that dev-method does not allow a merged record to be edited, that only he can agree to it, and that his answer covers these three links only. He ratified the rule, this record's Decision and Reopen if, the register class, the todos and the code-owner lines word for word with 「照檔案逐字核准 (Recommended)」 ("ratify word for word, as the file has it"), and the dates of the two new todos with 「照建議的日期 (Recommended)」 ("the dates as proposed"). Later that day he ratified the words that name the check among the gate files of [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval), and the line on that rule under Rules changed, with 「照這兩段逐字核准 (Recommended)」 ("ratify these two passages word for word"). After the review of the pull request he ratified a corrected count of links in the todo `records-link-renamed-headings`, with 「照 After 逐字核准 (Recommended)」 ("ratify word for word, as the After text has it").

## Context

The pull request that does the work of a todo deletes its entry from [`docs/todo.md`](../todo.md), and a decision record is not edited once merged. So a record's link to an entry breaks when the todo closes, and dev-method's `links-resolve`, which the required checks run, fails the pull request that closes it. Three links of two merged records stood in the way of a closing: two to `check-core-unsure-sentences` and one to `cite-sections-by-heading`. The todo `records-link-no-todo-anchor` asked for a check or a rule, and for the first record to resolve once its todo is closed. The class is [`stale-text`](../problem-classes.md#stale-text): a link lags the list it names.

## Options

For the three older links:

**Edit their destinations once (chosen).** Each names the same entry at a commit. It is finished in one commit, leaves nothing of a closed todo in the list, and leaves the check without an exception for older text. It changes two merged records, which the method's text does not allow, so only Norman could approve it. What "never edited" protects is what a record says, and an address at a fixed commit changes neither its decision nor its reasons.

*Keep the links, and keep a row for each of the two todos once closed.* It is rejected: it edits no record, and a reader of the link would see that the todo is closed and where its result is. But the row is a permanent entry for finished work in a list whose entries the method deletes, and it needs a table, a list of exceptions, about fifty more lines of code and a paragraph of the rule for ever. It would also hide a leftover link of another file, since `links-resolve` accepts a link to the row.

*Point the three links to the `main` of today.* It is rejected: the entry `check-core-unsure-sentences` has changed since, so the reader would see a text that the record's author did not link.

*Keep a heading or a bare anchor in place of the entry.* It is rejected: dev-method reads each second-level heading of the list as an open todo and asks for its next date, and the class check refuses a heading of another level and a line that opens with a tag, either of which could hide an entry or fake one.

*An exception in `dev-method.json`.* It is rejected: it would switch a check off for more than these three links.

*Declare the list in the `anchorSources` of `dev-method.json`.* It is rejected: dev-method refuses the declaration, since the slugs of that file are its own already.

*Keep the closed todos in a second file.* It is rejected: the three links name the list itself, and an anchor in another file does not serve them.

For new records:

**Refuse the file's name followed by an anchor wherever a record writes it, beside spec-graph's own reading (chosen).** It is default-deny on what every link to an entry of the file has in common, so no form of link is listed, and it never asks which text a forge makes a link.

*An allowlist of link forms.* It is rejected: the first form of this check was one. It was open where GitHub and spec-graph disagree about whether a text is a link at all, and it forbade reference links and images in every record.

*The name alone, or spec-graph alone.* It is rejected: the name alone misses a wikilink that names the file without its ending, which `links-resolve` reads, and spec-graph alone misses the links that only GitHub makes.

*Refuse the file's name altogether.* It is rejected: a link to the whole list never breaks.

*Refuse only the slugs the list holds today.* It is rejected: it misses a link to a todo that is already closed, and one by an anchor that is no slug.

*Render each record through GitHub's API.* It is rejected: it puts the network and a token into `npm test`.

*Allow the link, and keep a row for every closed todo.* It is rejected: the list would grow for ever, and each leftover link of another file would resolve silently.

*The rule's text alone, held by review.* It is rejected: three links passed review.

## Decision

A decision record links an entry of `docs/todo.md` only at a commit ([`records-outlive-todos`](../rules/project-records.md#records-outlive-todos)). Elsewhere it names a todo by its slug in backticks. `test/record-links.test.ts` holds this by what the links to an entry of the file have in common: it refuses the name `todo.md` followed by an anchor wherever a record writes it, in a link or out of one, but in an address at a commit, and it refuses the two things that could hide the name, a character reference and an HTML attribute that takes an address. Beside that it asks spec-graph, the parser of dev-method's `links-resolve`, which references of a record would break if `docs/todo.md` held only its title, and refuses those.

Three older links, in two merged records, led to an entry that a later pull request deletes. The pull request of this record edits their destinations once, and nothing else of the two records. Each now names the entry at the last commit of the pull request that brought its record, so that a reader finds the text its author linked:

- [`2026-12-13-core-summary-wording`](2026-12-13-core-summary-wording.md): its two links to `check-core-unsure-sentences`, at commit `e84e3f756891b77905dc87c5108e7a5793c7dd19`.
- [`2026-12-13-dev-method-1-9-0-and-ledger-anchors`](2026-12-13-dev-method-1-9-0-and-ledger-anchors.md): its link to `cite-sections-by-heading`, at commit `abdf8acc1d2cf09650c00004907e35863630361e`.

A merged record is otherwise never edited. Norman approved the edit of these three destinations, and of nothing else: 「改這三個連結一次 (Recommended)」 ("edit these three links once").

## Premises

Each premise was checked on 2026-12-22 before Norman was asked, and again that day for this pull request, with Node v24.22.1 and spec-graph 0.31.0 in Git Bash on Windows, against `main` at `88af0b7`, as its bullet says; a scratch clone is one of `88af0b7` with LF line ends, and the scripts and texts of the comparisons with GitHub are kept with the design's notes, outside this repository.

- Three links of the 18 records led to an entry of the list, on lines 123 and 141 of `2026-12-13-core-summary-wording` and on line 33 of `2026-12-13-dev-method-1-9-0-and-ledger-anchors`, and no record held anything else that the check refuses: checked by `node --test test/record-links.test.ts`, which, over the two records as they stand at `88af0b7`, fails only in the test of the real tree and names these three lines, and which passes once the three destinations are edited.
- Deleting the entry `check-core-unsure-sentences` breaks both links to it: checked by deleting it in a scratch clone and running `npm run dev-method`, which names lines 123 and 141 of the record and line 131 of `docs/design-review.md`, a file its own pull request may edit; with the changes of this pull request made first, it names line 131 alone.
- `links-resolve` runs spec-graph over every Markdown file at the root and under `docs/`, by the anchors that GitHub renders: checked by `sed -n 9,11p .dev-method/1.10.0/checks/links-resolve.md` and `grep -n linkAnchors dev-method.json`, which prints `"linkAnchors": "rendered"`.
- spec-graph's library, which the test calls, reads a reference to an entry as `links-resolve` does: checked by deleting the entry `check-core-unsure-sentences` in a scratch clone, where the references to it that `analyseSources` finds dangling over `docs/`, by rendered anchors, and the errors of `npm run dev-method` name the same three places.
- The method's text does not allow a merged record to be edited, since it says that a record is "never edited or renamed afterwards": checked by `sed -n 9,10p .dev-method/1.10.0/checks/decision-records.md`.
- A merged record's link has been repointed before, when the todo it named closed, with Norman's approval: checked by `git show c865119`, whose message says so.
- `e84e3f756891b77905dc87c5108e7a5793c7dd19` and `abdf8acc1d2cf09650c00004907e35863630361e` are the last commits of the pull requests that added the two records, 98 and 97, and the list holds the linked entry at each: checked by GitHub's API, whose `repos/unbound-logic/logic-spec/commits/<commit>/pulls` gives each as the `merge_commit_sha` of its pull request and whose `pulls/<number>/files` lists the record as added, by `git merge-base --is-ancestor <commit> origin/main`, and by `git show <commit>:docs/todo.md`, which holds the entry's heading.
- The entry `check-core-unsure-sentences` has changed since the first of these commits, and `cite-sections-by-heading` has not since the second: checked by `diff` of each entry as `git show` prints it at its commit and at `88af0b7`.
- GitHub and spec-graph disagree in both directions about which text is a link: checked by rendering 591 texts through GitHub's `POST /markdown` and reading each with the installed spec-graph, where GitHub alone links the entry from a table cell that starts with a stray backtick, and spec-graph alone reads a wikilink.
- Of these 591 texts the check passes four that GitHub links to an entry on a branch, all of one form, a full address in angle brackets with a blank in its query, which the rule's Check line leaves to review: checked by comparing, for each text, the target of each link GitHub rendered with the check's findings.
- dev-method reads each second-level heading of the list as an entry that needs a `**Next:**` line: checked by `sed -n 7,11p .dev-method/1.10.0/checks/todo-triggers.md`.
- The class check admits in the list no heading of another level and no line that opens with a tag: checked by the tests of `test/class-tags.test.ts` on `docs/todo.md`.

## Consequences

It permits a record to name a todo by its slug, to link the whole list, and to link an entry at a commit. It excludes, in a record, the file's name followed by any anchor but the title's, wherever it stands outside an address at a commit, a code span included; each reference that spec-graph resolves only while the entry exists, such as a wikilink that names the file without its ending; and a character reference and the HTML attributes that hold the address of a link or of an image, since any of these could hide the name.

- The pull request that closes a todo deletes the entry and rewrites the links of other files, as before, and no record can block it. A leftover relative link that spec-graph reads fails `links-resolve` in a root document or in `docs/`, and `npm run spec-graph` in `spec/`. No check follows a full address to the list on a branch, and none reads the links of `formal/README.md` and `test/oracle/AMBIGUITIES.md`, as [`decision-home`](../rules/project-records.md#decision-home) says.
- `check-core-unsure-sentences` can close in a later pull request of its own.
- Each of the three links now shows an entry that looks open, with the `**Next:**` line it had. Its address carries the commit. No rule asks that a record of the closing name the todo, so a reader who finds none in `docs/records/` finds the closing with `git log -S'## <slug>' -- docs/todo.md`.
- The check reads lines and not Markdown, so it refuses some texts that link nothing, such as the name with an anchor in a code span. Its message says what to write instead.
- `test/record-links.test.ts` loads the installed spec-graph as a library, so a pull request that bumps spec-graph runs the new release's code in `npm test` before a record certifies it, as it runs the code of any other development dependency.
- What becomes of a record's link when the rule or the ledger key it names is renamed is not decided here; the todo `records-link-renamed-headings` asks it.

What stays open is held by review, as the Check line of `records-outlive-todos` says.

**Reopen if:** a record on `main` is found to hold a link that GitHub renders, that leads to an entry of `docs/todo.md` other than at a commit, and that the check passes; or `links-resolve` comes to read links by another parser than spec-graph, or by other anchors than the rendered ones.

## Rules changed

- [`records-outlive-todos`](../rules/project-records.md#records-outlive-todos), new and active: a decision record links an entry of the todo list only at a commit.
- [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval): the gate files include the check.
