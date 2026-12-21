# Check by an allowlist that new todos and ledger rows name their class and that decision records list their premises

**Decided:** 2026-12-21 by Norman, in his answers 「全部照建議 (Recommended)」 ("all as recommended") and 「照檔案逐字核准 (Recommended)」 ("ratify word for word as in the file") to the questions of the design of the todo `check-class-tags`, which the manager session relayed; the second ratified the text the design gave for the rules this record changes and for this record, and with it the text it gave for `docs/problem-classes.md` and `docs/todo.md`

## Context

[The record that set up the register of problem classes](2026-12-15-problem-class-register.md) adopted [`problem-class-tags`](../rules/project-records.md#problem-class-tags) and [`decisions-list-premises`](../rules/project-records.md#decisions-list-premises), and left their check to review until the allowlist check of the todo `check-class-tags` was designed and reviewed. The design was reviewed by a fresh reviewer before any code, as dev-method's Review asks of a check that guards an input space.

Review alone missed one premise since: [`2026-12-21-slot-closure`](2026-12-21-slot-closure.md) adopts Lean statements and definitions that Norman reviewed, and no premise of it names the revision he reviewed or shows that nothing he reviewed changed after.

## Options

- **An allowlist check of the form, with the entries written before the rule listed by name.** Every new todo and ledger row carries one marker in a fixed place, whose value is a link to a live class or the one form of no defect, and every record not listed has one premises section of a fixed form. The list only shrinks and is code-owned.
- **Review alone, as before.** Rejected: nothing then stops an entry with no class or a record with no premises, and the counts of classes the register exists for depend on each review remembering.
- **The check the todo sketched: open and proposed rows only, records exempted by the date in their name, a free reason for no defect.** Rejected: every row written under the rule so far is `done`, a date is written by the author so a backdated record escapes, and a free form cannot tell a reason from a typo.
- **Rows exempted by their problem cell as well as their key.** Rejected: it would force a class on corrected rows that the rule says are not edited to add one.

## Decision

Norman chose 「全部照建議 (Recommended)」 ("all as recommended"):

1. `test/class-tags.test.ts`, with the list of `scripts/class-tags.ts`, holds the form of the register's classes, that each todo and each ledger row the list does not name carries exactly one `**Class:**` marker in its place whose value is a link to a live class or `none (not a defect: <reason>)`, and that each record the list does not name has one `## Premises` section of the form [`decisions-list-premises`](../rules/project-records.md#decisions-list-premises) gives. Rows are checked whatever their status.
2. The list names the todos and rows that were present without a marker at `8374f09`, the commit that adopted the rules, and are still present at the base of the pull request that adds it, a todo by its slug and title and a row by its key, and the records written before 2026-12-15 without the section. It only shrinks.
3. The check and its list are gate files of [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval).
4. Item 8 of [`review-class-questions`](../rules/merge-flow.md#review-class-questions) also asks which revision the maintainer reviewed, and what shows that nothing the review covers changed after it.

## Premises

Each premise but the last was checked on `a0095fb` before the question went to Norman, by the command named, and is checked again by the pull request's `npm test`, on its merge with `6b599bf`, and by the commands its body quotes with their output, run at `6b599bf`; the last is a fact about the pull request, checked on its head.

- At `a0095fb`, with the todo `check-class-tags` deleted as the pull request deletes it, the 6 ledger rows and 35 todos that the list does not name each carry a valid marker, and the 6 rows are all `done`, so a check of `open` and `proposed` rows alone would have held none of them: checked by `measure-rules.mjs` of the design's notes, which applies the check's rules to the tree and printed `findings 0; classes 17; grandfathered todos 32, rows 89, records 9`, and by reading the ledger through `readRegisters` of `scripts/register-form.ts`, which gave 95 rows, 86 `done` and 3 `open` with no marker and 6 `done` with one.
- The list names only todos and rows present at `8374f09` with no marker, and records whose names sort before `2026-12-15`: checked by `git archive 8374f09 docs scripts package.json`, run on `a0095fb` into a scratch folder, and `measure-rules.mjs <that folder> --save-list`, whose comparison printed `todos 32 not in 8374f09: 0`, `rows 89 not in 8374f09: 0` and `records 9 not in 8374f09: 0`, and by the `records` field of `list-a0095fb.json`, whose 9 names all sort before `2026-12-15`.
- At `a0095fb`, the 57 premise bullets of the 5 records the list does not name each name a check: checked by `measure-rules.mjs`, in the run the first premise quotes.
- The premises section of `2026-12-21-slot-closure` names no review: checked by `sed -n '/^## Premises/,/^## Consequences/p' docs/records/2026-12-21-slot-closure.md | grep -c -i review`, which prints 0.
- The check runs in every mode the workflow runs for a pull request, a docs-only pull request included: checked by reading `.github/workflows/verify.yml` and `package.json`, whose `verify:docs` runs `npm test`.
- The pull request that adds the check changes no workflow: checked by `git diff --stat 6b599bf...HEAD -- .github/workflows` on its head, which prints nothing.

## Consequences

A new todo or ledger row names its class or says it records no defect, in one place and one form, and a new record lists its premises, or the pull request fails `npm run verify`. A change to the list or the check needs the code owner. What no shape check holds stays with review: that the class named is the right one, that a review finding names one, that a premise list is complete and that each named check was made.

**Reopen if:** an entry or a record that the rules allow fails the check, so that the form refuses what the rules permit; or an entry with no class, or a record with no premises, reaches `main` past it.

## Rules changed

- [`problem-class-tags`](../rules/project-records.md#problem-class-tags): its Check line names the test, and its text gives the place and form of the marker and the list of older entries.
- [`decisions-list-premises`](../rules/project-records.md#decisions-list-premises): its Check line names the test, and its text gives the form of the section.
- [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval): the gate files include the check and its list.
- [`review-class-questions`](../rules/merge-flow.md#review-class-questions): item 8 also asks which revision the maintainer reviewed.
