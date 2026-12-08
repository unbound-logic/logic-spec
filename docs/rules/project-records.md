# Project records

The rules about how this project keeps its rules and its records of decisions. Each topic document of `docs/rules/` holds the rules of one topic, each under a heading that is its slug, with a title, a Status line and a Check line, as dev-method's template of a topic document has them.

## check-lines-name-checks

**Every rule's Check line names checks that CI runs, or says what review looks at.**

**Status:** active
**Check:** `test/check-lines.test.ts`; unchecked: whether each check a Check line names holds its rule, which the review of the rule's pull request reads

Each rule of a topic document in `docs/rules/` names on its Check line the checks that hold it, in the grammar of `scripts/check-lines.ts`, and ends with `unchecked:` and what a reviewer looks at for whatever no check holds. Each check it names exists and runs in CI: an npm script or a file that a workflow started by a pull request, a push or the schedule runs, a job of such a workflow, a check of dev-method that its runner runs, or a setting of the forge from the vocabulary in that file, each with the call that shows it. No rule line is hidden from a reader: `docs/rules/` holds only topic documents, each a regular file named `<slug>.md` that holds only headings, paragraphs, lists, tables and fenced code, with no raw HTML and no character a reader may not see. No Status, Check or Depends on line stands in fenced code or anywhere but together below its rule's title, so a rule's text does not quote one, even in a code span. A pending rule links the todo whose trigger is its clock.
