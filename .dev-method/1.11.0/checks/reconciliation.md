---
module: core
when: docs/reconciliation.md
---
# reconciliation

While a project migrates from serial IDs, `docs/reconciliation.md` proves
that every old record has a destination. It is one table, with one row for
each old ID:

| Old ID | Title | Destination | Verbatim | Reason |
| --- | --- | --- | --- | --- |

The destination of an old record is one of three: a link to the rule it went
into, `[<slug>](rules/<topic>.md#<slug>)`; a link to a new decision record,
`[<name>](records/YYYY-MM-DD-<slug>.md)`, only for a trade-off that still
matters; or `obsolete`, with the reason in the last column. An old open item
that is still open goes to its todo, `[<slug>](todo.md#<slug>)`, and an old
numbered quantity to its entry in the register,
`[<slug>](quantities.md#<slug>)`.

`Verbatim` is `yes` when the old record's normative sentences were carried
into the rule word for word, and `no` otherwise. It is `yes` only when the
destination is a rule, since only a rule carries normative sentences. This
check holds that every row says one or the other; whether the words were
really carried unchanged is a judgment for the review of that row's rule.

This check fails until every row has a destination and a `Verbatim`;
[links-resolve](links-resolve.md) holds that each link reaches what it names.
It runs only while the table exists, and no exception can switch it off. The
pull request that finishes the migration deletes the table, and the check
stops with it.

The table has its five columns.

<!-- @assert-count target="docs/reconciliation.md" regex="true" min="1" symbol='^\|[ \t]*Old ID[ \t]*\|[ \t]*Title[ \t]*\|[ \t]*Destination[ \t]*\|[ \t]*Verbatim[ \t]*\|[ \t]*Reason[ \t]*\|[ \t]*$' reason="docs/reconciliation.md has a table with the columns Old ID, Title, Destination, Verbatim and Reason, in that order" -->

Every row names its old ID.

<!-- @assert-absence target="docs/reconciliation.md" regex="true" symbol='^\|(?![ \t]*Old ID[ \t]*\|)(?![ \t:|-]*$)[ \t]*\|' reason="a row of the reconciliation table has no old ID" -->

Every row has a destination of one of those kinds.

<!-- @assert-absence target="docs/reconciliation.md" regex="true" symbol='^\|(?![ \t]*Old ID[ \t]*\|)(?![ \t:|-]*$)[^|\r\n]*\|[^|\r\n]*\|(?![ \t]*(?:\[[^\]\r\n]+\]\(rules/[a-z0-9-]+\.md#[a-z][a-z0-9-]*\)|\[[^\]\r\n]+\]\(records/[0-9]{4}-[0-9]{2}-[0-9]{2}-[a-z][a-z0-9-]*\.md\)|\[[^\]\r\n]+\]\(todo\.md#[a-z][a-z0-9-]*\)|\[[^\]\r\n]+\]\(quantities\.md#[a-z][a-z0-9-]*\)|obsolete)[ \t]*\|)' reason="a row's destination is a link to a rule, a link to a decision record, a link to a todo for an item still open, a link to a quantity, or obsolete" -->

Every row says `yes` or `no` under Verbatim.

<!-- @assert-absence target="docs/reconciliation.md" regex="true" symbol='^\|(?![ \t]*Old ID[ \t]*\|)(?![ \t:|-]*$)[^|\r\n]*\|[^|\r\n]*\|[^|\r\n]*\|(?![ \t]*(?:yes|no)[ \t]*\|)' reason="a row says yes or no under Verbatim" -->

A row says `yes` under Verbatim only when its destination is a rule.

<!-- @assert-absence target="docs/reconciliation.md" regex="true" symbol='^\|(?![ \t]*Old ID[ \t]*\|)(?![ \t:|-]*$)[^|\r\n]*\|[^|\r\n]*\|(?![ \t]*\[[^\]\r\n]+\]\(rules/[a-z0-9-]+\.md#[a-z][a-z0-9-]*\)[ \t]*\|)[^|\r\n]*\|[ \t]*yes[ \t]*\|' reason="Verbatim is yes only when the destination is a rule" -->

Every row marked `obsolete` says why.

<!-- @assert-absence target="docs/reconciliation.md" regex="true" symbol='^\|(?![ \t]*Old ID[ \t]*\|)(?![ \t:|-]*$)[^|\r\n]*\|[^|\r\n]*\|[ \t]*obsolete[ \t]*\|[^|\r\n]*\|[ \t]*\|' reason="a row marked obsolete gives its reason" -->
