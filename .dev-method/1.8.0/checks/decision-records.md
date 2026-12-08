---
principle: records-match-decisions
module: decisions
---
# decision-records

A decision record says why the project chose what it chose: the context, the
options it had, what it decided, what that costs, and which rules changed.
It is written once, when the decision is made, and never edited or renamed
afterwards.

Records live in `docs/records/`, one file each, named
`YYYY-MM-DD-<slug>.md`: the day of the decision, then a slug of two or more
words and 3 to 50 characters, in which a word may be a number, since a record
names an event that does not change: `2026-11-11-take-wasmtime-50`.
[slugs-resolve](slugs-resolve.md) holds that no two records share a slug. The
directory holds nothing else: the listing is the index. The runner holds the
names, since a spec-guard rule reads a file's text and not its name.

Every record has a title, says who decided and when, and has the five
sections of `templates/decision-record.md`, in any order.

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^# \S)[\s\S]' allow-empty="true" reason="a decision record opens with a title: a line starting with '# '" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^\*\*Decided:\*\*[ \t]+[0-9]{4}-[0-9]{2}-[0-9]{2} by \S)[\s\S]' allow-empty="true" reason="a decision record has a line '**Decided:** YYYY-MM-DD by <who>, <where>'" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^## Context[ \t]*$)[\s\S]' allow-empty="true" reason="a decision record has a '## Context' section" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^## Options[ \t]*$)[\s\S]' allow-empty="true" reason="a decision record has an '## Options' section" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^## Decision[ \t]*$)[\s\S]' allow-empty="true" reason="a decision record has a '## Decision' section" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^## Consequences[ \t]*$)[\s\S]' allow-empty="true" reason="a decision record has a '## Consequences' section" -->

<!-- @assert-absence target="docs" glob="docs/records/*.md" regex="true" symbol='(?<![\s\S])(?![\s\S]*^## Rules changed[ \t]*$)[\s\S]' allow-empty="true" reason="a decision record has a '## Rules changed' section, which links each rule it changed or says none" -->
