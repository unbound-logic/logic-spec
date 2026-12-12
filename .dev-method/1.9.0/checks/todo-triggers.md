---
principle: close-what-you-open
module: core
---
# todo-triggers

Every todo the project has is one entry in one register, `docs/todo.md`. An
entry is a second-level heading that is its slug, written out by hand, and a
`**Next:**` line that says when somebody looks at it again: a date, `when` an
event, or `after` another entry. An entry is deleted when its work is done;
git keeps it.

The register is there.

<!-- @assert-present file="docs/todo.md" -->

Every entry heading is a slug: two or more words of lowercase letters and
digits, joined by single hyphens and starting with a letter, 3 to 40
characters, with no word only digits, such as `remove-python` and never
`python` or `upgrade-to-50`. [slugs-resolve](slugs-resolve.md) holds that no
slug names two things.

<!-- @assert-absence target="docs/todo.md" regex="true" symbol='^## (?!(?=[a-z0-9-]{3,40}[ \t]*$)[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+[ \t]*$)' reason="a todo heading is its slug: two or more words of lowercase letters and digits, joined by single hyphens and starting with a letter, 3 to 40 characters, no word only digits, such as geometry-engine and never geometry or wasmtime-50" -->

Every todo has a title for people on the line after its heading, in bold,
such as `**Move the link checker from shell to Node.**`. The title is the todo's
wording, and changes freely; the slug above it does not.

<!-- @assert-absence target="docs/todo.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n[ \t]*)*\r?\n\*\*(?![A-Z][a-z]+:\*\*)[^*\r\n]+\*\*[ \t]*$)' reason="the line after a todo's heading is its title, in bold: **Move the link checker from shell to Node.**" -->

Every entry has its next trigger.

<!-- @assert-absence target="docs/todo.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Next:\*\*[ \t]+(?:[0-9]{4}-[0-9]{2}-[0-9]{2}\b|when[ \t]+\S|after[ \t]+\[))' reason="a todo entry has a line '**Next:** YYYY-MM-DD ...', '**Next:** when <event>' or '**Next:** after [<slug>](#<slug>)' before the next entry" -->
