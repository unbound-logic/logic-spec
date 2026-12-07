---
principle: names-not-numbers
module: quantities
---
# quantities

With the `quantities` module, every number the project depends on, such as a
limit, a budget or a timeout, is one entry in one register,
`docs/quantities.md`, and code and documents cite it by its slug instead of
repeating it. An entry is a second-level heading that is its slug, written
out by hand, then three lines: `**Value:**`, the number with its unit;
`**Status:**`, how the number was arrived at; and `**Source:**`, where it
comes from.

- `decided`: somebody chose it; the source links the decision or the rule.
- `measured`: it was measured; the source says how, when, and at which
  commit.
- `estimated`: it is a working figure until it is measured; the source says
  what it rests on.

The register is there.

<!-- @assert-present file="docs/quantities.md" -->

Every entry heading is a slug: two or more words of lowercase letters and
digits, joined by single hyphens and starting with a letter, 3 to 40
characters, with no word only digits, such as `session-timeout-minutes` and
never `timeout` or `timeout-30`. [slugs-resolve](slugs-resolve.md) holds that
no slug names two things.

<!-- @assert-absence target="docs/quantities.md" regex="true" symbol='^## (?!(?=[a-z0-9-]{3,40}[ \t]*$)[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+[ \t]*$)' reason="a quantity heading is its slug: two or more words of lowercase letters and digits, joined by single hyphens and starting with a letter, 3 to 40 characters, no word only digits, such as geometry-engine and never geometry or wasmtime-50" -->

Every quantity has a title for people on the line after its heading, in bold,
such as `**How long a manual upgrade waits.**`. The title is the quantity's
wording, and changes freely; the slug above it does not.

<!-- @assert-absence target="docs/quantities.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n[ \t]*)*\r?\n\*\*(?![A-Z][a-z]+:\*\*)[^*\r\n]+\*\*[ \t]*$)' reason="the line after a quantity's heading is its title, in bold: **How long a manual upgrade waits.**" -->

Every entry has its value, its status and its source.

<!-- @assert-absence target="docs/quantities.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Value:\*\*[ \t]+\S)' reason="a quantity has a line '**Value:** <the number and its unit>' before the next entry" -->

<!-- @assert-absence target="docs/quantities.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Status:\*\*[ \t]+(?:decided|measured|estimated)[ \t]*$)' reason="a quantity has a line '**Status:** decided', 'measured' or 'estimated' before the next entry" -->

<!-- @assert-absence target="docs/quantities.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Source:\*\*[ \t]+\S)' reason="a quantity has a line '**Source:** <where the number comes from>' before the next entry" -->

No number is named `Q-` and a number, anywhere in the tree: a quantity is
cited by its slug.

<!-- @assert-absence target="." exclude=".dev-method" regex="true" comments="include" symbol='\bQ-[0-9]+\b' reason="a quantity is cited by its slug, never as Q-<number> (names-not-numbers)" -->
