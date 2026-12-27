---
principle: every-obligation-checked
module: decisions
---
# rule-checks

The rules in force live in topic documents in `docs/rules/`, one topic to a
file, and are edited in place, so each document always says what is true now.
In a topic document every second-level heading is a rule, and the heading is
the rule's slug, written out by hand: `## pin-by-digest`. That heading is the
rule's anchor, so a link reaches it as
`docs/rules/supply-chain.md#pin-by-digest`. The anchor is never derived from
the rule's wording, which follows the heading and may change freely without
breaking a link. Prose that is not a rule goes above the first rule.

Every rule heading is a slug: two or more words of lowercase letters and
digits, joined by single hyphens and starting with a letter, 3 to 40
characters, such as `geometry-engine` and never `geometry`. A single word
could be mistaken, in code, for something else in double brackets, such as a
TOML table `[[package]]`. No word is only digits: a value in a name goes stale
when the value moves, so `wasmtime-50` is refused. The runner holds that the
file name of every topic document is a slug too, in which a word may be a
number; [slugs-resolve](slugs-resolve.md) holds that no slug names two
things.

<!-- @assert-absence target="docs" glob="docs/rules/*.md" regex="true" symbol='^## (?!(?=[a-z0-9-]{3,40}[ \t]*$)[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+[ \t]*$)' allow-empty="true" reason="a rule heading is its slug: two or more words of lowercase letters and digits, joined by single hyphens and starting with a letter, 3 to 40 characters, no word only digits, such as geometry-engine and never geometry or wasmtime-50" -->

Every rule has a title for people on the line after its heading, in bold,
such as `**Every container image is pinned by digest.**`. The title is the rule's
wording, and changes freely; the slug above it does not.

<!-- @assert-absence target="docs" glob="docs/rules/*.md" allow-empty="true" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n[ \t]*)*\r?\n\*\*(?![A-Z][a-z]+:\*\*)[^*\r\n]+\*\*[ \t]*$)' reason="the line after a rule's heading is its title, in bold: **Every container image is pinned by digest.**" -->

Every rule says whether it is in force: `**Status:** active`, or
`**Status:** pending` for a rule agreed and not yet in force.

<!-- @assert-absence target="docs" glob="docs/rules/*.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Status:\*\*[ \t]+(?:active|pending)[ \t]*$)' allow-empty="true" reason="a rule has a line '**Status:** active' or '**Status:** pending' before the next rule" -->

Every rule names the check that holds it, or says `unchecked`.

<!-- @assert-absence target="docs" glob="docs/rules/*.md" regex="true" symbol='^## [^\r\n]*$(?!(?:\r?\n(?!## )[^\r\n]*)*\r?\n\*\*Check:\*\*[ \t]+\S)' allow-empty="true" reason="a rule has a line '**Check:** <the check that holds it>' or '**Check:** unchecked' before the next rule" -->
