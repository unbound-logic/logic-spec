---
principle: close-what-you-open
module: core
---
# instruction-budget

An agent loads some instruction files at the start of every session, before
it reads anything about the task. Every character in them is paid for in
every session, so they grow only by decision. This check holds each file an
agent loads at the root to 16,384 characters: `CLAUDE.md`, `AGENTS.md` and
`.claude/CLAUDE.md`. A file that is not there passes.

The budget is counted in characters, not bytes, because that is what the
check can count: one ASCII character is one byte, and a CJK character is one
character and three bytes. Files an instruction file imports, with `@path`,
are loaded too and are not counted here; keeping imports small is a review
judgment.

<!-- @assert-absence target="." glob="/CLAUDE.md" regex="true" symbol="[\s\S]" max="16384" comments="include" allow-empty="true" reason="CLAUDE.md is over its budget of 16,384 characters; move what is not needed in every session to a document it links" -->

<!-- @assert-absence target="." glob="/AGENTS.md" regex="true" symbol="[\s\S]" max="16384" comments="include" allow-empty="true" reason="AGENTS.md is over its budget of 16,384 characters; move what is not needed in every session to a document it links" -->

<!-- @assert-absence target="." glob="/.claude/CLAUDE.md" regex="true" symbol="[\s\S]" max="16384" comments="include" allow-empty="true" reason=".claude/CLAUDE.md is over its budget of 16,384 characters; move what is not needed in every session to a document it links" -->
