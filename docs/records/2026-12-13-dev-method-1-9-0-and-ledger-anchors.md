# Adopt dev-method 1.9.0 and give the ledger's rows anchors that render

**Decided:** 2026-12-13 by Norman, in his answers that the manager session relayed: the order of the work on 2026-12-12 and the wait for dev-method 1.9.0 on 2026-12-13, and the rule text below on 2026-12-13, "all as recommended" (「全部照建議」), and the escape of one row's pipes on 2026-12-13, "escape them as `\|`" (「跳脫成 `\|`」), and the rule text of the three guards and of the order of commits on 2026-12-13, again "all as recommended" (「全部照建議」), with "white space" for "a space" in the end of the region that `history-rows-closed` holds; the pull request that closes `anchor-ledger-rows` chose the rest within that todo

## Context

GitHub and Forgejo render no anchor for a table row, so a link to a row of the [design review ledger](../design-review.md) landed at the top of the file: 292 Markdown links at `ffb2d94`, and three more from the topic documents of `docs/rules/` since the move of the rules. The todo `anchor-ledger-rows` planned the fix: an explicit anchor in each row's key cell, and the ledger's `Key` column declared an anchor source, so that dev-method reads the rows in its namespace. Three keys were longer than the 40 characters a slug may have, and had to be renamed first.

Two releases stood in the way. spec-graph 0.26.0, which logic-spec pinned, binds a link `design-review.md#S` to the whole file once the file holds `<a id="S">`: at `ffb2d94` that moved all 226 relations that enter a row to the file, 8 of them `depends-on`, `assumes` or `delegates-to`, with every check still passing. spec-graph 0.28.0 names a row whose key cell opens with `<a id="S"></a>` by the key it shows, and binds the link to that row. But dev-method 1.8.0's runner reads only the report of spec-graph 0.26 and stops on the shape 0.27 changed, so the engine could not move alone. dev-method 1.9.0, released on 2026-12-13, reads both reports and adds `linkAnchors`, whose value `rendered` binds a link's anchor only to what GitHub and Forgejo render, and holds every anchor the namespace places in a file to render there and nowhere else in it. Measured on `f20e850` by the session that released 1.9.0, rendered mode found 188 links whose row has no anchor that renders, and nothing else.

The row [`governance-dev-method`](../design-review.md#governance-dev-method), which adopted dev-method 1.8.0, is to be reopened if "spec-graph binds a link to a register row's explicit anchor to that row, which starts `anchor-ledger-rows`". spec-graph 0.28.0 does, so that condition has fired, and this record is its follow-through. The row is a row of history and stays as it was.

## Options

- **The method and the engine.** (a) dev-method 1.9.0 and spec-graph 0.28.0 in one commit. (b) Stay on 1.8.0 and 0.26.0 and anchor the rows: every relation into a row moves to the file. (c) spec-graph 0.28.0 first: 1.8.0's runner exits 2 on its report.
- **How a link's anchor binds.** (a) `linkAnchors` `rendered`, once the rows render their anchors. (b) spec-graph's default, which also binds what no forge renders: a heading in another case or spelling, a heading's `{#id}`, a register row's key, so a reader who follows such a link may land at the top of the page.
- **The three keys.** The todo proposed `layer4-conjunction-disjunction-covers`, `audit-refine-universal-foreign-handles` and `audit-query-undeclared-divergence`. Any name of at most 40 characters that says what its row is about would do.

## Decision

On 2026-12-12 Norman placed the work right after the move of the rules (M2, pull request #94): 「M2 後馬上做」 ("do it right after M2"). On 2026-12-13 he decided that it waits for dev-method 1.9.0, so the method and the engine move together. Within the todo, the method and the engine take option (a), and links take option (a).

The keys are renamed in every file that cites them:

- `layer4-conjunction-disjunction-and-covers` → `layer4-conjunction-disjunction-covers`, as proposed: it drops only "and".
- `audit-refinement-universal-foreign-handles` → `audit-refinement-foreign-handles`, not the proposed `audit-refine-universal-foreign-handles`: it is the name of the row's test, `test/refinement-foreign-handles.test.ts`, and of its reproduction, `repro-refinement-foreign-handle`, and the row's title names both the universal and the criterion, so the key singles out neither.
- `audit-query-undeclared-boundary-divergence` → `audit-undeclared-boundary-queries`, not the proposed `audit-query-undeclared-divergence`: the proposal drops "boundary", which is what is undeclared; the new key pairs the row with [`audit-undeclared-boundary-references`](../design-review.md#audit-undeclared-boundary-references), whose refusals it carries from the transitions to queries, and is the name of the queries the differential suites add, `undeclaredBoundaryQueries`.

## Consequences

Each of the 87 rows of the ledger's ten tables opens its key cell with `<a id="key"></a>` before the key in backticks, and a link to a row lands on it on GitHub and Forgejo. The graph spec-graph 0.28.0 builds is the same without the anchors and with them, as `spec-graph diff` finds, so no check judges the file where it judged a row. The ledger's keys share dev-method's namespace with the rules, the todos, the readings, the reproductions and the tensions, and `slugs-resolve` holds each to be named once. The exception to `one-source-of-truth` for the ledger's keys ends, and so does the todo.

This permits a link between documents the method reads to name a row, a rule, a todo or a declared anchor only as the forges render it. It excludes such a link whose anchor binds in spec-graph but not on the forge, a row of the ledger's tables without an anchor, and a key longer than 40 characters. The method reads no document of `spec/`, so a link into `spec/` is not held so: 41 links of the ledger name a numbered item of `spec/core.md` or `spec/metatheory.md`, which spec-graph binds and no forge renders, and `.spec-graph.json` keeps spec-graph's default binding until they are rewritten, which the todo [`cite-sections-by-heading`](../todo.md#cite-sections-by-heading) now plans. Rejected: option (b) of the method, since it moves relations off the rows; option (c), since the runner stops; spec-graph's default binding, since it accepts links that land nowhere; and the two proposed names above, for the reasons given. `test/rule-homes.test.ts` reads a row of §8–§10 only as `<a id="key"></a>` before the same key in backticks, and holds the rest of its line to the sha256 of its text at `f20e850`, where the move of the rules ended. `scripts/release-blockers.ts` reads a key cell after its anchor, as spec-graph 0.28.0 does, refuses a key cell that holds an anchor and no key, and a test compares its reading of the ledger with the pinned spec-graph's. A new row takes the anchored form.

One decided row changed in markup only. The Problem cell of [`audit-closure-pass-bound`](../design-review.md#audit-closure-pass-bound) held the code span `2·|𝔅| + 3`, whose unescaped pipes GitHub reads as cell boundaries, as GFM does inside code spans too, so the forge showed the row with six cells and its decision and status pushed out of the table. Norman decided to escape them: the span is now written `2·\|𝔅\| + 3`, which GitHub shows as `2·|𝔅| + 3` inside the cell. The row's decision is unchanged. release-blockers reads the row the same before and after, key, status and target; spec-graph reads it the same but for the Problem cell's text, which keeps the backslashes and from which it takes no status or relation.

**Reopen if:** a link that rendered mode accepts lands at the top of its page on GitHub or Forgejo, or one it refuses lands on its target; a row of the ledger loses relations to its file because of its anchor; or the ledger needs a row that a slug of at most 40 characters cannot name.

## Rules changed

- [`method-pinned-and-run`](../rules/project-records.md#method-pinned-and-run): dev-method 1.9.0, with `linkAnchors` `rendered` for the links between documents the method reads; `test/register-headings.test.ts` on its Check line, which holds that setting.
- [`register-entries-take-slugs`](../rules/project-records.md#register-entries-take-slugs): a fourth anchor source, the ledger's rows by their `Key` column; no counts, since `slugs-resolve` prints them on every run.
- [`history-rows-closed`](../rules/project-records.md#history-rows-closed): the explicit anchor that opens a row's key cell, which `slugs-resolve` requires, is no amendment, and `test/rule-homes.test.ts` holds each row, apart from that anchor, to the sha256 of its text at the move.
- [`decision-home`](../rules/project-records.md#decision-home): the anchor of a key, and a key renamed with every citation of it, change no decision; a row of §8–§10 takes no link, and its record names the rule it changes under `## Rules changed`.
- [`release-blockers-defined`](../rules/release-process.md#release-blockers-defined): a second target is malformed, and `npm run spec-graph` refuses a target off the pattern and a second target too.
- [`release-blockers-strict`](../rules/release-process.md#release-blockers-strict): a key cell that holds an anchor and no key blocks every strict check.
- [`small-scoped-commits`](../rules/agent-conduct.md#small-scoped-commits): rule text, and the record a change needs, land before that change or in the same commit, never after it in the same pull request.
- [`records-by-tokens`](../rules/mutation-runs.md#records-by-tokens): names dev-method 1.9.0, whose `mutation-testing` part 2 is unchanged.
