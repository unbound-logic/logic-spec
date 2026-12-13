# Adopt dev-method 1.10.0 and spec-graph 0.29.0

**Decided:** 2026-12-13 by Norman, in his answer 「開，照這樣」 ("start it, as written") to the brief of this change, which the manager session relayed

## Context

logic-spec followed dev-method 1.9.0, pinned on 2026-12-13 by [the adoption of 1.9.0](2026-12-13-dev-method-1-9-0-and-ledger-anchors.md), and spec-graph 0.28.0. Each has a newer release.

- **dev-method 1.10.0**, tagged `v1.10.0` on 2026-12-12 at 23:40 UTC, the sha256 of its `SHA256SUMS` `1370e351cbfc53ce9648000c5aad36d8436bb8c83a5fea431c0ccf623b0f5906`, adds a section to its `METHOD.md`, Review: who reviews a change (a fresh reviewer, never its author), when a design is reviewed before any code (among others, a check or a wall that guards an input space), how review rounds run, when a review survives an update of its base, and what the merger checks. It defines the words Manager, coordinator and wall, adds how a change was reviewed to the obligations of an ordinary change, and its pull-request template gains a section "How it was reviewed". No check changed: between `v1.9.0` and `v1.10.0` the vendored files differ only in the version they name, so `checks/run.mjs` decides which check runs, its step 5, as it did. Its runner was proved with spec-graph 0.28.x, and prints a warning when another version is installed.
- **spec-graph 0.29.0** reads a register row's phase from the term its status cell opens with, and no longer from a word later in the row, where a slug or a commit message the row cites could retire it: a misjudgment that Norman forwarded. Its `rendered` anchor mode reads raw HTML as CommonMark and the forges' sanitizers do, so it no longer binds a heading inside an HTML block, or an `id` on a tag that GitHub and Forgejo render as text; such a link is now `broken-reference`.

## Options

- **The method.** (a) Move to 1.10.0 now. (b) Stay on 1.9.0 until a release that changes a check: the pin then lags behind the review the sessions already follow.
- **The engine.** (a) Move to spec-graph 0.29.0 in the same pull request, past the 0.28.x that the 1.10.0 runner was proved with, which it warns about on every run. (b) Stay on 0.28.0, the version that runner was proved with, and keep the misread phases and the looser rendered mode. (c) Move it in the pull request of [`switch-to-spec-graph-release`](2026-12-14-release-gate-on-spec-graph.md), which replaces `scripts/release-blockers.ts` with `spec-graph check --release` and also changes `package.json`.
- **The rules that touch review.** (a) Align each rule of `docs/rules/` that restates how a change is reviewed with Review, or cite it. (b) Change no rule where none restates it.

## Decision

Norman answered the brief of this change 「開，照這樣」 ("start it, as written"), and the brief chose these options. The method takes option (a), and the engine option (a): one pull request moves both, in separate commits. The rules take option (b): no rule of `docs/rules/` restates how a change is reviewed. [`code-owner-approval`](../rules/merge-flow.md#code-owner-approval) and [`required-checks`](../rules/merge-flow.md#required-checks) say what the forge requires before a merge, the maintainer's approval and four checks, and the Check lines that end with `unchecked: review` name what a review looks at, not who reviews or how. Review governs those through the pin, and no text of logic-spec repeats it.

## Consequences

`dev-method.json` pins 1.10.0 by its `$schema`, its `version` and the sha256 above, `.dev-method/1.10.0/` holds its `checks`, `schema`, `tools` and `SHA256SUMS` as the tag has them, and `.dev-method/1.9.0/` is removed. Every citation of the method's version moves to 1.10.0: the runner in `package.json` and `.github/workflows/scheduled.yml`, `AGENTS.md`, `README.md`, the rules below, `docs/todo.md`, the mirror of the runner's step 5 in `scripts/check-lines.ts`, and the tests that name the vendored path, `test/check-lines.test.ts` and `test/docs-only.test.ts`. The records of earlier decisions keep the version they adopted. `@spec-family/spec-graph` is pinned to exactly 0.29.0 in `package.json` and `package-lock.json`. The 1.10.0 runner then warns on every run that it was proved with 0.28.x, and that warning is accepted: on this tree, `spec-graph check` gives the same output under 0.28.0 and 0.29.0 apart from its timing, and so does the method's runner apart from the warning, as the `verify` runs 49117927136 (0.28.0) and 49118310804 (0.29.0) show. spec-guard 0.36.0 already runs past the 0.35.x that the runner was proved with.

This permits every change of logic-spec to be reviewed as Review says, with no rule of its own to keep in step with it, and a register row's phase to be read from its status term alone. The method's checks are unchanged. Under the rendered mode that `linkAnchors` sets, spec-graph 0.29.0 also refuses a link to a heading inside an HTML block, or to an `id` that GitHub and Forgejo render as text; the tree holds no such link. By review, Review excludes a change reviewed only by its author, and a merge without the merge check. Rejected: staying on dev-method 1.9.0, since it gains nothing while no check changed and leaves the pin behind the review the sessions already follow; staying on spec-graph 0.28.0, since it keeps a phase misread from the words a row cites and binds links that land at the top of their page; moving spec-graph with `switch-to-spec-graph-release`, since that pull request compares its own reader with the pinned spec-graph, and would then change two readers at once; and aligning the rules with Review, since no rule restates it, so aligning could only add text that repeats Review, against `one-source-of-truth`.

**Reopen if:** the 1.10.0 runner stops (exit 2), or misreads a finding, on a report of spec-graph 0.29.0, which it was not proved with; a link that rendered mode refuses under 0.29.0 lands on its target on GitHub or Forgejo, or one it accepts lands at the top of its page; or a rule of `docs/rules/` comes to restate review in words that differ from Review.

## Rules changed

- [`method-pinned-and-run`](../rules/project-records.md#method-pinned-and-run): names dev-method 1.10.0 and its copy `.dev-method/1.10.0/`.
- [`register-entries-take-slugs`](../rules/project-records.md#register-entries-take-slugs): 1.10.0 reads the slugs that `anchorSources` declares, as 1.9.0 did.
- [`records-by-tokens`](../rules/mutation-runs.md#records-by-tokens): names dev-method 1.10.0, whose `mutation-testing` part 2 is unchanged.
