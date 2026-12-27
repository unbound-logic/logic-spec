# Todo

Every todo of `logic-spec` that no row of the [design review ledger](design-review.md) tracks, as dev-method keeps them: one entry per piece of work, a second-level heading that is its slug, a title in bold on the next line, one `**Next:**` line, directly after it a `**Class:**` line on each todo but the older ones `scripts/class-tags.ts` lists ([`problem-class-tags`](rules/project-records.md#problem-class-tags)), and what is to be done. The pull request that does the work deletes the entry, and git keeps it. A decision not yet carried out stays a `decided` row of the ledger, where the release gate holds it to its release; it is not copied here.

An entry that ends an exception of `dev-method.json` says so; the runner refuses an exception whose todo is missing. A `**Next:**` date is a clock: the daily scheduled run of the method's checks fails once it has come, and opens an alarm issue, but no pull request is blocked by it.

## certify-checker-bumps

**Make a bump of spec-guard, Stryker or TypeScript fail until someone re-certifies what the checks read from it.**

**Next:** 2027-01-10
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

[`spec-graph-certified`](rules/release-process.md#spec-graph-certified) holds the release gate to the spec-graph whose contract a record re-certified. The checks that `main` and a tag rely on trust more npm packages, and Dependabot proposes each in its grouped update of the npm packages: `npm run spec-guard`, `spec-guard:prove` and `spec-guard:claims` trust `@spec-family/spec-guard` by its exit status, and Dependabot bumped it alone on 2026-12-13; [`mutation-clean-before-tag`](rules/release-process.md#mutation-clean-before-tag) trusts the statuses `@stryker-mutator/core` reports, through a large tree of packages it depends on; and `npm run typecheck` trusts `typescript`, held below 7 only by an `ignore` of `.github/dependabot.yml`, and `@types/node`. A release of one of them that checks less passes its check unchanged. It is done when each check refuses any installed release but one that a record certifies, as `spec-graph-certified` does for spec-graph, or a record decides that the tool needs no certification and says why. The release of Node that runs the checks and the gate, which no file pins, the git they start from `PATH`, and the install scripts that `npm ci` runs before any check, are decided in the same records. Of two closures that `spec-graph-certified` leaves to review, the check that no record already on `main` is edited or renamed is the todo [merged-record-edits](#merged-record-edits), and the other belongs here: a resolve hook, loaded with `--import` through `module.registerHooks` (Node 22.15 or later), that refuses any module Node's loader resolves for spec-graph outside its folder but Node's own; it would not see a process spec-graph spawns or code it runs through `vm`, which stay with review.

## cite-sections-by-heading

**Cite a section of a document by a link to its heading, never by its number alone.**

**Next:** after [prove-tested-core-claims](#prove-tested-core-claims), and before then when a numbered section of `spec/` or `docs/design-review.md` is added, removed or renumbered

A section's number moves when a section is added above it, and a citation such as "core.md §5 item 14" then names another section without anything noticing. After the move of the rules to `docs/rules/`, which rewrote the 35 citations of `AGENTS.md`, `git grep -o '§' -- . ':!.dev-method'` counts 457: most cite a section of `spec/`, and a few one of the ledger or of the organization's `CHARTER.md`. The change that renumbers a section rewrites the citations of the sections it moves, as links to their headings, and leaves this entry open. The entry is done when that count is 0, or every `§` left is an example of the form rather than a citation, such as the history of `governance-dev-method`. `dev-method.json` records the section numbers as a part of `names-not-numbers` not met yet, an exception with a `part` that switches no check off. Closing this entry removes that exception.

A link that names a numbered item of a section moves with the numbers too, and no forge renders an anchor for an item, so a reader who follows one lands at the top of the page. When the ledger's rows were anchored, 41 links of the [design review ledger](design-review.md) named such an item: 16 into `spec/core.md` and 25 into `spec/metatheory.md`, such as `core.md#2-boundary-algebra--inquiry-state-dynamics.4`. spec-graph binds them by its default, and dev-method, which reads no document of `spec/`, checks no anchor there. This entry rewrites them as links to their headings as well, and finishes by setting `"anchors": "rendered"` in `.spec-graph.json`, so that `npm run spec-graph` refuses a link whose anchor no forge renders; it is not done until `npm run spec-graph` passes so. Their list is `.notes/ledger-anchors/evidence/sg-rendered-41-item-links.txt` in the maintainer's workspace, beside the repository, and `npm run spec-graph` with that setting lists them again.

## check-bare-slug-citations

**Check that every slug cited outside Markdown names a reading, a reproduction, a tension or a ledger row.**

**Next:** after [cite-sections-by-heading](#cite-sections-by-heading)

Code, tests, Lean comments and workflows cite about 730 slugs bare, such as `reading-bottom-always-tracked`, and nothing checks that each still names something. dev-method 1.11.0, which logic-spec follows, reads the slugs a project declares as anchor sources in one namespace with its own, and its `[[slug]]` form can cite them: `dev-method.json` declares the oracle's readings, the audit reproductions, the rows of the ledger's tables, the rows of the table of open tensions and the problem classes. The `reading-`, `repro-` and `tension-` prefixes are reserved, so a check can refuse any such token that names no anchor; ledger rows have no common prefix, so only the list of rows can hold them. The check builds on the declared anchor sources, reading the anchors as the method reads them rather than a second list. Its design is reviewed before any of it is written, the choice between `[[slug]]` citations that the method checks and a check of logic-spec's own that reads the bare slugs among them. Code that cites a rule of `docs/rules/` already writes it as `[[slug]]` since the move of the rules, so `slugs-resolve` checks those; a comment that cites a decision by its ledger row stays bare.

## records-link-renamed-headings

**Decide what happens to a decision record's link when the rule or the ledger key it names is renamed.**

**Next:** 2027-01-19
**Class:** [stale-text](problem-classes.md#stale-text)

A decision record is not edited once merged, but the anchors it links can be renamed. At `88af0b7` the 18 records of `docs/records/` link 144 times to a rule of `docs/rules/` and 40 times into the [design review ledger](design-review.md): 34 times to a row, whose key [`decision-home`](rules/project-records.md#decision-home) lets be renamed "together with every citation of it", and 6 times to the heading of a reproduction. `links-resolve` of dev-method fails when such an anchor goes, so the first rename after a merge has to edit a merged record or keep the old anchor, and no rule says which. For the classes the question is answered: [`docs/problem-classes.md`](problem-classes.md) says that a class slug the tree links is never renamed. One link is broken for a reader already: `docs/records/2026-12-20-disjoint-pairs-read-unordered.md` links item 1 of section 2 of `spec/core.md` by an anchor that no forge renders, which `npm run spec-graph` refuses once [cite-sections-by-heading](#cite-sections-by-heading) sets `"anchors": "rendered"`, so this entry is decided before that one is done. It is done when a rule of `docs/rules/project-records.md` says whether such a name is never changed, keeps its old anchor, or has the record's destination edited, a check fails on a rename that does not do what the rule says, and that one link resolves by rendered anchors.

## evaluate-boundary-system-model

**Decide whether the Lean proofs should build the boundary system instead of taking its laws as hypotheses.**

**Next:** 2027-02-23

The Lean `BoundaryAlgebra` reads the boundaries, meets and witnessed covers as data and states no law of CORE-4 or CORE-5, so MT-3 to MT-6 and MT-9b take the laws they use as hypotheses (`ReflOn`, `TransOn`, `MeetBelow`, `DisjointBelow`, `Valid`, coverage), MT-4 takes the readings `Keeps`, `Env.Reads` and `BasesNamed` of the kernel, and MT-6 (1) reads `Withdraw` of a registered cover by a written step. A Lean model of the boundary system (declared boundaries, registered meets and disjointness, registered covers closed under the axioms of CORE-5 and judged valid) would prove those laws for every system it builds. With them it would prove these claims that only tests hold now: every witnessed cover is valid and no base change is empty (CORE-5), a cover's judgment does not depend on when it was registered (CORE-5), an ambiguous pair refutes no cover (CORE-14), and a declared boundary's domain never changes (CORE-6). The kernel's own boundary system would still be compared with it, not proved. Since [`2026-12-09-registered-meets-are-kept`](records/2026-12-09-registered-meets-are-kept.md) and [`2026-12-24-registry-states-by-identity`](records/2026-12-24-registry-states-by-identity.md), no edit of the kernel's boundary system removes a refinement and an inquiry refuses a boundary system put back to a state that is neither the one it read nor made from it, so the keeping of refinements is a property of the construction; the evaluation weighs the model against its cost and ends in a decision by the maintainer.

## prove-mt9-in-lean

**Prove MT-9 in Lean, and close the readings that MT-9b leaves unproved.**

**Next:** after [evaluate-boundary-system-model](#evaluate-boundary-system-model)

MT-9 is the one result of `spec/metatheory.md` proved by a written proof alone, which the maintainer approved on 2026-11-26. MT-9b's `Proof:` says that Lean states no closure condition (C1)–(C7), so two readings of its part (c) are not proved: that the facts contain every record that (C5)–(C7) require, and that MT-9 applies to the state of (c). A design note comes first and is reviewed before any Lean is written. The expected shape: (C1)–(C7) as Lean conditions on the items of `U(Σ, Q)`; the state of MT-9b (c) shown to meet them; then MT-9 (1) and (2), with that state as the witness that they are not vacuous. The Lean statement will likely restate MT-9: `Π(Σ)` has no rule that introduces a conditional (`formal/ULFormal/Pi/Upper.lean`), so (C6) and (C7) read as conditions on records rather than as rules that derive, and the scope becomes the items of `U(Σ, Q)` rather than every closed level-`0` item.

The work also covers MT-9's consequences (`v(~A) = v(A → ⊥)`, `A ∨ ~A`, vacuous explosion), CORE-13's Negation Collapse and its double-negation elimination, MT-9b's reading that every item `univ` builds is canonical, and CORE-14's "When no slot of `U(Σ, ∅)` is in `Collision`, no slot of a queried item is either", for which no Lean theorem exists. The change of MT-9's proof route is recorded. The same change takes the exception for MT-9 out of every place that states it: the abstract of `CITATION.cff` and the repository's description on GitHub, which both say "except for one written proof (MT-9)", and the sentences in `README.md` and at the head of `spec/metatheory.md` that rest MT-9 on its written proof.

## reduce-lean-build-memory

**Fit a full `lake build` at the default parallelism within 16 GB.**

**Next:** after [prove-mt9-in-lean](#prove-mt9-in-lean)

`formal/ULFormal/Pi/ExamplesMT7Honest.lean` alone takes about 10 GB, so `.github/workflows/formal.yml` and `formal/README.md` set `LEAN_NUM_THREADS=1`, and its theorems raise `maxHeartbeats` to 8,000,000 (4,000,000 in two other modules of MT-7's examples, 2,000,000 in `ExamplesMT5`). Measure first, on GitHub runners:

- each module's and each theorem's peak memory and time;
- for the states those theorems evaluate, the size of `U(Σ, Q)` and of the program, and the number of alternation rounds;
- whether the cost lies in the size of the program, in `m1m2Refusal` evaluating up to three query sets, or in the kernel's reduction of `loop`.

Then choose by the data among a certificate of the alternating fixpoint that Lean checks, atoms numbered by an injective renaming proved to keep the well-founded model, and fewer evaluations. A certificate checker uses the project's `memB` and `subB` with soundness lemmas, since core list membership decided over numbers pulls in `Classical.choice`. If the per-choice expansion of `Π(Σ)` drives the size, the work adds a Lean lemma that the compilation through auxiliary atoms, as the kernel and the oracle do it, keeps the well-founded model on the original atoms.

Done when the theorems state the same facts of `m1m2Verdict` and `livePattern`, the axiom check is unchanged, the heartbeat overrides are gone, a full build at the default parallelism fits a runner of 16 GB so that `LEAN_NUM_THREADS=1` is dropped, and `formal/README.md` gives each module's peak. The same pull request states in MT-1 what drives the size of `Π(Σ)`: the single-position congruence closure, the slots `𝔅(Σ) × U(Σ, Q)`, and the per-choice expansion of a constrained quantifier, exponential in its domain, which the kernel and the oracle compile linearly.

## replay-lean-in-checkers

**Check the built Lean environment again, with Lean's kernel and with an independent checker.**

**Next:** after [reduce-lean-build-memory](#reduce-lean-build-memory)

The `formal` check builds `formal/` and checks the axioms of each declaration (`formal/scripts/AxiomCheck.lean`), and nothing checks the built environment again. `lean4checker`, from the Lean FRO, replays every declaration through the kernel, which catches one that a metaprogram added without the kernel's check; an independent implementation, such as nanoda reading the export that `lean4export` writes, checks it a second time. Both run on GitHub runners, on pull requests that change `formal/` or on the scheduled run, as the measured cost decides. The replay checks again the examples that `decide +kernel` evaluates, so it waits for the build's memory. If [freeze-lean-statements](#freeze-lean-statements) brings in `lake comparator --paranoid` first, that step already runs second kernels for the theorems it names, and this entry covers the rest of the environment. The change is to `.github/workflows/`, which the maintainer approves. Norman chose this on 2026-12-12.

## prove-tested-core-claims

**Prove in Lean the general claims of `spec/core.md` about `Π(Σ)` and the proof checker that only tests hold.**

**Next:** after [replay-lean-in-checkers](#replay-lean-in-checkers)

The sweep of 2026-12-09 found these, each held by tests and by no Lean theorem:

- CORE-9's Meet Collision Corollary;
- CORE-14's "since otherwise the instance can never fire", for a Scoped Cut whose meet is ambiguous (Lean has one example, `ambiguousUnused_checked`);
- CORE-14's finiteness of `U(Σ, Q)`: `evalPi` checks `universeClosed`, and several theorems take it as a premise, which a proof that the universe closes within its fuel removes;
- CORE-14's symmetric conflict, in `Collision` with `Undetermined` authority on both sides, once "symmetric conflict" is defined (Lean has one example, `symmetric_undetermined`);
- CORE-12's "Mere absence of `+A`, or defeasible `-A`, does not fabricate `+(A → C)`", which `piOn₂_upper_imp_not_tru` proves only for conditionals outside `U(Σ, ∅)`;
- CORE-12's "The items of a derivation name, at any depth, only boundaries of `𝔅(Σ)`", where `check_chained` gives only the conclusion's boundary;
- CORE-6's Anti-Equivocation, as the wording sync leaves it.

Each proof gets an `@assert-count` binding in `spec/core.md`.

## check-workflow-hardening

**Hold the workflows to the supply-chain rule by checks, each by allowlist.**

**Next:** 2027-01-10

[`actions-hardened`](rules/ci-checks.md#actions-hardened) is `unchecked:` where no check reads the workflows yet. A test over `.github/workflows/*.yml` should hold each of these by allowlist:

- every `uses:` value: a workflow of this repository, `./.github/workflows/<name>.yml`, or `<owner>/<repo>[/<path>]@<full commit SHA>` with its version in a comment beside it. Anything else fails, which also closes `docker://` steps (B3 of the review of #89);
- the top-level keys of a workflow and the keys of each job, as #89 holds a step's keys by `STEP_KEYS` in `scripts/mutation/bounds.test.mjs` (B2 of the review of #89);
- `persist-credentials: false` on every checkout, `permissions: contents: read` at the top of every workflow, a job's own `permissions:` only from a list (today `actions: read` and `issues: write` in `.github/workflows/scheduled.yml`), and no `pull_request_target` trigger.

## check-commit-titles

**Hold the title of each commit of a pull request to the Conventional Commits form, in `verify`.**

**Next:** 2027-01-10

[`conventional-commits`](rules/agent-conduct.md#conventional-commits) is `unchecked:` and review reads each title. A step of the `verify` job on a pull request could read the title of each commit between the base and the head and fail on one that does not open with a type the rule lists, `meta:`, `docs:`, `spec:`, `feat:`, `test:` or `chore:`, with an optional scope, or that is not English. The check names the commit and its title, and the rule's Check line then names it. The rule's list has no `fix:`, of which `main` has five commits and pull request #111 two; before the check, the rule either lists `fix:` or says which listed type such a commit takes.

## check-license-field

**Hold the license that `package.json` names and the text of `LICENSE` to the Apache License 2.0, by a test.**

**Next:** 2027-01-10

[`apache-license`](rules/release-process.md#apache-license) is `unchecked:` until a test holds what it can see: `package.json` names the license `Apache-2.0`, and `LICENSE` holds the license's text unchanged, compared with a digest of it. A file that comes in on other terms stays review's, as the rule's Check line says.

## check-agents-orientation

**Hold `AGENTS.md` to an orientation, by an allowlist of its parts, so that no rule reappears there.**

**Next:** 2027-01-10

`AGENTS.md` names the documents every session reads first, says what the repository is and where rules, decisions and todos are written, maps the topic documents of `docs/rules/` and names the method, and states no rule. Nothing holds that, so a rule added there would sit outside every topic document and its Check line. A test should hold `AGENTS.md` to its parts by allowlist: its headings, the lines of its reading map, each a link to a topic document of `docs/rules/` that exists, and every topic document listed once.

## scheduled-fresh-inputs

**Give each input the scheduled decision reads a directory made new for its run.**

**Next:** 2027-01-10

The job `alarm` of `.github/workflows/scheduled.yml` reads the forge answers from a directory that `mktemp` makes new for each run and hands to `Decide` as a step output, so no answer of an earlier attempt is read. Two other inputs still come from fixed paths under `$RUNNER_TEMP`: the listing of runs (`--runs`, made by `mkdir -p`) and the mutation report (`--summary`, downloaded under `continue-on-error`). A fresh runner holds neither, but nothing makes them new by construction: a step that fails under `continue-on-error` would leave whatever an earlier attempt wrote there. Each should get its own `mktemp` directory through a step output, as the forge answers do, with a step test that runs the step twice in one `RUNNER_TEMP`.

## pin-main-branch-protection

**Compare whether a branch protection rule of `main` requires a merge queue, if the job's token can read it.**

**Next:** 2027-01-10

The job's token does not read the branch protection rules of the classic kind, so `main-has-no-merge-queue` and `merge-method-rebase` name after `unchecked:` whether a branch protection rule of `main` requires a merge queue (`ABSENCE_UNSEEN` in `scripts/check-lines.ts`). `GET repos/unbound-logic/logic-spec/branches/main` gives `protected` and part of `protection` to a token that reads the contents. What it shows of a classic rule, and of a merge queue, is not known. A run of `.github/workflows/scheduled.yml` on a branch should first log that answer for the job's token. If it shows enough, a fifth call of `FORGE_CALLS` pins it, a change raises the alarm, and `ABSENCE_UNSEEN` drops the part for that call. If not, the entry is deleted with what the run showed.

## tighten-forge-data

**Close what the reviews of the forge settings as data left: the scope of a ruleset of tags, a whole-value `equals`, the unseen text of an absence's call, two stale names, and whether a private repository would leave the settings green.**

**Next:** 2027-01-10

The code review of the commit that made each forge setting data, `chore: make each forge setting data that one evaluator reads`, found four low points. None of them changes a verdict today:

- `tagRules` in `scripts/check-lines.ts` reads `conditions.ref_name` of a ruleset of tags by its `include` and `exclude`, but does not require it to hold exactly those two keys, as `mainTie` does for the ruleset `main`, so a key added there is held only by the pin. It should require exactly `exclude, include` (L3).
- A pattern's `equals` on a list or an object is sound only where the job's token reads the whole field: one that GitHub documents with no condition on who sees it and that holds no actors, today `allowed_merge_methods` alone. That definition is written only in the design, outside the repository. `readForge` should refuse an `equals` of a list or an object on any field outside a list of such fields in `scripts/check-lines.ts`, with the definition beside it (L4).
- `unseenOf` reads `ABSENCE_UNSEEN["rules-of-main"]` for every setting. It should read `ABSENCE_UNSEEN[callOf(setting)]`, so that a second call whose settings hold an absence cannot borrow the texts of `main` (L6).
- The header comment of `scripts/check-lines.ts` still names the fields `lacks` and `unseen`, which a setting no longer has, and so does "What the comparison does not see" in [the record of the comparison](records/2026-12-13-forge-settings-compared.md) (`unseen`). They should name `lacksOf` and `unseenOf`; the record's wording goes to Norman first (L5).

The final review of the pull request added one hypothesis to settle (L-3). GitHub enforces rulesets on a private repository only on a paid plan, and the free plan of `unbound-logic` offers none, as [`org-repositories-flow`](rules/merge-flow.md#org-repositories-flow) says of `reviewer-notes`. If `logic-spec` were made private, nothing shown so far says that the answers of `rules/branches/main` and of each ruleset would change: they describe the rulesets as configured, and `enforcement` would stay `active`, so every setting of `FORGE` would stay green while none binds. Only an admin can change the visibility. The first step is to learn what the two calls answer for a private repository of a free organization, from GitHub's documentation or a throwaway repository. If they do not show it, either every setting names after `unchecked:` that the repository stays public, which rulesets need on the free plan, or a call that shows the visibility is added with its own narrow comparison, since `GET repos/unbound-logic/logic-spec` changes with every push and cannot be pinned whole.

## main-guard-through-link

**Make every script that is an entry know by construction whether node runs it: through a link, under `--preserve-symlinks-main`, or with an entry that names no path.**

**Next:** 2027-01-12

Code review r1 of the release gate on `spec-graph check --release` found that a script whose main guard compares `import.meta.url` with `pathToFileURL(path.resolve(process.argv[1]))` never runs its main when `process.argv[1]` reaches it through a symbolic link or a junction: node runs the real path of its entry, so the two never match, and the script exits 0 having done nothing. `scripts/register-form.ts` and `scripts/release-gate.ts` now compare real paths through `isMain`, which `scripts/register-form.ts` exports. `scripts/docs-only.ts:169` and `scripts/scheduled-alarm.ts:774` still hold the old guard.

The verification of those fixes found that `isMain` calls `fs.realpathSync(process.argv[1])` with no guard. When `process.argv[1]` is not an existing path, as with `node -e "import('./scripts/register-form.ts')" x`, importing `scripts/register-form.ts` or `scripts/release-gate.ts` throws `ENOENT`. That fails loudly, not open, and no caller does it today.

The final review of that pull request found a case the real-path guard misses. Under `--preserve-symlinks-main`, given as a flag or in `NODE_OPTIONS`, node keeps the link's path in `import.meta.url`, so through a link it differs from the resolved `process.argv[1]`, the guard is false, and the gate exits 0 having checked nothing; the reviewer saw it do so at `v1.0.0`, which has two blockers. CI does not reach it: the tag step of `.github/workflows/verify.yml` runs the gate by its real path and sets no `NODE_OPTIONS`, and [`confirm-each-tag`](rules/release-process.md#confirm-each-tag) needs the line `release-gate: <commit> may be tagged vX.Y.Z`, which a silent run never prints.

The fix closes the class by construction, not one case at a time: either each command line runs an entry file that holds no guard and only calls its module's `main`, or the guard resolves both sides, the real paths of `fileURLToPath(import.meta.url)` and of `process.argv[1]`, and gives false when either names no existing path. It covers every script that is an entry today: `scripts/register-form.ts`, `scripts/release-gate.ts`, `scripts/docs-only.ts` and `scripts/scheduled-alarm.ts`. It is done when each has a test of its command line, run as written, through a link to the repository, and through a link under `--preserve-symlinks-main`, that fails on each old guard, and, where a guard stays, a test imports its module with an entry that names no path and sees it neither throw nor run its main.

## test-gate-spawn-timeouts

**Make a test fail when the timeout is removed from any process the release gate starts.**

**Next:** 2027-01-10
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

[`release-blockers-strict`](rules/release-process.md#release-blockers-strict) says the gate exits 2 on a git or spec-graph process that does not finish within 900 s. Each of the three calls that start one passes `timeout: TIMEOUT_MS`: `runNode` in `scripts/register-form.ts`, which runs spec-graph, `runGit` in `scripts/release-gate.ts`, and `gitLastChange` in `scripts/release-frontmatter.ts`. The tests hold what `stoppedBy` makes of a timeout, and that a stopped spec-graph or `git log` gives 2, but the verification of code review r1 found that removing `timeout: TIMEOUT_MS` from any of the three calls survives them: a process that never ends would then hold the gate until the job's own limit. It is done when each call takes its options from one place that a test reads, or starts through a seam a test can stub, so that a test fails when any of the three loses its timeout, without a test that waits that long.

## delimiter-row-reasons-open

**Make the comment on `GFM_DELIMITER_ROW` give its reasons as examples, not as a closed list.**

**Next:** 2027-01-12

The comment on `GFM_DELIMITER_ROW` in `scripts/register-form.ts` says why the delimiter-row grammar holds more lines than GFM reads as a delimiter row: GFM reads one only under a paragraph line of as many cells, and not where a setext underline or an indentation of four spaces or more takes the line first. The verification of the review that asked for that clause found a reason it leaves out: under `a | b`, cmark-gfm reads `- | -` as a list item, since its list-item check runs before the table extension and a bullet item may interrupt a paragraph. That was read from cmark-gfm's source, not rendered on GitHub. Each claim of the clause stays true, but any closed list of reasons can miss another, so adding the list item is no fix. It is done when the clause gives its reasons as examples, such as "and not where another block, such as a setext underline, a list item or an indented line, takes the line first", or gives none.

## link-text-backtick-rule

**Make `release-blockers-defined` and `scripts/register-form.ts` agree on a stray backtick in a link's text.**

**Next:** 2027-01-12

[`release-blockers-defined`](rules/release-process.md#release-blockers-defined) says a link's text is free of brackets and backslashes outside code spans, so by its words it admits a backtick that closes no code span. `PLAIN_LINK` in `scripts/register-form.ts` refuses one on purpose: its text is plain or code spans, because a stray backtick may pair with a later one on the line and turn the link into a code span. The gate is stricter than the rule there. That predates the case "a backtick in a link's text" of `test/register-form.test.ts`, which now pins the refusal. Changing the rule is the maintainer's decision; one wording is "its text free of brackets, backslashes and backticks outside code spans". It is done when the rule's words and the script refuse the same link texts.

## formal-readme-conflict-kind

**Say in `formal/README.md` that `lean-wfs` and `lean-pi` compare the kind of each conflict.**

**Next:** 2027-01-15

`formal/README.md` says what `test/formal/lean-wfs.ts` compares with the model `ULFormal.wfs` computes, and, in its section on the three-way comparison, what `test/formal/lean-pi.ts` compares with `pieval` and when it fails. Both scripts now also compare the kind of each conflict with the kernel's `conflictOf`: settled when Lean's `coll(B, A)` is true, possible when it is undefined. `lean-pi` also fails when no settled or no possible conflict of `SUITES` and the undetermined suite is compared ([`2026-12-12-settled-and-possible-conflicts`](records/2026-12-12-settled-and-possible-conflicts.md)). The pull request that added the comparisons did not edit `formal/`. It is done when both accounts in `formal/README.md` name the kind, and its account of when `lean-pi` fails names a kind that no slot compared.

## glossary-conflict-kinds

**Make the glossary's `Collision` entry fit a possible conflict, and decide whether settled and possible conflicts get entries.**

**Next:** 2027-01-15

The **Collision** entry of `docs/glossary.md` reads "both witnessed (`+`) and excluded (`-`) over overlapping boundary `B`", and the entries **Consistency** and **Contradiction** describe `Collision` the same way. CORE-14 puts `(B, A)` in `Collision` when `coll(B, A)` is true or undefined in `M`. Since `coll` has one rule, that wording fits a settled conflict exactly, where both records are present, and not a possible one, where at least one of them is possible but not present. The glossary has no entry for a settled or a possible conflict ([`2026-12-12-settled-and-possible-conflicts`](records/2026-12-12-settled-and-possible-conflicts.md)), and a ratified boundary of a term is the maintainer's to record ([`terminology-boundaries`](rules/inquiry-guardrails.md#terminology-boundaries)). It is done when those entries cover both kinds and the maintainer has decided whether the two kinds get entries of their own.

## tags-checked-from-main

**Check every tag and Release from `main`'s own code.**

**Next:** 2027-01-15

A tag's `verify` run executes the tagged tree's own workflow and gate, so a tree cut before the part `main` of the release gate, or a hostile tree, decides its own run ([`2026-12-14-release-gate-on-every-tag`](records/2026-12-14-release-gate-on-every-tag.md)). The confirmation of [`confirm-each-tag`](rules/release-process.md#confirm-each-tag) and the exact last line of [`publish-checked-tag-release`](rules/release-process.md#publish-checked-tag-release) hold that line before a tag and a Release exist; nothing finds a bad tag after the fact. It is done when the scheduled run, from `main`'s own workflow, reads every tag and Release through the forge and raises an alarm on a tag whose name is not `vX.Y.Z` or whose commit is not on `main`.

## mutation-base-release-tags

**Make the default base of a `diff` mutation run the newest release tag, not any tag that starts with `v`.**

**Next:** 2027-01-15

`scripts/mutation/plan.mjs` takes the default base of a `diff` run from `git describe --tags --abbrev=0 --match "v*" HEAD`. That pattern matches any tag that starts with `v`, such as `v1/x` or `vnext`, which the release gate refuses and which the App (`vnext`) or any writer (`v1/x`) can create. A `diff` run would then start from a tag that is no release, and [`mutation-clean-before-tag`](rules/release-process.md#mutation-clean-before-tag) would read a run from the wrong base. It is done when the default base is the newest tag reachable from HEAD whose name the release gate's `RELEASE` grammar accepts, with a test that a `v*` tag outside that grammar is passed over.

## git-graft-file-warning-on-windows

**Keep the release gate's tests free of any assertion that git's stderr is empty.**

**Next:** 2027-01-15

The part `main` of the release gate runs `git merge-base` with `GIT_GRAFT_FILE` set to the empty string. On Windows git then writes `warning: unable to access '': Invalid argument` to stderr; on Linux it writes nothing. It is harmless, since the part prints git's stderr only when `merge-base` exits with a status other than 0 or 1, but on Windows that message carries the warning, and a test that asserts an empty stderr from git would pass on Linux and fail on Windows. It is done when a review confirms that no test asserts an empty stderr from such a git, and the comment on the part `main` in `scripts/release-gate.ts` names the warning.

## verify-release-step-pinned

**Pin by a test the condition and the command of the release step of `verify.yml`.**

**Next:** 2027-01-15

The release step of `.github/workflows/verify.yml` runs when `steps.scope.outputs.mode == 'release'`, and runs `node scripts/release-gate.ts "$TAG"`; the step that runs `npm run verify` runs when `steps.scope.outputs.mode != 'release'`. No test pins either: the YAML test of `test/docs-only.test.ts` reads only `on:`. A change such as `mode == 'releases'` would skip both steps, and a tag's run would be green with no gate. [`publish-checked-tag-release`](rules/release-process.md#publish-checked-tag-release) still refuses a Release then, since it needs the gate's exact last line. This was so before [`2026-12-14-release-gate-on-every-tag`](records/2026-12-14-release-gate-on-every-tag.md). It is done when the YAML test of `test/docs-only.test.ts` asserts the release step's `if:` and `run:` exactly, and that the condition of the step that runs `npm run verify` is the complement of the release step's.

## shallow-checkout-guard

**Make the tests that borrow this checkout's objects refuse a shallow checkout by name, and say in `mutation.yml` which tests need the whole history.**

**Next:** 2027-01-15

The `scratchRoot()` helpers of `test/register-form.test.ts` and `test/release-gate.test.ts` make a git root that borrows this checkout's objects through git's alternates, with its HEAD on this checkout's HEAD, and run spec-graph there, which reads every commit HEAD reaches. In a shallow checkout git cannot read HEAD's parents, and both fail with git's own `Failed to traverse parents of commit`, which names neither the cause nor the fix. No mutation shard runs either test, since `REACHES_NO_SRC` leaves both out, but the plan job of `.github/workflows/mutation.yml` runs both in its check of that list, so it needs the whole history in every scope, `full` and `list` included. The comment on its checkout says only that the diff scope and tests that this check runs read the history, and names neither test. It is done when each `scratchRoot()` refuses a shallow checkout with a message that names `fetch-depth: 0`, in place of git's error, and that comment names both tests and why each needs the whole history: the register-form test for the commits `docs/design-review.md` cites, and the release-gate test for its fixture register.

## case-2a-grounding-steps

**List in worked-examples.md §2 the steps that ground the narrowed universal of Case 2A, and assert its status in the bound test.**

**Next:** 2027-01-12

[`worked-examples.md`](../spec/worked-examples.md) §2, Case 2A, states `(ℝ*, ∀(x : ℝ*) Invertible(x))` `Grounded (+)` and lists no step that grounds it. At `2300fc9` the state the example names, `RefineBoundary(ℝ → ℝ*)` after `-Invertible(0)` and `+AddId(0)`, leaves it `Open`, and so does `+Invertible(2)` alone or `CloseDomain(ℝ*)` alone. `+Invertible(2)` with `CloseDomain(ℝ*)` grounds it, and so does the field law `∀(u : ℝ) (~AddId(u) → Invertible(u))` with `-AddId(2)` and `CloseDomain(ℝ*)`, the law observed after the refinement; observed before it, the refinement is refused ([`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking)). The bound test, `test_m1_m2_admit_structural_singularities_and_refuse_contingent_excision` in `test/boundary-and-inquiry.test.ts`, asserts only that the refinement is admitted and the status on `ℝ`. Found by review r1 of the pull request that opened that row, on 2026-12-15. Since [`2026-12-18-standing-admissibility`](records/2026-12-18-standing-admissibility.md), the route through the field law observed after the refinement leaves the refinement with the standing obligation `M1-circular` ([CORE-16](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.6)), and the slot report lists it beside the slot it answers; the route through `+Invertible(2)` and `CloseDomain(ℝ*)` carries no obligation, so §2 lists that route, or says why it lists the other with its flag. It is done when §2 lists the steps that ground the `ℝ*` universal, and the bound test takes them and asserts its status.

## spec-adequacy-checks

**Add checks that do not depend on the text of the specification's rules, as metamorphic properties the specification states.**

**Next:** 2027-01-19

The kernel, the oracle and the Lean evaluator implement the same rule text and are compared with one another, and mutation testing measures the tests against the kernel, so a rule that is wrong is wrong in each of them alike. Only the metatheorems of `spec/metatheory.md`, proved in Lean, check the rules against properties stated apart from them, and only for the properties they state. This entry adds properties of that kind, stated in the specification as metamorphic properties:

- renaming relations, handles and boundaries leaves every verdict unchanged: for relations and handles, the property behind MT-7's Formal Horizon Corollary (b), which X1 and X2 of [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking) rest on. A check of it confirms the horizon and does not catch X1 or X2. Renaming of bound variables is already checked, by `test/alpha-equivalent-items.test.ts` and the respelling of `test/differential-states.ts`, and an order-reversing renaming of boundary names is checked for the boundary registry's guard verdicts by `fuzz declared disjoint pairs under an order-reversing renaming of boundary names` in `test/property-fuzz.test.ts`, a property test bound to no claim, which [`2026-12-20-disjoint-pairs-read-unordered`](records/2026-12-20-disjoint-pairs-read-unordered.md) confirmed as a property the specification intends; this extends the check to the names of relations and handles, and to every verdict under a renaming of boundaries;
- conservative extension: adding a boundary or an observation unrelated to a verdict leaves the existing verdicts unchanged. It is known to fail through `⊥`, which two sets of observations can both name without sharing a relation ([`bottom-conflict-interference`](design-review.md#bottom-conflict-interference)). For observations and incompatibilities the property is therefore stated for two sets that share no relation and no name of a recursive definition, state no equivalence or reflection, and do not both name `⊥`, whenever the joined state can be evaluated; how far the condition on `⊥` can be relaxed depends on how that row is decided. The check draws two such sets at random over the same boundaries and compares each claim of one set that names a relation, alone and beside the other, in its status, its conflict and the authority of both polarities on every boundary. `⊥` itself is left out, since its value can change for the set that does not name it. The check counts the pairs it could evaluate, and it holds one example where both sets name `⊥` and a verdict changes, so that a change of the rules there is noticed;
- every example of `spec/core.md` and `spec/worked-examples.md` runs and gives the verdict it states (the class of [`case-2a-grounding-steps`](#case-2a-grounding-steps)). The examples are already bound to tests by `@assert-count` ([`claim-status`](rules/claim-status.md)), which checks that a test exists, not what it asserts; this adds that each bound test asserts every verdict its example states.

Before any of them becomes a check, it is first confirmed as a property the specification intends. Out of scope for refinements, since `spec/` states it and tests hold it: that the checks which admit a refinement are read again in every later state (CORE-16), the replay invariant (on the final state, every admitted refinement passes its checks or has a standing obligation), and the agreement of the two orders of a refinement and another transition (MT-10; `test/order-agreement.test.ts`, `test/order-agreement-rest.test.ts`, `test/order-seeds.test.ts`). Out of scope for the other guards too: `test/guards/outcomes.ts` says what a later transition can do to each, and what is open there belongs to the class [`time-of-check-guard`](problem-classes.md#time-of-check-guard). The maintainer approved this entry on 2026-12-15, 「照修改版 (建議)」 ("go with the revised version (recommended)"), answering the Manager's revised plan for a class audit, which put these checks in a todo of their own. It is done when each property is either stated in the specification with a check that holds it, or set aside with the reason.

## check-tested-statements

**Make the test of each `Tested` claim count the states that meet the claim's premise, and fail when it meets none.**

**Next:** 2027-01-12
**Class:** [statement-overclaims](problem-classes.md#statement-overclaims)

`@assert-count` binds a `Tested` claim of `spec/` to a test, and `npm run spec-guard:claims` holds that the binding exists, but nothing checks that the test's generator ever builds a state that meets the claim's premise. [`audit-mt4-selective-survival`](design-review.md#audit-mt4-selective-survival) and [`audit-reflection-first-values`](design-review.md#audit-reflection-first-values) were missed that way, and the check that found [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles) existed before it and failed only with `UL_FUZZ_MULTIPLIER` at 100. This entry writes each `Tested` statement as a predicate on a state, evaluates it over the states its bound test generates, and makes the test report how many meet the premise and fail when none does. A claim that [prove-tested-core-claims](#prove-tested-core-claims) proves in Lean leaves it. It also lists the summary sentences of `spec/core.md` and `spec/worked-examples.md` that restate a claim without its id, so that each can carry the id of the claim it restates and `npm run spec-guard:claims` holds it, or be marked as no claim. It is done when every `Tested` claim's test reports its count and fails at zero, and that list is empty.

## information-monotonicity

**State and check what adding missing information may do to a verdict, so that an absence is never read as a definite verdict by default.**

**Next:** 2027-01-19
**Class:** [absence-read-as-verdict](problem-classes.md#absence-read-as-verdict)

Four rows read missing information as a definite verdict through an inherited classical default: [`audit-unregistered-meet-closed-world`](design-review.md#audit-unregistered-meet-closed-world), [`audit-universal-existential-import`](design-review.md#audit-universal-existential-import), [`audit-top-domain-quantifiers`](design-review.md#audit-top-domain-quantifiers) and [`audit-reflection-authority-flattening`](design-review.md#audit-reflection-authority-flattening). Only [`anti-inertia-audit`](rules/inquiry-guardrails.md#anti-inertia-audit), a review, guards against another. This entry first asks the maintainer to state in `spec/core.md` which changes of verdict adding a registration, a handle or a record may cause, since some closed-world readings are intended, such as a verdict after `CloseDomain`; then it checks over the generated states of `test/differential-states.ts` that adding each kind of missing information never turns a definite verdict into its opposite outside what that statement permits. It is done when the statement is in `spec/` with a check that holds it, or the maintainer sets the property aside with the reason.

## clean-room-reading-first

**Read each new rule of `spec/` clean-room, as a line of the oracle or a Lean statement, before the kernel implements it, and log every gap the reading meets.**

**Next:** 2027-01-26
**Class:** [spec-underspecified](problem-classes.md#spec-underspecified)

Six rows record a case that `spec/` did not decide, which the kernel, the oracle or the Lean proofs then decided: [`audit-spec-kernel-coupling`](design-review.md#audit-spec-kernel-coupling), [`audit-oracle-readings-promotion`](design-review.md#audit-oracle-readings-promotion), [`audit-unexecuted-syntax`](design-review.md#audit-unexecuted-syntax), [`audit-status-obstruction-mismatch`](design-review.md#audit-status-obstruction-mismatch), [`audit-free-handle-policy`](design-review.md#audit-free-handle-policy) and [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report). The clean-room oracle surfaces such a gap only when its author meets one, after the kernel has decided it. The word itself needs the same care. It holds for the oracle's first version (`adcd186`), which was written from the specification without reading the kernel, though it already imported the item syntax and the boundary system from `src/`. The file has since been changed together with the kernel (`b17b595`, `91f6cdb`). This entry proposes a step for a change that adds or changes a rule of `spec/`: before the kernel implements the rule, an author who has not read the kernel writes it as a line of the oracle or a Lean statement, logs each case the rule does not decide as a reading of `test/oracle/AMBIGUITIES.md`, and the maintainer settles each reading in `spec/` before the kernel's change merges. Which changes need the step, and who may read clean-room, is the maintainer's choice. It is done when the step is a rule of `docs/rules/` with its Check line, or the maintainer declines it with the reason. Whichever is chosen, each place in `README.md`, `spec/`, `formal/`, `test/` and `docs/problem-classes.md` that calls the oracle clean-room then says so of its first version only, or uses a word that fits the maintained file; the ledger and the records keep the word where they describe the past.

## must-admit-corpus

**Keep a corpus of lawful refinements and entailments that the guards must admit, run on every change to `M1` or `M2`.**

**Next:** 2027-02-02
**Class:** [over-blocking](problem-classes.md#over-blocking)

`M1` has refused input that the specification means to admit three times: [`audit-m1-indirect-overblocking`](design-review.md#audit-m1-indirect-overblocking), and the field law of Case 2A and the Latin-1 fix beside a lemma that [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking) records. The ratified refinements of the worked examples are kept admitted in three places: §1's `B_all → B_1atm` by `test_quarantine_upstream_obstruction_and_selective_survival` in `test/calculus-and-quarantine.test.ts`, Case 2A of §2 by `test_m1_m2_admit_structural_singularities_and_refuse_contingent_excision` in `test/boundary-and-inquiry.test.ts`, and Case 2B's attempts by `namedRefineCases` in `test/random-refinements.ts`. This entry collects, as named cases with the maintainer's ratification of each, the refinements and entailments that must stay admitted: those of worked-examples §1 and §2, textbook laws such as the field law, and each over-blocking case a red team reports, and fails a change that refuses one. A case that the kernel refuses today, such as the field law with the law observed first, is listed with the row that holds it open and enters the check only when the maintainer decides that row. It is done when the corpus runs in `npm test` and each case in it is ratified.

## default-deny-entries

**Refuse by construction, at every public entry of the kernel, a name or a value outside the sort the specification intends.**

**Next:** 2027-02-09
**Class:** [out-of-sort-input](problem-classes.md#out-of-sort-input)

Seven rows record a public entry that accepted an input outside its sort, or threw where a refusal was due, each fixed at its own entry: [`audit-constraint-foreign-handles`](design-review.md#audit-constraint-foreign-handles), [`audit-refinement-foreign-handles`](design-review.md#audit-refinement-foreign-handles), [`audit-undeclared-boundary-references`](design-review.md#audit-undeclared-boundary-references), [`audit-reflection-level-domain`](design-review.md#audit-reflection-level-domain), [`audit-identifier-reuse`](design-review.md#audit-identifier-reuse), [`audit-cover-id-reuse`](design-review.md#audit-cover-id-reuse) and [`audit-admission-throws`](design-review.md#audit-admission-throws). A new entry starts open, since nothing refuses by default. This entry adds one test that lists every public method of `InquiryEngine` (`src/engine.ts`) and `BoundarySystem` (`src/boundary.ts`) by reflection, so that a method added later is included with no edit, and calls each with an undeclared boundary, a foreign handle, a reused identifier and a level that is not a natural number, where its parameters take one, expecting a refusal and never a throw or an acceptance. A method that takes none of them is listed in the test by name, with the reason. Two more inputs belong to the same test: an item of a kind that no constructor of `src/syntax.ts` makes, which `snapshotItem` refuses under guard `G74` at every entry that copies its items, wherever in the item it stands (before that guard, it was left out where it stood as a quantifier's domain constraint, so that the quantifier was recorded as an unconstrained one, and it ended in a `TypeError` anywhere else); and a value that is not a string where the parameter's type declares one, such as a handle or a cell that is an object whose `toString` changes between reads, which no entry turns into a string. It is done when that test runs in `npm test` and passes.

## undeclared-boundaries-refinement-control

**Make the control of `test_transitions_refuse_undeclared_boundaries` assert an outcome for `RefineBoundary`, with a universal in sort.**

**Next:** 2027-01-19
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

`test/undeclared-boundaries.test.ts` passes `RefineBoundary` the universal `and(forall("x", "B", P("x")), item)`, which is no `∀`. Its control for `⊤_B` and a boundary declared just before (`Late`) asserts only that the `Declare` is logged, no outcome of the request, and since the sort check ([CORE-15](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.5)) the request stops there with `M2-out-of-sort`: a mutant that refused a declared boundary inside a refinement's universal would leave it green. Writing the entry as `forall("x", "B", and(P("x"), item))` puts the reference inside a universal in sort, and the control then asserts the request's outcome. Beside it, the draw `forall("x", "Nowhere", P("x"))` of `test/random-refinements.ts` is refused as an undeclared boundary before the sort check runs, so no draw there reaches `M2-out-of-sort` with a declared boundary. It is done when the control asserts the outcome of a request in sort, and a mutant that refuses `⊤_B` or `Late` in a refinement's universal fails the test.

## guard-ids-behind-catch-alls

**Make a wrong guard ID at a site that a catch-all catch reaches fail a test.**

**Next:** 2027-02-02
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

A refusal names its guard through the guard helpers of `src/guards.ts`, which throw a `GuardFault` for an ID outside `GUARD_IDS`. A guard site whose call is reached only through a catch that takes every error swallows that fault: `isDefinedNonEmptyBoundary` in `src/deduction.ts` and `#isDefinedNonEmptyBoundary` in `src/engine.ts` return `false`, `#revocation` in `src/engine.ts` skips the covers it cannot judge or returns the error's message, and `#refusalOf` turns any error that is not a `GuardError` into the refusal `G54` with the code `evaluation-error`. A mutant that changes the guard ID at such a site can then survive, unless a test asserts the exact refusal that site gives. This entry lists the guard sites each of these catches reaches, and for each either narrows the catch to the errors it means, so that a `GuardFault` propagates, or adds a test that asserts the site's guard ID. It is done when every guard site behind these catches is killed by a test under an ID mutant, in the mutation runs of [`mutation-runs`](rules/mutation-runs.md).

## request-identity-role-order

**Make the kernel and Lean agree on when two records of a refinement are the same request, whatever the order of an atom's roles.**

**Next:** 2027-02-02
**Class:** [presentation-dependence](problem-classes.md#presentation-dependence)

The standing verdict of a recorded refinement `r` is read on `Σ ∖ r` ([CORE-16](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.6)), which erases `r`'s records, and the same request recorded twice is erased once. Both find the same request up to the names of bound variables, but the kernel's key takes an atom's roles in any order, as an atom is role-indexed (`core.md` §1 item 1; [`audit-item-key-role-order`](design-review.md#audit-item-key-role-order)); Lean's locally nameless record keeps the order the roles were written in. Two records that differ only in role order are then one request to the kernel and two to Lean. `test/formal/lean-pi.ts` keeps such states out of the standing and provenance comparisons and counts them under the gap `roles` of `requestIdentityGap`, with no occurrence so far; its comment leaves which reading CORE-16 means open. It is done when Lean's request identity ignores role order and the gap `roles` is removed from the comparison, or, if CORE-16 means the order-sensitive reading, the maintainer decides that, and the kernel follows it.

## record-theorem-chaining

**Refuse at `recordTheorem` a theorem whose premises its boundary does not reach, as Lean refuses such a state.**

**Next:** 2027-01-19
**Class:** [out-of-sort-input](problem-classes.md#out-of-sort-input)

`recordTheorem` in `src/engine.ts` records an externally verified theorem and trusts its caller: it checks the theorem's boundary, its identifier, the base observations and grounds it names and the covers it requires, but not that each premise, a named base observation or a required ground, lies on a boundary that a climb from the theorem's boundary through the covers it names reaches. Lean's `RecordedTheorem.chained` (`formal/ULFormal/Pi/Program.lean`) states that condition, and `checkState` refuses a state with an unchained theorem. The kernel and Lean therefore disagree on which states are valid, through an entry the kernel trusts: a theorem recorded as given on a boundary its ground does not lie below is admitted by the kernel and refused by Lean, which is how `lean-pi` failed on one seed before the generator kept such theorems out. MT-4's proof in [`metatheory.md` §3](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability) takes every recorded theorem to be chained, on the ground that a theorem recorded from an admitted derivation is; a theorem recorded directly carries that premise only on its caller's word. This is not [`audit-undeclared-boundary-references`](design-review.md#audit-undeclared-boundary-references), which refuses names outside `𝔅(Σ)`, nor [`audit-admission-throws`](design-review.md#audit-admission-throws), which turns throws into refusals; it belongs with the other entries of [`default-deny-entries`](#default-deny-entries). Who may call `recordTheorem` at all is the question of the authority model, which [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) answers for its facade; the gap here does not rest on it, since any caller of the bare `InquiryEngine` can pass an unchained theorem. It is done when `recordTheorem` refuses an unchained theorem with a guard of its own, a test asserts the refusal, and `lean-pi` compares the two on such a request.

## local-verify-memory

**Let `npm run verify` run on a laptop with little memory.**

**Next:** 2027-02-09
**Class:** none (not a defect: repository tooling)

`npm test` runs `node --test`, which starts one test process per core, and on a laptop with little memory the literal `npm run verify` runs out of memory; sessions have run its steps one by one, with `--test-concurrency` lowered. This entry sets a test concurrency that fits, either a fixed one in the `test` script or one read from the environment, with the default kept for the runners, and says in `README.md` how to run the checks locally. It is done when `npm run verify` completes locally on such a laptop with no step run by hand, and the runners' time is no worse.

## lean-pi-later-large-cases

**Run on a runner the refinement cases with later transitions that `lean-pi` skips past its rule bound.**

**Next:** 2027-01-19
**Class:** [differential-blind-spot](problem-classes.md#differential-blind-spot)

`test/formal/lean-pi.ts` runs a random refinement case with later transitions only if every state it passes through has at most `UL_PI_LATER_MAX_RULES` ground rules by the oracle's count, 3000 by default, so that the step stays within the time limit of `formal.yml`: Lean's alternating fixpoint costs more than linearly in the rules, and the largest cases, up to fifteen thousand rules, took most of the suite's time. On the commit that set the bound, 31 of the 82 seeds ran, in 128.5 seconds, and 51 were skipped; a seed replayed with `UL_FUZZ_SEED` always runs. The Lean model and the kernel are therefore compared after later transitions only on small states. The other suites are not bounded this way. This entry adds a runner job, dispatchable or scheduled, with a long timeout such as the 120 minutes of `fuzz.yml`, that builds `pieval` and runs `lean-pi` with the bound lifted. The job changes `.github/`, so it is a pull request of its own under [`ci-checks`](rules/ci-checks.md). It is done when such a job has run every seed of the suite with no case skipped and its result is recorded here or in the ledger.

## standing-list-freeze

**Freeze the standing obligation lists a stage snapshot caches, as the request snapshot freezes what it copies.**

**Next:** 2027-01-19
**Class:** [guard-bypass-by-route](problem-classes.md#guard-bypass-by-route)

`#standing` in `src/engine.ts` caches each record's standing obligations and returns the cached array itself; `standingObligations` and the `standing` field of each narrowing provenance entry hand that array to the caller. The types mark it readonly, but the array is not frozen, so a caller that ignores the types can push into it and change what every later read of the same snapshot returns, a route around the guards that compute it. Freezing the array where `#standing` stores it closes the route.

It is done when the cached array is frozen and a test fails if the freeze is removed.

## status-outside-universe

**Make a read of an item outside `U(Σ, Q)` tell itself apart from a slot with no record.**

**Next:** 2027-02-09
**Class:** [spec-underspecified](problem-classes.md#spec-underspecified)

`EvaluationSnapshot.localStatus` in `src/engine.ts` returns `Open` for an item that is neither tracked nor queried, and item 14 gives such an item no slot at all. Since a refinement tracks nothing ([CORE-18](../spec/core.md#5-evaluation-program.2)), a caller of the bare engine that asks for the refined universal without querying it reads `Open` where the queried slot is `Excluded`. The facade queries the item it is asked for, so its answers are not affected. A trial that made the read throw failed 19 tests that read items on purpose this way. It is done when the read of such an item throws or returns a value of its own, or the specification says that `Open` covers it, with a bound test either way.

## link-completeness-theorem

**Prove in Lean that the links of CORE-22 are all the ways a criterion can yield the narrowed claim, or state the derivation they miss.**

**Next:** 2027-03-09
**Class:** [statement-overclaims](problem-classes.md#statement-overclaims)

`M1` (i) refuses a criterion from which a path of links leads to the claim ([CORE-22](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.9)). That a derivation of the claim that uses `+δ(h)` always gives such a path is argued premise by premise and tested, not proved. The theorem would say: for a derivation in `Π(Σ)` with `+δ(h)` added on some boundary, each step either keeps the literals of its premises or follows a link of CORE-22, and a reflection whose value `+δ(h)` changed judges a literal that `δ` touches. It leaves out what `+δ(h)` takes away on a boundary through `obs`, the one negative premise, which CORE-22 item 5 states as a limit: for that part its form is a derivation whose premises are followed down to `+δ(h)`, not a comparison of two states. It is done when the theorem is in `formal/` with an example, or CORE-22 names the derivation that the links miss.

## revision-on-target

**Say whether a `Live -δ(v)` on the target, for a handle the narrowing kept, gives the revision obligation of `M1` (iv).**

**Next:** 2027-02-09
**Class:** [guard-bypass-by-route](problem-classes.md#guard-bypass-by-route)

`M1` (iii) and (iv) read `Live -δ(v)` on the refined boundary `B`. An observation `-δ(v)` on the target `B'`, where the narrowed claim is read, reaches `B` by no rule, so a kept handle that the criterion excludes on `B'` itself blocks no request and leaves no obligation. The admitted request lets the facade close the slot, and the narrowed claim is then `Grounded` over that handle. Reading `B'` as well refused none of the 750 requests that the test suite admitted when this was written. It is done when the obligation reads the target too, with MT-7 (5) and its Lean statement, or the specification says why only `B` counts, with a bound test either way.

## undecided-disjunct-in-criterion

**Say whether a criterion may answer an observed exclusion with a disjunct that is only undecided.**

**Next:** 2027-03-09
**Class:** [guard-bypass-by-route](problem-classes.md#guard-bypass-by-route)

`M1` (iii) refuses a criterion when it reads `Live -δ(v)` for a kept handle `v`. With `-Marked(v)` observed, `Marked(x)` is refused as `M1-unwitnessed-proxy`, and `Marked(x) ∨ (Z(x) ∧ ~Z(x))` is admitted when nothing is recorded of `Z`: `-δ(v)` would need an exclusion of both disjuncts. The admitted request lets the facade close the slot, and the narrowed claim is then `Grounded` over `v`; the choice of the criterion is the refiner's (MT-7, Formal Horizon Corollary (b)). It is done when that corollary names the case, or `M1` (iii) asks for more than the absence of a `Live` exclusion, with a bound test either way.

## closed-stage-chain-cost

**Bound what a request costs when many laws each read a further closed stage, or state that no bound holds.**

**Next:** 2027-03-16
**Class:** [unbounded-input-cost](problem-classes.md#unbounded-input-cost)

For each reflection of a stage that has closed, `M1` (i) reads the links of that stage ([CORE-22](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.9) item 3), and reading them evaluates that stage. With `k` laws that each read a further closed stage, the time of a request about doubles with each one, as it did before CORE-22, because the evaluator reads the earlier stages again for each later one. At `k` = 12 one request took 19.8 s on the prototype of CORE-22 and 6.7 s on the kernel before it, and 8.8 s with the reachable set of each stage kept for the length of the request. It is done when the evaluator reads each closed stage once in an evaluation and the reachable sets are kept, with a test that bounds the growth in `k`, or `README.md` states that no bound holds.

## mutation-equivalence-evidence

**Make each `mutation-equivalent` comment name its evidence, and have review ask for a run of each.**

**Next:** 2027-02-02
**Class:** [wrong-decision-premise](problem-classes.md#wrong-decision-premise)

A `mutation-equivalent` comment ([`precise-equivalence-comments`](rules/mutation-runs.md#precise-equivalence-comments)) turns a surviving mutant into `Ignored`, and the report fails only when a test later kills it; nothing checks that its reason holds when it is written. The fix round of the change that introduced standing admissibility found nine of the thirty-three comments one commit had added false, 27 per cent: five on the filter of the standing replay, three on the separators of the boundary guards' messages, and one on the spelling a refinement's tracking keeps. Each was found by running the mutant, and each had a scenario that changed a verdict, a list or a refusal message.

The comments already on `main` were written the same way. On 2026-12-20, `git grep -c -i "mutation-equivalent\|Stryker disable" origin/main -- src`, with `origin/main` at `61b9c32`, counted 402 lines that hold one: 239 in `src/engine.ts`, 76 in `src/boundary.ts`, 38 in `src/deduction.ts`, 29 in `src/specializations.ts` and 20 in `src/syntax.ts`. If the same share of them is false, about a hundred mutants are hidden from the report. They are not fixed one by one here.

The first step, before the design below: a job on a GitHub runner applies each suppressed mutant to a copy of the kernel in turn and compares that kernel's output with the unmutated kernel's, over the property generators and the order seeds. This is a differential, not a run of the test suite, which by definition does not kill these mutants: any difference in a verdict, a list or a message marks the comment false. The job reports the false comments by file and line, and its count of them sizes the work that follows.

The fix to design after that: each comment names its evidence, either a test that shows the mutant unreachable or changes nothing observable, or an argument that a reviewer has checked, and review asks for a run of each mutant on a scratch copy before the comment lands. It is done when the differential has run over every comment on `main`, the false ones are removed or replaced by tests, the rule of `mutation-runs` asks for that evidence, review applies it, and the comments in force name theirs.

## refine-docstring-alpha-key

**Correct the docstring of `Refinement.sameRequest`, which says the kernel's key tells α-variants apart.**

**Next:** 2027-01-19
**Class:** [stale-text](problem-classes.md#stale-text)

The docstring of `Refinement.sameRequest` in `formal/ULFormal/Pi/Refine.lean` says that Lean cannot tell α-variants apart, which the kernel's key does, and that this is the one definition a key up to α-renaming would change. The kernel's key is now up to α-renaming (`alphaKey`), so the kernel and Lean find the same request up to the names of bound variables, and they differ only in the order of an atom's roles ([`request-identity-role-order`](#request-identity-role-order)). The docstring is fixed in a later pull request, since the record [`2026-12-18-standing-admissibility`](records/2026-12-18-standing-admissibility.md) checked that no commit of pull request #111 after its Lean proof changes `formal/`.

It is done when the docstring states what the kernel's key and Lean's equality each find to be one request.

## derivation-entry-unknown-proof-kind

**Refuse, instead of throwing a `TypeError`, a proof given to `verifyDerivation` or `admitVerifiedDerivation` that is not a proof node, or a proof node that holds an item outside its type.**

**Next:** 2027-02-09
**Class:** [out-of-sort-input](problem-classes.md#out-of-sort-input)

`verifyDerivation` and `admitVerifiedDerivation` in `src/deduction.ts` throw `TypeError: Cannot read properties of undefined (reading 'ok')` on a proof that is a number, a string, a boolean, an empty object or an object whose `kind` names no rule, and `Cannot convert undefined or null to object` on `null`, where a typed refusal is due. A proof node that holds an item outside its type, such as an atom without roles, can end in a `TypeError` too. A proof is external input that may come from JSON, so its shape is checked at run time. The facade `GovernedInquiry` of [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) relays the throw of its `recordTheorem` as a fresh error and records no step, so no state changes, but the caller gets a crash instead of a refusal. The test of [`default-deny-entries`](#default-deny-entries) lists the methods of `InquiryEngine` and `BoundarySystem`, and these two are free functions, so it does not reach them. The work on the facade of the authority model found it and rated it low. It is done when each of these proofs is refused with a guard and a reason, and a test asserts each refusal, through both functions and through the facade.

## facade-entry-out-of-sort-shapes

**Refuse, at the handle methods and the constructor of the facade, an argument whose shape is outside the sort its type declares.**

**Next:** 2027-02-09
**Class:** [out-of-sort-input](problem-classes.md#out-of-sort-input)

The facade `GovernedInquiry` of [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) checks that an argument is plain data, and not that it has the shape its type declares. The review of its pull request found, by a probe: `declareRefinementTarget("T3", "R", "0")` is accepted, since the list of excluded ids is read by iterating the string's characters, so `"01"` would leave out both `0` and `1`; `declareRefinementTarget("T4", "R", [5])` is accepted; `new GovernedInquiry({ boundaries: [{ id: 5 }] })` is accepted; `new GovernedInquiry({ boundaries: [null] })` throws a raw `TypeError` with no guard; and `refineBoundary(null)` throws a raw `Error` with no guard. The declares are the registrar's, a trusted role, and `refineBoundary(null)` changes no state, so the review rated it low. The plain-data entry of the facade (CORE-21 item 2) does not catch these, since a string and a number are primitives, and the reflection test of [`default-deny-entries`](#default-deny-entries) lists only the methods of `InquiryEngine` and `BoundarySystem`. The design of the facade's plain-data entry and its reviews found more by probes: `closeSlot("T", null)` throws a raw `Error`, an object such as `{ toString: 1 }` passed where `closeDomain` or `closeSlot` takes a boundary id throws a raw `TypeError` from the conversion of a property key, a method of `GovernedInquiry` called with another `this` throws a raw `TypeError` or `Error` from a private-field check, and `declareBoundary` with `kept: {}`, or with a `Date` whose prototype was reset (copied to `{}`), throws a raw `TypeError` "ids is not iterable" from `idsOf`, while `kept: "ab"` is iterated character by character and accepted; none runs party code, and each is plain data or no argument at all, so the plain-data entry does not refuse them. It is done when the facade's handle methods and its constructor refuse each of these with a guard and a reason, for example by extending `default-deny-entries` to the facade, and a test asserts each refusal.

## bottom-parent-order

**Make the guard that refuses a definition under `⊥_B` and a boundary declared disjoint from it independent of the order of its parents.**

**Next:** 2027-02-16
**Class:** [presentation-dependence](problem-classes.md#presentation-dependence)

After `defineBoundary("b")` and `declareDisjoint("b", "⊥_B")`, which stores the pair, `defineBoundary("W", { parents: ["b", "⊥_B"] })` is refused with G27, under disjoint parents, while `parents: ["⊥_B", "b"]` is refused with G50: the loop over the parents of `defineBoundary` reads the up-set of `⊥_B` as a later parent before it reaches the G50 check for it. Both orders are refused, so no state goes wrong; what changes with the order of parents in one request is the guard. Found by the review of the design of [`2026-12-20-disjoint-pairs-read-unordered`](records/2026-12-20-disjoint-pairs-read-unordered.md); it predates that change, and the order-reversing renaming of its property test keeps the order of parents and stores no pair with `⊥_B`.

It is done when a definition whose parents hold `⊥_B` is refused with the same guard whatever the order of its parents, for example by checking every parent for `⊥_B` before any pair of them, with a test that asserts it for both orders. Its pull request checks that the test 'a ⊥_B meet with ⊥_B stores no disjoint pair' still kills the mutants of the two comparisons of the pair with `⊥_B` in `defineMeet`, which it tells apart by the guard that changes here. If that change leaves no way to tell them apart, it gives each a precise equivalence comment with that reason, or removes the condition.

## conventional-commits-fix-type

**List the type `fix:` in the rule `conventional-commits`, which `main` uses and the rule leaves out.**

**Next:** 2027-02-16
**Class:** [stale-text](problem-classes.md#stale-text)

The rule [`conventional-commits`](rules/agent-conduct.md#conventional-commits) lists the types `meta:`, `docs:`, `spec:`, `feat:`, `test:` and `chore:`, and the commits `4b6a6ef`, `b37bb6c`, `9959cc9` and `fa9b0ef` on `main` use `fix:`, which it does not list. Found by the review of the design of [`2026-12-20-disjoint-pairs-read-unordered`](records/2026-12-20-disjoint-pairs-read-unordered.md). It is done when the rule lists `fix:` and what it covers, through the code-owner approval of `docs/rules/`, or says that the types it lists are the only ones.

## slot-report-test-name

**Rename the order-agreement test whose name says "slot closure" for the closure of the slot report.**

**Next:** 2027-02-23
**Class:** [spec-underspecified](problem-classes.md#spec-underspecified)

`test_named_cases_keep_the_order_agreement_the_replay_invariant_and_the_slot_closure`, bound at `spec/metatheory.md:354` and defined in `test/order-agreement.test.ts`, uses "slot closure" for the closure of CORE-20's slot report. Since [`2026-12-21-slot-closure`](records/2026-12-21-slot-closure.md), "slot closure" also names the transition `CloseSlot(D, u)`, so a bound name carries two meanings. Done when the test and its binding use a name that does not say "slot closure".

## assert-count-symbol-prefix

**Bind a Lean theorem by its whole name, never by a prefix of another's.**

**Next:** 2027-02-23
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

`@assert-count` matches a substring, so a new name that extends a bound one (as `nonvacuous_premise_free_slot` extends `nonvacuous_premise_free`) makes the old binding vacuous without failing anything. Done when a check that `npm run verify` runs fails for any `@assert-count` on `formal/` whose symbol matches more than one declaration, or every such directive carries `word="true"`.

## differential-slot-closure-lifecycle

**Compare a withdrawn and an invalidated slot closure in the kernel–oracle differential.**

**Next:** 2027-02-23
**Class:** [differential-blind-spot](problem-classes.md#differential-blind-spot)

`test/differential-states.ts` draws the slot closure last, so `npm test` never compares a slot closure that a later `Withdraw` removed or a `Declare` invalidated. Done when a profile draws slot closures before `declareLater` and withdrawal, and the generator tracks invalidation by `Dom(D)`'s handle set, as `RefineWorld.closedSlots()` does.

## cite-line-numbers

**Cite a line of `spec/` by an anchor, not by its number.**

**Next:** 2027-02-23
**Class:** [stale-text](problem-classes.md#stale-text)

The guard comments of `src/guards.ts` cite `core:N`, and each insertion above shifts them. Pull request #118 moved core:192, :229, :250, :252, :254, :255, :287 and :343; pull request #119 moved all but core:192 two lines further. Done when each citation names an anchor or a heading, or a check fails when the cited line's text changes.

## facade-refusal-vm-throw-row

**Send a value that a party threw into the facade's entry catch, in a test.**

**Next:** 2027-03-02
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

`test_a_refusal_reads_nothing_a_party_threw` in `test/governed-entry.test.ts` sends a getter, which the plain-data walk of [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 2 never runs, and a recording Proxy, which it refuses before any trap. So no value a party threw ever reaches `entry`'s `catch`, and a regression to a catch that reads the thrown value would stay green. The global of a `node:vm` context made from a Proxy, its prototype reset, does reach it: when its `ownKeys` trap throws a recording Proxy, the throw leaves the walk, `entry` gives `G66` with the fixed text, and the recording Proxy counts 0 traps (probed in a container by the design of the facade's plain-data entry). Found by the coordinator's review of that design. It is done when the test has that row, asserting `G66`, the fixed text and 0 recording traps.

## handle-method-arity-check

**Check that no handle method of the facade reads an argument past its declared ones.**

**Next:** 2027-03-02
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

`test/governed.test.ts` (line 638 at `a0095fb`, now `test_a_proxy_or_a_function_argument_is_refused_and_changes_nothing` and `test_a_refusal_reads_nothing_a_party_threw` in `test/governed-entry.test.ts`) takes a handle method's arity from its `.length`, which stops counting at a default or a rest parameter, so a handle method that gained `b = x` or `...rest` could read an argument the check never sends. The design of the facade's plain-data entry covers its new table `FACADE_ENTRIES` with a comment on defaults and rest parameters and a call with one extra argument, but not the handle methods. Found by the coordinator's review of that design. It is done when the handle methods carry the same comment, and a test calls each `CASES` method with one extra argument, a recording Proxy, and asserts 0 traps and the same result as without it.

## facade-refusal-string-only

**Let a facade refusal interpolate a caller's value only when it is a string.**

**Next:** 2027-03-09
**Class:** [out-of-sort-input](problem-classes.md#out-of-sort-input)

`G65` (`src/governed.ts:239` at `a0095fb`) and `G70` (`:250`, `:255`, `:267` at `a0095fb`) interpolate a boundary id as `${d}`, which converts caller data: `{ a: 1 }` reads as "[object Object]", and `["T"]` reads as `T`, the same conversion to a property key that `this.#targets[d]` does. A probe found no state change and no party code run: `closeDomain(["T"], …)` gives `G65` naming the refinement target "T", `closeSlot(["T"], …)` and `closeSlot(["V"], …)` give `G70` naming `T` and `V`, and `closeDomain(["U"], …)` reaches the kernel, whose `G01` says 'Unknown boundary "U".'; all the same on `main` and through the plain-data walk. Found by the coordinator's review of the design of the facade's plain-data entry, which makes `G64` interpolate only a string. It is done when each facade refusal that interpolates a caller's value does so only when `typeof` gives `"string"`, with a fixed text otherwise, and a test asserts the fixed text for an array id and an object id at each site. A kernel message such as `G01` still renders the id, since the facade passes a non-string id on; refusing that id is `facade-entry-out-of-sort-shapes`.

## cover-closure-size

**Bound the number of covers in the closure of the covers, or state that no bound holds.**

**Next:** 2027-03-16
**Class:** [unbounded-input-cost](problem-classes.md#unbounded-input-cost)

`BoundarySystem.witnessedCoversOf` (`src/boundary.ts`) answers from the closure of the verified covers under Identity, Meet-Stability and Transitivity. Guard `G53` refuses a cover of more than 16 cells, but nothing bounds the number of covers. A boundary covered by n cells, each covered by two parts, has 2^n + 1 covers in the closure, so each further covered cell about doubles them: 17 at four cells and 257 at eight. A further level of covers about squares them: where every cover has two cells, the boundary at the top has 2, 5, 26 and 677 covers at one to four levels. Both stop there: at nine such cells, and at five levels, a composed cover has more than 16 cells and `G53` refuses the closure. Covers of one cell are not stopped: ten cells, each covered by one part, give 1025 covers, and four cells, each at the head of a chain of seven one-cell covers, give 4097. The registry builds the closure once until it changes, so an evaluation builds it once, but that one build grows with the number of covers. The first question to answer is whether the composed covers add anything, since gluing is itself repeated to a fixed point. That they add nothing is an idea from reading the code, and it is untested. It is done when the closure no longer holds covers that add nothing, with a test that bounds its growth in the number of covered cells and of levels, or `README.md` states that no bound holds.

## item-key-atom-quadratic

**Key an atom in one sorted pass over its roles.**

**Next:** 2027-03-09
**Class:** [unbounded-input-cost](problem-classes.md#unbounded-input-cost)

`itemKey`'s atom case (`src/syntax.ts:280–296` at `a0095fb`) collects the distinct role names and then filters `item.roles` once per name, so an atom of R distinct roles costs time quadratic in R. An observation that passes its first checks keys its item (`src/engine.ts:2108` and `2113`): in `G05`'s message when the item names a handle outside the boundary, and as the key it stores otherwise, so a call that `G05` refuses pays it too. An atom of 57,712 distinct roles, which the facade admits (within CORE-21 item 2's bound of 2^20 objects, keys and characters), takes about 11.5 seconds in one `itemKey` call on one CPU, and about four times that on the kernel's frozen snapshot of it: one `observePositive` of an atom of 54,826 roles took 92 seconds through the facade (probed in a container by the design of the facade's plain-data entry). `alphaKey` on the same atom takes milliseconds. Found by the coordinator's verification of that design. It is done when the atom key is built from one sorted pass over the `(role, handle)` pairs, in time O(R log R), with the same text as today, and a test pins the key of an atom with repeated and distinct roles.

## deep-item-evaluation-cost

**Bound the cost of evaluating an item that the facade admits.**

**Next:** 2027-02-23
**Class:** [unbounded-input-cost](problem-classes.md#unbounded-input-cost)

An observer can record an item nested 1000 deep through the facade, which admits up to 1024 levels ([CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 2), and `evaluate().localStatus` on such an item did not finish in 140 seconds on the maintainer's laptop. Found while sizing the facade's depth bound, outside that design's scope. Its size matters as much as its depth: an item that shares an object, `s = { a: s, b: s }` nested d deep, is d + 1 objects whose expanded tree has 2^d leaves, and the kernel's `snapshotItem`, `itemKey` and `alphaKey` expand it, so an item of 23 objects ends the process (found by the coordinator's review of the same design). CORE-21 item 2 bounds an argument's expanded tree at 2^20 objects, keys and characters, so what stays open is the cost per unit of that size, as the chain 1000 deep shows. The cost per unit is not constant before evaluation either: an observation keys its item before any evaluation, and an atom of 57,712 distinct roles, which the facade admits, takes about 11.5 seconds in one `itemKey` call, since its atom case is quadratic in distinct roles; that key path is [`item-key-atom-quadratic`](#item-key-atom-quadratic), and this todo keeps the cost of evaluation. It is done when the cost of evaluating an admitted item is measured against its expanded tree size, its objects, own keys of plain objects, array elements, and characters (UTF-16 code units) of those keys and of strings, with each shared object counted at each place it occurs, and against its depth, and either a bound that CORE-21 states keeps it within a stated time, or the specification says that no such bound holds.

## rights-tables-frozen

**Freeze the kernel's rights tables at load.**

**Next:** 2027-03-02
**Class:** [statement-overclaims](problem-classes.md#statement-overclaims)

`ROLES`, `RIGHTS`, `GATING`, `METHOD_KINDS` and `HANDLE_METHODS` in `src/rights.ts` are mutable, and the facade reads them when it builds a handle and on each call, so party code that shares the process ([CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 4) can widen a role: after `RIGHTS.retract.push("observer")` an observer's handle has `retract`. Item 2's "a capability handle that has exactly the methods of its roles" then overclaims. Found by the review of the design of the facade's plain-data entry, outside that design's scope. It is done when each of the five tables, and each array inside one, is frozen when the module loads, a test asserts `Object.isFrozen` on every one of them and that a push into a role list throws, and item 4 says that the kernel's own tables are frozen at load.

## class-tags-list-growth

**Hold the list of entries written before the class check to what was there when the rule came in.**

**Next:** 2027-03-01
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

`WRITTEN_BEFORE` of `scripts/class-tags.ts` is meant only to shrink, but for todos and ledger rows only the code owner and review hold that: a pull request that the code owner approves can add a slug and title or a key to it and re-pin it in the same change. The check refuses only a listed record dated on or after 2026-12-15, and the re-derivation from `8374f09` covered only the pull request that added the check. `docs/problem-classes.md` is not code-owned either, so a pull request can add a broad class and tag new entries with it. Done when a check run on each pull request refuses a list that gains an entry over the list at the pull request's base, and the register needs the code owner, or a record decides that the code owner and review alone hold both.

## records-folder-real

**Hold `docs/records` as one real folder, so that no record sits beside it unread.**

**Next:** 2027-03-01
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

The class check of `scripts/class-tags.ts` reads `docs/records/` with `readdirSync`. A Linux tree can hold `docs/Records/2026-12-22-x.md` beside it: the check on Linux does not read it, the CODEOWNERS line `/docs/records/` does not match it, and a Windows checkout merges the two folders. A symlinked `docs/records` is followed. Done when the check holds by `lstat` that `docs/records` is a directory, and reports `record-name` for each entry of `docs/` whose name equals `records` in another case.

## class-check-lines-after-blank

**Make each todo's next-date line and each class's definition line follow a blank line, so that no line the class check reads is hidden on the page.**

**Next:** 2027-03-01
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

The class check of `scripts/class-tags.ts` reads a todo's next-date and class lines, and a class's bold definition line in `docs/problem-classes.md`, by their text, but CommonMark lets the title or label of a link reference definition run across lines: a line `[h]: /u "` above them and a line `"` below hide them from the GitHub page, and the check passes them. The footnote form of the same hiding is closed, since the check refuses a line that starts a footnote definition. All 68 next-date lines and all 17 definition lines at `a0095fb` follow a blank line, which no title, label or lazy line crosses. Done when `todo-form` refuses a next-date line, and `register-form` a definition line, whose line above is not blank, and a test plants the title that runs across lines in each file.

## size-bound-short-form

**Say the facade's size bound in CORE-21's unit wherever the short form stands.**

**Next:** 2027-03-01
**Class:** [stale-text](problem-classes.md#stale-text)

[CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 2 counts an argument's size in plain-object keys, array elements and UTF-16 code units (`7409a6c`), but the short form "objects, keys and characters" still stands in the fixed reason `TOO_LARGE` (`src/plain-data.ts:44`), in `ENTRY_REFUSAL` (`src/governed.ts:78–81`), in the texts that pin them (`R_SIZE` at `test/plain-data.test.ts:24`, and `test/governed-world.ts:165`), and in the todos `item-key-atom-quadratic` and `deep-item-evaluation-cost`. Read loosely it is a fair abbreviation, but it names neither array elements nor code units. Found in the verification round of #119. The record `2026-12-21-facade-plain-data-entry` uses the short form too, at its line 58; that line is ratified and stays as written, so this todo covers the code, the tests and `docs/todo.md` only. Done when those texts give the bound in CORE-21's unit, or name the item that does, and the tests pin the new texts.

## undetectable-comment-addons

**Name native addons in the equivalence comment of the plain-data walk's `undefined` case.**

**Next:** 2027-03-01
**Class:** [stale-text](problem-classes.md#stale-text)

The comment at `src/plain-data.ts:79` marks a mutant of the walk's `case "undefined"` equivalent because the only value it differs on is an undetectable host object, "which Node makes only through V8's %GetUndetectable natives syntax". A native addon can make one too, with `ObjectTemplate::MarkAsUndetectable`. The equivalence still holds, since [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 4 excludes native addons, but the comment's reason leaves them out. Found in the verification round of #119. Done when the comment gives both, for example "Node itself makes one only through %GetUndetectable; a native addon, which CORE-21 item 4 excludes, can too."

## governed-test-header-stale

**Point the header of `test/governed.test.ts` at the file that now holds the per-method tests.**

**Next:** 2027-03-01
**Class:** [stale-text](problem-classes.md#stale-text)

The header comment of `test/governed.test.ts` (lines 1–10) says that no getter runs, no trap of a Proxy runs and no argument or returned object stays shared with the kernel, "which the per-method tests below show against a control run". The per-method tests of getters and Proxies now live in `test/governed-entry.test.ts`, as the pointer comment at line 487 says; what stays in this file is `test_only_plain_data_crosses_in`, which covers the `NOT_PLAIN` reasons per member and per role. Found in the verification round of #119. The header is ratified text, so its fix goes to Norman as a Before/After and lands only as he ratifies it. Done when the header names where each of its claims is shown, in the text Norman ratified.

## class-check-line-pattern-cost

**Make the heading patterns of the class check run in time linear in a line's length.**

**Next:** 2027-03-01
**Class:** [unbounded-input-cost](problem-classes.md#unbounded-input-cost)

`ATX` and `NESTED` of `scripts/class-tags.ts` (lines 41 and 43), which `test/register-headings.test.ts` imports too, backtrack polynomially on a long line. They predate the class check, which took them over from `test/register-headings.test.ts`, and CodeQL's `js/redos` query, which reports only exponential cases, does not flag them. `ATX` is cubic on `#`, a run of spaces and then a lone CR, U+2028 or U+2029, which `.` does not match: on 2026-12-21, on the maintainer's laptop, it took 0.19 s at 1,000 spaces, 1.5 s at 2,000 and 5.0 s at 3,000, about three minutes at 10,000 by that growth. The todo and register readers reach it, since a line that `unseen()` refuses goes on to `ATX` (lines 393–396 and 566–569): one todo line with 2,000 such spaces took the whole check 1.9 s, against 0.03 s without it. `ATX` is quadratic when it matches `# a`, a run of spaces and `b`, 0.55 s at 32,000 spaces, and `NESTED` is quadratic on a run of spaces and then `x`, 0.31 s at 16,000 and 1.2 s at 32,000. Merged text is reviewed, and a pull request's CI runs its author's own code anyway, so the risk is low, but the guard test that follows `MARKERS` in `test/class-tags.test.ts` reads only a line of list markers, and 16,000 spaces and then `x`, which the todo reader does not refuse, took the whole check 0.49 s. The second code review of #120 gave a linear form of each, found equal to the pattern it replaces over 12.1 million strings of up to 9 characters for `ATX` and 19.2 million of up to 8 for `NESTED`, and under 2 ms at 200,000 characters: `/^ {0,3}#{1,6}(?:[ \t][^\n\r\u2028\u2029]*)?$/` where `ATX` only tests a line, and `/^(?: {4}|\t|[ \t]*>|[ \t]*(?:[-*+]|[0-9]{1,9}[.)])[ \t])(?=([ \t>]*))\1(?:(?:[-*+]|[0-9]{1,9}[.)])[ \t]+)?#{1,6}(?:[ \t]|$)/` for `NESTED`, whose run of blanks and `>` can be taken whole, since the token after it is a list marker or `#`, neither of which it holds. `test/register-headings.test.ts:96` still needs the captures of `ATX`. Done when `ATX` and `NESTED`, and any pattern that replaces them in `scripts/class-tags.ts` or `test/register-headings.test.ts`, run in time linear in a line's length, and a test reads each of the three lines above, at 100,000 characters, in each reader that applies them, under a time limit as `class-check-guard-test-timeout` asks of the guard test.

## class-check-guard-test-timeout

**Make the class check's guard test of long lines fail when a read takes too long, rather than pass or hang.**

**Next:** 2027-03-01
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

The test "a long run of list markers and spaces is read at once in a todo, the register and a record" of `test/class-tags.test.ts` says "at once" but measures no time: it holds only that the three reads of its long line end without a finding. A line pattern that takes a minute on that line passes it, and one that backtracks for hours does not fail it but hangs it, since a regular expression runs synchronously and neither `node:test` nor a timer in the same process can stop it. The verify jobs of `.github/workflows/verify.yml` set no `timeout-minutes`, so GitHub's default of 360 minutes would end them. In #120's own mutation run, the hand mutant M59, which brought back the pattern that CodeQL flagged, was killed only by the runner's limit of 60 seconds a mutant. Done when the three reads run in a child process with a time limit of a few seconds, so that the test fails, naming the reader, when a read runs past it, or a record decides that a short `timeout-minutes` on the jobs that run the test is enough, and those jobs set it.

## class-check-refused-class-family

**Pin by a test that a refused class heading of the register leaves its family open.**

**Next:** 2027-03-01
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

The register reader of `scripts/class-tags.ts` ends the family above a refused `#` or `##` heading but not above a refused heading of three to six marks (line 584), since on GitHub a `###` heading stays under its family. No test holds the second half: with line 584 made to end the family after every refused heading, all 112 tests of `test/class-tags.test.ts` still pass on 2026-12-21. That change fails closed, adding a finding on each valid class that follows a refused `###` heading in its family, but the reason the comment above line 584 gives is not tested. Found in the second code review of #120. Done when a test puts `### Bad_Slug` and then a valid class in one family, and finds the first heading refused and the second accepted.

## spec-graph-installed-message-test

**Hold by tests how the `installed` finding of `spec-graph-certified` names an installed version that is not the certified one.**

**Next:** 2027-03-01
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

Since #122, the `installed` finding of `certificationFindings` in `scripts/register-form.ts` (lines 882–884) names a version that is a string quoted and escaped once, and any other value by its JSON, escaped, or as `undefined` when the installed `package.json` holds no `version`. Every installed version that reaches line 883 in `test/register-form.test.ts` is `"9.8.8"` or `"9.8.7"`, which prints the same by either branch, and `test/release-gate.test.ts` reaches it with none; the other versions the tests install equal the certified one and never reach it. So five mutants of line 883 pass both files on 2026-12-22: the string branch put back to `escaped(String(JSON.stringify(version)))`; the other branch replaced by `` `"${escaped(String(version))}"` ``, which names a missing version `"undefined"`; `escaped` dropped from the string branch; and `escaped`, or `JSON.stringify`, dropped from the other branch. Dropping `escaped` from the string branch matters most: `escaped` alone now keeps a version that holds a newline on the finding's one line, where before the commit `chore: name a lockfile key and an installed version escaped once` of #122 `JSON.stringify` kept it there as well. Such a finding still refuses, since `resolveSpecGraph` throws on any finding, but `runSpecGraph` prints each of its lines apart, and the second carries no `<path>:<line>:` of its own. Found in the verification round of the code review of #122. Done when tests install a version that holds `\` and a newline, a `package.json` with no `version`, and a version that is not a string but holds a `\`, such as the array `["a\\b"]`, named `["a\u005c\u005cb"]`, and hold each finding whole.

## refused-spec-graph-fails-by-name

**Make a refused spec-graph fail the tests that need it, not whole test files, and decide whether `verify` then runs its later steps.**

**Next:** 2027-03-01
**Class:** none (not a defect: the refusal is right and stays red, only its report is poor)

`test/register-form.test.ts` and `test/release-gate.test.ts` each build a fixture `BASE` while the file loads, and it calls `resolveSpecGraph`. When the installed spec-graph is not the certified one ([`spec-graph-certified`](rules/release-process.md#spec-graph-certified)), that call throws and the whole file fails: on Dependabot's pull request for spec-graph 0.31.0 (#124), `npm test` reported two failures, the two files, with the reason only inside their load errors, and no result of the tests in them that need no spec-graph. `npm test` then stops `verify:docs`, whose steps are joined by `&&`, so the pull request did not show what else the new release changes. Building `BASE` inside the tests that use it gives every other test its own result. It does not let the later steps run, since a test that the repository runs the certified spec-graph is meant to fail. It is done when a refused spec-graph fails only tests that name it, and the maintainer has decided whether `verify` runs its later steps after a failed one.

## rule-text-after-review

**Say in the rule `small-scoped-commits` how a pull request corrects its own rule text or decision record after a review.**

**Next:** 2027-01-05
**Class:** none (not a defect: process choice)

[`small-scoped-commits`](rules/agent-conduct.md#small-scoped-commits) says that rule text, and the decision record a change needs, land before that change or in the same commit, never after it in the same pull request. A review reads the change once it is there, so a correction it asks for in such text comes after the change, unless the branch is rewritten. Since the clause came in with `1330af2` (2026-12-13), later commits of a pull request have done four things:

- `833dffe` (#101) added the rule text and the record of a review's fixes before the code of those fixes, as the clause asks;
- `6841541` (#106) and `84f460d` (#110) changed a rule and the record in one commit, after the commits that first wrote them;
- `320c5e8` (#108) and `99adbf7` (#127) corrected the record, and no rule, after the change it decides;
- `52c2b23` (#127), which no review asked for, added to a rule and to the record what the change before it had left out.

Whether the clause forbids the last three depends on what it means by "that change": the change of the whole pull request, which each of them follows, or that of the commit itself, which `6841541` and `84f460d` make together with its record. Norman excepted pull request #127 on 2026-12-22 and left the wording to this entry. Three things are undecided: which of the two changes the clause means; whether a correction that a review asks for may be a commit of its own or is folded into the commit it corrects, which rewrites a branch that the review has read; and whether text that was missing is treated as text that was wrong. It is done when the text of the rule, through the code-owner approval of `docs/rules/`, answers the three, so that a reader can say of each commit named here whether the rule allows it.

## merged-record-edits

**Decide which edits of a merged decision record are allowed, if any, and make `verify` fail on every other.**

**Next:** 2027-01-12
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

dev-method says that a decision record is "never edited or renamed afterwards" (`.dev-method/1.11.0/checks/decision-records.md`), and [`records-outlive-todos`](rules/project-records.md#records-outlive-todos) and [`docs/problem-classes.md`](problem-classes.md) rely on it. No check holds it: `verify` reads the records as they stand, so a pull request that changes what a merged record says can pass every check, and only the code owner's approval of `docs/records/` is in its way. By `5717dc4`, six commits of four pull requests had edited a record that an earlier pull request merged, and none had renamed or deleted one:

- `c865119` (#101) and `14b3bbd` (#127) changed the destinations of one link and of three, each time with Norman's approval of that edit;
- `0e0c502` and `97e21c2` (#112) reworded a premise, to name a commit by its SHA on `main` and to add the run of its check there;
- `0fc55f0` and `e5977c0` (#114) added Norman's later answers on the review of MT-11's Lean theorems, with the premises of those answers, and changed the scope and the lead of the premises to fit.

The method, that rule and the [record on links to a todo's entry](records/2026-12-22-records-link-no-todo-entry.md) say never. It is undecided whether one of these reasons becomes an exception, which would depart from the method's text, or whether such edits stop, and where a later answer, or a SHA that only the rebase merge gives, is then written. The answer also settles one of the three choices of [records-link-renamed-headings](#records-link-renamed-headings), the edit of a record's destination, so this entry comes first. The check compares the records with those of the base, which the `verify` job has, since it fetches the whole history. It also holds a part of [`spec-graph-certified`](rules/release-process.md#spec-graph-certified) that is review only today, that the record it names was not edited or renamed from an older one. It is done when a rule of `docs/rules/project-records.md` says which edits of a merged record are allowed, if any, and a step of `verify` fails on a pull request that edits a record of its base in any other way, renames it or deletes it, with a test of each case.

## property-fuzz-nul-separators

**Write the two NUL characters of `test/property-fuzz.test.ts` as escapes, so that spec-guard can count the tests of the file.**

**Next:** 2027-01-26
**Class:** none (not a defect: no check passes wrongly, one kind of binding is unavailable)

Two template strings of `test/property-fuzz.test.ts` hold a raw NUL character as a separator. spec-guard reads such a file as binary and counts no symbol in it, so no claim of `spec/` can bind a test of the file: [the record of the core wording](records/2026-12-13-core-summary-wording.md) left out a binding of CORE-10 for this. `\u0000` in the source gives the same string. Done when the file holds no NUL character, and each test of the file that checks a claim no other bound test checks is bound under it.

## blockers-compared-with-own-reader

**Compare spec-graph's blocking rows with those our own reader finds.**

**Next:** 2027-03-01
**Class:** none (not a defect: a second reading of a list that one reader gives today)

Since 0.32.0 the report of a release run lists the blocking rows in `account.blocking`. `scripts/register-form.ts` reads the same rows, with their targets, and compares them with `registers[].open`, but nothing compares either with `account.blocking`. A report that lists an open row at or below the release and no blocker passes the gate. It is done when a release run compares the two lists in both directions, or when a decision record says why not.

## spec-graph-run-environment

**Keep code that the environment names out of the release gate and its run of spec-graph.**

**Next:** 2027-03-01
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

[`spec-graph-certified`](rules/release-process.md#spec-graph-certified) holds the release gate to the files of a certified spec-graph, but not to what Node loads beside them. `childEnv` in `scripts/register-form.ts` takes the `GIT_*` variables out of the environment of each process the gate starts and leaves the others, so spec-graph inherits `NODE_OPTIONS`, whose `--import` and `--require` load code before the program, and `NODE_PATH`. The gate's own process reads both too, before its first line runs. Setting them takes control of the machine that runs the gate, and no workflow of the repository sets either. It is done when the gate and `register-form` exit 2 while either is set, with a test for each, or when a decision record says why not.

## spec-graph-strict-register-form

**Decide whether spec-graph's strict register form runs beside the form check of `scripts/register-form.ts`.**

**Next:** 2027-03-01
**Class:** none (not a defect: a further check of a form that one check already holds)

Since 0.32.0, spec-graph can hold a register to a form of its own, by `"form": "strict"` in `registers` of `.spec-graph.json`; the gate's contract refuses a report made with it, which adds `unformed` to the account and `form` to each entry of `registers`. It cannot replace `parseRegister`: the gate compares two readings of the register, and both readers of the strict form are spec-graph's. Beside ours it could name a line that ours misses. On 2026-12-22, at `5717dc4`, nine characters kept the ledger from passing it, each a `&`, on lines 11, 20, 28, 36, 43, 51, 55, 57 and 74 of `docs/design-review.md`; it names one line at a time. Line 11 is the heading "Status & Entry Rules", which `test/register-headings.test.ts` and a rule of `docs/rules/project-records.md` quote. The strict form took no longer than the plain one. It is done when the strict form is on, with the ledger, those two places, `SPEC_GRAPH_CONFIG` and the contract changed to fit it, or when a decision record says why it stays off.

## shard-rerun-room-warning

**Warn when a shard's first pass leaves less than twice the time that a rerun needs.**

**Next:** 2027-02-01
**Class:** none (not a defect: a budget for the mutation run)

A kill that rests on time needs a rerun, and a rerun starts only if its whole deadline, 40 times the test command's dry-run time plus 160 s, ends before the shard's ([`shard-deadlines`](rules/mutation-runs.md#shard-deadlines)). In full run 51215395624, when a shard had 120 minutes, eight of sixteen shards had less than that left, so 46 kills stayed unconfirmed and the run did not stand. The weekly run before it had already left three reruns of one shard unstarted. A shard has 240 minutes since, so by a model today's heaviest shard, on the slowest runner seen, can about double before a rerun starves. Neither run gave today's warning, which compares only the time left at a shard's end with half of its reserve. It is done when the run warns of each shard whose first pass ended with less than twice that need before its deadline, and a test of `scripts/mutation/` holds the warning on both sides of the bound.

## named-mutants-in-the-gate

**Decide whether the pull-request gate also runs every mutant that a precise equivalence comment names.**

**Next:** 2027-03-01
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

The gate of [`mutation-diff-gate`](rules/mutation-runs.md#mutation-diff-gate) runs only the mutants on the lines that a pull request changes in `src/`. A pull request that adds a test, or changes other lines, can refute a comment elsewhere, and only the next full run says so: `deec700` and `7d05c93` each refuted one on 2026-12-20, and full run 50683862068, later that day, was the first to say so. By an estimate from full run 51215395624, all named mutants together would take about 12 minutes on sixteen runners. It is done when the gate runs them on each pull request that changes `src/` or `test/`, with the time it took, or a record says why the weekly full run is enough.

## src-text-list-by-syntax

**Find the test files that build a TypeScript program by their syntax, not by a word in their text.**

**Next:** 2027-03-01
**Class:** [gate-trusts-its-input](problem-classes.md#gate-trusts-its-input)

The test of the lists in `scripts/mutation/run-tests.test.mjs` asks `READS_SRC_TEXT` to name every test file whose text holds a call of `createProgram`, which it finds by a pattern, before it reads the file's imports ([`mutation-test-bounds`](rules/mutation-runs.md#mutation-test-bounds)). A comment counts as well: with `// a note on createProgram(` added to `test/item-key.test.ts`, which runs `src/`, the test fails and asks for that file on the list. An author who obeys takes it out of the mutation run, and the mutants that only it kills survive, unseen where a precise equivalence comment names them. Found by the review of the design of the change that added `REACHES_NO_SRC`. It is done when the test finds the call in the parsed file, as it reads the imports, and a test holds that a comment or a string with that word does not count and that a call does.

## readme-file-list

**Make README's list of source and test files complete, or cut it down to what a check can hold.**

**Next:** 2027-02-16
**Class:** [stale-text](problem-classes.md#stale-text)

The section "Reference Kernel & Adversarial Test Suite" of `README.md` opens with a list that describes files one by one. `npm run spec-graph` fails for a path in it that the tree does not hold, but nothing fails for a file of the tree that the list leaves out. At `00f7a12` the list describes five of the ten files of `src/`; `governed.ts`, `guards.ts`, `plain-data.ts`, `rights.ts` and `transitions.ts` are missing. Of the 66 files `test/*.test.ts` it describes nine. A reader cannot tell a file that was left out on purpose from one that was forgotten. It is done when a test fails for a file of `src/` that the list does not name, and the tests are either held the same way or described by group, with no claim to be complete.

## freeze-lean-statements

**Make a changed statement of a ratified Lean theorem fail a check, also when only a definition it uses changed.**

**Next:** 2027-01-26
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

`@assert-count` binds 318 Lean theorems of `formal/` to `spec/metatheory.md` by name, and `formal/scripts/AxiomCheck.lean` holds the axioms they use. A theorem whose statement is weakened under the same name, or whose definitions are, keeps every check green, and only the reviewer of that change stands against it. Lean's `lake comparator`, by the source of version 4.36.0, which this project uses, compares a theorem with a frozen statement, and compares every definition the statement uses, provided that the frozen file holds its own copy of those definitions instead of importing `ULFormal`. It has to be told which axioms are permitted, so it can allow `propext` and `Quot.sound` alone, and with `--paranoid` it runs second kernels. Its source was read; the tool was not run. It needs Linux with `bwrap`, and a job of its own, since the `formal` job already takes up to 30 of its 45 minutes. The theorems of the example files, 144 of the 318, stay out, since those files take most of the build's time. `AxiomCheck.lean` stays, because it covers every declaration. It is done when the theorems outside the example files that `spec/metatheory.md` cites for a `Proved` label are frozen in a file under `formal/`, whose changes need the maintainer's approval, and a pull request that weakens one of them, or a definition one of them uses, fails, shown once for each of the two; or when a trial shows that the tool cannot do this, and a record says what holds the statements instead.

## lean-definitions-two-sided

**For each Lean definition that only theorem statements use, prove what it amounts to, show a case it excludes, or write down why it needs neither; `LinkEdge` first.**

**Next:** 2027-02-02
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

A definition that no computation uses can be narrowed by mistake, and the theorems stated with it stay provable while they say less. `LinkEdge` in `formal/ULFormal/Pi/MT7.lean` is the clearest case: MT-7 (2) says that the links of `Σ` lead from no signed literal of the criterion to one of the claim on the narrower boundary, and `LinkEdge` defines the steps of such a path, except the link that starts from the criterion itself, which `LinkReach` adds; `linkEdge_mem` proves that each such edge is among those the check computes, but no theorem proves the converse. By reading, the two agree today. At `308e18b` a script that matches names, not kept, found 398 definitions outside the example files, 107 of them used only in statements. Of the 107, 26 appear in an "if and only if" theorem and 8 in an example of a case they exclude; 43 appear only in examples of cases they admit, and 30 in none of these, among them `LinkEdge`, `LinkReach`, `Flow`, `State.Shrinks`, `Label.keeps`, `BoundaryAlgebra.CoversBelow`, `Blocked`, `NoIntro`, `InRun` and `Step` of `Refine.lean`. The counts are approximate, and `formal/` has changed since, so they are taken again when this starts. The theorem for `LinkEdge` can merge alone, before the rest. It is done when `formal/README.md` holds a table that gives, for each definition used only in statements, its "if and only if" theorem, a decided example of a case it excludes, or the reason it needs neither, and a check fails for such a definition that the table does not name.

## evaluator-from-spec-alone

**Write an evaluator of `Π(Σ)` that shares no source file with the kernel, and compare it with the kernel and the oracle.**

**Next:** 2027-02-09
**Class:** [vacuous-evidence](problem-classes.md#vacuous-evidence)

The oracle builds the program of item 14 on its own, but it imports the item syntax, with its substitution and its keys, from `src/syntax.ts`, and the boundary registry, with its meets, from `src/boundary.ts` (`test/oracle/pi-sigma.ts`). A mistake in what the oracle takes from them is therefore the same on both sides of the differential comparison, which cannot show it. The cover closure and the cover validity check of `src/boundary.ts` are not part of this, since the oracle has its own. The Lean evaluator has a syntax and a boundary algebra of its own, but each state reaches it through a translation that also reads `src/` (`test/formal/lean-pi.ts`), and some large cases are left out to keep the job within its time. This entry is a fourth evaluator. Its author writes it from `spec/` and has not read `src/` or the oracle, and it reads a state as plain data. An error found on either side is fixed where it is, and each case `spec/` does not decide is logged as a reading, as `test/oracle/AMBIGUITIES.md` does. Who writes it, in which language, and whether to start, is the maintainer's choice. It is done when the evaluator imports nothing from `src/` or `test/oracle/`, which a test holds; a record says who wrote it and what they were given to read; the state it reads holds only what was declared, and nothing that `src/boundary.ts` inferred; and it agrees with the kernel and the oracle on every state of the default differential seeds, or each difference has a ledger row. It is also done when the maintainer declines it with the reason.

## pi-in-swi-prolog

**Run the ground programs of the differential suites in SWI-Prolog and compare the well-founded model it computes with the oracle's.**

**Next:** 2027-02-02
**Class:** none (not a defect: a further check of a computation on which three implementations agree)

The kernel, the oracle and Lean each compute the well-founded model with code of this project. SWI-Prolog computes well-founded semantics by tabling, with undefined results, and has nothing in common with that code. The oracle already writes out its ground program (`test_oracle_ground_program_export_matches_the_rows`). The run checks the computation of the model only: the grounding, which turns a state into rules, comes from the oracle, and a mistake there passes. [evaluator-from-spec-alone](#evaluator-from-spec-alone) covers the grounding. Whether it runs on every pull request or in the scheduled run is decided by its cost. It is done when, for every state of the default differential seeds that can be evaluated, each `rec`, `live`, `coll` and `obs` atom has the same value, true, undefined or false, in both, and the comparison fails for a program from which one rule that its model needs was removed.

## weekly-fuzz-with-offset

**Run the random suites every week, and once before each tag, on seeds that no earlier run has used.**

**Next:** 2027-01-26
**Class:** [differential-blind-spot](problem-classes.md#differential-blind-spot)

`defaultSeeds` in `test/differential-states.ts` gives each suite the same seeds in every run, so the check of each pull request compares the same 520 random states again. `UL_FUZZ_MULTIPLIER` makes that list longer and starts it at the same place. `fuzz.yml` is started by hand; its last run was on 2026-12-23 at `308e18b` with the multiplier at 100, and 14 commits have changed `src/` between that commit and `00f7a12`. It runs five test files. Eight others that read one or both of the variables `UL_FUZZ_MULTIPLIER` and `UL_FUZZ_SEED` are not in it: `core-clauses`, `deduction`, `governed`, `m1-links`, `mt9b-valuations`, `order-agreement`, `order-agreement-rest` and `standing-admissibility`. Failures that the default seeds miss do occur: [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles) showed only with the multiplier at 100, and the order agreement fails today with one known seed, a case that [correct-g43-outcome](#correct-g43-outcome) settles first. This entry adds an offset to the seeds and prints it, so that any run can be repeated. Three files make seeds, and the offset has to reach each: `test/differential-states.ts`, `test/property-fuzz.test.ts` and `test/deduction.test.ts`. The offset is chosen so that no two runs share a seed, the runs before a tag included, for instance as the run's number times the most seeds any run takes. The run takes the comparison with Lean as well, which `fuzz.yml` does not cover, in the job that [lean-pi-later-large-cases](#lean-pi-later-large-cases) adds. It is done when the weekly schedule runs every test file whose random cases either variable changes, which a test holds, on seeds that no earlier scheduled run has used, a failure opens an alarm issue that names the offset, a run with that offset repeats the failure, and a rule of `docs/rules/release-process.md` asks for one green run on the commit to be tagged.

## why-not-live-report

**Report why a record is not `Live`, and change no verdict.**

**Next:** 2027-02-23
**Class:** none (not a defect: a report the kernel does not have)

A snapshot tells the authority of a record (`authorityOf`), the conflict on a claim (`conflictOf`), the derivations of a record (`allGrounds`) and what is to be revised (`revisionObligations`). It does not say which of these is the reason that a given record is `Quarantined` or `Undetermined`. The reason can lie on another boundary, below the one asked about, or several steps back in a derivation, and a user has to trace it by hand. This entry adds a report for one record: the conflicts on its claim at or below its boundary, settled or possible, and for each of its derivations the premises that are not `Live`, to be asked about in turn. It is done when, on every state of the default differential seeds, each present record that is not `Live` has a report with at least one reason, each reason in it is confirmed by the oracle, a `Live` record has none, and the results of `localStatus` and `authorityOf` are the same as before.

## link-theorem-one-target

**State and prove which known system the authority of `Π(Σ)` is, on one boundary.**

**Next:** 2027-03-16
**Class:** none (not a defect: a result not yet stated or proved)

`docs/related-work.md` compares the calculus with other logics feature by feature, and no theorem ties `Π(Σ)` to one of them. The conjecture to try first has a single target: the logic programs with introspection in section 5 of C. V. Damásio and L. M. Pereira, "A paraconsistent semantics detecting contradiction support" (LPNMR 1997). On one boundary, each rule of item 14 is translated premise by premise. A premise that is a record becomes "the claim is derived"; a `Live` premise becomes "the claim is derived, and does not rest on a contradiction", which the paper writes `L, not C_d L`. The conjecture is that the stable models of the two programs then correspond. The well-founded models do not correspond, so the theorem is not to be stated on them: of 10,000 random programs 837 differ there, none with opposite verdicts, while the stable models agreed in all 9,997 that were compared. These programs were abstract, with a few atoms and one scope; none came from a state of the kernel, and nothing is proved. Two special cases should then follow: with record premises only, the translation in the same paper, and with `Live` premises only, the conservative reasoning of G. Wagner (IJCAI 1991), if his definitions are read under stable models too. Several boundaries, and the loss of authority upwards, are outside it. `ULFormal` has no definition of stable models yet, so the proof begins with one. It is done when the theorem is proved in Lean over `ULFormal.Pi` and `docs/related-work.md` cites it, or a counterexample from a state of the kernel is recorded there with what it rules out.

## gate-on-agent-traces

**Run the refinement gate on published traces of AI research agents, after writing down which result would count against it.**

**Next:** 2027-03-23
**Class:** none (not a defect: an experiment)

The gate is meant to admit sound narrowings of a refuted claim and to refuse unsound ones, and every example it has been tried on was written by this project. A study of AI research agents ([arXiv 2604.18805](https://arxiv.org/abs/2604.18805)) reports that 68% of its traces ignore evidence and that 26% show a revision driven by a refutation, and its authors publish the traces, reports and annotations ([collection](https://huggingface.co/collections/jablonkagroup/corral), [code](https://github.com/lamalab-org/corral)). The files have not been opened for this entry; their licence is read first, and the maintainer approves the download. Before any trace is read, a record states how traces are chosen, who writes each revision as a `RefineBoundary` request and who judges, without seeing the gate's answer, whether the revision was sound, and which rates of sound revisions refused and of unsound ones admitted would count as a failure of the gate. The second rate cannot be asked to be zero: the gate reads the archive and cannot tell a fabricated record from an honest one (the Formal Horizon Corollary of MT-7 in `spec/metatheory.md`). A trace that cannot be written as a request is counted and not dropped. It is done when the merge commit of that record is older than the first commit that holds a trace or a request, and a second record gives the counts for every trace chosen, whatever they show, or says that the licence or the form of the files does not allow the experiment.

## weigh-opposite-record-live-rule

**When item 14, the oracle and the Lean proofs over `Π` change for another reason, weigh a `Live` rule that asks for no opposite record instead of no obstruction.**

**Next:** 2027-03-30
**Class:** none (not a defect: the maintainer kept the present reading on 2026-11-30)

[`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report) records that `Π(Σ)` reports a possible conflict in some states where none of its stable models has one, and the maintainer kept that reading on 2026-11-30. A rule was measured at `308e18b` on 2026-12-23 that has fewer such reports: `live(B, p, A)` asks that no opposite record of `A` exists on `B` or below it, in place of `not obs(B, A)`. In 2,663 random states it changed 69, made no verdict weaker or opposite, and lowered the possible conflicts that no stable model has from 934 of 2,359 to 878 of 2,302; the stable models were the same in all 2,628 states where both could be enumerated. Of the 1,189 tests, 704 ran on the changed kernel and oracle: 13 failed, each because it states a value that the change alters or uses the over-report as its setup. The other 485 were not run. The rule would change item 14, the oracle and the Lean proofs over `Π`, and it reopens the decision of 2026-11-30, so it is not worth a change of its own. It does not repair [`bottom-conflict-interference`](design-review.md#bottom-conflict-interference). Whether it changes [`audit-theorem-tracking-erasure`](design-review.md#audit-theorem-tracking-erasure) or [`audit-request-item-in-own-check`](design-review.md#audit-request-item-in-own-check) was not measured. It is done when the maintainer adopts the rule in a change that touches item 14 for another reason, after the whole test suite has run on it, or declines it in a record.

## correct-equivalence-reasons

**Correct the `mutation-equivalent` comments whose reason is known to be false or incomplete, and test the two mutants among them that are not equivalent.**

**Next:** 2027-01-26
**Class:** [wrong-decision-premise](problem-classes.md#wrong-decision-premise)

A `mutation-equivalent` comment takes a mutant out of the report, so its reason has to be true and complete. These are known to be false or incomplete, with the lines of `00f7a12`. They need not wait for the differential of [mutation-equivalence-evidence](#mutation-equivalence-evidence), which looks for the unknown ones.

- `src/deduction.ts:1527` hides a mutant that is not equivalent, the one that drops `"live-ground"` from `PROOF_KINDS`. Its reason says that nothing lies beneath a cited ground, but `introducedItems` reads the cited item itself. With the mutant, a derivation that cites an item with an undeclared boundary below another step throws instead of being answered with `invalid-boundary`. `test/undeclared-boundaries.test.ts` cites such an item only as the whole derivation. One more assertion, which cites it below an `and-elim` step, was tried: it passes on the kernel and fails with the mutant.
- `src/engine.ts:2266` says that two items with one key are the same item. Two spellings of one atom with its roles in another order have one key, and with the mutant `universe()` returns the spelling observed last instead of the first. No status changed in the case tried. Whether the first spelling is promised is decided here.
- `src/deduction.ts:1528`, `1531`, `1532` and `1538` name two readers of `proofNodes` and leave out the third, `introducedItems`. `src/deduction.ts:1547` to `1550` say that `proofNodes` walks only accepted proofs, but `introducedItems` walks a proof before it is checked. `src/engine.ts:2275` and `2278` say that a domain only grows, and `2590` and `2768` to `2773` that the boundary system never undefines a boundary; `restore` can undo both, but guard `G72` refuses such a registry before the next evaluation, and that is the reason to give. By reading, the mutants of this item stay equivalent for a proof of the declared types.

It is done when each of these comments gives a true and complete reason or is removed, and a test kills each of the first two mutants; or, for the second, the maintainer decides that the spelling is not promised, and [`precise-equivalence-comments`](rules/mutation-runs.md#precise-equivalence-comments) says how a difference of that kind is recorded.

## correct-g43-outcome

**Give guard `G43` the outcome it has when a later `Declare` makes a meet ambiguous, and bind the second file of the order agreement to MT-10.**

**Next:** 2027-01-12
**Class:** [wrong-decision-premise](problem-classes.md#wrong-decision-premise)

`test/guards/outcomes.ts` lists what a later transition can do to each guard, and says of `G43`, which refuses an overlap whose meet is ambiguous or unknown, that nothing can: "registered meets only grow". The guard also reads meets that are inferred and not registered. When two boundaries have one common part, that part is their meet; when a later `Declare` adds a second, unrelated one, the meet is ambiguous. A refinement that is admitted when it comes before that `Declare` is refused when it comes after. `test/order-agreement.test.ts` and `test/order-agreement-rest.test.ts` both fail for this reason with `UL_FUZZ_SEED=994034345`, and pass with the default seeds, which do not reach it. In these cases the kernel refuses to evaluate the state in either order, as long as the evaluation needs that meet, so they show no wrong verdict; what is wrong is the outcome in the table.

`spec/metatheory.md` binds the random cases of MT-10 (2) and (3) to `test/order-agreement.test.ts` alone. The other two thirds of these cases run in `test/order-agreement-rest.test.ts`, as `test_both_orders_of_a_pair_agree_over_the_other_random_cases`, which no claim binds. That is no defect of its own, since the cases run in every check; it is mended here because it concerns the same two files. The binding is a change of `spec/`, which the maintainer approves.

It is done when the table gives `G43` an outcome that holds for every meet the guard reads and every transition it guards, both files pass with that seed and with `UL_FUZZ_MULTIPLIER` at 25, the case is a named case that runs with the default seeds, and MT-10 binds both files.

## refresh-problem-classes

**Bring the entries `time-of-check-guard`, `differential-blind-spot` and `guard-bypass-by-route` of the class register up to date, and reread what the others say is covered and planned.**

**Next:** 2027-01-26
**Class:** [stale-text](problem-classes.md#stale-text)

The register says of each class what covers it now and what is planned, and a design that starts from it repeats what is out of date. At `00f7a12` three entries still describe the state before standing admissibility was built.

- [`time-of-check-guard`](problem-classes.md#time-of-check-guard) says that an alias observed after an admitted refinement leaves the claim `Grounded` "with no obligation"; since CORE-16 the refinement then carries a standing obligation. It says that no generator draws the later step; `test/random-refinements.ts` now draws declarations, meets, covers, closures, withdrawals and theorems after a request, and `DECLARING_SUITE` in `test/differential-states.ts` declares boundaries, meets and covers after the inquiry has started. Of its plan, the audit exists for every guard (`test/guards/outcomes.ts`), and the replay invariant and the order agreement for refinements (CORE-16, MT-10).
- [`differential-blind-spot`](problem-classes.md#differential-blind-spot) says the same of the generators, gives "none" as what is covered, and plans a test of what they reach. That test exists: `test/generator-coverage.test.ts` fails when no shared generator reaches a kind or a mode of transition.
- [`guard-bypass-by-route`](problem-classes.md#guard-bypass-by-route) names that same audit as its plan.

It is done when these entries say what is covered at the commit that changes them, and every other "Covered now" and "Planned" line has been read against the tree in the same change.

## lean-words-in-verify

**Run the word check of the Lean sources in `npm run verify` as well, so that it fails in seconds and not after the Lean build.**

**Next:** 2027-02-02
**Class:** none (not a defect: the check holds, and only comes late)

`#check_sources` in `formal/scripts/AxiomCheck.lean` refuses certain words in every source file of `ULFormal`, comments included, such as `sorry` and `example`. It reads text only, but it runs in the `formal` job after the whole build. In December 2026 the word `example` in two comments cost a run of 14 minutes. The check in the `formal` job stays, since it is the one that is required. It is done when `npm run verify` refuses the same lines, and a test fails when the two disagree about a word or about which files are read.

## schedule-without-cron

**Count a workflow as run by the schedule only when each item of its `schedule` has a `cron` that gives a time.**

**Next:** 2027-01-21
**Class:** [guard-bypass-by-route](problem-classes.md#guard-bypass-by-route)

`readWorkflow` in `scripts/check-lines.ts` counts a workflow as one that CI runs when its `schedule` is a list with at least one item, and never reads the items. So an item with no `cron`, or with an empty one, counts, and so does one whose `cron` is `~`, `null`, a list, a map or a word such as `never`. None of these names a time, and a Check line that names a job of such a workflow passes though nothing shows that the job ever runs. The one `schedule` of the tree, in `scheduled.yml`, has a `cron` in each item, so no rule rests on the gap today. A quoted empty text after `pull_request:` or `push:` counts as an event with no filter in the same way, since the reader of the workflows gives one value for it and for no value.

It is done when a `schedule` counts only if each of its items is a map whose `cron` is text in the form of five fields that GitHub documents, with every other form refused by default; when a quoted empty text after an event is told from no value, or the comment on that reading says why it may count; and when a test that was seen to fail first holds each form named here.

## unnamed-required-check

**Refuse a pin whose rules of `main` require a check that `REQUIRED_CHECKS` does not name.**

**Next:** 2027-01-28
**Class:** [guard-bypass-by-route](problem-classes.md#guard-bypass-by-route)

`pinFindings` in `scripts/check-lines.ts` asks that the pinned answers in `scripts/forge-answers.json` show each check of `REQUIRED_CHECKS`, and never the other way. A setting of the forge holds beside any further rule or check, which is meant, so when the ruleset `main` gets one more required check and the pin follows it, nothing is a finding, and `main-requires-checks` and the rule [`required-checks`](rules/merge-flow.md#required-checks) say less than `main` asks. The daily comparison of the forge settings sees the change until the pin holds it, and not after.

Two cases need an answer before the check is written:

- A check that only another ruleset requires, one of the organization for example, needs a way out. If `REQUIRED_CHECKS` leaves it out, the new check refuses the pin; if the list names it, `main-requires-checks` and `main-requires-up-to-date` fail, since both read only the ruleset `main`. The pin holds no such check today.
- A second check of a name that the list holds, reported by another App, is a further requirement too, and a comparison of names alone lets it pass. The comparison takes the App as well.

It is done when a pin that requires a check beyond the list is a finding that names the check and its App, whichever ruleset requires it, when a list of checks or an element of it that cannot be read is one too, when a check that only another ruleset requires has a written place where it passes, and when a test that was seen to fail first holds each of these.
