# Adopt dev-method 1.11.0 with its module problem-records

**Decided:** 2026-12-27 by the maintainer, who chose 「現在做」 ("do it now") on moving to dev-method 1.11.0 and trying its module `problem-records`, in one pull request that changes `dev-method.json`, `.dev-method/` and `.github/workflows/` and leaves the specification, the kernel and the Lean proofs as they are; the pull request that adds this record proposes the rest, which the maintainer approves with it as code owner

## Context

logic-spec followed dev-method 1.10.0, by [the record of its adoption](2026-12-13-dev-method-1-10-0-and-spec-graph-0-29-0.md). Version 1.11.0, tagged `v1.11.0` on 2026-12-24 at 18:06 UTC, adds to its `METHOD.md` seven questions that a design answers before code and a section on problems, which says what a fix states and when its siblings are searched. It also adds a list of shared problem classes, `checks/problem-classes.md`, and a module, `problem-records`, which a project may list. With the module, the description of every pull request starts with a section `## Declaration`, in a fixed form that a script can count: for a fix the class of the problem, its root cause, what stops it now and where its siblings were looked for, and for any other change a sentence that says what it is instead; and for both the class of each problem that was caught before the merge. A workflow of the method's own judges the form.

logic-spec has a [register of problem classes](../problem-classes.md) of its own, with eighteen classes, and each todo and each new row of the ledger names one by the rule [`problem-class-tags`](../rules/project-records.md#problem-class-tags). The module reads the same `**Class:**` lines of `docs/todo.md`, and accepts there a shared class or one that `problemClasses` in `dev-method.json` names with the shared class it belongs to.

## Options

- **The method.** (a) 1.11.0 with the module. (b) 1.11.0 without it: a fix then says its classes, its cause and what stops it now in its own words, which no script can count. (c) Stay on 1.10.0.
- **The classes.** (a) Name every class of the register in `problemClasses`. (b) Name only the thirteen that `docs/todo.md` uses today: the first todo or Declaration that names another fails until that pull request also changes `dev-method.json`. (c) Replace the register's classes by the shared ones: records link the register's headings and are never edited, and the shared classes are wider, so the review questions of [`review-class-questions`](../rules/merge-flow.md#review-class-questions) would lose what they ask about.
- **Who needs no Declaration.** (a) Dependabot alone. (b) Also the GitHub App through which agents open their pull requests: every pull request that an agent writes would then pass unread.
- **When the check is required on `main`.** (a) After the merge, in a change of its own. (b) At once: a pull request whose merge commit lacks the workflow would then wait for a check that never reports.

## Decision

Option (a) in each.

Sixteen of the eighteen classes have a shared class whose membership test they meet, and `dev-method.json` names it. The other two belong to `none`, since the method says that a list that often does not fit "is changed, not stretched":

- `spec-underspecified` belongs to `none`. A case the specification leaves undecided is not a claim that was false, nor two sources that differ: there is no source yet. No shared class has that membership test.
- `presentation-dependence` belongs to `none`. The nearest shared class, `verdict-by-chance`, is for a result that the clock, the order, the machine or the like decided "with nothing changed in what was judged". Two of its six instances meet that: the order of the declarations or of two names decided. In the other four what was judged did change, by a renaming, a refinement declared rather than inferred, or a query added, in a way the specification means to be irrelevant, and each result is the same on every run.

One choice among the sixteen is not plain from the names: `out-of-sort-input` belongs to `trusted-without-proof`, since a caller set what a rule should have held and nothing refused it, and not to `bounds-not-stated`, which is for an input that every written rule allows; `unbounded-input-cost` belongs there.

The heading of a class becomes an anchor of the method's namespace, by an entry of `anchorSources`, since `problemClasses` may name only an anchor of the project.

## Premises

Each premise was checked on 2026-12-27 with Node v24.22.1, in Git Bash on Windows, against `main` at `00f7a12` or this change on it, by the command named.

- The vendored copy is the release's: `sha256sum -c SHA256SUMS`, run in `.dev-method/1.11.0/`, prints `OK` for each of its 22 files, and `sha256sum SHA256SUMS` prints `f0c47f778bdae9f581ced82351e0f71a818200b65fdef2ebbde7585b4d0ed096`, the digest of that file at the tag `v1.11.0`, commit `05d331fd1e9b455c75178fcb11649c62ddda782c`.
- Without the module, 1.11.0 runs the checks that 1.10.0 ran and finds nothing on this tree, checked by `npm run dev-method` with each version pinned: both exit 0, and the names of the checks on their `ok` lines are the same.
- The register holds eighteen classes, none of them split: `grep -c '^### ' docs/problem-classes.md` prints `18`, and `grep -c '^- \*\*Split into' docs/problem-classes.md` prints `0`.
- The todos use thirteen of them: `grep -o 'Class:\*\* \[[a-z-]*\]' docs/todo.md | sort -u | wc -l` prints `13`.
- Four of the six instances of `presentation-dependence` changed what was judged, checked against their rows in the ledger: `audit-alpha-equivalent-items` renames a bound variable, `audit-native-relation-inheritance` compares a declared refinement with an inferred one, and `audit-unverified-cover-authority` and `audit-query-conservativity-cycles` add a query; in `audit-top-boundary-kind` the order of the declarations decides, and in `audit-disjoint-pair-name-order` the order of two names.
- `problemClasses` may name only an anchor of the project, checked by `npm run dev-method` with the entry of `docs/problem-classes.md` taken out of `anchorSources`: it exits 2 and says of each of the 18 entries that its name "is no anchor of the project".
- Agents open their pull requests through one GitHub App, checked against the rule [`agents-act-as-app`](../rules/agent-conduct.md#agents-act-as-app); how many of the pull requests of this repository those are was not counted.
- Dependabot is the only automated author whose commits `main` holds: `git log --format=%an 00f7a12 | sort | uniq -c` prints two names, the maintainer's and `dependabot[bot]`, the second with 8 commits.
- The login that the runner compares, `pull_request.user.login` of the event, is `dependabot[bot]` for a pull request of Dependabot, checked against GitHub's documentation of Dependabot with GitHub Actions, whose example compares the same field with that login; it was not seen in an event of this repository, and the first runs of the pull request that adds this record do not show it. Were it another, the check would refuse Dependabot's pull requests and pass none wrongly.

## Consequences

It permits a script to count the problems of this project by class, beside those of other projects that list the module, and a Declaration and a todo to go on naming the register's own classes. It excludes a pull request whose description does not start with a well-formed Declaration, unless Dependabot opened it, a class in the register that `problemClasses` does not name, and a todo or an anchor with the name of a shared class.

- The check holds the form alone. Whether a class fits, a cause is the cause or a search was made stays for the review.
- The check is called `declaration`, after the only job of its workflow. The runner compares the workflow with the vendored copy line by line, so the name cannot change unseen.
- Two quick edits of a description start two runs in one concurrency group, and the newer cancels the older, so the last description decides. A run started again reads the description its event had, so a red run is mended by an edit and not by running it again.
- Until `main` requires the check, a red one blocks no merge. The todo `require-the-declaration` holds that work, since the ruleset, its pinned answer and the texts that count four required checks move together.

**Reopen if:** a pull request whose description says what the form asks is refused, and no rewording that stays true passes; the shared classes of a later release include one for a case that a specification leaves undecided, or for a verdict that changes with a presentation meant to be irrelevant; an event of a pull request that Dependabot opened holds another login than `dependabot[bot]`; or no script and no person has read the Declarations of the first twenty pull requests after this one.

## Rules changed

- [`method-pinned-and-run`](../rules/project-records.md#method-pinned-and-run): names dev-method 1.11.0 and its copy, the module, and the Declaration that every pull request starts with.
- [`register-entries-take-slugs`](../rules/project-records.md#register-entries-take-slugs): a fifth anchor source, the classes of the register.
- [`problem-class-tags`](../rules/project-records.md#problem-class-tags): a new class also gets its entry in `problemClasses`.
- [`records-by-tokens`](../rules/mutation-runs.md#records-by-tokens): names dev-method 1.11.0, whose `mutation-testing` part 2 is unchanged.
