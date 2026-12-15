# Keep a register of problem classes, tag new findings with their class, and check the premises of decisions

**Decided:** 2026-12-15 by Norman, in his answer to the manager session's question on the class audit, which the manager session relayed

## Context

Between 2026-12-12 and 2026-12-15 the external red-team review of `3d449f6`, review r1 of the pull request that recorded it, and the reproductions of [`audit-m1-lawful-entailment-overblocking`](../design-review.md#audit-m1-lawful-entailment-overblocking) found defects of kinds that earlier rows had already met: a guard that reads the state once while a later transition changes it, a guard that refuses a lawful entailment, a claimant who chooses the guard's inputs. Each was fixed or recorded on its own, and nothing counted how often a kind came back.

A class audit of `main` at `2300fc9` read every row of `docs/design-review.md`, the nine records, the thirty todos, the Check lines of `docs/rules/`, the generators of the differential and property tests, and the red-team notes. It sorted 112 instances into 17 classes by root cause, each class named by the check that would have caught all its instances, in four families: spec semantics (S1 to S7), the kernel against the specification (K1 to K5), evidence and text (E1 to E3), and process and governance (P1 and P2). It found that:

- the seven classes of spec semantics are the ones no conformance check can see, since the kernel, the oracle and the Lean proofs agree with a wrong rule;
- no generator draws a `Declare` or a meet replacement after a guarded transition, that is, a `RefineBoundary` request, a cover or a recorded theorem, nor a `CloseDomain` after a `RefineBoundary` request, which are the orders the instances of the time-of-check class need;
- four decisions or judgments rested on a factual premise that was false and could have been checked first, two of them from the manager session's own work, and a fresh reviewer caught three of the four, each after the decision had been drafted.

The audit's labels, such as S1, are serial numbers, which [`register-entries-take-slugs`](../rules/project-records.md#register-entries-take-slugs) keeps out of the register. Each class takes a slug instead; the labels map to them once, here:

- S1 [`time-of-check-guard`](../problem-classes.md#time-of-check-guard), S2 [`statement-overclaims`](../problem-classes.md#statement-overclaims), S3 [`presentation-dependence`](../problem-classes.md#presentation-dependence), S4 [`absence-read-as-verdict`](../problem-classes.md#absence-read-as-verdict), S5 [`spec-underspecified`](../problem-classes.md#spec-underspecified), S6 [`over-blocking`](../problem-classes.md#over-blocking), S7 [`no-authority-model`](../problem-classes.md#no-authority-model);
- K1 [`guard-bypass-by-route`](../problem-classes.md#guard-bypass-by-route), K2 [`out-of-sort-input`](../problem-classes.md#out-of-sort-input), K3 [`key-not-injective`](../problem-classes.md#key-not-injective), K4 [`checker-diverges-from-pi`](../problem-classes.md#checker-diverges-from-pi), K5 [`differential-blind-spot`](../problem-classes.md#differential-blind-spot);
- E1 [`vacuous-evidence`](../problem-classes.md#vacuous-evidence), E2 [`example-not-executed`](../problem-classes.md#example-not-executed), E3 [`stale-text`](../problem-classes.md#stale-text);
- P1 [`wrong-decision-premise`](../problem-classes.md#wrong-decision-premise), P2 [`gate-trusts-its-input`](../problem-classes.md#gate-trusts-its-input).

The manager session asked Norman whether to write five parts: the register, the tag rule, the review questions, the premises rule and the todos of the classes that have no planned coverage yet.

## Options

- **Write all five.** It permits counting how often a class recurs, so that a class that keeps coming back leads to a check designed for the whole class, as the third finding on the forge's settings did in [the record that compares them whole](2026-12-13-forge-settings-compared.md). It costs a line on each new row, todo and finding, eight written answers in each fresh or outside review, and a premise list in each record.
- **The register alone, as a reference.** Cheaper, but nothing ties a new finding to it, so recurrence stays uncounted and the register goes stale.
- **The register and the tags, with no review questions or premise list.** Counts recurrence, but leaves the two classes that only review can catch, the spec-semantics classes and wrong premises, to a free-form review, which is where they were missed.
- **A mechanical check of the tags now.** A check that every new todo and row names a class guards an input space, so dev-method's Review asks for its design to be reviewed before code; it is left for later rather than rejected.
- **Retag the rows and todos already written.** Rejected: decided and done rows are not edited, and the register already lists every instance the audit found.

## Decision

Norman chose 「五項都寫 (Recommended)」 ("write all five (recommended)"):

1. The register [`docs/problem-classes.md`](../problem-classes.md), with the 17 classes, each instance the audit found that can be cited in the tree, and the checks that cover each class now.
2. [`problem-class-tags`](../rules/project-records.md#problem-class-tags): every new ledger row, new todo and review finding names its class.
3. [`review-class-questions`](../rules/merge-flow.md#review-class-questions): a fresh reviewer and an outside review answer in writing one question for each class of spec semantics and one for wrong premises.
4. [`decisions-list-premises`](../rules/project-records.md#decisions-list-premises): a decision record lists its factual premises as checkable sentences, each checked by a command or a fresh reviewer before the maintainer is asked.
5. A todo for each class that no check closes now, apart from the classes that work already approved takes up: `check-tested-statements` for `statement-overclaims`, `information-monotonicity` for `absence-read-as-verdict`, `clean-room-reading-first` for `spec-underspecified`, `must-admit-corpus` for `over-blocking`, and `default-deny-entries` for `out-of-sort-input`. `statement-overclaims` is among them although three todos plan work on it, since none of those checks that the test bound to a `Tested` claim reaches the claim's premise.

Three classes that no check closes take no todo here, because work already approved takes them up:

- `time-of-check-guard` and `differential-blind-spot` go to the design that follows [`audit-m1-lawful-entailment-overblocking`](../design-review.md#audit-m1-lawful-entailment-overblocking). That design audits the time-of-check class first, as the row records. Norman also approved on 2026-12-15, 「三項都放 (Recommended)」 ("put all three in (recommended)"), that it adds a test of the generators' feature coverage: each generator reports the transitions and features it reaches, and the test fails when no generator reaches a transition of the list of `core.md` §2 item 7. That is the check `differential-blind-spot` lacks, so it takes no todo of its own.
- `no-authority-model` goes to the todo `state-claimant-rights`, and to a written threat and authority model that no todo holds yet.

Every other class either closes by construction, or has a todo or a ledger row that plans the rest of its coverage, or is the subject of the rule of item 4, as the register lists.

## Premises

These premises were checked after Norman's answer, since the rule of item 4 did not exist when he was asked. The second, third, fourth, sixth and seventh below are the ones his question rested on. He answered the question that adds the generators' feature-coverage test in the same batch of four questions, so the fifth is a premise of item 5's wording, not of his answer; the others are premises of the register.

- The ledger keys, records and todos the register cites exist on `main` at `37325dd`: checked by `npm run dev-method`, whose `links-resolve` resolves each link, and, for each slug the register names in backticks, by `git grep -E "^## <slug>$" -- docs/todo.md` or a search of its anchor in `docs/design-review.md`; every slug resolved.
- No generator draws a `Declare` or a meet replacement after a guarded transition, that is, a `RefineBoundary` request, a cover or a recorded theorem, nor a `CloseDomain` after a `RefineBoundary` request: checked by `git grep -n -E "closeDomain|defineBoundary|declareDisjoint|defineMeet|registerCover|witnessCover|recordTheorem|refineBoundary\(" -- test/differential-states.ts test/random-refinements.ts test/property-fuzz.test.ts`, whose lines show that `test/differential-states.ts` declares every boundary before its covers and makes no refinement request, that the steps of `test/random-refinements.ts` declare nothing and close no domain, that suite 7 of `test/property-fuzz.test.ts` closes no domain, and that its stage suite declares its late boundary before witnessing the late boundary's cover, and its semilattice suite declares after a cover only where `registerCover` was refused (`:303`, `:309`); no generator records a theorem. `test/differential-states.ts` and suite 6 of `test/property-fuzz.test.ts` close a domain after a cover, a step that leaves the boundary system unchanged, while a cover is re-validated only when `defineBoundary`, `declareDisjoint` or `defineMeet` changes it ([`audit-cover-non-vacuity-drift`](../design-review.md#audit-cover-non-vacuity-drift)). The fresh review's verification round 2 confirmed it over the thirteen test files that draw from `Rng`; its round 1 had missed `witnessCover` and wrongly read `test/differential-states.ts` as witnessing no cover.
- No check closes any of the five classes of item 5: checked by `git grep -n "Covered now" -- docs/problem-classes.md`, whose lines give each of the five as none, review only or catches some; and for `statement-overclaims`, that none of the todos `prove-tested-core-claims`, `check-core-unsure-sentences` and `prove-mt9-in-lean` mentions a generator or its reach, by `grep -c -i -E "generator|reach"` over each entry of `docs/todo.md`, which counts none.
- The design that follows `audit-m1-lawful-entailment-overblocking` audits the time-of-check class first: checked by `git grep -n "audits the class the alias route belongs to" -- docs/design-review.md`, which finds the row.
- That design adds the generators' feature-coverage test: checked against the manager session's relay of Norman's answer of 2026-12-15, given in the same batch of questions as the answer this record adopts, which no file of the tree holds yet; the design records it when it is written.
- The todo `state-claimant-rights` exists, and no todo or row holds a threat and authority model: checked by `git grep -n -E "^## state-claimant-rights$" -- docs/todo.md` and by `git grep -n -i "threat model\|authority model" -- docs spec`, which finds only the register and this record.
- Four decisions or judgments between 2026-12-12 and 2026-12-15 rested on a false premise, as [`wrong-decision-premise`](../problem-classes.md#wrong-decision-premise) lists them, and two of them came from the manager session's own work: the citations checked by `git merge-base --is-ancestor` for the commits below and by `npm run dev-method` for the linked record and rows; which two were the manager session's rests on its own account, since the tree does not record who drafted a judgment.
- The three commits that corrected wrong premises, `320c5e8`, `e87824a` and `4c613c4`, are on `main`: checked by `git merge-base --is-ancestor`.
- No class slug collides with a rule, todo, ledger key or topic: checked by `git grep -w` for each slug.

## Consequences

The register grows with the project: a new class is added when a finding fits none, and a class's coverage line changes when a check for it lands. The cost is small per change but permanent: a class link on each new row, todo and finding, written answers in each fresh or outside review, and a premise list in each record.

The tags are checked only by dev-method `links-resolve`, which holds that a class link leads to a heading of the register; whether each new entry carries one is left to review until the allowlist check of the todo `check-class-tags` is designed and reviewed. The register is not a normative document: it is not under `CODEOWNERS`, and a change to it needs no record.

**Reopen if:** after three months the tags show no class recurring, or a class recurs at the same rate whether or not its review question was answered, so that the questions and tags cost more than they find; or a wrong premise reaches the maintainer although its record's premise list marked it checked.

## Rules changed

- [`problem-class-tags`](../rules/project-records.md#problem-class-tags): new.
- [`decisions-list-premises`](../rules/project-records.md#decisions-list-premises): new.
- [`review-class-questions`](../rules/merge-flow.md#review-class-questions): new.
