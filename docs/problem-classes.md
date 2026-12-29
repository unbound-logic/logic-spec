# Problem classes

The classes of defect that logic-spec has met, each named by the check that would have caught every instance in it, had that check existed. A class is defined by its root cause, not by its symptom: "a test missed it" fits almost every defect, so the class names the property or the check that was missing. Each class below has a slug heading, its definition in a line, a membership test, the instances the class audit of 2026-12-15 assigned to it, the checks that cover it now, and the work planned for it.

An instance is one ledger row that records a defect, one finding in a record or a review, or one finding in a todo; a todo that names several findings is split, and each instance has exactly one class. The instances listed are those of the audit, read at `2300fc9` and re-checked against `main` at `37325dd`. A later instance names its class where it is written, as [`problem-class-tags`](rules/project-records.md#problem-class-tags) asks, so it is found by its class link rather than added here; `test/class-tags.test.ts` holds that each new todo and ledger row names one, and review that each new finding does.

Where a defect meets the membership tests of two classes, the class of its root cause wins, and `stale-text` takes only text that was once true. A class slug that the tree links is never renamed, since decision records that link it are never edited: a class found too broad is split by adding classes, and the old heading stays with one line `- **Split into:** ` that links each of them, in place of its membership test and its coverage.

Under its heading, each class has one line in bold that defines it, one line `- **Member if:** ` that gives its membership test, and one line `- **Covered now:** ` that starts with its coverage, which is one of: none; review only; catches some; closes by construction.

## Spec semantics

The rule or statement of `spec/` is itself wrong or missing. The kernel, the oracle and the Lean proofs agree with it, so no check that compares them can see the problem: only a check that does not depend on the rule's text can.

### time-of-check-guard

**A guard reads the state at one transition, and a later transition changes what it read with no re-check and no obligation.**

- **Member if:** the reproduction needs a transition after the guarded one (`Observe`, `CloseDomain`, `Declare`, `defineMeet`, `Retract`), and the same final set of transitions in another order is refused or obligated.
- **Instances:** [`audit-cover-non-vacuity-drift`](design-review.md#audit-cover-non-vacuity-drift); [`audit-theorem-dependency-gaps`](design-review.md#audit-theorem-dependency-gaps); [`audit-boundary-sync-reads`](design-review.md#audit-boundary-sync-reads); [`kernel-meet-replacement`](design-review.md#kernel-meet-replacement); the order route of [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking), where an alias observed after an admitted `RefineBoundary` and a `CloseDomain` leave the narrowed universal `Grounded` with no obligation.
- **Covered now:** catches some. Each instance has its own follow-up: M1(iv)'s revision obligation, the unverified-cover obligation, `Rev(B, A)` and `refinementObligations()`. `test/mt7-non-erasure.test.ts` re-checks non-erasure in later states, but not admission. No generator draws the later step: `test/random-refinements.ts` draws observations, retractions, incompatibilities and refinement requests only, `test/differential-states.ts` builds every boundary before the first transition, and no suite of `test/property-fuzz.test.ts` declares a boundary after a cover or a refinement request.
- **Planned:** the design that follows `audit-m1-lawful-entailment-overblocking` audits this class first, with the replay invariant and the order independence of verdicts and obligations, which the todo `spec-adequacy-checks` leaves to it.

### statement-overclaims

**A metatheorem, a summary sentence of `spec/` or a claim label states more than `Π(Σ)` or its proof gives.**

- **Member if:** the corrected text is strictly weaker, or the old text has a counterexample state.
- **Instances:** [`audit-metatheorem-overclaim`](design-review.md#audit-metatheorem-overclaim); [`audit-mt8b-statement`](design-review.md#audit-mt8b-statement); [`audit-mt4-selective-survival`](design-review.md#audit-mt4-selective-survival); [`audit-mt9b-statement`](design-review.md#audit-mt9b-statement); [`audit-reflection-first-values`](design-review.md#audit-reflection-first-values); [`audit-mt6-retraction-overclaim`](design-review.md#audit-mt6-retraction-overclaim); [`audit-mt7-statement`](design-review.md#audit-mt7-statement); [`audit-mt2-statement`](design-review.md#audit-mt2-statement); [`audit-mt8a-statement`](design-review.md#audit-mt8a-statement); [`audit-reflection-reduction-strata`](design-review.md#audit-reflection-reduction-strata); [`audit-formal-layer-observed-values`](design-review.md#audit-formal-layer-observed-values); [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos); the summary sentences of CORE-5, CORE-6, CORE-7, CORE-8, CORE-10 and WE-4, the `M2` sentence and MT-7's `Proof:` text, restated by [the record of the core wording](records/2026-12-13-core-summary-wording.md); the sentences of CORE-10, CORE-11, CORE-12 and CORE-14, restated by [the record of the one-way rules](records/2026-12-22-core-rules-one-way.md).
- **Covered now:** catches some for `Proved` claims. The Lean proofs and their axiom check hold the Lean statement, with [`lean-nonvacuous-premises`](rules/lean-proofs.md#lean-nonvacuous-premises), which leaves unchecked whether each example meets its premise non-trivially; whether the Lean statement says what the sentence of `spec/` says is review only, through the code-owner approval of `formal/`. Catches some for `Tested` claims: `@assert-count` binds a test, but the test's generator may never reach the claim's premise, which is how `audit-query-conservativity-cycles`, `audit-mt4-selective-survival` and `audit-reflection-first-values` were missed. None for summary sentences: the claim-by-claim sweep of the core wording was a review, run once.
- **Planned:** the todos `prove-tested-core-claims` and `prove-mt9-in-lean`, and `check-tested-statements`.

### presentation-dependence

**A verdict changes under a change the specification means to be irrelevant: a renaming, the order of declarations, a refinement declared rather than inferred, or an unrelated query, item or boundary added.**

- **Member if:** two states that are the same up to such a change get different verdicts.
- **Instances:** [`audit-alpha-equivalent-items`](design-review.md#audit-alpha-equivalent-items); [`audit-native-relation-inheritance`](design-review.md#audit-native-relation-inheritance); [`audit-unverified-cover-authority`](design-review.md#audit-unverified-cover-authority); [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles); [`audit-top-boundary-kind`](design-review.md#audit-top-boundary-kind); [`audit-disjoint-pair-name-order`](design-review.md#audit-disjoint-pair-name-order).
- **Covered now:** catches some. The α-variants of `test/differential-states.ts` and `test/alpha-equivalent-items.test.ts`, the query-conservativity seeds of the same differential, the order-reversing renaming of boundary names in `test/property-fuzz.test.ts`, which compares the boundary registry's guard verdicts step by step, and the locally nameless encoding of the Lean proofs. The query-conservativity check existed before `audit-query-conservativity-cycles` and failed only with `UL_FUZZ_MULTIPLIER` at 100.
- **Planned:** the todo `spec-adequacy-checks`: renaming of relations, handles and boundaries, and conservative extension.

### absence-read-as-verdict

**A rule turns missing information, such as an unregistered meet, an empty domain or an `Undetermined` authority, into a definite verdict by an inherited classical default, instead of leaving it open.**

- **Member if:** adding the missing information can flip the verdict to its opposite.
- **Instances:** [`audit-unregistered-meet-closed-world`](design-review.md#audit-unregistered-meet-closed-world); [`audit-universal-existential-import`](design-review.md#audit-universal-existential-import); [`audit-top-domain-quantifiers`](design-review.md#audit-top-domain-quantifiers); [`audit-reflection-authority-flattening`](design-review.md#audit-reflection-authority-flattening).
- **Covered now:** review only, by [`anti-inertia-audit`](rules/inquiry-guardrails.md#anti-inertia-audit).
- **Planned:** the todo `information-monotonicity`.

### spec-underspecified

**The specification does not decide a case, so the kernel, the oracle or the Lean proofs decide it and become the specification in fact.**

- **Member if:** the fix adds a rule to `spec/` rather than changing code.
- **Instances:** [`audit-spec-kernel-coupling`](design-review.md#audit-spec-kernel-coupling); [`audit-oracle-readings-promotion`](design-review.md#audit-oracle-readings-promotion); [`audit-unexecuted-syntax`](design-review.md#audit-unexecuted-syntax); [`audit-status-obstruction-mismatch`](design-review.md#audit-status-obstruction-mismatch); [`audit-free-handle-policy`](design-review.md#audit-free-handle-policy); [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report), whose reading the maintainer kept, so it may be no defect.
- **Covered now:** catches some. The clean-room oracle and its readings in `test/oracle/AMBIGUITIES.md` surface a gap when the oracle's author meets one.
- **Planned:** the todo `clean-room-reading-first`.

### over-blocking

**A guard refuses an input that the specification means to admit, such as a ratified example or a lawful entailment.**

- **Member if:** the input is a lawful refinement or entailment that the maintainer ratifies, and the kernel refuses it.
- **Instances:** [`audit-m1-indirect-overblocking`](design-review.md#audit-m1-indirect-overblocking); the field law of Case 2A that [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking) reproduces (the red-team review's O2), and the Latin-1 fix refused beside a lemma, which the same row records unreproduced (O1), both recorded as a limit of `M1` (i) by [`2026-12-24-links-to-the-narrowed-claim`](records/2026-12-24-links-to-the-narrowed-claim.md).
- **Covered now:** catches some. Three tests keep the ratified refinements of the worked examples admitted: §1's `B_all → B_1atm` in `test_quarantine_upstream_obstruction_and_selective_survival` of `test/calculus-and-quarantine.test.ts`, Case 2A of §2 in `test_m1_m2_admit_structural_singularities_and_refuse_contingent_excision` of `test/boundary-and-inquiry.test.ts`, and the attempts of Case 2B in `namedRefineCases` of `test/random-refinements.ts`.
- **Planned:** the todo `must-admit-corpus`.

### no-authority-model

**The party a guard constrains chooses the guard's inputs, such as items, criteria, boundaries, retractions or the route around the guard, and nothing says which moves that party may make.**

- **Member if:** the erasure uses only legal transitions, each chosen by the claimant.
- **Instances:** [`audit-chosen-derived-erasure`](design-review.md#audit-chosen-derived-erasure); [`audit-theorem-tracking-erasure`](design-review.md#audit-theorem-tracking-erasure) (open); [`audit-request-item-in-own-check`](design-review.md#audit-request-item-in-own-check); the red-team review's X1 (an unregistered synonym of the target), X2 (a property chosen to exclude the failure) and X3 (a parallel boundary that declares the counterexample's handle structural), which [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking) records; its X4 (a boundary declared and its domain closed with no `RefineBoundary`) and X5 (the counterexample retracted), which the todo `state-claimant-rights` recorded.
- **Covered now:** catches some. X3, X4 and X5 are refused to the claimant when the inquiry runs through `GovernedInquiry`: `test_x3_x4_and_x5_are_out_of_the_claimants_reach` and the refusal table `test_every_kind_a_role_does_not_hold_is_refused_to_it` of `test/governed.test.ts`, with `restore`'s rollback in `test/boundary-restore.test.ts`. What a claimant adds settles no conflict for `M1` and `M2` (CORE-23): `test_a_recorded_theorem_excuses_no_kept_handle` and `test_an_item_of_the_request_excuses_no_kept_handle`, and `test_an_act_of_the_claimant_turns_no_refusal_into_an_admission` on random states. The bare `InquiryEngine` still takes every transition from any caller, and the other instances are still found by red teams by hand.
- **Planned:** none for the rights model itself, which is done: CORE-21 ([`spec/core.md`](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7) states which party may make each transition, the deployment assumption it rests on and what it leaves outside `M1` and `M2`, and MT-11 ([`spec/metatheory.md`](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization)) states what a run of the claimant's transitions keeps, both decided by [`2026-12-19-transition-rights`](records/2026-12-19-transition-rights.md) and `Tested`. What that record leaves open is held where it routes it: the tracking lever of `audit-chosen-derived-erasure`, closed for refinements by [`2026-12-24-refinements-track-nothing`](records/2026-12-24-refinements-track-nothing.md) and held for recorded theorems by `audit-theorem-tracking-erasure`, X1 and X2 with `audit-m1-lawful-entailment-overblocking`, and the target residual, closed by [`2026-12-21-slot-closure`](records/2026-12-21-slot-closure.md), with the link on the target itself closed by [`2026-12-24-links-to-the-narrowed-claim`](records/2026-12-24-links-to-the-narrowed-claim.md).

## Kernel against spec

The implementation departs from a specification that is right; for a check of `scripts/`, the rule it holds stands for the specification.

### guard-bypass-by-route

**A guard exists but does not inspect some item constructor, special boundary or second transition that reaches the guarded effect.**

- **Member if:** the bypass works in a single fixed order, through a form or a route that the guard's code never reads.
- **Instances:** [`audit-m1-criterion-decoupling`](design-review.md#audit-m1-criterion-decoupling); [`audit-m1-guard-bypasses`](design-review.md#audit-m1-guard-bypasses); [`audit-top-boundary-meet`](design-review.md#audit-top-boundary-meet); [`audit-boundary-mutation-staging`](design-review.md#audit-boundary-mutation-staging); [`audit-declare-monotone-revocation`](design-review.md#audit-declare-monotone-revocation); the links `M1` (i) did not follow, on the target and through a constrained universal, a congruence, a recorded theorem, a reflection, `⊥` or a cover ([`2026-12-24-links-to-the-narrowed-claim`](records/2026-12-24-links-to-the-narrowed-claim.md)); [`narrowing-in-several-steps`](design-review.md#narrowing-in-several-steps).
- **Covered now:** catches some. The Lean comparison of `M1` and `M2` (`formal/ULFormal/Pi/Refine.lean` against `refineBoundary`) shares the specification's reading. For `M1` (i), the type check fails when a rule of item 14 has no entry in the table of the links or a kind of item no case where its literals are read, and three property tests compare the links with the program's own derivations, one premise by premise and two by adding `+δ(h)`, one of them on laws that read what was not known (CORE-22). Mutation testing finds branches no test exercises, not branches that are missing.
- **Planned:** the audit of [`time-of-check-guard`](#time-of-check-guard) covers the `Declare` route in part.

### out-of-sort-input

**A public entry accepts a name or a value outside the sort the specification intends, or throws where a refusal is due.**

- **Member if:** the fix is a refusal at the entry.
- **Instances:** [`audit-constraint-foreign-handles`](design-review.md#audit-constraint-foreign-handles); [`audit-refinement-foreign-handles`](design-review.md#audit-refinement-foreign-handles); [`audit-undeclared-boundary-references`](design-review.md#audit-undeclared-boundary-references); [`audit-reflection-level-domain`](design-review.md#audit-reflection-level-domain); [`audit-identifier-reuse`](design-review.md#audit-identifier-reuse); [`audit-cover-id-reuse`](design-review.md#audit-cover-id-reuse); [`audit-admission-throws`](design-review.md#audit-admission-throws).
- **Covered now:** catches some. Each entry that was fixed has its own refusal tests (`test/undeclared-boundaries.test.ts`, `test/constraint-foreign-handles.test.ts`, `test/refinement-foreign-handles.test.ts`, `test/admission-refusal.test.ts`). Nothing refuses by default, so a new entry starts open.
- **Planned:** the todo `default-deny-entries`.

### key-not-injective

**An internal identity encoding maps distinct items or pairs to one key.**

- **Member if:** two distinct inputs share a key.
- **Instances:** [`audit-composite-key-collision`](design-review.md#audit-composite-key-collision); [`audit-item-key-injectivity`](design-review.md#audit-item-key-injectivity); [`audit-item-key-role-order`](design-review.md#audit-item-key-role-order).
- **Covered now:** closes by construction: JSON pair keys, the reworked item key, and a registry state known by its identity, with `test/composite-keys.test.ts`, `test/item-key.test.ts` and `test/boundary-restore.test.ts`.
- **Planned:** none needed.

### checker-diverges-from-pi

**The derivation checker admits what `Π(Σ)` does not ground, or refuses what it does, through eigenvariables, congruence or skipped items.**

- **Member if:** a derivation's verdict disagrees with `Π(Σ)` on the same state.
- **Instances:** [`audit-eigenvariable-reflection`](design-review.md#audit-eigenvariable-reflection); [`audit-equiv-subst-eigenvariable`](design-review.md#audit-equiv-subst-eigenvariable); [`audit-deduction-freshness-and-congruence`](design-review.md#audit-deduction-freshness-and-congruence); [`audit-classical-check-completeness`](design-review.md#audit-classical-check-completeness).
- **Covered now:** catches some. `test/random-derivations.ts` and the deduction tests; no generated derivation combined `∀I` or `∃E` with reflection before `audit-eigenvariable-reflection`. The Lean proof of chained derivations ([`formal-derivations-chained`](design-review.md#formal-derivations-chained)).
- **Planned:** the todo `replay-lean-in-checkers`.

### differential-blind-spot

**The kernel, the oracle and the Lean proofs are compared only on generated inputs, and the generators never produce some feature of the specification.**

- **Member if:** the existing differential catches the defect once its generator is given the feature.
- **Instances:** [`audit-eager-ambiguous-meet`](design-review.md#audit-eager-ambiguous-meet); [`audit-lean-seams`](design-review.md#audit-lean-seams); [`audit-undeclared-boundary-queries`](design-review.md#audit-undeclared-boundary-queries); and, found by the class audit itself, that no generator draws a `Declare` or a meet replacement after a guarded transition, that is, a `RefineBoundary` request, a cover or a recorded theorem, nor a `CloseDomain` after a `RefineBoundary` request, the orders the instances of [`time-of-check-guard`](#time-of-check-guard) need.
- **Covered now:** none. Each gap was closed by adding its feature to one generator.
- **Planned:** a test of the generators' feature coverage, which the maintainer approved on 2026-12-15 for the design that follows `audit-m1-lawful-entailment-overblocking`: each generator reports the transitions and features it reaches, and the test fails when no generator reaches a transition of `spec/core.md` §2 item 7.

### unbounded-input-cost

**A public entry, or a check that reads the tree, accepts an input whose processing cost has no bound that the specification, or the rule the check holds, states.**

- **Member if:** the fix bounds the input at the entry, or bounds the work done on it, or states that no bound holds.
- **Not a member if:** the input is outside its sort (`out-of-sort-input`).
- **Covered now:** none.
- **Instances:** the todos `item-key-atom-quadratic`, `deep-item-evaluation-cost` and `closed-stage-chain-cost`.

## Evidence and text

A check, a label or a description says more than it exercises.

### vacuous-evidence

**A check, a label or a returned value passes without exercising what it names.**

- **Member if:** mutating the claimed behaviour leaves the check green.
- **Instances:** [`audit-evidence-label-integrity`](design-review.md#audit-evidence-label-integrity); [`audit-closure-pass-bound`](design-review.md#audit-closure-pass-bound); [`audit-definition-min-level`](design-review.md#audit-definition-min-level); [`audit-lean-anonymous-examples`](design-review.md#audit-lean-anonymous-examples); [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values); the refinement result's `originalExcludedPreserved`, the constant `true`, removed by [the record of the one-way rules](records/2026-12-22-core-rules-one-way.md); the todos `verify-release-step-pinned`, `main-guard-through-link`, `test-gate-spawn-timeouts` and `evaluate-boundary-system-model`.
- **Covered now:** catches some. Stryker on `src/` and the mutation gate of [`mutation-diff-gate`](rules/mutation-runs.md#mutation-diff-gate); `@assert-count`. Anonymous Lean examples close by construction. The scripts and the assumptions of the Lean proofs are not mutated.
- **Planned:** the todos listed.

### example-not-executed

**A worked example states a verdict that no test asserts.**

- **Member if:** the example's bound test asserts less than the verdicts the example states.
- **Instances:** Case 2A of worked-examples §2, whose `ℝ*` universal is stated `Grounded` while its bound test asserts only the refinement's admission and the status on `ℝ` (the todo `case-2a-grounding-steps`); the heading of WE-1's stage `Σ₂`, restated by [the record of the one-way rules](records/2026-12-22-core-rules-one-way.md).
- **Covered now:** catches some. The tests of the worked examples are bound by id, and some assert less than their example states: Case 2A of WE-2 asserts the refinement's admission and the status on `ℝ` only.
- **Planned:** the todo `spec-adequacy-checks`: each bound test asserts every verdict its example states.

### stale-text

**A description, a glossary entry, frontmatter or a citation lags the specification it describes.**

- **Member if:** the fix changes only prose or a link.
- **Instances:** [`audit-terminology-drift`](design-review.md#audit-terminology-drift); [`audit-stale-descriptions`](design-review.md#audit-stale-descriptions); [`audit-stale-texts-at-v1`](design-review.md#audit-stale-texts-at-v1); [`governance-release-frontmatter`](design-review.md#governance-release-frontmatter); the todos `glossary-conflict-kinds`, `formal-readme-conflict-kind`, `cite-sections-by-heading`, `check-bare-slug-citations` and `link-text-backtick-rule`.
- **Covered now:** catches some. dev-method `links-resolve` and `slugs-resolve`, `npm run spec-graph`, the frontmatter check of `test/release-frontmatter.test.ts`, and `test/record-links.test.ts`, which keeps a record from linking a todo's entry but at a commit ([`records-outlive-todos`](rules/project-records.md#records-outlive-todos)).
- **Planned:** the todos listed.

## Process and governance

A decision or a gate rests on something nobody checked.

### wrong-decision-premise

**A decision or a judgment rests on a factual premise that was false and could have been checked before deciding.**

- **Member if:** a later check overturns the premise, not the preference.
- **Instances:**
  - the premise of [the record on settled and possible conflicts](records/2026-12-12-settled-and-possible-conflicts.md), that nothing reported tells the two kinds of conflict apart, which the code review of its change refuted, corrected in `320c5e8`;
  - the first reading of the red-team review of `3d449f6`, that none of its findings met a reopen condition of [`audit-m1-indirect-overblocking`](design-review.md#audit-m1-indirect-overblocking), overturned the same day by the alias route that [`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking) records as meeting its first clause;
  - the first draft of that row, which read the decision of 2026-11-28 as not counting a law of the boundary, while that decision counts every conditional `Live` on `B` or above and M1(i)'s own `Marked` example in `spec/core.md` has the law's form, corrected in `e87824a`;
  - the todo `state-claimant-rights`, which cited a decision of lang-spec that nobody could find, a citation dropped in `4c613c4`.

  Two of the four came from the manager session's own work, and two were caught only after the maintainer had decided.
- **Covered now:** catches some. A fresh reviewer, as dev-method's Review asks, caught three of the four, each after the decision had been drafted.
- **Planned:** the rule [`decisions-list-premises`](rules/project-records.md#decisions-list-premises).

### gate-trusts-its-input

**A governance gate compares hand-picked fields, passes its own arguments through, runs code from the tree it judges, or changes meaning when a tool is upgraded.**

- **Member if:** an adversarial or upgraded input passes the gate unchanged.
- **Instances:** [`governance-pr-flow`](design-review.md#governance-pr-flow); [the comparison of forge settings](records/2026-12-13-forge-settings-compared.md), the third finding of its kind; [the release gate on spec-graph](records/2026-12-14-release-gate-on-spec-graph.md), where spec-graph let 31 of 45 adversarial cases pass; [the release gate on every tag](records/2026-12-14-release-gate-on-every-tag.md) and the holes it lists; [dev-method 1.9.0 and the ledger's anchors](records/2026-12-13-dev-method-1-9-0-and-ledger-anchors.md), where 226 relations moved with every check still passing; [spec-graph 0.30.0](records/2026-12-14-spec-graph-0-30-0-and-spec-guard-0-37-0.md), whose re-certification of the gate's contract nothing enforced then; [spec-graph certified by its files](records/2026-12-22-spec-graph-0-30-0-certified-by-its-files.md), which makes a bump fail until `CERTIFIED_SPEC_GRAPH` and a record name its files; the todos `certify-checker-bumps`, `tags-checked-from-main`, `shallow-checkout-guard`, `pin-main-branch-protection`, `tighten-forge-data`, `mutation-base-release-tags`, `check-workflow-hardening` and `git-graft-file-warning-on-windows`.
- **Covered now:** closes by construction for the rulesets the scheduled run reads, compared whole with a pinned answer ([`forge-settings`](rules/merge-flow.md#forge-settings)), and for the files of the spec-graph package the release gate runs, which must be the files a record certifies ([`spec-graph-certified`](rules/release-process.md#spec-graph-certified)); review only for what `forge-settings` leaves unchecked, for whether that record re-read the contract, and for what the package reaches outside its folder. Catches some for the release gate, through an adversarial corpus.
- **Planned:** the todos listed.

## Review questions

The review questions, one for each class of spec semantics and one for [`wrong-decision-premise`](#wrong-decision-premise), are written in the rule [`review-class-questions`](rules/merge-flow.md#review-class-questions), where the code-owner approval of `docs/rules/` holds them.
