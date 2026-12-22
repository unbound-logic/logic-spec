# Read the core's rule lines one way, and its authority sentences in one state

**Decided:** 2026-12-22 by Norman, whose answer the manager session relayed: 「逐字核准，開 PR」 ("approve word for word, open the pull request") on the texts and the two new todos, 「不發，下一版更正」 ("issue none, correct in the next version") on an erratum for v1.0.0 and v1.0.1, 「照現況，另開一列」 ("as it stands, open a row for it") on elimination rules for `-(A ∨ C)` and `-∃`, and 「移除」 ("remove") on the kernel's field, each the label of an option chosen. The answer covers each text of this record's pull request word for word, the removal of the kernel's field, and the row and the todos it opens.

## Context

The core wording sync ([`2026-12-13-core-summary-wording`](2026-12-13-core-summary-wording.md)) left six sentences unchecked, or held by no test, and one field of the kernel that claims `M2` for every admitted refinement. They are sentences of items 10, 11, 12 and 14 of [`spec/core.md`](../../spec/core.md), a heading of WE-1 and an entry of the glossary. Item 14 governs items 8 to 12 where they disagree, so a sentence that says more than item 14 does is corrected here, and no rule changes.

## Options

**Restate each sentence as what the rules do, beside the test or theorem that fails if it is false (chosen).** Each sentence was read in each of its readings, and each reading was run on the kernel and the oracle, or proved.

*Leave the sentences, since item 14 governs.* It is rejected: a reader of item 12 alone concludes from `⟺` that a refuted conjunction refutes a conjunct, and the glossary repeats it with no word on item 14.

*Keep `⟺` in item 12 and add one sentence that limits it.* It is rejected: each line would still state what the added sentence takes back, and a quotation of a line would carry only the line.

*Replace the lines of item 12 by references to the rows of item 14.* It is rejected: the lines carry what the rows do not, such as the sub-proofs of `∀I` and `∃E`, and a reader would lose the summary.

*Change the rules so that each `⟺` holds.* It is rejected here: four of the converses, such as that of `-(A ∧ C)`, name no part, so a rule for them would invent one. Two do name their parts, `-(A ∨ C)` and `-∃`, but the converse of `-(A → C)`, which names its parts too, was dropped on 2026-11-25 because it brings back LEM and DNE. Whether the calculus should have those two is the row [`refuted-disjunction-elimination`](../design-review.md#refuted-disjunction-elimination).

For the kernel's field:

**Remove `originalExcludedPreserved` (chosen).** It is the constant `true`, and only three assertions, in two tests, read it. A caller who wants the status after a refinement evaluates the universal, as for any other transition.

*Compute it from an evaluation after the refinement.* It is rejected: `refineBoundary` would evaluate after it has recorded the transition, where an ambiguous meet makes the evaluation throw, and a boolean has no value to give when the universal was in `Collision` before.

*Return the status after as a value beside `originalStatusBefore`.* It is rejected for the same evaluation after the transition. If a caller needs it, it is a new field with a test of its own.

## Decision

- **Item 10.** A ground is `Live` by some DAG whose premises are `Live`, not by every DAG of it. Whether a derived ground is `Live` after a collision is read in the state after it. DAGs that were `Live` before keep nothing `Live` by themselves.
- **Item 11.** `Live` authority is not monotone along transitions, and neither a new `Collision` nor the kind of the transition marks when it is lost.
- **Item 12.** Each line gives rules. It introduces a compound from its parts, and the lines of `~`, `∧`, `∀` and `A → ⊥` say where a compound gives its parts back. It defines no compound, so a compound that is observed, or that another rule of item 14 concludes, can be a ground without what its line asks for.
- **Item 14.** Every `Live` record has a provenance DAG, proved in Lean as `pi_live_iff_derivation`.
- **WE-1.** The `Retract`s discharge `O_rev`, and the refinement does not.
- **The kernel.** A refinement's answer reports the status that `M2` read before, and claims nothing of the status after.

The glossary and the metatheory say the same where they state the same claims. Where the decisions of 2026-11-25 on negation, conjunction, disjunction and quantifiers say "iff" or "requires" of a compound, they are read as these rules, and their rows link this record.

## Premises

Each was checked on 2026-12-22 against `main` at `5717dc4`, with Node v24.22.1 and the pinned Lean toolchain; the tests are those of this record's pull request.

- Item 14 governs items 8 to 12 where they disagree, and its table has no row that gives a part from `-(A ∨ C)` or `-∃`: checked against item 14 of `spec/core.md`.
- The decisions of 2026-11-25 in the rows `layer4-negation-vs-exclusion`, `layer4-conjunction-disjunction-covers` and `layer5-content-and-coreference` say `⟺`, "iff" or "requires" of the compounds restated here: checked by `git grep -nE "iff|⟺|requires" 5717dc4 -- docs/design-review.md`.
- The converse of `-(A → C)` was dropped on 2026-11-25 because it brings back LEM and DNE: checked against the row `layer4-implication-and-curry-barrier` and [`tension-biconditional-revives-lem`](../../spec/metatheory.md#tension-biconditional-revives-lem).
- A ground whose DAG had only `Live` nodes can lose authority to a collision on a disjoint boundary: checked by `test_a_dag_live_before_a_collision_need_not_keep_its_ground_live` and by the Lean theorem `upstream_counterexample`.
- A record is `Live` exactly when a finite derivation of it has only `Live` nodes on unobstructed slots: checked by the Lean theorem `pi_live_iff_derivation` and by `test_a_record_is_live_exactly_when_a_dag_of_live_premises_reaches_an_unobstructed_slot`.
- An observation, a `Retract` and a `Withdraw` can each take `Live` authority away and can each take nothing away, a new `Collision` can lose nothing, and `Live` authority can be lost with no new `Collision` and no `Retract`: checked by `test_no_single_kind_of_transition_marks_a_loss_of_live_authority`.
- An observed `∧`, `∨`, `∀` or `∃` by itself gives no part but by `∧E` and `∀E`, and an observed `~A` gives its part: checked by `test_a_compound_can_be_a_ground_without_what_its_line_asks`.
- Each introduction, `∧E` and `∀E` conclude with what their lines ask for and not without it: checked by `test_each_introduction_needs_all_its_line_asks` and `test_the_connective_lines_hold_at_every_slot`.
- The two `Retract`s of WE-1 empty `O_rev` before the refinement: checked by `test_quarantine_upstream_obstruction_and_selective_survival`.
- An admitted refinement can erase the refutation that the field claimed to preserve, when its counterexample is derived or its universal is constrained: checked by `test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample`.
- No code outside the tests reads the field, and the package is not published: checked by `git grep -n originalExcludedPreserved` and by `"private": true` in `package.json`.

## Consequences

This permits a compound to be a ground of its own, as when a disjunction is refuted by one observation, and a reader to use each line of item 12 as a rule. It excludes the readings that a refuted conjunction refutes a conjunct, that an observed existential names a witness, that a DAG once `Live` protects its conclusion, and that a refinement's answer vouches for the status after it.

An implementation built on an old sentence alone may differ from item 14, which governed before too: one that eliminates a compound by a `⟺` line, that asks every DAG of a ground to be `Live`, or that evaluates again only after a new `Collision` or a `Retract`. It should be checked against item 14.

- The texts of the releases v1.0.0 and v1.0.1 carry the old sentences. They stay as published, and the next release carries these.
- The type `M1Result` loses a field, which is a change of the kernel's public type.
- Each restated claim keeps its status `Tested`.

**Reopen if:** a state is found where the kernel or the oracle breaks a restated sentence; or a rule of item 14 is added that gives a part from a compound, for instance by the row `refuted-disjunction-elimination`; or a caller of the kernel needs the status after a refinement from its answer.

## Rules changed

None. The sentences are claims of `spec/` and entries of `docs/glossary.md`, not rules of `docs/rules/`.
