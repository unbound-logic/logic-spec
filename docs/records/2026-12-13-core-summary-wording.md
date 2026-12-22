# Bring the summary sentences of the core in line with the restated claims

**Decided:** 2026-12-13 by Norman, in his answers to the two wording batches of `sync-core-wording`, which the manager session relayed

## Context

A sweep of `spec/core.md` on 2026-12-09 found summary sentences that say more than the restated metatheorems and the evaluation program of item 14 support. The todo `sync-core-wording` collected five of them, and two claims to check against the kernel, each to be restated only if it failed. All seven sentences are listed below; the checks and the companions are described after the list.

- CORE-7's `Retract` (item 2) said that `(B, A)` "returns toward `Open` without fabricating the opposite polarity". [`repro-retract-reinstates-exclusion`](../design-review.md#repro-retract-reinstates-exclusion) turns a slot that is `Grounded` through the retracted ground alone `Excluded`, and MT-6 (1) was restated, for states in which no stage-indexed reflection item reads the current stage, to "reveals, creates nothing" by [`audit-mt6-retraction-overclaim`](../design-review.md#audit-mt6-retraction-overclaim).
- CORE-10 said that a revision obligation lasts "until discharged via `Retract` or `RefineBoundary`". Item 14 gives `Rev(B, A)` exactly while `(B, A)` is in `Collision`, and the kernel showed three things: the admitted refinement of [`repro-refinement-stays-in-collision`](../design-review.md#repro-refinement-stays-in-collision) leaves its universal in `Collision` with its obligation; a `Withdraw` ends a collision; and so does a new observation that obstructs a `Live` premise.
- CORE-8 said that the leaves of a provenance DAG are base grounds or structural axioms in `C_B`. MT-1 (2) and `piOn_premise_free_of_nonVacuous` also name structural facts outside `C_B`, premise-free recorded theorems and the closure of an empty domain.
- WE-4 derived a conditional and an arbitrary item "by `No-Gaps`", which (C5) gives for atoms and congruence items only.
- CORE-7's `M2` sentence stated non-erasure without MT-7 (1)'s premise of a base counterexample observation that is not retracted. [`audit-mt7-statement`](../design-review.md#audit-mt7-statement) had decided to reword it.
- CORE-5 said that "the order in which boundaries and covers are registered does not change the outcome".
- CORE-6's Anti-Equivocation said that evidence about `t'` interacts with prior grounds on `(B, A(t))` only through a witnessed `t' ≈ t`.

Both checks failed against the kernel at `f20e850`:
- **CORE-5.** A meet and a disjointness of one pair, requested in either order, leave one cover valid in one order and invalid in the other. A cover whose cell refines its target only after a meet is refused before that meet.
- **CORE-6.** Evidence about `t2` turned `(B, A(t))` from `Grounded` to `Open` through a universal, and from `Grounded` to `Collision` through an incompatibility, with no `≈` witnessed.

The sweep had named the glossary's entry for `Retract`, but not three other entries of `docs/glossary.md` and one sentence of WE-1 that said the same things; the batch listed all five as choices of their own.

## Options

The batch offered these options for each sentence:

- **`Retract`** (CORE-7 item 2):
  - (a) state MT-6 (1) with its reflection premise in CORE-7;
  - (b) cite MT-6 (1) "under its premise on reflections".
- **The `M2` sentence** (CORE-7):
  - (a) MT-7 (1)'s premise and wording, as decided on 2026-12-06;
  - (b) (a) together with a sentence that the narrowing itself keeps the universal's status whatever refutes it.
- **WE-4**:
  - (a) cite bivalence (MT-9 (1)) and (C6) in all three steps that cite `No-Gaps`;
  - (b) only the two steps the sweep named;
  - (c) restrict `A` to atoms.
- **CORE-5**:
  - (a) say that a cover's judgment does not depend on when it was registered, and that the order can still decide what is registered through refusals;
  - (b) the first half alone.
- **CORE-6**:
  - (a) state the admission guard the kernel enforces and the congruence part, and say that evidence about `t'` can still reach `(B, A(t))` through items that link the handles;
  - (b) a narrowed "only through a witnessed `≈` or items that link the handles".
- **Each companion** (`docs/glossary.md` entries `Pure Cancellation (Retract)`, `Revision Obligation`, `Well-Founded Provenance (DAG)` and `Non-Erasure Scope-Shrinkage (M2)`, and WE-1 Stage `Σ₂`):
  - (a) reword it to match;
  - (b) leave it as it was.

The second batch, written after review r1 of the pull request, offered these options:

- **The `RefineBoundary` sentence** (CORE-7 item 3):
  - (a) say that a refutation by a base counterexample is not erased and that one by a derived counterexample can be, and why;
  - (b) name the base case alone.
- **A refinement and the obligation** (CORE-10, and the glossary entry `Revision Obligation`):
  - (a) delete the sentence that a refinement leaves the universal it narrows as it was;
  - (b) confine it to a universal whose `+` record is observed and whose refutation is by a base counterexample.
- **The binding of `test_mt7_refinement_keeps_the_status_m2_read` under CORE-7**:
  - (a) delete it, leaving the test bound under MT-7;
  - (b) keep it, with a reason confined to M2's base case.
- **MT-7's `Proof:` text** and its reading in `formal/README.md`:
  - (a) say on which cases the admission alone keeps the status that `M2` read, and that it does not in general;
  - (b) the same, keeping what the Lean comparison asserts in MT-7, and dropping only the status clause in `formal/README.md`.
- **Anti-Equivocation** (CORE-6):
  - (a) state the admission guard, and name two routes by which a record about an individual that `B` does not admit still reaches `B`;
  - (b) state the guard alone.
- **`Retract`** (the glossary entry, and CORE-7's own sentence):
  - (a) state the reflection premise before "creates none";
  - (b) point the glossary to CORE-7's premise, and keep CORE-7's sentence with one added on the first value of a reflection.
- **WE-1's check at `Σ₂`**:
  - (a) name it a refutation check, drop "(never erased)" and "with explicit narrowing provenance", and rename the section;
  - (b) drop the two phrases alone.
- **The ledger rows decided before 2026-12-13 that state a restated claim**:
  - (a) link this record from each status cell;
  - (b) leave them.
- **A ledger row for an erasure that the refiner can choose**:
  - (a) none, with the caveat stated in this record;
  - (b) an open row with no release target.
- **The trigger of a todo for the sentences left unsure**:
  - (a) after `report-possible-conflicts`;
  - (b) the date 2027-01-10;
  - (c) after `prove-tested-core-claims`.
- **Test titles, messages and comments, and the doc comment of `retract`**:
  - (a) reword them to match;
  - (b) leave them.

## Decision

On 2026-12-13 Norman answered the batch: 「全部照建議」 ("all as recommended"). These are the choices it made:

- `Retract` (a) and its glossary entry (a).
- CORE-10 and the first sentence of `RefineBoundary` as written, with the glossary entry `Revision Obligation` (a) and WE-1 (a).
- CORE-8 as written, with its glossary entry (a).
- WE-4 (a).
- `M2` (a), with its glossary entry (a).
- CORE-5 (a).
- CORE-6 (a).

The batch's `@assert-count` bindings and its three repro tests come with these choices:
- Bindings to the Lean theorems behind the sentences: `pi_mt6_retract_reveal_only`, `pi_mt6_open_unless_derivable`, `pi_mt7_non_erasure`, `piOn_premise_free_of_nonVacuous`, `pi_mt1_underivable_false` and `pi_mt1_cycle_false`. These bindings make no item `Proved`.
- Bindings to the kernel tests that hold the restated sentences.
- `test_revision_obligation_lasts_while_the_collision_does`, `test_the_order_of_registration_decides_only_through_refusals` and `test_evidence_about_a_handle_reaches_another_without_congruence`.

The batch also bound `test_fuzz_inquiry_dynamics_quarantine_and_biased_conflict_graphs` of `test/property-fuzz.test.ts` under CORE-10. spec-guard reads that file as binary and cannot count a symbol in it, so that binding was left out; `test_revision_obligation_lasts_while_the_collision_does` holds the sentence.

Review r1 of the pull request found that two chosen sentences say more than the kernel gives: S2's refinement sentences, refuted by `test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample`; and Anti-Equivocation's consequence clause, refuted by `test_a_record_about_an_individual_b_does_not_admit_reaches_b`. An audit of the other chosen sentences, made while answering it, found a third: the glossary's `Retract` entry without MT-6 (1)'s premise, refuted by `test_mt6_retract_needs_no_first_reflection_value`. Review r2 found that MT-7's `Proof:` text and one of its binding reasons still stated the first. Since the same class was found twice, the second batch searched the repository by claim, not by location, and restated or kept, with a reason, every sentence that restates one of the three. On 2026-12-13 Norman answered a second batch: 「全部照建議」 ("all as recommended") for every item but the ledger row, and 「(b) 開 open row」 ("(b), open a row") for the row.

These are the choices it made:

- `RefineBoundary` (a), with MT-7's `Proof:` text (a) and its reading in `formal/README.md` (a).
- A refinement and the obligation (a), in CORE-10 and in the glossary entry `Revision Obligation`.
- Anti-Equivocation (a).
- `Retract` (a), in the glossary entry and in CORE-7's own sentence.
- WE-1's check at `Σ₂` (a).
- The decided ledger rows (a).
- The todo's trigger (a).
- The test titles, messages and comments, and the doc comment of `retract` (a).
- A ledger row for an erasure that the refiner can choose (b): [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure).

These bindings and links come with them:
- New bindings: `test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample` under CORE-7 and under MT-7, and `test_handle_authentication_checks_the_criterion` and `test_a_record_about_an_individual_b_does_not_admit_reaches_b` under CORE-6. The three tests were committed before the wording, to pin what review r1 found.
- Reasons changed: of `test_revision_obligation_lasts_while_the_collision_does` under CORE-10, of `test_mt7_refinement_keeps_the_status_m2_read` under MT-7, and of WE-1's `test_quarantine_upstream_obstruction_and_selective_survival`.
- Deleted: the binding of `test_mt7_refinement_keeps_the_status_m2_read` under CORE-7. The test stays bound under MT-7.
- The status cells of [`layer1-collision-quarantine`](../design-review.md#layer1-collision-quarantine), [`layer3-boundary-composition`](../design-review.md#layer3-boundary-composition), [`layer4-negation-vs-exclusion`](../design-review.md#layer4-negation-vs-exclusion) and [`layer5-content-and-coreference`](../design-review.md#layer5-content-and-coreference) link this record. Each states a claim this record restates, and stays as the record of its decision.

The three claims were searched for by claim over `spec/`, `docs/`, `README.md`, `formal/`, `test/` and `src/`, with `git grep -n -I -E` and these terms: for the refinement claim, `never erase|not erased|non-erasure|Non-Erasure|keeps the status|keep the status|keeps its status|leaves the universal|leave the universal|as it was|status it had|status M2 read|status that M2 read|stays refuted|remains refuted|stays Excluded|remains Excluded|refutation survives|survives the refinement|does not erase|cannot erase|can.t erase|erases? (the|a|no) refutation|refutation (is|stays|remains) (kept|preserved|intact)|preserv\w* the refutation|immuniz`; `discharg\w*`, case-insensitive, on lines that also match `refine|narrow|retract`; and `[Pp]reserv\w*|[Nn]on_?[Ee]rasure`; for Anti-Equivocation, `does not admit|do not admit|doesn.t admit|not admitted by|outside .?Dom\(B|∉ .?Dom\(B|reaches no|reach no|cannot reach|can.t reach|never reach|no evidence about|evidence about an? (individual|handle)|Anti-Equivocation|anti-equivocation|equivocat|foreign (handle|individual)|zero-leakage|leak`, and `many-sorted|only through|interacts? with`; for `Retract`, `creates? (none|no |nothing)|creating none|adds? nothing|adding nothing|add nothing|reveal\w*|fabricat\w*|toward .?Open|returns? (\(B, A\) )?(to|toward) .?Open|reveal-only|only reveals|purely|Pure Cancellation|pure cancellation|prasajya|cancels purely`. The search found the refinement claim in the kernel's code as well: `refineBoundary` returns `originalExcludedPreserved: true` for every admitted refinement. This pull request changes no kernel code, so [`check-core-unsure-sentences`](https://github.com/unbound-logic/logic-spec/blob/e84e3f756891b77905dc87c5108e7a5793c7dd19/docs/todo.md#check-core-unsure-sentences) records it as a kernel fix.

## Consequences

The summary sentences of items 5 to 10, WE-1 and WE-4 of `spec/worked-examples.md`, MT-7's `Proof:` text and its reading in `formal/README.md`, and their glossary entries now say what item 14 and the restated metatheorems give.

- A retraction is read as revealing records that a conflict suppressed, possibly of the opposite polarity, and, when no reflection reads the current stage, creating none.
- A revision obligation lasts exactly while its collision does, and any transition that ends the collision discharges it.
- The leaves of a provenance DAG are the premise-free instances of item 14.
- `M2` holds while the base counterexample stands.
- A refinement keeps a refutation by a base counterexample and can erase one by a derived counterexample: tracking its universal or its criterion instances can close a possible conflict on the counterexample's only `Live` premise. An observation that tracks the same item erases the same refutation with no refinement.
- A cover's judgment does not depend on when it was registered, but the order of requests can decide what is registered.
- Anti-Equivocation is the admission guard of `I_B` together with the congruence condition; a record about an individual that `B` does not admit can still reach `B`, and evidence can still travel between handles through items that link them.

The refiner chooses `δ` and the universal, so the erasure of a refutation by a derived counterexample can be chosen. Norman opened the row [`audit-chosen-derived-erasure`](../design-review.md#audit-chosen-derived-erasure) for it (option (b)), on the manager's recommendation: an observation is evidence, while `δ` is a choice by the party that `M1` and `M2` constrain, and neither [`audit-wfs-collision-over-report`](../design-review.md#audit-wfs-collision-over-report) nor [`audit-mt7-statement`](../design-review.md#audit-mt7-statement) weighed that the tracked items can be chosen. On 2026-12-13 Norman approved the text of the row and of its reproduction as drafted: 「照草稿核准」 ("approved as drafted"). The batch had recommended no row (option (a)) on this evidence, which the row keeps: an `Observe⁺` that tracks the same item erases the same refutation with no refinement (`test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample`), so the erasure is the reading `audit-wfs-collision-over-report` decided for every transition that tracks such an item, and a guard on `δ` alone would not prevent it; `audit-mt7-statement` confined `M2` to base counterexamples, knowing that a derived one can vanish; and the erasure leaves a revision obligation on the premise whose conflict it closed. Until the row is decided, the restated sentences hold as written: a refinement can erase a refutation by a derived counterexample.

Each of the six Lean theorems is bound under the item whose sentence it stands behind, so renaming or deleting one fails `npm run verify`. Every item stays `Tested`. No kernel code and no Lean proof changed; the doc comment of `retract` in `src/engine.ts` was reworded.

The sentences the sweep of 2026-12-09 left unsure, and those found while checking, are the todo [`check-core-unsure-sentences`](https://github.com/unbound-logic/logic-spec/blob/e84e3f756891b77905dc87c5108e7a5793c7dd19/docs/todo.md#check-core-unsure-sentences).

This permits a reader to take each restated sentence at its word: each is held by a test, and where a Lean theorem stands behind it, by that theorem too. It excludes the readings that the reproductions refuted:
- a retraction that cannot reinstate an exclusion;
- an obligation that only a `Retract` or a `RefineBoundary` discharges;
- a refinement that always discharges the obligation of the universal it narrows;
- a refinement that never erases a refutation of the universal it narrows;
- an order of registration that never matters;
- evidence that never crosses handles without `≈`;
- a ground on `B` that never concerns an individual `B` does not admit.

Rejected alternatives:
- Citing MT-6 (1) "under its premise" without stating it, since CORE-7 is where `Retract` is read.
- Adding to `M2` that the narrowing keeps the universal's status whatever refutes it, since it is false: tracking the items of a refinement, its universal and its criterion instances, can close a possible conflict on the only `Live` premise of a derived counterexample and erase the refutation (`test_a_refinement_can_erase_a_refutation_by_a_derived_counterexample`).
- Restricting WE-4 to atoms, since Derivation 4A is about a non-atomic item.
- A CORE-5 sentence silent on refusals, since it invites the reading that the kernel refutes.
- A CORE-6 "only through" with a closed list of links, since a chain of conditionals links two handles with no single item naming both, and nothing would test such a list.
- A silent `RefineBoundary` sentence that names only the base case, since the silent version was read as covering every counterexample.
- A CORE-10 sentence confined to an observed `+` record and a base counterexample, since the bullet already says that the obligation lasts exactly while the collision does, whichever transition ends it.
- Keeping `test_mt7_refinement_keeps_the_status_m2_read` bound under CORE-7, since no sentence of item 7 claims what it checks beyond M2's base case, which two bindings already hold.
- Keeping in MT-7's `Proof:` text what the Lean comparison asserts, since that is a fact about Lean matching the kernel, not about the property.
- An Anti-Equivocation sentence that states the guard alone, since it leaves the reader to infer the promise about what reaches `B` that the kernel breaks.
- A `Retract` sentence that states "creates none" before its premise, or that adds a sentence for the case without it, since stating the premise first scopes "creates none" as MT-6 (1) does.
- Keeping WE-1's label `M2 Check` and its section heading, since WE-1's counterexample is derived and `M2` does not cover it.
- Leaving the decided ledger rows without a link, since a reader of a row would find no pointer to the restatement.
- A date as the todo's trigger, since a date fires the daily alarm while the todos ahead of it are unfinished; and the trigger after `prove-tested-core-claims`, which is five todos away.
- No ledger row for an erasure that the refiner can choose, with the caveat stated in this record alone, since the decided rows weighed the over-report as a reading of the program, not as a choice of the party that `M1` and `M2` constrain.

**Reopen if:** a kernel run or a Lean proof gives a counterexample to a restated sentence. Examples:
- a record present after a retraction, under the reflection premise, that `Π⁺` did not derive before it;
- an admitted refinement after which a refutation by a base counterexample in force is gone;
- a `Rev(B, A)` reported for a slot not in `Collision`, or missing from one in it;
- a premise-free instance of item 14 that is not among the leaves listed;
- two orders of the same accepted registrations that judge one cover differently;
- an observation naming a handle that fails `I_B` that is admitted.

## Rules changed

None. The sentences reworded are claims of `spec/` and entries of `docs/glossary.md`, not rules of `docs/rules/`.
