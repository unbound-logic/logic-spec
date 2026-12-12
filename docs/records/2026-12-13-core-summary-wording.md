# Bring the summary sentences of the core in line with the restated claims

**Decided:** 2026-12-13 by Norman, in his answer to the wording batch of `sync-core-wording`, which the manager session relayed

## Context

A sweep of `spec/core.md` on 2026-12-09 found summary sentences that say more than the restated metatheorems and the evaluation program of item 14 support. The todo `sync-core-wording` collected five of them, and two claims to check against the kernel, each to be restated only if it failed. All seven sentences are listed below; the checks and the companions are described after the list.

- CORE-7's `Retract` (item 2) said that `(B, A)` "returns toward `Open` without fabricating the opposite polarity". [`repro-retract-reinstates-exclusion`](../design-review.md#repro-retract-reinstates-exclusion) turns a slot that is `Grounded` through the retracted ground alone `Excluded`, and MT-6 (1) was restated to "reveals, creates nothing" by [`audit-mt6-retraction-overclaim`](../design-review.md#audit-mt6-retraction-overclaim).
- CORE-10 said that a revision obligation lasts "until discharged via `Retract` or `RefineBoundary`". Item 14 gives `Rev(B, A)` exactly while `(B, A)` is in `Collision`, and the kernel showed three things: an admitted refinement leaves the universal in `Collision` with its obligation; a `Withdraw` ends a collision; and so does a new observation that obstructs a `Live` premise.
- CORE-8 said that the leaves of a provenance DAG are base grounds or structural axioms in `C_B`. MT-1 (2) and `piOn_premise_free_of_nonVacuous` also name structural facts outside `C_B`, premise-free recorded theorems and the closure of an empty domain.
- WE-4 derived a conditional and an arbitrary item "by `No-Gaps`", which (C5) gives for atoms and congruence items only.
- CORE-7's `M2` sentence stated non-erasure without MT-7 (1)'s premise of a base counterexample observation that is not retracted. [`audit-mt7-statement`](../design-review.md#audit-mt7-statement) had decided to reword it.
- CORE-5 said that "the order in which boundaries and covers are registered does not change the outcome".
- CORE-6's Anti-Equivocation said that evidence about `t'` interacts with prior grounds on `(B, A(t))` only through a witnessed `t' ≈ t`.

Both checks failed against the kernel at `f20e850`:
- **CORE-5.** A meet and a disjointness of one pair, requested in either order, leave one cover valid in one order and invalid in the other. A cover whose cell refines its target only after a meet is refused before that meet.
- **CORE-6.** Evidence about `t2` turned `(B, A(t))` from `Grounded` to `Open` through a universal, and from `Grounded` to `Collision` through an incompatibility, with no `≈` witnessed.

The sweep had not named four companion sentences of `docs/glossary.md` and one of WE-1 that said the same things, and the batch listed them as choices of their own.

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

## Consequences

The summary sentences of items 5 to 10 and their glossary entries now say what item 14 and the restated metatheorems give.

- A retraction is read as revealing records that a conflict suppressed, possibly of the opposite polarity, and creating none.
- A revision obligation lasts exactly while its collision does, and any transition that ends the collision discharges it.
- The leaves of a provenance DAG are the premise-free instances of item 14.
- `M2` holds while the base counterexample stands.
- A cover's judgment does not depend on when it was registered, but the order of requests can decide what is registered.
- Anti-Equivocation is the admission guard of `I_B` together with the congruence condition, and evidence can still travel between handles through items that link them.

Each of the six Lean theorems is bound under the item whose sentence it stands behind, so renaming or deleting one fails `npm run verify`. Every item stays `Tested`. No kernel code and no Lean proof changed.

This permits a reader to take each restated sentence at its word: each is held by a test, and where a Lean theorem stands behind it, by that theorem too. It excludes the readings that the reproductions refuted:
- a retraction that cannot reinstate an exclusion;
- a refinement that discharges the obligation of the universal it narrows;
- an order of registration that never matters;
- evidence that never crosses handles without `≈`.

Rejected alternatives:
- Citing MT-6 (1) "under its premise" without stating it, since CORE-7 is where `Retract` is read.
- Adding to `M2` that the narrowing keeps the universal's status whatever refutes it, since that is a new claim. An unverified mechanism could break it: tracking the criterion instances could close a negative cycle.
- Restricting WE-4 to atoms, since Derivation 4A is about a non-atomic item.
- A CORE-5 sentence silent on refusals, since it invites the reading that the kernel refutes.
- A CORE-6 "only through" with a closed list of links, since a chain of conditionals links two handles with no single item naming both, and nothing would test such a list.

**Reopen if:** a kernel run or a Lean proof gives a counterexample to a restated sentence. Examples:
- a record present after a retraction, under the reflection premise, that `Π⁺` did not derive before it;
- a `Rev(B, A)` reported for a slot not in `Collision`, or missing from one in it;
- a premise-free instance of item 14 that is not among the leaves listed;
- two orders of the same accepted registrations that judge one cover differently;
- an observation naming a handle that fails `I_B` that is admitted.

## Rules changed

None. The sentences reworded are claims of `spec/` and entries of `docs/glossary.md`, not rules of `docs/rules/`.
