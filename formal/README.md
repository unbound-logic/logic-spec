# `formal/` — Lean 4 proofs of the metatheory

A Lake package that proves results of [`spec/metatheory.md`](../spec/metatheory.md) in Lean 4, beside the TypeScript kernel and oracle, which remain the differential targets ([`formal-lean-sealing`](../docs/design-review.md#formal-lean-sealing)). It uses Lean's core library only (no Mathlib, no other dependency), and the toolchain is pinned in [`lean-toolchain`](lean-toolchain). No declaration of the package may depend on an axiom beyond `propext` and `Quot.sound`: not `sorryAx`, not `Classical.choice`, not the compiler trust of `native_decide`.

This package proves the statements below about Lean definitions. Whether such a statement matches a claim of `spec/` is a separate question, which the claim's own evidence label settles ([`claim-status-ladder`](../docs/rules/claim-status.md#claim-status-ladder)): a Lean theorem is not a `Proof:` of a claim until the maintainer has reviewed that its statement matches the claim.

## Phase 1: MT-1 for finite ground normal programs

`Π(Σ)` of `spec/core.md` §5 item 14 is a finite ground normal program. Phase 1 proves MT-1 for every such program; phase 2 translates `Π(Σ)` into a `Program` (below).

| Module | Content |
| :--- | :--- |
| `ULFormal/Finite.lean` | Lists as finite sets, decided by `memB` and `subB`; the counting argument that bounds a growing chain of subsets of a fixed list (`chain_bound`); the early-stopping iteration `loop` (`loop_spec`). |
| `ULFormal/Program.lean` | Rules and programs; the reduct's immediate consequence operator `step`; `gamma P N`, the least model Γ_P(N) of the Gelfond–Lifschitz reduct, characterized by finite derivations (`mem_gamma`). |
| `ULFormal/Semantics.lean` | The well-founded model defined without an algorithm (Van Gelder, Ross and Schlipf, 1991): three-valued interpretations, unfounded sets, `W P = ⟨T_P, greatest unfounded set⟩`, and `IsWFM P M`, the least fixpoint of `W P` in the knowledge order. |
| `ULFormal/AltFixpoint.lean` | The alternating fixpoint `wfs P`, an executable function, and the proof that it is the well-founded model (`wfsInterp_isWFM`), consistent, and the same as the least fixpoint among consistent interpretations (`isWFM_iff_least_consistent`). |
| `ULFormal/MT1.lean` | The three parts of MT-1 (below). |
| `ULFormal/Examples.lean` | Programs whose models `decide` computes, and a program that satisfies each theorem's premise non-trivially (`nonvacuous_*`). |
| `Main.lean` | The `wfs` executable (below). |
| `scripts/AxiomCheck.lean` | Prints `#print axioms` for each theorem below and fails on any declaration of the package that depends on an axiom beyond `propext` and `Quot.sound`, and on a source file of the package that holds an anonymous `example`, which the environment drops and so no axiom check can see, or the words of an unfinished proof, of a proof that trusts the compiler or of code run while elaborating (`#check_sources`). |
| `test/`, with [`../test/formal/wfs-cases.ts`](../test/formal/wfs-cases.ts) | The test cases of `wfs`: the script runs it on each `test/*.json` and compares its output with the `.out` file beside it; malformed input must fail. |

The theorems, each for every finite ground normal program `P` over atoms with decidable equality:

- **MT-1 (1)** — `mt1_wfm_exists_unique`: `P` has exactly one well-founded model. `mt1_alternating_fixpoint_is_wfm`: the alternating fixpoint is that model. `mt1_iteration_bound`: Γ reaches its fixpoint within `P.length` applications of `step`, over lists of at most `P.length` atoms, and the alternating fixpoint within `P.length` applications of Γ², so `wfs P` evaluates `step` at most `(2 · P.length + 1) · P.length` times. This iteration bound is what is proved of MT-1's polynomial time; no cost model of the evaluation is formalized.
- **MT-1 (2)** — `mt1_unfounded_false`: every atom of an unfounded set with respect to the well-founded model is false in it. Its readings: `mt1_cycle_false` (atoms that support each other only through cycles), `mt1_underivable_false` (an atom with no derivation from the facts, even with every `not` literal read as satisfied), `mt1_unsupported_false` (an atom each of whose rules has a false body literal).
- **MT-1 (3)** — `mt1_negated_atoms_false`: if every atom that occurs under `not` is false in the well-founded model, the model is two-valued and equals the least model of the program with every negative literal deleted (`leastModel`, characterized by `leastModel_isModel` and `leastModel_least`). `mt1_negated_atoms_unsupported` derives that premise when every rule for a negated atom has a false positive body atom, as each rule `obs(B, A) ← coll(B', A)` of `Π(Σ)` has when no `coll` atom is true or undefined.

## The `wfs` executable

`wfs` reads a ground program as JSON on standard input and prints its well-founded model, computed by the same `wfs` function the theorems are about:

```text
{"rules": [{"head": "p", "pos": ["q"], "neg": ["r"]}, ...]}
{"false": [...], "true": [...], "undefined": [...]}
```

Atoms are strings; `pos` and `neg` default to `[]`; each output list holds atoms of the program, sorted and without repetition. Malformed input is reported on standard error with exit code 1. It computes with lists: its time is polynomial but steep in the worst case (about the cube of the number of rules, times their length), a case the programs of the comparison below are far from.

## Phase 2: the comparison with the oracle and the kernel

Before `Π(Σ)` is translated in Lean, the evaluation engine is checked on its own. [`test/formal/lean-wfs.ts`](../test/formal/lean-wfs.ts) takes every seeded state of the differential suites `SUITES`, `UNDETERMINED_SUITE` and `ALPHA_SUITE` ([`test/differential-states.ts`](../test/differential-states.ts)), has the oracle write out its own ground program and well-founded model (`PiModel.groundProgram` in [`test/oracle/pi-sigma.ts`](../test/oracle/pi-sigma.ts): the guarded clauses with their `not obs(B, A)`, and the rules for `coll` and `obs` that the oracle applies inside Γ), gives the program to `wfs`, and requires

- the Lean model to equal the oracle's atom by atom, for every `rec`, `live`, `coll`, `obs` and auxiliary atom, and
- the local status, the authority of each polarity, obstruction and the revision obligations read from the Lean model to equal the kernel's, for every slot of 𝔅(Σ) × U(Σ, Q).

A state whose program needs an ambiguous meet has no program (the kernel and the oracle both report the error) and is skipped. Besides `SUITES`, it compares `UNDETERMINED_SUITE`, whose states plant negation cycles, and `ALPHA_SUITE`, whose states name two members of one α-class. For each of the three it prints how many states agree and how many were skipped, the rules and atoms of their programs, and how many of them have an undefined atom. The script reports the three apart and fails unless at least half of the programs of `UNDETERMINED_SUITE` have an undefined atom and some state of `ALPHA_SUITE` has a program. The run takes about a minute. From the repository root, after `lake build`:

```bash
node test/formal/lean-wfs.ts formal/.lake/build/bin/wfs
```

`UL_FUZZ_MULTIPLIER` and `UL_FUZZ_SEED` act as in the differential suite. The comparison tests the oracle's evaluation, not its reading of item 14: the program is the oracle's own. The reading is checked by the three-way comparison of the Lean translation of `Π(Σ)` below.

## Phase 2: `Π(Σ)` in Lean

`ULFormal/Pi/` translates the evaluation program of item 14 into a `Program`, following item 14 and the readings of the clean-room oracle in [`test/oracle/AMBIGUITIES.md`](../test/oracle/AMBIGUITIES.md), which the doc comments cite where they apply.

| Module | Content |
| :--- | :--- |
| `ULFormal/Pi/Item.lean` | Items of G3, locally nameless: a handle position holds a handle or the de Bruijn index of an enclosing quantifier, which keeps no name for its variable, so two items that differ only in the names of their bound variables are equal (decided by the maintainer on 2026-11-29). `Item.open` instantiates a quantifier body; `Item.canon` lists every atom's roles in a fixed order. Names are values of one type `N`: strings in an executable, numbers in proofs. |
| `ULFormal/Pi/Boundary.lean` | `BoundaryAlgebra`, the interface through which `Π(Σ)` reads the boundaries: 𝔅(Σ), `⊥_B`, the declared boundaries, refinement, the three-valued overlap with its meet or an ambiguous meet, `Dom`, the native relations, the witnessed covers, and the kind of each handle, which only the check of `RefineBoundary` reads. It is plain data and states no law of item 4. |
| `ULFormal/Pi/State.lean` | The parts of Σ that `Π(Σ)` reads: base observations with their ids, incompatibilities, collapses, closed domains, slot closures, the items of past transitions, the recorded theorems, the reflection values and the admitted refinements; the tracked items. |
| `ULFormal/Pi/Universe.lean` | `univ σ Q`, U(Σ, Q) grown by rounds within a bound, and `universeClosed`, which checks that it closed. |
| `ULFormal/Pi/Program.lean` | The rule instances of item 14's table, `piOn σ U`, the stratified `piOn₂ σ U₀ U` and `pi σ Q`, and the checked entry point `evalPi`. |
| `ULFormal/Pi/Shape.lean` | The shape of the rules of `Π(Σ)` (below). |
| `ULFormal/Pi/MT1.lean` | MT-1 read for `Π(Σ)` (below). |
| `ULFormal/Pi/Facts.lean` | The rules of `Π(Σ)` with no positive premise and the instances they come from (below). |
| `ULFormal/Pi/Examples.lean` | States whose programs and models `decide` computes, a rule of a concrete program for each shape lemma with a premise, and a state that meets the premise of each MT-1 reading (`nonvacuous_*`). |
| `ULFormal/Pi/Flow.lean` | Boundary flow: where the premises of a rule of `Π(Σ)` lie relative to its head (below). |
| `ULFormal/Pi/MT3.lean` | MT-3 read for `Π(Σ)`, and lemmas on true atoms of a well-founded model (below). |
| `ULFormal/Pi/LiveDerivation.lean` | CORE-14's provenance DAG: a record is `Live` in a well-founded model of `Π(Σ)` exactly when a finite derivation of it has only `Live` nodes on unobstructed slots, stated for the tree the DAG unfolds to; a state where the condition holds, and one where a record has no such derivation. |
| `ULFormal/Pi/Members.lean` | U(Σ, Q), `Π(Σ)` and the well-founded model depend only on members, not on the order of the lists that hold them (below). |
| `ULFormal/Pi/MT4.lean` | The laws of items 4 and 5 that MT-4 uses, and MT-4 read for `Π(Σ)` (below). |
| `ULFormal/Pi/ExamplesMT34.lean` | States that meet the premises of the MT-3 and MT-4 readings (`nonvacuous_*`), an algebra whose laws `decide` checks, and the two states that refute MT-4 (3) as first stated. |
| `ULFormal/Pi/Valuation.lean` | `Item.val`, the classical value of an item under an assignment of atoms and congruence items (MT-9 (1)), with `val_open` for quantifier instances and `val_canon` for the canonical order of roles (below). |
| `ULFormal/Pi/MT9b.lean` | MT-9b read for `Π(Σ)`: the hypotheses as structures, the soundness of every rule, and (a)–(c) (below). |
| `ULFormal/Pi/ExamplesMT9b.lean` | States that meet the premises of the MT-9b readings (`nonvacuous_*`), and a base that agrees with the valuations on the cells alone and collides. |
| `ULFormal/Pi/Cover.lean` | The laws of item 5 that MT-5 uses, stated over the covers `Π(Σ)` reads, the base change of a cover, and a check of each law of items 4 and 5 that the theorems take as hypotheses, proved to imply it (below). |
| `ULFormal/Pi/MT5.lean` | MT-5 read for `Π(Σ)` (below). |
| `ULFormal/Pi/ExamplesMT5.lean` | States that meet the premises of the MT-5 readings (`nonvacuous_*`), and an invalid cover under which the record of `∨E` is obstructed. |
| `ULFormal/Pi/Upper.lean` | No introduction above the lower stratum: in the stratified program a conditional outside U(Σ, ∅) has no true record (below). |
| `ULFormal/Pi/MT5Q.lean` | MT-5 (2) read for `pi σ Q` without the premise on U(Σ, ∅) (below). |
| `ULFormal/Pi/ExamplesMT5Q.lean` | States that meet the premises of the theorems of `Upper.lean` and `MT5Q.lean` (`nonvacuous_*`), and an algebra without `B ⊓ B = B` under which `∨E` fails on a cell. |
| `ULFormal/Pi/ExamplesMT4Q.lean` | A state that meets every premise of `pi_mt4_selective_survival_closed` but the one on U(Σ₀, ∅) and loses a query-level answer (below). |
| `ULFormal/Pi/MT6.lean` | `Retract`, `Withdraw` and `Observe⁺`, what `Retract` and `Withdraw` keep, and MT-6 (1) and (2) read for `Π(Σ)` (below). |
| `ULFormal/Pi/ExamplesMT6.lean` | The counterexample of MT-6 (3), and states that meet the premises of the MT-6 (1) and (2) readings (`nonvacuous_*`). |
| `ULFormal/Pi/MT8b.lean` | When the record a recorded theorem supplies is `Live`, and MT-8b read for `Π(Σ)` (below). |
| `ULFormal/Pi/ExamplesThm.lean` | A state with a recorded theorem glued over a witnessed cover and weakened onto one of its cells: its rule crosses disjoint boundaries, and the states that meet the premises of the MT-8b readings (`nonvacuous_*`); a reflection value that reaches `Π(Σ)`. |
| `ULFormal/Pi/Query.lean` | Splitting the well-founded semantics, the rules of `Π(Σ)` over a lower stratum, and query conservativity (below). |
| `ULFormal/Pi/Refine.lean` | The transitions model of MT-7: a `RefineBoundary` request (`Refinement`), the `M1 + M2` check as an executable default-deny function (`m1m2Refusal`, `m1m2`), `State.refine`, the revision obligations, and the transitions `Step` and downstream states `Reach` (below). |
| `ULFormal/Pi/MT7.lean` | MT-7 read for the transitions model: non-erasure, the conditions the check guarantees, and the obligations (below). |
| `ULFormal/Pi/ExamplesMT7.lean`, `ExamplesMT7Downstream.lean`, `ExamplesMT7Honest.lean` | Decided requests on the swan inquiry of `spec/worked-examples.md` §2: Corollary (a) and (b), a bare extensional excision refused, a downstream state that meets the premises of non-erasure and is in `Collision`, the conditions of `m1m2_sound` met by the admitted proxy, and a downstream state, with the fabricated record retracted and its true values observed, in which the refinement owes a revision (`nonvacuous_refinement_obligation`). The slow evaluations are split over three modules, which `lake build` checks side by side. |
| `ULFormal/Pi/Rights.lean` | MT-11 for the transitions model: the steps of `Step` labelled with their constructor (`StepK`), runs of a set of kinds (`ReachBy`), one step of a kind outside the gating ones keeping the boundary algebra, the closed domains, the slot closures, the incompatibilities, the collapses and the observations (`pi_mt11_step`), and what a run of such steps keeps: (a) the `-` record of a base counterexample, (b) the frame, the rules of quantifiers over domains closed neither whole nor by a slot closure and the covers, and (c) without `observe`, the observations; the claimant's kinds form such a set. |
| `ULFormal/Pi/ExamplesMT11.lean` | A run of the claimant's kinds on the swan inquiry, a refinement, a recorded theorem and reflection values, that meets the premises of MT-11 (`nonvacuous_mt11*`), and a `Retract` of the counterexample after which `decide`, with the universal queried, finds its `-` record gone (`retract_control_mt11`). |
| `ULFormal/Pi/Defs.lean` | Definition systems of MT-2: the formation check `checkDefs`, the kernel's `checkRecursiveDefinitionSystem` on natural levels, and the proof that it admits exactly the systems meeting MT-2's conditions with CORE-3's level cover (below). |
| `ULFormal/Pi/DefSem.lean` | A semantics of the formal layer in which `ref` and stage-less reflections have values: frames, the clauses `ev`, their congruence and monotonicity, and the model of a definition system, built layer by layer (below). |
| `ULFormal/Pi/MT2.lean` | MT-2 for that model: the equations, leastness on each component, the hierarchy of levels with each level's model, and a Curry sentence's consequent underivable in any calculus sound for the semantics (below). |
| `ULFormal/Pi/ExamplesMT2.lean` | The four vectors refused with their labels, cross-stage reflection and positive cycles admitted with their models, G1, the Liar and a domain constraint, each a named theorem, and a non-vacuity witness for each theorem of MT-2 (`nonvacuous_mt2_*`). |
| `ULFormal/Pi/MT8a.lean` | MT-8a part 1 read for `Π(Σ)`: under `No-Gluts` a record is present exactly when it is `Live` (below). |
| `ULFormal/ND/Check.lean` | The proof checker as an executable model: derivations (`Proof`), what the checker reads from Σ and the boundary system (`Env`), and `check`, `verify` and `admitDerivation` with the kernel's refusals in its order (below). |
| `ULFormal/ND/Derives.lean` | One rule per rule kind (`Derives`), and every derivation `check` accepts is one (`check_derives`, `verify_derives`). |
| `ULFormal/ND/Kripke.lean` | Bilateral Kripke models of erased items, and the soundness of the checker for them (below). |
| `ULFormal/ND/MT8a.lean` | The countermodels `M₁` and `M₂`, and MT-8a for the checker (below). |
| `ULFormal/ND/NJ.lean` | `NJ_min` and `NJ` sorted by boundaries, and their derivations simulated in the checker (below). |
| `ULFormal/ND/Chained.lean` | Every derivation the checker accepts is chained, and so is the theorem it records, in any order and repetition of its lists (`check_chained`, `recorded_chained`, `State.thmChained_of_admitted`; the MT-4 section below). |
| `ULFormal/ND/Examples.lean` | The reproductions [`repro-cut-needs-known-overlap`](../docs/design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](../docs/design-review.md#repro-refl-intro-excluded-middle), [`repro-closed-bottom-under-no-gluts`](../docs/design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](../docs/design-review.md#repro-ex-falso-separates-minimal) of the review of MT-8a, each a named theorem that `decide +kernel` evaluates, and a non-vacuity witness for each theorem of MT-8a with a premise (`nonvacuous_*`). |
| `ULFormal/ND/ExamplesChained.lean` | Non-vacuity witnesses (`nonvacuous_*`) for `check_chained`, `recordOf_chained` and `State.thmChained_of_admitted`, on the derivation of `crossThm` (`ULFormal/Pi/ExamplesThm.lean`); the second witness of `State.thmChained_of_admitted` records the theorem in the kernel's shape on a larger algebra. |
| `PiMain.lean` | The `pieval` executable (below). |

A requirement with several alternatives (`∨` by cover, and `∀` generic and `∃` exclusion over a constrained domain) stands for one rule instance per choice ([`reading-exists-exclusion-handles`](../test/oracle/AMBIGUITIES.md#reading-exists-exclusion-handles)), so the program has only `rec`, `live`, `coll` and `obs` atoms; the oracle compiles the same choices through auxiliary atoms. Queries are evaluated above Σ (item 14, Atoms; [`reading-queries-above-sigma`](../test/oracle/AMBIGUITIES.md#reading-queries-above-sigma), decided by the maintainer on 2026-11-30): an instance whose conclusion lies in U(Σ, ∅) takes every premise from U(Σ, ∅), and one with a premise outside it does not exist. `piOn₂ σ U₀ U` is `Π(Σ)` over `U` with the lower stratum `U₀` (`instRules₂`), and `pi σ Q` is `piOn₂ σ (univ σ []) (univ σ Q)`. The Scoped Cut instances over a pair whose meet is ambiguous are left out of `pi`. `evalPi` reports one of them when both its `Live` premises are in `gamma (pi σ Q) []` ([`reading-ambiguous-meet-error`](../test/oracle/AMBIGUITIES.md#reading-ambiguous-meet-error) and [`reading-cut-needs-ambiguous-meet`](../test/oracle/AMBIGUITIES.md#reading-cut-needs-ambiguous-meet)), unless the stratification removes it (`ambiguousCuts`); it also rejects an invalid state ([`reading-invalid-states-rejected`](../test/oracle/AMBIGUITIES.md#reading-invalid-states-rejected)), an algebra in which two boundaries of 𝔅(Σ) are known to overlap at a meet outside 𝔅(Σ) (item 4 makes that meet a declared boundary other than `⊥_B`, so a member of 𝔅(Σ): [`reading-top-in-boundary-set`](../test/oracle/AMBIGUITIES.md#reading-top-in-boundary-set) and [`reading-overlap-from-meet-status`](../test/oracle/AMBIGUITIES.md#reading-overlap-from-meet-status)), or an item that is not closed, and reports a universe, U(Σ, ∅) or U(Σ, Q), that did not close within its bound rather than truncate it. Every program it returns is `pi σ Q` (`evalPi_ok`).

The shape lemmas hold for every state `σ` and list of items `U`. The rules of `piOn₂ σ U₀ U` are those of `piOn σ U` whose positive premises lie over `U₀` when their head does (`mem_piOn₂_iff`), so every lemma about the rules of `piOn σ U` holds of `pi σ Q` through `pi_sub`, and `pi σ []` is `piOn σ (univ σ [])` (`piOn₂_self`, `pi_nil`):

- `piOn_cases`: a rule is the `rec` or the `live` rule of an instance whose conclusion and premises lie in 𝔅(Σ) × U, a `coll` rule, or an `obs` rule.
- `piOn_neg`, `piOn_live`, `piOn_record`: negation occurs only in a `live` rule, as `not obs(B, A)` for its own conclusion `(B, p, A)`; a `rec` rule has none.
- `piOn_coll`, `piOn_coll_mem`: the rules for `coll(B, A)` are exactly `coll(B, A) ← rec(B, +, A), rec(B, -, A)`.
- `piOn_obs`, `piOn_obs_mem`: the rules for `obs(B, A)` are exactly `obs(B, A) ← coll(B', A)` for the `B' ∈ 𝔅(Σ)` with `B' ⊑ B`.
- `piOn_obs_not_pos`, `piOn_coll_pos`: `obs` is never a positive premise, and `coll` is one only in the `obs` rules.
- `piOn_atoms`: every atom of every rule lies in 𝔅(Σ) × U.
- `piOn_live_twin`: a `live` rule has only `live` premises, and `Π(Σ)` holds the `rec` rule of the same instance, whose premises are the same records.

## Phase 2: MT-1 for `Π(Σ)`

`ULFormal/Pi/MT1.lean` reads MT-1 for `pi σ Q`, for every state `σ` and query list `Q`:

- **MT-1 (1)** — `pi_mt1_wfm_exists_unique`, `pi_mt1_alternating_fixpoint`, `pi_mt1_iteration_bound`: `Π(Σ)` has exactly one well-founded model, `wfs (pi σ Q)` computes it, and the computation is bounded by the number of rules of the ground instantiation, as in phase 1.
- **MT-1 (2)** — `pi_mt1_cycle_false`: atoms of `Π(Σ)` that support each other only through cycles are false. `pi_mt1_underivable_false`: an atom with no derivation from the facts of `Π(Σ)`, even with every `not obs(…)` literal read as satisfied, is false. The facts are the rules with no positive premise; `ULFormal/Pi/Facts.lean` proves where they come from (below).
- **MT-1 (3)** — `pi_mt1_collision_free`: if every `coll` atom is false in the well-founded model, the model is two-valued, every `obs` atom is false (`pi_obs_false`), and the model is the least model of `(pi σ Q).positive`. `piOn_neg_obs` makes every negative literal a `not obs(…)` literal, so `positive` deletes exactly those.

`piOn_premise_free` proves where the facts come from, for every state and universe: a rule of `Π(Σ)` with no positive premise is the `rec` or the `live` rule, with no premise, of an instance of item 14 with no requirement, and such an instance (`instances_fact`) is

- Base: `(B, p, A)` for `Observe±(B, A, w)`;
- Structural: `(B, -, ⊥)`, `(B, +, A → ⊥)` and `(B, -, A)` for a collapse `B ⊓ [A] = ⊥_B`, `(D, +, t ≈_D t)` for `t ∈ Dom(D)`, and `(B, p, R)` on every boundary of 𝔅(Σ) for a reflection value `(p, R)` (`State.reflections`, `reflInsts`);
- `∀` generic or `∃` exclusion over a closed domain `D ≠ ⊥_B` whose `Dom(D)` is empty, or `∀` generic over a domain `D ≠ ⊥_B` whose `Dom(D)` is empty with a slot closure of that universal, true or false vacuously, grounded by the closure or the slot closure;
- or `∨` by cover or Cover-Gluing over an empty witnessed cover, which item 5's Non-Vacuity rules out for every boundary of 𝔅(Σ), so that `piOn_premise_free_of_nonVacuous` leaves it out;
- Theorem: `(B, p, A)` for a recorded theorem in force that names no base observation and requires no ground.

`nonvacuous_premise_free` exhibits a premise-free rule from a closed empty domain, which is neither a base observation nor a structural axiom, and `nonvacuous_premise_free_slot` one from a slot closure of a `∀` over an empty domain; `bottom_slot_grounds_nothing` shows that a slot closure over `⊥_B` gives its universal no premise-free `+` record. The maintainer decided on 2026-11-29 that MT-1 (2) names this source: a record with no derivation from base observations, recorded theorems or structural axioms, or the closure of an empty domain (`∀` generic and `∃` exclusion over a closed `D` with empty `Dom(D)`), is false; the record `2026-12-21-slot-closure` adds "or a slot closure of the universal". Read so, part 2 is `pi_mt1_underivable_false` with `piOn_premise_free_of_nonVacuous`; MT-1 cites these theorems by `Proof:` and is `Proved` (`formal-lean-sealing`, *Claim labels*).

Each theorem is the corollary of one proved for every stratified program `piOn₂ σ U₀ U`, whatever the strata, with no hypothesis on them (`piOn₂_mt1_wfm_exists_unique`, `piOn₂_mt1_alternating_fixpoint`, `piOn₂_mt1_iteration_bound`, `piOn₂_mt1_cycle_false`, `piOn₂_mt1_underivable_false`, `piOn₂_mt1_obs_false`, `piOn₂_mt1_collision_free`). Reflection values are data of the state (`State.reflections`), as the kernel computes them from its archived stages, and each gives its item a premise-free instance on every boundary of 𝔅(Σ) (`reflInsts`, `FactSource.refl`), so these theorems cover them directly. The stratified form also covers the reading that the `Proof:` lines used before reflection values were modelled, of `Π(Σ)` with its values as `piOn₂ (Σ.addObs extra) (univ Σ []) (univ Σ Q)`, where `extra` holds the values as base observations and `Σ.addObs extra` has a lower stratum of its own that can differ ([`audit-reflection-reduction-strata`](../docs/design-review.md#audit-reflection-reduction-strata)). Parts 1 and 2 are the general theorems of phase 1 applied to these programs; part 3 rests on `piOn_neg` and `piOn_obs`. `nonvacuous_pi_cycle_false` and `nonvacuous_pi_underivable_false` meet the premises of part 2 with `+(P → C)` and `+(C → P)` alone, and `nonvacuous_pi_collision_free` the premise of part 3 with a state that closes a domain; in `symmetric_undetermined` the premise fails and the model is not two-valued.

## MT-3 and MT-4 for `Π(Σ)`

`ULFormal/Pi/MT3.lean` reads MT-3 for `pi σ Q`, for every state `σ` and query list `Q`:

- **MT-3 (2)** — `pi_mt3_bot_not_live`: `live(B, +, ⊥)` is never true in the well-founded model. The proof follows the sketch. A true `live` atom has a true `rec` twin (`pi_record_of_live`, from `piOn_live_twin`), so `live(B, +, A)` and `rec(B, -, A)` are never both true (`pi_live_no_opposite`). The structural `rec(B, -, ⊥)` is a fact. The theorem holds in every state, with or without base admissibility (`⊥ ∉ G⁺`); its one hypothesis is that `⊑` is reflexive on 𝔅(Σ) ([`reading-obstruction-includes-self`](../test/oracle/AMBIGUITIES.md#reading-obstruction-includes-self)), which `BoundaryAlgebra` does not state.
- **MT-3 (1)** — `pi_mt3_non_explosion`: every `rec` or `live` atom that is true or undefined in the well-founded model has a derivation from the facts of `Π(Σ)` by `recordRules (pi σ Q)`. Those are the rules for `rec` and `live` atoms with their `not obs(…)` literals deleted, and no `coll` or `obs` atom occurs in them (`recordRules_atoms`, for `recordRules P` of every program `P` whose rules are rules of some `piOn σ U`). A collision therefore supplies no premise to any record.

As for MT-1, each is the corollary of one proved for every stratified program with no hypothesis on the strata (`piOn₂_live_no_opposite`, `piOn₂_mt3_bot_not_live`, `piOn₂_mt3_non_explosion`), and so are MT-4 (1) and (2) below (`piOn₂_premise_meets`, `piOn₂_mt4_no_premise_on_disjoint`, `piOn₂_mt4_zero_leakage`, `piOn₂_mt4_local_non_obstruction`).

`ULFormal/Pi/Flow.lean` proves where the premises of a rule lie (`piOn_pos_flow`). A premise of a rule whose head lies on a boundary `bh` lies on one of these:

- `bh` itself;
- a boundary that `bh` refines (downward heredity), or one of the pair whose known meet is `bh` (Scoped Cut);
- a cell of a minimal witnessed cover of `bh` (`∨` by cover, Cover-Gluing);
- for an `obs(B, A)` rule, the premise `coll(B', A)` with `B' ⊑ B`;
- for the rule of a recorded theorem in force, one of the theorem's premises: the records of the base observations it names and the grounds it requires, the leaves of its derivation, which may lie on any boundary the derivation passed through.

Where a theorem's premises lie is a condition on the recorded theorems: each is reached from the theorem's boundary by the boundary moves of the proof checker, read from the conclusion, through the covers the theorem names (`Climb`, `State.ThmChained`). A move goes to a boundary the current one refines (Weaken-Boundary, and the meet of Implies-Elim, And-Intro and Equiv-Subst) or to a cell of a named cover of it (Cover-Glue, Or-Cover-Intro). `checkState` refuses a state with a theorem that breaks it (`unchainedTheorem`, `checkState_chained`, `evalPi_chained`), as it refuses a state whose algebra breaks a law: the condition holds of every theorem the proof checker admits, which `ULFormal/ND/Chained.lean` proves of the checker's model (below), and the comparison checks it of every theorem the kernel records.

`ULFormal/ND/Chained.lean` proves the condition for the model of the proof checker in `ULFormal/ND/Check.lean` (see the MT-8a section). It reads the checker's `Env` against the boundary algebra: `Env.Reads env A` says that the declared boundaries lie in 𝔅(Σ) and that the refinements and known meets it reads are among those of `A`, and the moves through a meet also take `MeetIn` and `MeetBelow` as hypotheses. Then:

- **Accepted derivations are chained** — `check_chained`, with `verify_chained` and `admitDerivation_chained`: a derivation `check` accepts concludes on a boundary of 𝔅(Σ); each ground it requires lies on a boundary that its conclusion's boundary reaches by `Climb` through the covers the derivation uses (`Proof.covers`); and each base identifier it names is listed by the `Live` grounds of one of those grounds. Read from conclusion to premises, Weaken-Boundary and the meets of Implies-Elim, And-Intro and Equiv-Subst move up, Cover-Glue and Or-Cover-Intro move into a cell, and every other rule keeps its boundary.
- **So are the theorems recorded from them** — `recorded_chained`: a theorem recorded from an admitted derivation is chained, when the base observations it names are those its base identifiers name, each a `Live` entry only on its own slot (`BasesNamed`). It reads the record's lists by membership (`Climb.covs_sub`), so it covers the kernel's record, which de-duplicates the grounds and base identifiers and sorts and de-duplicates the covers and their cells, as well as `recordOf`, which copies the model's lists (`recordOf_chained`).
- **And stay so** — `Climb.mono`: a climb stays one in an algebra that keeps the boundaries of the first and the refinements among them (`BoundaryAlgebra.Keeps`); `State.thmChained_of_admitted`: a state whose recorded theorems were all so admitted (`RecordedTheorem.Admitted`), each against the algebra of its stage, meets `State.ThmChained`, when its algebra keeps those earlier ones. That the kernel's does is a reading of `src/boundary.ts`, where no edit removes a boundary, a refinement or a registered meet, and of `src/engine.ts`, which refuses a boundary system that `restore` put back to a state that is neither the one it read nor made from it (MT-4).

`ULFormal/ND/ExamplesChained.lean` meets every premise with the derivation of `crossThm` on the algebra of `crossState`: its theorem on `1` has a premise on the disjoint `2` (`nonvacuous_check_chained`, `nonvacuous_recordOf_chained`, `nonvacuous_thmChained_of_admitted`). `nonvacuous_kernel_record_chained` writes the cells of its cover as `2, 1`, records the theorem as the kernel does, with them sorted, so not as `recordOf` would, and puts it in a state that `evalPi` accepts on an algebra with a boundary `3` below `1` besides, which keeps the one the theorem was admitted against. That `check` and `admitDerivation` decide as the kernel does is tested by the derivations suite of the comparison below, not proved. `Env.Reads`, `MeetIn` and `MeetBelow` of each stage, and `BasesNamed` are readings of the kernel, not proved: the comparison reads the `Env` and the algebra from one boundary system, a known meet is a defined boundary that refines both members of its pair, and the kernel emits a base entry only at its observation's boundary and gives a base identifier to one observation. [`test/theorem-chained.test.ts`](../test/theorem-chained.test.ts) checks the chaining they yield on the theorems the kernel records.

`BoundaryAlgebra` states no law of items 4 and 5, so `ULFormal/Pi/MT4.lean` takes the laws it uses as hypotheses over 𝔅(Σ). They are `ReflOn`, `TransOn`, `MeetBelow` (a known meet refines both boundaries), `DisjointBelow` (no boundary refines two disjoint ones) and `CellsBelow` (the cells of a witnessed cover refine the boundary). Under these laws:

- **MT-4 (1)** — `pi_mt4_zero_leakage`: if `B₁` and `B₂` are disjoint, no rule of an inheritance instance (downward heredity) whose head lies on a sub-boundary `B' ⊑ B₁` has a positive or negative premise on `B₂`, so `B₂ ⊩⁻ A` is not inherited onto `B'`. By the maintainer's ruling of 2026-12-05 (1) speaks of inheritance: a recorded theorem glued over a witnessed cover `{B₁, B₂} ▷ Z` and weakened onto `B₁` has a premise on `B₂`, which is a derivation, not inheritance, and (3) covers it.
- **MT-4 (2)** — `pi_mt4_local_non_obstruction`: no rule for `obs(B₁, A)` takes `coll(B₂, A)`, so a collision on `(B₂, A)` does not obstruct `(B₁, A)`.
- **No premise on a disjoint boundary**, the support of (3) — `pi_mt4_no_premise_on_disjoint`: no rule of `Π(Σ)` whose head lies on a sub-boundary of `B₁` has a positive or negative premise on `B₂`, unless a recorded theorem in force names a witnessed cover crossing `B₂`, one of a boundary not at or below `B₂` with a cell at or below `B₂` (`State.ThmCoversBelow`); the recorded theorems are chained (`State.ThmChained`).

  These are one-step statements about the rules of `Π(Σ)`; a record can still reach `B₁` from `B₂` in several steps, through a common ancestor or a witnessed cover.
- **MT-4 (3)** — `piOn_mt4_selective_survival`, `piOn₂_mt4_selective_survival` for the stratified program, and `pi_mt4_selective_survival` over `U(Σ, ∅)` and `U(Σ, Q)`. This is selective survival as the maintainer restated it on 2026-11-30.
  - Premises:
    - `Σ₁` adds to `Σ₀` observations, of either polarity, on boundaries at or below `B₂` (`State.addObs`);
    - `Σ₀` has no `Collision`: every `coll` atom is false;
    - the universe has the same items, in whatever order (`SameMem`);
    - no witnessed cover of a boundary not at or below `B₂` has a cell at or below `B₂` (`BoundaryAlgebra.WitnessedBelow`), the premise as the claim words it, over item 5's judgment of which families are witnessed covers (`BoundaryAlgebra.witnessed`). It gives both the covers `Π(Σ)` glues over (`CoversBelow`, by `WitnessedBelow.coversBelow`) and those a recorded theorem in force for `Σ₁` names (`State.ThmCoversBelow`, by `WitnessedBelow.thmCoversBelow`);
    - every cover the provider lists is judged witnessed (`BoundaryAlgebra.CoversWitnessed`), a condition of a valid `Σ` that `checkState` checks (`checkState_coversWitnessed`, error `unwitnessedCover`);
    - the recorded theorems are chained (`State.ThmChained`), the condition of a valid `Σ` that the proof checker guarantees and `checkState` checks;
    - `TransOn` and `MeetBelow` hold.
  - Conclusion: an atom derived by rules of `Π(Σ₀)` is true for `Σ₀` and stays true for `Σ₁`. Those rules must have their heads, the nodes of the provenance DAG, on boundaries with no non-empty sub-boundary at or below `B₂` (`Clear`). The derivation reads every `not obs(…)` as satisfied.
  - Proof: `piOn₂_addObs_local` shows that an atom other than `obs` that `Σ₁` newly derives lies at or below `B₂`, by `Flow.below`, and for the rule of a recorded theorem by `Climb.start_below`: a premise at or below `B₂` puts the theorem's boundary there, and a theorem that `Σ₁` brings into force names an added observation, which lies at or below `B₂`. So `Σ₁` has no `Collision` on a boundary not at or below `B₂` (`piOn₂_addObs_coll_false`). Every `obs` atom of a node is then false, and the derivation stands in the reduct that gives the true atoms of `Σ₁`.
  - The `pi` form takes as its premises that `univ σ₁ Q` and `univ σ₀ Q` have the same items, and so do `univ σ₁ []` and `univ σ₀ []`, not that they are equal lists. `dedupB` keeps the last occurrence of an item and `State.addObs` appends, so an observation that repeats an item moves it, and `univ` lists the same items in another order. `ULFormal/Pi/Members.lean` shows that the order does not matter:
    - programs with the same rules have the same well-founded models (`isWFM_congr`);
    - universes with the same items give `Π(Σ)` the same rules (`piOn_congr`, and `piOn₂_congr` for both strata);
    - a closed universe is the least set that holds the roots and is closed under `succs` (`univ_sub_of_closed`), so two closed universes over one algebra whose roots lie in each other have the same items (`univ_sameMem`).
  - `pi_mt4_selective_survival_closed` meets those premises when the items `Σ₁` adds already belong to `U(Σ₀, ∅)` and the four universes are closed (`univ_addObs_sameMem`, `univ_nil_sub`), as `evalPi` checks of every state it accepts. It asks for `U(Σ₀, ∅)`, not `U(Σ₀, Q)`, by the maintainer's ruling of 2026-11-30 on `audit-query-conservativity-cycles`: an observation of an item that was only queried moves it into the lower stratum and changes which instances exist.
  - That premise cannot be weakened to `U(Σ₀, Q)` (`queriedAll_refutes` in `ULFormal/Pi/ExamplesMT4Q.lean`). In `queriedAll₀`, the constrained universal `∀(x : b ⊓ [D(x)]) (P(x) ∨ R(x))` is only queried. It is glued over a valid cover `{c₁, c₂} ▷ b` whose cell `c₂` holds it vacuously, and `∀E` then gives `W = P(h) ∨ R(h)` on `B₁ ⊑ b`. `Σ₁` adds `-W` on a `B₂` disjoint from `b`. Every other premise holds, the four universes are closed, and the rules that derive `live(B₁, +, W)` have heads clear of `B₂` (`queriedAll_derivable`, `queriedAll_clear`). Yet `live(B₁, +, W)` is true for `Σ₀` and false for `Σ₁`: `W` has entered U(Σ₁, ∅), and the stratification removes the `∀E` instance whose premise, the universal, is only queried. The query-level answer is reclassified when its item enters `Σ`, while the items of `Σ` keep zero-leakage. The kernel and the oracle give the same values (`test_mt4_selective_survival_needs_items_of_sigma` in [`test/query-stratification.test.ts`](../test/query-stratification.test.ts)).

The `nonvacuous_*` theorems of `ULFormal/Pi/ExamplesMT34.lean` meet each premise:

- `nonvacuous_bot_not_live`: in `+P` and `+(P → ⊥)` on `⊤_B`, `live(⊤_B, +, ⊥)` has a rule and is undefined, not false.
- `nonvacuous_non_explosion`: in `+P` and `-P` on `⊤_B` with the query `C`, `(⊤_B, P)` is in `Collision` and `C` has no record.
- `disjointPair_laws`: an algebra with two disjoint boundaries meets the five laws.
- `nonvacuous_no_premise_on_disjoint`, `nonvacuous_zero_leakage`, `nonvacuous_local_non_obstruction`: in `+P` on `1`, and `+P` and `-P` on the disjoint `2`, `(2, P)` collides while `+P` on `1` stays `Live` and `1` holds no record of `-P`.
- `nonvacuous_selective_survival`: `Σ₀` is collision-free, with `+P` and `+(P → C)` on `1` and `+P` on `2`. Adding `-P` on `2` makes `(2, P)` collide and obstructs `⊤_B`, while `live(1, +, C)`, derived on `1` by Scoped Cut, stays true.
- `reorder_univ` and `nonvacuous_selective_survival_reordered`: the same observations in another order, `+P` on `1` and `2` before `+(P → C)` on `1`. Adding `-P` on `2` moves `P` behind `P → C` in the roots, so `univ σ₁ []` and `univ σ₀ []` are different lists with the same items, and `live(1, +, C)` stays true.
- `upstream_counterexample`, and `ancestor_counterexample₀` with `ancestor_counterexample₁`: the two states that refute MT-4 (3) as first stated, whose only node condition was "no node above `B₂`".
  - `upstream_counterexample`: a node on `B_mid` has the sub-boundary `B_mid ⊓ B₂`, where the new `-P` collides with the inherited `+P` and obstructs `B_mid`.
  - `ancestor_counterexample₀` and `ancestor_counterexample₁`: `Σ₀` has a `Collision`, and the new observation removes the record behind it.

## MT-9b for `Π(Σ)`

`ULFormal/Pi/Valuation.lean` extends an assignment `v` of atoms and congruence items to every item by the clauses of MT-9 (1) (`Item.val`). `⊥` is `0`; `~`, `∧`, `∨` and `→` are classical; a quantifier over `D` takes the minimum or the maximum over `Dom(D)`, restricted by its constraint, with `min ∅ = 1` and `max ∅ = 0`. An environment lists the handles the enclosing quantifiers stand for, so `Item.val` values an open body directly. `val_open` says the instance `A(w)` has the value of the body with `w` for its variable, and `val_canon` that the canonical order of an atom's roles changes no value when `v` ignores that order. Reflection items and named references are valued `0`; MT-9b assumes none occurs ((C2)), and the Lean theorems do not need that assumption.

`ULFormal/Pi/MT9b.lean` reads MT-9b for `piOn σ U`, for every state `σ` and list of items `U`, and for a list `cells` with an assignment `v₀ c` for each cell. Its value of an item on a cell is `cellVal`. The hypotheses are:

- the laws `TransOn` and `MeetBelow` of item 4, which `BoundaryAlgebra` does not state;
- **Coverage** (`Coverage`): the cells lie in 𝔅(Σ); every boundary of 𝔅(Σ) has a cell below it; every cell below the target of a witnessed cover refines one of its cells. Lean takes this as a hypothesis because `BoundaryAlgebra` states no validity law for covers;
- **Valuations and Congruence** (`CellValuations`):
  - `v₀ c` ignores the order of an atom's roles;
  - its `≈_D` is symmetric and transitive for every `D`, and reflexive on `Dom(D)` when `c ⊑ D` and `D ∈ 𝔅(Σ)`;
  - it is substitutive in every relation native to `D` when `c` lies below some `B ⊑ D` of 𝔅(Σ), which under transitivity of `⊑` is `c ⊑ D`;
- **Agreement on every boundary** (`Agrees`): every observation, incompatibility, collapse and recorded theorem in force on a boundary `B` agrees with every cell `c ⊑ B`, an incompatibility lies on a boundary of 𝔅(Σ), and every reflection value, which lies on every boundary, agrees with every cell (`Agrees.refl`). A reflection item is valued `0`, so that holds vacuously at object level `0`, where (C2) leaves no reflection item and so no value.

The proof follows the plan in MT-9b's status note:

- With every `not obs(…)` premise read as satisfied, each rule of `Π(Σ)` takes sound positive premises to a sound head (`instances_sound`, `piOn_rule_sound`).
- A record is sound when every cell below its boundary values its item by its polarity, and `coll(B, A)` is sound when `B ∈ 𝔅(Σ)` and no cell lies below `B` (`AtomSound`).
- So every derivable atom is sound (`piOn_derivable_sound`).

The proof does not assume (C4). The conclusions:

- **(a) Soundness**: `piOn_mt9b_soundness`. An atom that is not false in the well-founded model is sound.
- **(b) No-Gluts**: `piOn_mt9b_no_gluts`. Every `coll` atom is false, since Coverage puts a cell below every boundary. So the model is two-valued and every `obs` atom is false (`piOn_mt1_collision_free`, MT-1 (3) over any universe).
- `pi_mt9b`: (a) for `rec` atoms and (b), for `pi σ Q`.
- **(c) Closure**: `piOn_mt9b_closure`. The setting adds the record `(c, v^c(A), A)` for every cell `c` and every `A ∈ U` as a base observation (`cellFacts`), each with an id that no recorded theorem names (`State.freshId`), as the kernel gives each new observation its own, so the facts bring no theorem into force. It needs no cell refining another, which holds for the atomic cells (`atomicCells`, `atomicCells_atomic`), and `ReflOn`. Then:
  - (a) and (b) still hold;
  - the facts decide every item of `U` on every cell: the record of `v^c(A)` is true and the opposite record false, for each `A ∈ U` whose canonical form lies in `U`.

The statement is general in two places, with the following scope:

- **Cells.** It takes any list of cells that meets Coverage, so it covers MT-9b's atomic cells 𝒞.
- **Universe.** It holds for any universe `U`. For (c), take `U = univ σ []` with the state `σ.addObs (cellFacts …)`; that is `Π(Σ)` over `U(Σ, ∅)` with the facts added (`pi_nil`). With a query, `pi σ Q` is stratified, and (c) is read over `U(Σ, ∅)`, which the query does not change (query conservativity, below).

The `nonvacuous_*` theorems of `ULFormal/Pi/ExamplesMT9b.lean` use `coveredPair`: `⊤_B` covered by the disjoint cells `1` and `2`, whose atomic cells `decide` computes (`coveredPair_cells`). Every table of nullary atoms meets the hypotheses on valuations (`tableVal_valuations`).

- `nonvacuous_mt9b` (`agreeing`: `+P` on `⊤_B`, `-C` on `1`, `+C` on `2`, the query `C ∨ ~C`):
  - `∨` by the cover `{1, 2} ▷ ⊤_B` grounds `+(C ∨ ~C)` on `⊤_B`, while neither `+C` nor `-C` holds there;
  - the record is sound on both cells, and there is no `Collision`.
- `nonvacuous_mt9b_closure`: with the cell facts added over the universe of `agreeing`, `C` and `C ∨ ~C` are decided on both cells, and there is no `Collision`.
- `glueClash_collides` (`+C` on both cells and `-C` on `⊤_B`):
  - valuations with `C` true on both cells agree with every observation on a cell, but not with the one on `⊤_B`;
  - `(1, C)` is in `Collision`, so hypothesis 4 must cover every boundary.

## MT-5 for `Π(Σ)`

`BoundaryAlgebra.covers` is plain data: the provider of the witnessed covers, here the oracle's ⊆-minimal witnessed covers, judges and closes them, and `Π(Σ)` reads them with the identity cover `{B}` (`allCovers`, whose ⊆-minimal members `minimalCovers` keeps). `ULFormal/Pi/Cover.lean` states the laws of item 5 that MT-5 uses over exactly the covers `Π(Σ)` reads, as hypotheses over 𝔅(Σ) like the laws of `ULFormal/Pi/MT4.lean`:

- `MeetIn` (item 4): the meet of two boundaries of 𝔅(Σ) known to overlap lies in 𝔅(Σ), as `evalPi` checks ([`reading-top-in-boundary-set`](../test/oracle/AMBIGUITIES.md#reading-top-in-boundary-set) and [`reading-overlap-from-meet-status`](../test/oracle/AMBIGUITIES.md#reading-overlap-from-meet-status)).
- `MeetStable` (Axiom 3, Meet-Stability): if `{Bᵢ} ▷ B`, `B' ⊑ B` and the overlap of every cell with `B'` is known, some cover of `B'` has all its cells in the base change `{Bᵢ ⊓ B' | Bᵢ known to overlap B'}` (`baseChange`). `Π(Σ)` holds the rule instances of the ⊆-minimal covers only, and every cover contains a ⊆-minimal one (`exists_minimal_sub`).
- `Valid` (Validity): every `B' ⊑ B` of 𝔅(Σ) is known to overlap some cell of every cover of `B`. With `DisjointBelow` it makes no base change empty (`baseChange_ne_nil`).
- Refinement is `CellsBelow` of `ULFormal/Pi/MT4.lean`, and Identity is built into `allCovers`.
- `MeetSelf` (item 4): `B ⊓ B = B` for every `B` of 𝔅(Σ). With `MeetBelow` it gives `ReflOn` (`reflOn_of_meetSelf`). Only `ULFormal/Pi/Upper.lean` and the full reading of MT-5 (2) take it.

No law makes `meet` symmetric: the base change reads `meet Bᵢ B'` and Validity `meet B' Bᵢ`, as the oracle does.

`ULFormal/Pi/MT5.lean` reads MT-5 for `piOn σ U`, for every state `σ` and list of items `U`, for the stratified `piOn₂ σ U₀ U` when a sub-item in `U` of an item of `U₀` lies in `U₀` (`LowClosed`, which a closed U(Σ, ∅) meets within every U(Σ, Q): `lowClosed_univ`), and for `pi σ Q`. "`B ⊩⁺ (A ∨ C)` grounded by `{Bᵢ} ▷ B`" reads: `live(B, +, A ∨ C)` is true, `{Bᵢ}` is a cover of `B` that `Π(Σ)` reads, and every cell has a true `live(Bᵢ, +, A)` or `live(Bᵢ, +, C)`. "Non-empty `B'`" in MT-5 (1) reads `B' ∈ 𝔅(Σ)`, since 𝔅(Σ) holds only non-empty boundaries ([`reading-top-in-boundary-set`](../test/oracle/AMBIGUITIES.md#reading-top-in-boundary-set)).

- **MT-5 (1)** — `piOn_mt5_base_change`, and `pi_mt5_base_change`, under `TransOn`, `MeetBelow`, `MeetIn`, `DisjointBelow`, `MeetStable` and `Valid`. For every `B' ⊑ B` of 𝔅(Σ) whose overlap with every cell is known, the base change
  - is not empty;
  - has a true `live(·, +, A)` or `live(·, +, C)` on each of its cells, inherited from the cell it comes from;
  - contains a ⊆-minimal witnessed cover of `B'` whose instance of `∨` by cover has a `rec` rule of `Π(Σ)` with a true body, so it witnesses `B' ⊩⁺ (A ∨ C)`;

  and `live(B', +, A ∨ C)` is true. The `pi` form takes `universeClosed σ []`, which `evalPi` checks.
- **MT-5 (2)** — `piOn_mt5_or_elim`, and `pi_mt5_or_elim`, under `TransOn`, `MeetBelow`, `MeetIn`, `CellsBelow` and `Valid`. If moreover `live(B, +, A → E)` and `live(B, +, C → E)` are true and `E ∈ U`, then `live(Bᵢ, +, E)` is true on every cell and `live(B, +, E)` is true. The `pi` form takes `universeClosed σ []` and `universeClosed σ Q`, which `evalPi` checks, in place of `E ∈ U`, and one more premise: if `E` lies in U(Σ, ∅), so do `A ∨ C`, `A → E` and `C → E`, which `Q = ∅` always meets. Otherwise the `∨E` instance on `B` is not in the stratified program.
  - `pi_mt5_or_elim_full` (`ULFormal/Pi/MT5Q.lean`) drops that premise and takes two others: `MeetSelf`, and `State.ReflItems`, that every reflection value is a stage-indexed reflection, as item 3 computes it (`State.reflections` is plain data in Lean). `pi_mt5_gluing_full` gives the gluing form likewise. When `E` lies outside U(Σ, ∅), `pi_mt5_or_elim` applies. When `E` lies in U(Σ, ∅), so do `A → E` and `C → E`, since they are true (`piOn₂_upper_imp_not_tru`). On each cell `c`, Scoped Cut with `c ⊓ c = c` concludes `+E` from `Live A` or `Live C` and the conditional inherited from `B`, and nothing obstructs `(c, E)`, as in the proof below. Cover-Gluing over a ⊆-minimal cover inside the cells then concludes `(B, +, E)`, unless that cover is `{B}`.
  - `piOn₂_upper_imp_not_tru` (`ULFormal/Pi/Upper.lean`): no rule introduces a conditional, so in `piOn₂ σ U₀ U` a conditional outside `U₀` has no true `rec(B, +, ·)` or `live(B, +, ·)`. It holds under `MeetSelf`, `TransOn`, `MeetBelow`, `MeetIn`, `Valid`, `LowClosed`, `RootsIn` (the roots of U(Σ, ∅) lie in `U₀`) and `ReflItems`. The proof is an induction over derivations: no true atom is blocked (`piOn₂_not_blocked`). An atom on `B` is blocked when some `m ⊑ B` of 𝔅(Σ) carries `NoIntro`. That holds of a conditional outside `U₀`, and of a conjunction, polarity flip or universal outside `U₀` with a part of that kind. For a constrained universal, the constraint of that instance must also be `Live` on `m`. Every instance family whose head is blocked has a blocked premise. The vacuous alternative of the constrained `∀` generic rule is shut by the clash of `live(B, -, δ)` with `live(m, +, δ)` on `m ⊑ B` (`piOn₂_live_clash`).
  - Proof: `∨E` records `+E` on `B`; what needs proof is that nothing obstructs `(B, E)` (`piOn_mt5_obs_false`). Take a record `-E` on some `z ⊑ B` of 𝔅(Σ). Validity gives a cell `Bⱼ` known to overlap `z` at `m`, which inherits `-E` from `z`, and `Live A` (or `Live C`) and `+(A → E)` from `Bⱼ` and `B`. On `m`, `Live A` and `-E` record the counterexample `-(A → E)`, which collides with `+(A → E)` and so obstructs `(B, A → E)`, against its `Live` (`piOn_neg_false_of_live_imp`). So no `-E` lies below `B`, and every cell inherits `live(B, +, E)`.
  - `piOn_mt5_gluing`: on a ⊆-minimal witnessed cover other than `{B}`, the `Live` witnesses on the cells fire the Cover-Gluing instance over them, which also concludes `(B, +, E)`.

Validity is needed in (2): `invalidCover_obstructs` below has `E` `Live` on both cells while `+E` on `B` is obstructed.

The laws are hypotheses because `BoundaryAlgebra` states none, and Lean does not compute the witnessed covers: judging the registered covers and closing them ([`reading-registered-cover-judgement`](../test/oracle/AMBIGUITIES.md#reading-registered-cover-judgement), [`reading-cover-revision-obligation`](../test/oracle/AMBIGUITIES.md#reading-cover-revision-obligation), [`reading-ambiguous-meet-stops-covers`](../test/oracle/AMBIGUITIES.md#reading-ambiguous-meet-stops-covers), [`reading-minimal-witnessed-covers`](../test/oracle/AMBIGUITIES.md#reading-minimal-witnessed-covers) and [`reading-invalid-derived-cover`](../test/oracle/AMBIGUITIES.md#reading-invalid-derived-cover)) stay with the provider. `pieval` checks, for every state it evaluates, every law of `lawsB`, the laws of items 4 and 5 that the MT-3, MT-4, MT-5, MT-6 and MT-9b theorems take as hypotheses, and the comparison below requires them of every compared state. MT-9b's Coverage, which speaks of a list of cells, is not among them.

The `nonvacuous_*` theorems of `ULFormal/Pi/ExamplesMT5.lean`:

- `coverFive_laws`: `⊤_B` covered by the disjoint `1` and `2`; `3`, above `2`, overlapping `1` at `4`; and `{4, 2} ▷ 3`. It meets the six laws of (1).
- `nonvacuous_base_change` (`split`: `+P` on `1`, `+C` on `2`, the query `P ∨ C`): `+(P ∨ C)` on `⊤_B` is grounded by `{1, 2} ▷ ⊤_B`, while neither `+P` nor `+C` is recorded on `⊤_B` or on `3`. The base change to `3` is `{4, 2}`, a ⊆-minimal witnessed cover of `3` whose instance of `∨` by cover fires, and `+(P ∨ C)` is `Live` on `3`.
- `coveredPair_mt5_laws`: `coveredPair` of `ULFormal/Pi/ExamplesMT9b.lean` meets the five laws of (2).
- `nonvacuous_or_elim` and `nonvacuous_gluing` (`glued`: `+P` on `1`, `+C` on `2`, `+(P → E)` and `+(C → E)` on `⊤_B`, `P ∨ C` among the items of past transitions, so that it lies in U(Σ, ∅), and the query `P ∨ C`; its universes are closed): `+(P ∨ C)`, `+(P → E)` and `+(C → E)` are `Live` on `⊤_B` while neither `+P` nor `+C` is recorded there; `E` is `Live` on both cells and on `⊤_B`, and the Cover-Gluing instance for `E` over `{1, 2}` fires.
- `invalidCover_laws` and `invalidCover_obstructs`: `⊤_B` covered by `{1, 2}`, with a third boundary `3 ⊑ ⊤_B` disjoint from both, which makes the cover invalid; every other law of (2) holds. `invalidGlued` is `glued` over this algebra with `-E` on `3`, so `P ∨ C` lies among the items of past transitions and every premise of `pi_mt5_or_elim` but Validity holds, the one on `U(Σ, ∅)` included (`invalidGlued_lower`). `E` is `Live` on both cells, but `+E` on `⊤_B`, recorded by `∨E` and by Cover-Gluing over the cells, is inherited by `3`, collides there with `-E`, and is obstructed.

The `nonvacuous_*` theorems of `ULFormal/Pi/ExamplesMT5Q.lean`:

- `coveredPair_meetSelf`: `coveredPair` meets `MeetSelf`.
- `nonvacuous_or_elim_full` and `nonvacuous_gluing_full` (`queried`: the records of `glued` with the query `P ∨ C` alone): `E` lies in U(Σ, ∅) and `P ∨ C` does not, so the premise of `pi_mt5_or_elim` on U(Σ, ∅) fails (`queried_strata`). `E` is still `Live` on both cells and on `⊤_B`, and the Cover-Gluing instance for `E` over `{1, 2}` fires.
- `nonvacuous_upper_imp` (`queried` with the queries `P ∨ C` and `C → P`): `C → P` lies in U(Σ, Q) outside U(Σ, ∅), and `⊤_B` holds no true record of it.
- `meetNotSelf_laws` and `meetNotSelf_values`: `⊤_B` and `1 ⊑ ⊤_B` with `⊤_B ⊓ ⊤_B = 1`. The algebra meets every law `pi_mt5_or_elim_full` takes but `MeetSelf`. In `notSelf`, with `+P`, `+(P → E)` and `+(C → E)` on `⊤_B` and the query `P ∨ C`, Scoped Cut over the identity cover concludes `+E` on `1` and nothing concludes it on `⊤_B`, the cell itself. So the full reading needs `MeetSelf`. The algebra also fails Meet-Stability, which the theorem does not assume: with Validity, Meet-Stability would make `{1}` a cover of `⊤_B`, and Cover-Gluing over it would conclude `+E` there.

## MT-6 for `Π(Σ)`

`ULFormal/Pi/MT6.lean` models the transitions that MT-6 speaks of. The constraints of the Lean `State` carry no identifiers, and `Retract` and `Withdraw` name their target by position, so a position that holds nothing changes nothing:

- `State.retract σ i` removes the base observation at position `i`; its item joins the items of past transitions, so it stays tracked ([`reading-past-transition-items`](../test/oracle/AMBIGUITIES.md#reading-past-transition-items)).
- `State.withdraw σ c` removes an incompatibility or a collapse, whose items join the items of past transitions ([`reading-withdrawn-constraints`](../test/oracle/AMBIGUITIES.md#reading-withdrawn-constraints)), or a closure or a slot closure; `.covers keep` keeps a sub-family of the witnessed covers, which reads `Withdraw` of a registered cover by the written step that MT-6's `Proof:` states.
- `State.observe σ o` is `Observe⁺`: it appends `o` (`addObs`).

`State.Shrinks σ' σ` holds when `σ'` keeps the algebra of `σ` up to a sub-family of its covers and of the covers it judges witnessed, sub-lists of its observations, constraints, recorded theorems and reflection values, and the same tracked items. A recorded theorem in force for `σ'` is in force for `σ` (`State.Shrinks.inForce`): retracting an observation it names, or withdrawing a cover it names, takes it out of force. `Retract` and `Withdraw` give it (`retract_shrinks`, `withdraw_shrinks`), and the universes then have the same items, with no hypothesis of closure (`univ_shrinks`). The theorems are proved for `piOn₂ σ U₀ U` with every pair of strata, and for `pi σ Q` as corollaries; `Π⁺` is derivability with every `not obs` literal read as satisfied (`Derivable P [] x`).

- **MT-6 (1)** — `piOn₂_mt6_reveal_only`, and `pi_mt6_retract_reveal_only` and `pi_mt6_withdraw_reveal_only`: if `σ'.Shrinks σ`, every atom that is not false in the well-founded model of `piOn₂ σ' U₀ U` is derivable in `Π⁺` of `piOn₂ σ U₀ U`.
  - The rules after a cover withdrawal are not a subset of those before: `Π(Σ)` reads only the ⊆-minimal covers, and a larger cover can become minimal. Each instance after is dominated by one before, with the same conclusion and no more premises (`State.Shrinks.piOn₂_dominated`), so derivability in `Π⁺` carries back (`piOn₂_derivable_shrinks`).
  - `Retract` and `Withdraw` keep the reflection values (`State.Shrinks.reflections`), which reads MT-6's premise that a transition gives every reflection the same value; `nonvacuous_reflection_value` of `ULFormal/Pi/ExamplesThm.lean` shows a value reaching `Π(Σ)` and kept by `Retract`.
  - `piOn₂_mt6_reveal_only_addObs` reads (1) with reflection values as base observations `extra` and the strata of `σ`, the reading of the reflection step of `audit-lean-theorem-values` (`State.Shrinks.addObs`).
  - The particular case: `piOn₂_mt6_open_unless_derivable` and `pi_mt6_open_unless_derivable`. A slot with no record derivable in `Π⁺` is `Open`.
- **MT-6 (2)** — `piOn₂_mt6_reinstatement` and `pi_mt6_reinstatement`, under `ReflOn`: for a positive base observation `o` of `σ'` on a boundary of 𝔅(Σ') whose item lies in `U` (for `pi`, `observation_mem_univ`), if no record `(B', -, A)` with `B' ⊑ o.b` is derivable in `Π⁺`, the record of `o` is true and `Live`, and the opposite record and the collision are false. The general part: `piOn₂_mt6_true_through_safe_slots` and `pi_mt6_true_through_safe_slots`.
- **MT-6 (3)** — `pi_mt6_vertical_non_commutative` of `ULFormal/Pi/ExamplesMT6.lean`, decided.

Three core list lemmas depend on `Classical.choice` (`List.mem_eraseIdx_iff_getElem?`, `List.Nodup.mem_erase_iff`, `List.mem_erase_of_ne`); `MT6.lean` proves what it needs of them directly.

The `nonvacuous_*` theorems of `ULFormal/Pi/ExamplesMT6.lean`:

- `nonvacuous_retract_reveal_only` (`quarantined`: `+P`, `-P` and `+(P → C)` on `⊤_B`): `rec(⊤_B, +, C)` is false, present after `Retract` of `-P`, and derivable in `Π⁺` before it.
- `nonvacuous_withdraw_reveal_only`: withdrawing `P ⊥ C` from `symmetric` makes `live(⊤_B, +, P)`, undefined before, true.
- `nonvacuous_cover_withdraw` (`coverState`: `+P` on the cells `1`, `2` and `3` of `⊤_B`, with the covers `{1, 2}` and `{1, 2, 3}`): withdrawing `{1, 2}` makes `{1, 2, 3}` minimal, and the program after holds a Cover-Gluing rule for `rec(⊤_B, +, P)` that takes `live(3, +, P)`, which no rule before does; the record is still derivable in `Π⁺` before.
- `nonvacuous_retract_open` (`groundedOnce`: `+P` alone): after `Retract`, `P` stays tracked, no record of `(⊤_B, P)` is derivable in `Π⁺`, and `(⊤_B, P)` is `Open`.
- `nonvacuous_reinstatement` and `nonvacuous_true_through_safe_slots` (`reinstated`: `quarantined` after `Retract` of `-P`): no opposite record is derivable in `Π⁺`, `(⊤_B, P)` is `Grounded` and `+P` `Live`, and `live(⊤_B, +, C)`, derived through slots with no derivable conflict, is true.

## MT-8b for `Π(Σ)`

`ULFormal/Pi/MT8b.lean` reads MT-8b of `spec/metatheory.md` for the Theorem row of item 14. The record a recorded theorem `t` supplies is `Live` in a model `M` of a program `P` (`ThmLive σ P M t`) when `t` is in force for `Σ`, the Theorem rule of its instance is in `P`, the `live` atoms of all its premises are true in `M` and `obs` on its boundary and item is false: the kernel's `isEntryLive` for a theorem entry.

- **Live only while its named premises hold** — `pi_mt8b_live_only_while`: if the record `t` supplies is `Live` in a model of `Π(Σ)`, every base observation `t` names is in the observations of `Σ` (by id as well as fact), every cover it names is witnessed, and the `live` atom of every ground it requires is true. So `Retract` of a named observation, or `Withdraw` of a named cover, takes the record out of `Live`, even when the same fact is observed again under another id.
- **It supplies a `Live` record** — `pi_mt8b_supplies`: if `ThmLive` holds in the well-founded model of `Π(Σ)`, the `live` atom of the theorem's boundary, polarity and item is true. `pi_thm_liveRule_mem` gives the Theorem rule's membership in `Π(Σ)` from the theorem being in force and its premises in the universe.
- **Order independence** — `pi_mt8b_order_independent`: `ThmLive` holds in the well-founded model of `Π(Σ)` exactly when it holds in that of `Π(Σ')`, where `Σ'` (`State.withObs`) holds the same observations and the same history in another order. The two programs have the same rules up to their order (`pi_withObs`: the same instances, and the same universe since `Σ'` shrinks `Σ`, `State.Shrinks`), so the two models are one (`isWFM_congr`, `IsWFM.unique`).

The theorems of `ULFormal/Pi/ExamplesThm.lean`, on `crossState`: `⊤_B` covered by the disjoint cells `1` and `2` with the cover judged witnessed, `+P` observed on each cell, and the recorded theorem `crossThm` that glues the two over the cover and weakens the result onto `1`:

- `crossing_premise` and `crossing_covers`: the rule of `crossThm` has its head on `1` and a premise on the disjoint `2`, and the theorem names a witnessed cover crossing `2`, the exception of `pi_mt4_no_premise_on_disjoint`; `crossState_checked` shows the state is valid, the theorem chained.
- `nonvacuous_supplies`: the record `crossThm` supplies is `Live` (`crossState_thmLive`).
- `nonvacuous_live_only_while_retract` (`retracted`: `Retract` of the observation on `2` and the same fact observed again with a new id): `+P` on `2` is `Live` again and `+P` on `1` stays `Live` by its own Base rule, but the record `crossThm` supplies is not `Live`.
- `nonvacuous_live_only_while_withdraw` (`withdrawn`: `Withdraw` of the cover): the record `crossThm` supplies is not `Live`.
- `nonvacuous_order_independent` (`reordered`: the observations in the other order): the record is `Live` there too.
- `nonvacuous_reflection_value` (`reflState`: `crossState` with the value `+` for a tracked reflection): the record of the reflection item is `Live` on every boundary, and `Retract` keeps the value.

## MT-7 for `Π(Σ)`

`ULFormal/Pi/Refine.lean` models `RefineBoundary(B → B')` (item 7). A request (`Refinement`) names `B`, `B'`, the universal `∀(x : D) A(x)`, the target relation and the criterion `δ` under one binder, so no occurrence of its variable is a handle. The algebra gives each handle's kind in a boundary (`BoundaryAlgebra.contingent`), with the kinds of `audit-m1-guard-bypasses` and `audit-top-boundary-kind`. `m1m2Refusal σ r` is the check, in the kernel's order: `B'` a declared sub-boundary other than `⊥_B`, handles of `Dom(⊤_B)` and boundaries of 𝔅(Σ) only, the target in the universal, a handle excised; then, on the values of `Π(Σ)` with the kernel's query sets, M2, M1(i), M1(ii), M1(iii) and the domain binding M1(iv). It reads `Live` and the status from the well-founded model and is default-deny: an error of `evalPi` refuses, and so does a reachable set of M1(i) that has not closed (`linkNotClosed`), which the comparison checks never happens. `State.refine` appends the request to the admitted refinements and tracks nothing, as the kernel does, so `pi` after it is `pi` before it for every query (`pi_refine`); `refinementObligations` queries the universal and `δ(h)` of every `h ∈ Dom(B)`, and lists `(r, v)` for every `v ∈ Dom(B')` with `Live -δ(v)` on `B`.

The downstream states are those `Reach` gives: finitely many `Step`s, each `Observe±`, `Retract`, `Withdraw`, an admitted `RefineBoundary`, a new incompatibility, collapse, closure or slot closure, a `Declare` or `WitnessCover` that only grows 𝔅(Σ), every domain and `⊑` (`BoundaryAlgebra.Grows`; the covers, overlaps, native relations and kinds may change in any way), a recorded theorem, or new reflection values. Every step keeps the tracked items (`Step.tracked_sub`), the admitted refinements (`Step.refinements_sub`) and every observation but the one a `Retract` removes (`Step.keeps_observation`).

- **(1) Non-Erasure** — `pi_mt7_non_erasure`: let `r` have the universal `∀(x : D) A(x)` and `o = Observe⁻(B₀, A(w))` be a base observation of `σ` with `B, B₀ ∈ 𝔅(Σ)`, `B ⊑ B₀` and `w ∈ Dom(D)`. In every `σ'` with `Reach (σ.refine r) σ'` that still holds `o`, `rec(B, -, ∀(x : D) A(x))` is true in the well-founded model of `pi σ' Q`, for every `Q` that holds the universal, and for every `Q` when `σ'` tracks it, and the status the kernel reads is `Excluded` or `Collision`. The record comes from the Base rule, downward heredity and the `∀` counterexample rule, none with a negative premise (`pi_counterexample_refutes`), and `pi_refuted_iff` reads the status off it. The admission is not assumed: the statement holds for any request. `Collision` cannot be dropped: `afterRefine_collision` is such a state.
- **(2)–(5), by construction** — `m1m2_sound`: when `m1m2 σ r = true`, `M1M2Conditions σ r` holds, every condition the check reads stated over the well-founded models of `Π(Σ)` with its query sets: M2 (`refuted`), M1(i) as no path from a literal of `δ` to `+` the target along the edges of the incompatibilities in scope and the `Live` conditionals of U(Σ, ∅) (`nonCircular`, `LinkReach`, `LinkEdge`), M1(ii) (`namesOnly`), M1(iii) (`excessWitness`) and the domain binding (`domainBinding`). `m1m2_of_verdict` gives `m1m2` from the verdict `admitted`.
- **Obligations** — `refinementObligations_iff`: `(r, v)` is an obligation exactly when `r` is admitted, `v ∈ Dom(B')` and `live(B, -, δ(v))` is true; with `Reach.refinements_sub`, an admitted refinement is checked in every downstream state.

That `m1m2` decides as the kernel's `refineBoundary` does is tested, not proved, by the refinement suite of the comparison below. That the kernel's admission changes no status and no authority beside what the stage it opens changes, as `pi_refine` says of the model, which opens none, is tested on the named and random cases of [`test/random-refinements.ts`](../test/random-refinements.ts) by [`test/mt7-non-erasure.test.ts`](../test/mt7-non-erasure.test.ts), together with (1).

The theorems of `ULFormal/Pi/ExamplesMT7.lean` and the two modules beside it, on the swan inquiry: `Swan` with the contingent `swan_402` and `swan_101`, and `Rest`, which keeps `swan_101`:

- `lake_refused` and `lake_admitted` (Corollary (a)): with `-White(swan_402)`, `+FoundInLake7(swan_402)` and `+TaggedOnTuesday(swan_402)`, the proxy `~(FoundInLake7(x) ∧ TaggedOnTuesday(x))` is refused `unwitnessedProxy`; one more record, `-FoundInLake7(swan_101)`, admits it.
- `honest_law_admitted`, `honest_proxy_admitted` and `honest_patterns` (Corollary (b)): where `Habitat(swan_402, Australia)` holds and `Habitat(swan_101, Australia)` does not, the proxy and `~Habitat(x, Australia)` are both admitted, with the same `Live ±δ` pattern over `Dom(Swan)`.
- `afterRefine_downstream`, `nonvacuous_non_erasure` and `afterRefine_collision`: after the admitted proxy and a later `Observe⁺(Swan, ∀(x : Swan) White(x))`, the universal keeps its `−` record, by `pi_mt7_non_erasure`, and is in `Collision`.
- `nonvacuous_m1m2_sound`: the admitted proxy meets the premise of `m1m2_sound`, so every condition the check reads holds for it.
- `owed_downstream`, `owed_obligations` and `nonvacuous_refinement_obligation`: `owed` follows the admitted proxy by retracting `-FoundInLake7(swan_101)` and observing `+FoundInLake7(swan_101)` and `+TaggedOnTuesday(swan_101)`. There the refinement owes a revision on `swan_101`, the one handle `Rest` keeps, and `refinementObligations_iff` reads that obligation as an admitted refinement, a handle of `Dom(B')` and a true `live(B, -, δ(v))`, in the program that queries the universal and every `δ(h)` (`Refinement.bindQuery`).
- `excision_named_refused`: the bare excision `~(x ≈_Swan swan_402)` is refused `contingentExcision`.

`decide +kernel` evaluates the models and verdicts they read; core list membership decided over numbers pulls in `Classical.choice`, so `nonvacuous_non_erasure` gives its memberships as terms.

## MT-2 for definition systems

`ULFormal/Pi/Defs.lean` models a definition system as a list of definitions `X(n) := A` (`Def`: a name, a natural level and a body, an `Item`), with the levels of external names. `checkDefs` is the kernel's `checkRecursiveDefinitionSystem` (`src/syntax.ts`) on natural levels, default-deny and in the kernel's order: a duplicate name, then for each definition every reflection `Refl_k(J)` of its body with `level(J) > k` or `k ≥` the definition's level, then the definition's level below its body's, all `stratification-violation`; then the first edge, in the kernel's order, that carries a label (inside a domain constraint, else inside `~`, else left of `→`; the flags stay set below) and whose target reaches its source. It returns the kernel's `minLevel` otherwise. Levels outside ℕ cannot be written.

- **The check is the conditions** — `checkDefs_ok_iff`: `checkDefs` admits a system exactly when it meets `Admissible`: names without repetition, `LevelStratified` and `LevelCover` (the two clauses of MT-2 (1): `level(J) ≤ k < n` for every reflection `Refl_k(J)` in a definition of level `n`, and no definition below the level of its body) and `StrictlyPositive` (MT-2 (2): no cycle of the dependency graph `DepReach` passes through an edge inside an antecedent, a polarity flip or a domain constraint). The closure `reach` the check computes is `DepReach` (`mem_reach`).

UL-Core's evaluation gives `ref` and a stage-less reflection no value of their own (`spec/core.md` §1 item 3): only a record of Σ gives one a status, and `Π(Σ)` keeps them opaque. `ULFormal/Pi/DefSem.lean` defines a semantics in which they have one, for MT-2 alone: `ev` implements the clauses of the sub-bullet of MT-2 that states it. A `Frame` gives the evaluation points, the order `w' ⊑ w` that the clause of `→` reads, the domains, the value `base` of every item a system does not define (atoms, `≈`, stage-indexed reflections, whose values come from archived stages, and names outside the system), and the status of a judgment's witnesses. `ev` evaluates an item bilaterally: `⊥` is refuted; `~` swaps the polarities; `∧` and `∨` are as in item 14; `A → C` is verified at `w` when every `w' ⊑ w` that verifies `A` verifies `C`, and refuted when `w` verifies `A` and refutes `C`; a domain constraint `[δ]` admits the handles whose `δ` is verified and reads as an antecedent; `Refl_k(B ⊩^q J)` is verified when `J` has a `q` witness at `B` and refuted when it has none; `ref X` reads the interpretation of `X`. `ev` depends only on the names an item reads (`ev_congr`) and is monotone in names that occur only outside antecedents, flips, domain constraints and reflection targets (`ev_mono`). The model `model F S` solves the names in the order of their ranks (how many defined names each reaches), one layer of equal rank at a time, each layer by Kleene iteration from `[]` over its finite cells `(name, point, polarity)`.

`ULFormal/Pi/MT2.lean` proves, for an admissible system and every frame:

- **The equations** — `mt2_interpretation`: `model F S` satisfies every equation `X := A` of the system at every point (`Model`).
- **Leastness** — `mt2_least`: on the component of any name (the names that reach one another), the model is the least solution of the component's equations over the names outside it.
- **The hierarchy** — `mt2_hierarchy`: the definitions of level at most `n` (`upTo S n`) give their names the values the whole system gives them, so a reflection `Refl_k` reads the fixed model of level `k`.
- **Each level's model** — `mt2_level_model`: those definitions form an admissible system of their own (`admissible_upTo`; a definition of level at most `n` reads every name at the level the whole system gives it, `levelOf_upTo`), so their model `model F (upTo S n)` satisfies their equations.
- **Curry blocked** — `mt2_curry_blocked`: a calculus sound for the semantics derives from the system no item that reads none of its names and is unverified at a point.

The construction is well founded because levels do not rise along edges (level cover) and a reflection target lies below its definition (stratification), so no cycle passes through a reflection target, and no cycle passes through an antecedent, a flip or a domain constraint (`not_reach_of_flagged`); names of equal rank that depend on each other lie on a cycle (`depReach_of_rank`), so each layer's equations are monotone (`atRoot_layer`). `ULFormal/Pi/ExamplesMT2.lean` shows what each condition excludes: vectors 1, 2 and 4 have no model on a one-point frame where `Z` is unverified, and vector 3 has one in every frame (the check refuses more than the semantics needs); G1, `X(1) := Refl_0(B ⊩⁻ Y)`, `Y(0) := X`, meets MT-2 (1) and (2) but not the level cover, and has no model in a frame that holds `B`; the Liar `K := ~K` has a model with a gap and none two-valued.

Not proved: persistence of the model along `⊑`, the soundness of any calculus for the semantics, and any link between `model` and `Π(Σ)`. That `checkDefs` decides as the kernel's `checkRecursiveDefinitionSystem` does is tested, by the definitions suite of the comparison below.

## MT-8a: the proof checker

`ULFormal/ND/Check.lean` models the proof checker of `src/deduction.ts` (`spec/core.md` §3 items 10–12, §4 item 13). `Proof` has the 21 rule kinds of `ProofNode` over the items of `Pi/Item.lean`, a cover rule's cells as a chain. `Env` is what the checker reads from Σ and the boundary system, as data given per derivation: the declared boundaries, refinement, meets, witnessed covers, admissible terms, native relations, handles, the `Live` grounds of the snapshot taken with the cited items, the values of stage-indexed reflections, and `monotoneOnly` and `No-Gluts`. `check`, `verify` and `admitDerivation` are `verifyNode`, `verifyDerivation` and `admitVerifiedDerivation`, with the kernel's refusals in its order; `admitDerivation` refuses what `recordTheorem` would refuse, which for a verified derivation is a positive `⊥`, as `unrecordableTheorem`. The kernel refuses a theorem identifier already used in the inquiry the same way; the model takes no identifier. A locally nameless item names no bound variable, so the model's freshness test for `∀I` and `∃E` accepts an eigenvariable spelled like one, which the kernel refuses: a derivation the model refuses, the kernel refuses too.

`ULFormal/ND/Derives.lean` gives one rule per kind (`Derives`) and proves that `check` accepts only what `Derives` derives (`check_derives`, `verify_derives`). `ULFormal/ND/Kripke.lean` reads items in bilateral Kripke models of their erasure: handles, bound variables and boundaries forgotten, a reflection an atom, `~` a polarity flip, the other negative judgments given by the model, which is intuitionistic when no world forces `+⊥`.

- **Soundness** — `derives_sound`, `verify_sound`: what an accepted derivation concludes is forced at every world of every model that forces the grounds it requires and the value of every reflection, and that is intuitionistic in `UL-Intuitionistic`.

`ULFormal/ND/MT8a.lean` proves MT-8a for the checker:

- **No excluded middle, double negation elimination or ex falso without `⊥E`** — `chk_mt8a_no_lem`, `chk_mt8a_no_dne`, `chk_mt8a_no_dne_open`, `chk_mt8a_no_efq`: in `UL-Core` and `UL-Minimal`, no accepted derivation concludes `+(A ∨ ~A)`, `+(((A → ⊥) → ⊥) → A)` or `+(⊥ → A)`, nor `+A` under the assumption `(A → ⊥) → ⊥`, for an atom `A` of a relation that no ground the derivation requires names outside a reflection; the countermodel `M₁` has one world. The condition cannot go: with a `Live` `+A` the checker accepts `A ∨ ~A`, and `refl-intro` decides a reflection `R`, so it accepts `R ∨ ~R` and `((R → ⊥) → ⊥) → R` when `R` holds ([`repro-refl-intro-excluded-middle`](../docs/design-review.md#repro-refl-intro-excluded-middle)).
- **`UL-Intuitionistic` stays intuitionistic** — `chk_mt8a_int_no_lem`, `chk_mt8a_int_no_wlem`, `chk_mt8a_int_no_dne`: in every mode, a derivation that requires no ground concludes none of `+(A ∨ ~A)`, `+(A ∨ (A → ⊥))` and `+(((A → ⊥) → ⊥) → A)` for an atom `A`; the countermodel `M₂` has two worlds and forces `+⊥` at neither.
- **The separation** — `chk_mt8a_efq`: `UL-Intuitionistic` accepts `→I(⊥ ⊢ ⊥E A)`, concluding `+(⊥ → A)` for every item `A` that names declared boundaries only. `chk_mt8a_admit_no_exfalso`: `admitDerivation` admits no derivation that uses `ex-falso-bottom`, which is what keeps `No-Gluts` from the closed `+⊥` that `UL-Minimal` can derive ([`repro-closed-bottom-under-no-gluts`](../docs/design-review.md#repro-closed-bottom-under-no-gluts)).

`ULFormal/ND/NJ.lean` defines `NJ`: natural deduction over items sorted by the boundaries of an `Env`, minimal or with `⊥E`, its eigenvariables fresh for the assumptions, the quantified item, the conclusion of `∃E`, the variables in scope and the state's handles.

- **Simulation** — `nj_simulation`, `nj_verify`: every `NJ` derivation is one the checker accepts, on a declared boundary `B` with `B ⊑ B` and `meet(B, B) = B`, in a mode with `⊥E` when the derivation uses it, and for `verify` under the mode precondition. So the rules of `UL-Minimal` include those of `NJ_min`, and with `⊥E` those of `NJ`. The converse would need the Kripke completeness of `NJ_min` and is not proved.

`ULFormal/Pi/MT8a.lean` reads part 1 for `Π(Σ)`, in every state with `No-Gluts` (no `coll` atom true or undefined in the well-founded model), whatever its history:

- `pi_mt8a_live_iff_record`: `live(B, p, A)` is true exactly when `rec(B, p, A)` is;
- `pi_mt8a_no_quarantine`: the model is two-valued, every `obs` atom is false (MT-1 (3)) and every present record is `Live`;
- `pi_mt8a_fires`: a `rec` rule of `Π(Σ)` whose premises are true gives a present, `Live` conclusion, Scoped Cut among them; a Cut still needs its two boundaries known to overlap, since only such instances are rules of `Π(Σ)`;
- `pi_mt8a_no_pos_bot`: when every boundary refines itself, no record `+⊥` is present.

The proof carries each atom of the least model of MT-1 (3) to its twin: every `live` rule has a `rec` rule with the same premises, and every `rec` rule a `live` one (`piOn₂_rec_twin`). `ULFormal/ND/Examples.lean` evaluates the reproductions [`repro-cut-needs-known-overlap`](../docs/design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](../docs/design-review.md#repro-refl-intro-excluded-middle), [`repro-closed-bottom-under-no-gluts`](../docs/design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](../docs/design-review.md#repro-ex-falso-separates-minimal) with `decide +kernel`, a closed `+⊥` refused at admission as `unrecordableTheorem` among them. That `verify` and `admitDerivation` decide as the kernel does is tested, not proved: by the derivations suite of the comparison below.

The `nonvacuous_*` theorems of `ULFormal/ND/Examples.lean` meet each premise:

- `nonvacuous_verify_derives`, `nonvacuous_verify_sound`, and `nonvacuous_chk_mt8a_no_lem`, `_no_dne` and `_no_efq`: `P ∨ ~P` by `∨I` from the `Live` ground `+P` is accepted in `UL-Minimal`; its ground names no `S`, and the one-world `M₁` for `S` forces it, so `M₁` forces `+(P ∨ ~P)`, and it is none of `S ∨ ~S`, `((S → ⊥) → ⊥) → S` and `⊥ → S`.
- `nonvacuous_chk_mt8a_no_dne_open`: the assumption `(S → ⊥) → ⊥`, cited, is accepted from no ground and is not `S`.
- `nonvacuous_chk_mt8a_int_no_lem`, `_int_no_wlem` and `_int_no_dne`, and `nonvacuous_chk_mt8a_efq`: `→I(⊥ ⊢ ⊥E Z)` is accepted in `UL-Intuitionistic` from no ground, on an environment that meets every premise of `chk_mt8a_efq`.
- `nonvacuous_chk_mt8a_admit_no_exfalso`: `P ∨ ~P` from `+P` is admitted in `UL-Minimal`.
- `nonvacuous_nj_simulation` and `nonvacuous_nj_verify`: `S → S` in `NJ_min`, simulated by `check` in `UL-Minimal`, and `⊥ → Z` in `NJ`, verified in `UL-Intuitionistic`.
- `nonvacuous_pi_mt8a_*`: the model of `closedAll` (`ULFormal/Pi/Examples.lean`) has `No-Gluts` (`closedAll_noGluts`), every boundary refines itself, and the premise-free base rule of `+R(r: 5)` on `⊤_B` fires: the record is present and `Live`.

## Query conservativity

`ULFormal/Pi/Query.lean` proves what evaluating queries above Σ is for.

- **Splitting** — `wfs_split`, `isWFM_split`, `wfsValue_split`, for any two programs `P` and `P'` and a set `L` of atoms: if `P` and `P'` have the same rules with heads in `L`, and the bodies of those rules lie in `L`, every atom of `L` has the same well-founded value in both. The proof follows the alternating fixpoint: `Γ` agrees on `L` when its arguments do (`gamma_split`, by `mem_gamma`), so does every stage of the chain of `Γ²` from `[]` (`chain_split`), and the chain settles at `afpTrue` from some stage on (`chain_sub_afpTrue`, `afpTrue_sub_chain`).
- **The lower rules** — `piOn_lower`: a rule of `piOn σ U` whose head and positive premises lie over `U₀` is a rule of `piOn σ U₀`. The item an instance is generated from is its conclusion or a premise with a single alternative (`shapeInsts_key`, `equivInsts_key`), and the instances that read `U` otherwise (`∨E`, `≈` transitivity, congruence) read it at such premises (`instances_lower`). `piOn_mono`: every rule of `piOn σ U₀` is a rule of `piOn σ U` when `U₀ ⊆ U`.
- **Conservativity** — `pi_query_conservative` and `pi_query_conservative_model`: when U(Σ, Q) is closed, as `evalPi` checks, every atom over an item of U(Σ, ∅) has the same well-founded value in `pi σ Q` as in `pi σ []`, whatever `Q` holds and whatever handles it names. The rules of `pi σ Q` with heads over U(Σ, ∅) are those of `pi σ []` (`pi_lower_iff`), and their bodies lie over U(Σ, ∅) (`piOn₂_lower`), so splitting applies (`pi_split`).

## Phase 2: the `pieval` executable and the three-way comparison

`pieval` reads Σ and `Q` as JSON on standard input, builds `Π(Σ)` with its own translation `evalPi`, computes the well-founded model with `wfs`, and prints it; by `evalPi_ok`, the theorems about `pi σ Q` hold of the program it evaluates.

```text
{"algebra": {"bounds", "bot", "declared", "refines", "meets", "handles", "native", "covers", "witnessed"?, "contingent"?},
 "observations", "incompatibilities", "collapses", "closedDomains", "closedSlots"?, "history", "queries", "maxRules"?,
 "theorems"?, "reflections"?, "refinements"?, "refine"?}
{"ok": {"boundaries": [...], "universe": [...], "rules": n, "values": ["ffttff", ...],
        "laws": {"reflOn": true, "transOn": true, ..., "meetSelf": true},
        "theorems": [{"inForce": true, "chained": true, "live": true}, ...]}}
```

The algebra comes as tables: 𝔅(Σ), `⊥_B` and the declared boundaries, the refinement pairs, the overlap of every pair of 𝔅(Σ) (`overlap` with its meet, `disjoint`, `unknown` or `ambiguous`), the handles of every declared boundary, the native relations, and the witnessed covers; `pieval` refuses a table with a pair or a boundary missing. Items take the JSON form of the TypeScript kernel (`src/syntax.ts`), and a bound variable's name becomes the index of its binder. The universe is printed locally nameless (`{"bound": i}` or `{"handle": h}` at each handle position, no variable on a quantifier), and `values` holds one entry per slot, boundary by boundary in the order of `boundaries` and `universe`: six letters `t`, `f` or `u` for `rec(B, +, A)`, `rec(B, -, A)`, `live(B, +, A)`, `live(B, -, A)`, `coll(B, A)` and `obs(B, A)`. `laws` gives each check of `BoundaryAlgebra.lawsB` (`ULFormal/Pi/Cover.lean`) on the algebra: `reflOn`, `transOn`, `meetBelow`, `disjointBelow`, `cellsBelow`, `meetIn`, `valid`, `meetStable` and `meetSelf`, the laws of items 4 and 5 that the theorems take as hypotheses, each check proved to imply its law. An observation carries the number of its base identifier (`id`). A recorded theorem gives its conclusion, the base observations it names with their ids, the grounds it requires and the covers it names; `witnessed` lists the covers judged witnessed, in any order of their cells: every cover of `covers`, or `evalPi` refuses the state (`unwitnessedCover`), and every named cover that is witnessed; and `reflections` the reflection values (`State.reflections`). `theorems` gives, for each recorded theorem in input order, whether it is in force, whether it is chained (`RecordedTheorem.chained`; `evalPi` refuses a state with one that is not) and whether the record it supplies is `Live` (`ThmLive`, its Theorem rule in `Π(Σ)` by the conditions of `pi_thm_liveRule_mem`). An error of `evalPi` prints `{"error": {"kind", "message", "cuts"?}}`, listing every Scoped Cut instance that needs an ambiguous meet; a program of more than `maxRules` rules is not evaluated and prints `{"skipped": …}`. Malformed input is reported on standard error with exit code 1.

With `refine`, `pieval` checks a `RefineBoundary` request instead (`{"request"?: {"from", "to", "universal", "target", "criterion", "variable"}}`): `contingent` lists the contingent handles of each declared boundary, `refinements` the requests admitted so far, and it prints `{"refine": {"obligations", "request"?}}`: the revision obligations of Σ, and for the request the verdict of `m1m2Verdict`, the reason (the constructor of `m1m2Refusal`), the two flags of `namesHandle`, the status of the universal that M2 reads, and when admitted, for `State.refine Σ request`, U(Σ', ∅), the status of the universal and the obligations.

With `derivations`, `pieval` reads derivations instead of Σ (`{"derivations": [{"env", "proof", "modes"}…]}`): each `env` gives the kernel's answers on the names its proof uses (`declared`, `refines`, `meets`, `witnessed`, `admissible`, `native`, `handles`, `stateHandles`, `live` with the base identifiers of each ground, `reflections` with each value or refusal, `monotone`, `collisionFree`), each `proof` a `ProofNode` of `src/deduction.ts`, and `modes` the modes to check it in. It prints `{"derivations": [[{"verify", "admit"}…]…]}`, per mode the result of `verify` and of `admitDerivation`: `{"ok": {"boundary", "polarity", "item", "ids", "grounds", "covers"}}` or `{"error": violation}` with the kernel's name of the refusal.

With `definitions`, `pieval` reads definition systems instead of Σ (`{"definitions": [{"defs": [{"name", "level", "body"}…], "external"?: [[name, level]…]}…]}`) and prints, for each, `checkDefs`: `{"ok": true, "minLevel": n}` or `{"ok": false, "violation": label}` with the kernel's label. A level that is not a natural number is malformed input.

[`test/formal/lean-pi.ts`](../test/formal/lean-pi.ts) gives every seeded state of `SUITES`, `UNDETERMINED_SUITE` and `ALPHA_SUITE` to `pieval`, with the boundaries read from the kernel's boundary system and each cover with the kernel's judgment that it is witnessed (`isWitnessedCover`), and requires

- U(Σ, Q) of Lean and of the oracle to be the same set of α-classes, and the `rec`, `live`, `coll` and `obs` values of every row of the oracle to equal those of the Lean slot of its α-class, and
- the local status, the authority of each polarity, obstruction and the revision obligations read from the Lean values to equal the kernel's, for every slot, and
- `laws` to hold exactly the checks of `lawsB`, by name, and every one of them to hold, so the theorems' hypotheses on the boundaries and covers hold of the state, and `evalPi` to accept the state, so the kernel judges every cover witnessed (`CoversWitnessed`).

Items are matched by α-class, under a key that sorts each atom's roles itself. The oracle and the kernel identify α-equivalent items ([`reading-alpha-equivalent-items`](../test/oracle/AMBIGUITIES.md#reading-alpha-equivalent-items)), so a class has one row, named by one of its members. The states of `ALPHA_SUITE` name two members of one α-class, and the script fails unless some compared state does.

`pi` reads overlaps and meets only through `BoundaryAlgebra`, and `evalPi` checks only the meets that Scoped Cut needs. The three other places where item 14 needs a meet are outside `Π(Σ)`: judging a registered cover and a base change belong to the provider of the witnessed covers, here the oracle's ⊆-minimal witnessed covers, which the script checks equal to the kernel's; the reporting of `OverlapUnknown` reads the model. A state on which the kernel and the oracle stop at an ambiguous meet is compared by where the oracle stops:

- at a Scoped Cut instance: Lean must report the same error, with the oracle's pair among its instances;
- at the reporting of `OverlapUnknown`: Lean must find no Scoped Cut that needs an ambiguous meet;
- at judging a cover or at a base change: Lean has no covers to read, and the state is skipped.

On the first ten states of each suite, the script adds the queries of `undeclaredBoundaryQueries` ([`test/differential-states.ts`](../test/differential-states.ts)), which name a boundary outside 𝔅(Σ) by each kind of reference item 14 refuses: the subscript of `≈`, the domain of a quantifier, a domain constraint, the boundary of a reflection and a boundary inside a reflection's judgment ([`audit-undeclared-boundary-queries`](../docs/design-review.md#audit-undeclared-boundary-queries)). The kernel and the oracle must refuse each, and `evalPi` must report `itemBoundary` for the same boundary: `checkState` walks every item of `Σ` and `Q` to any depth (`Item.boundaries`).

The states of these suites hold no recorded theorem, as the oracle reads none ([`reading-no-theorem-reflection-values`](../test/oracle/AMBIGUITIES.md#reading-no-theorem-reflection-values)). The theorem suite compares Lean with the kernel alone on states that do ([`test/random-derivations.ts`](../test/random-derivations.ts)): base observations on a boundary system whose overlaps are all known, derivations built from every rule kind of UL-Core and admitted by the proof checker, and then sometimes `Retract` of a base observation a theorem names with its fact observed again under a new id, `Withdraw` of a cover a theorem names, or an observation that obstructs a theorem in force; a derivation may use refl-intro, so the state can hold stage-indexed reflections, whose values the script reads off the kernel's model (its premise-free `refl-eval` entries) and sends to `pieval`; with them the twin of `crossState` (`ULFormal/Pi/ExamplesThm.lean`) as it is, after that `Retract` and after that `Withdraw`. The script requires

- every recorded theorem to be chained, by Lean and by the same boundary moves read from the kernel's boundaries, so the hypothesis `State.ThmChained` of MT-4 (3) holds of every theorem the kernel records;
- Lean's `inForce` to be the kernel's, and Lean's `live` to be whether the kernel's model holds a `Live` entry of the theorem's own rule, as `isEntryLive` reads it;
- U(Σ, ∅) to be the kernel's as α-classes, and the local status, the authority of each polarity, obstruction and the revision obligations read from the Lean values to equal the kernel's on every slot;
- the observations sent in the reverse order to give the same values and verdicts (MT-8b, Order Independence);

and fails unless some theorem is `Live`, some is out of force, some in force is not `Live`, some has a premise on a boundary disjoint from its own, some reflection item has a value, and some random state retracts a named base and observes its fact again and some withdraws a named cover. [`test/theorem-chained.test.ts`](../test/theorem-chained.test.ts) checks in `npm test` that the theorems the proof checker admits are chained: one planted derivation for each rule kind of UL-Core, each in a state of its own (`everyKindTheoremStates`), and random derivations, whose number `UL_FUZZ_MULTIPLIER` scales.

The refinement suite compares the `M1 + M2` check with the kernel's `refineBoundary`, against the kernel alone, on the cases of [`test/random-refinements.ts`](../test/random-refinements.ts): the named requests of the specification and the audit rows on M1 (the attempts of `spec/worked-examples.md` §2, Corollary (a) and (b), [`repro-m1-guard-bypasses`](../docs/design-review.md#repro-m1-guard-bypasses) and [`repro-top-refinement-handle-kind`](../docs/design-review.md#repro-top-refinement-handle-kind) in both declaration orders, and the reproductions [`repro-refinement-stays-in-collision`](../docs/design-review.md#repro-refinement-stays-in-collision), [`repro-later-observe-collides`](../docs/design-review.md#repro-later-observe-collides), [`repro-derived-counterexample-vanishes`](../docs/design-review.md#repro-derived-counterexample-vanishes) and [`repro-refinement-keeps-counterexample`](../docs/design-review.md#repro-refinement-keeps-counterexample) of [`audit-mt7-statement`](../docs/design-review.md#audit-mt7-statement)), and random cases of observations, retractions, incompatibilities and two to four requests, on a boundary system whose overlaps are all known. Before each request, Σ goes to `pieval` in refinement mode with the refinements admitted so far. The script requires

- Lean's verdict to be the kernel's, except that a criterion naming both a handle outside `Dom(B)` and a contingent one may read either, as the kernel reports the first it collects;
- past the checks before M2, the status of the universal that M2 reads to be the kernel's;
- after an admitted request, U(Σ', ∅) of `State.refine` to be the kernel's as α-classes, with the kernel's status of the universal;
- the revision obligations against refinements to be the kernel's, before each request, after each admission, and after every other step of a named case or in the last state of a random one;

and fails unless some request gives each reason of the check, some admitted request excises a contingent handle, some is admitted in `Collision`, some is refused by a path of M1(i) through a conditional alone and some through an incompatibility alone, some criterion names both kinds of handle, and some obligation is compared.

The definitions suite compares `checkDefs` with the kernel's `checkRecursiveDefinitionSystem`, against the kernel alone, on the systems of [`test/random-definitions.ts`](../test/random-definitions.ts), all in one run of `pieval`: the named ones (the four vectors, cross-stage reflection, and every system of the audit of MT-2's statement) and 1,500 random ones of one to four definitions at levels 0 to 3, with external and unknown names, quantifiers with and without a domain constraint, and reflections with and without a stage, of a polarity or a status, nested. It requires the same acceptance, label and `minLevel` for every system, and fails unless each label and acceptance occur at least 50 times among the random systems and a fifth of them are accepted. It takes under a second.

The derivations suite compares `verify` and `admitDerivation` of `ULFormal/ND/Check.lean` with the kernel's `verifyDerivation` and `admitVerifiedDerivation`, against the kernel alone. Each derivation goes to `pieval` with its `Env`, read from the kernel: the declared boundaries the derivation names, closed under known meets, with refinement and meets among them; the witnessed covers; the admissible handles, native relations, handles of the domains and handles of Σ; the `Live` grounds of the snapshot the kernel takes; the value of each reflection by the kernel's `refl-intro`; `monotoneOnly` and `No-Gluts`. The derivations are every candidate that `randomTheoremState` builds in twelve monotone states, accepted or refused (its `onAttempt` hook); one mutation of each accepted one that is not a bare `live-ground` (the polarity of a ground, another boundary, a reused assumption identifier, a dropped constraint proof, a cell outside the cover, ex falso on it, a reflection on a stage not yet reached, a variable that is a handle of Σ); the reproductions [`repro-retract-state-all-live`](../docs/design-review.md#repro-retract-state-all-live), [`repro-cut-needs-known-overlap`](../docs/design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](../docs/design-review.md#repro-refl-intro-excluded-middle), [`repro-strong-negation-is-flip`](../docs/design-review.md#repro-strong-negation-is-flip), [`repro-closed-bottom-under-no-gluts`](../docs/design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](../docs/design-review.md#repro-ex-falso-separates-minimal) of the review of MT-8a; and an open assumption. The script requires, in each of the three modes, Lean's verdict to be the kernel's: the same refusal, or the same boundary, polarity and item (as an α-class) with the same base identifiers, grounds and covers (as sets); and each admission the kernel makes, in the random states and in the reproductions, to be Lean's, the refusal of a closed `+⊥` that `recordTheorem` would refuse included (`unrecordable-theorem`). A kernel exception, and the freshness test on a variable that a quantified item binds by name, are skipped and counted. It fails unless every rule kind occurs in some derivation the kernel accepts and concludes some it refuses.

A program of more than `UL_PI_MAX_RULES` rules (default 200,000) is skipped as well. The script prints every skip with its reason and fails when no state is compared, no atom is undefined, fewer than half of the compared states of `UNDETERMINED_SUITE` have an undefined atom, no ambiguous Scoped Cut is matched, no compared state of `ALPHA_SUITE` names two members of one α-class, no compared state of `UNDETERMINED_SUITE` plants [`repro-query-changes-sigma-slot`](../docs/design-review.md#repro-query-changes-sigma-slot)'s query cycle through Σ, or one of the ten states of v0.6.0's generator that broke query conservativity (`QUERY_CONSERVATIVITY_SEEDS`) is not compared. A Lean evaluator left as one stratum would disagree with the kernel and the oracle on those. For each suite and for the replayed states, the script prints how many states agree and meet every law of `lawsB`, with their rules and how many have an undefined atom, how many report the same ambiguous Scoped Cut or stop only at the reporting of `OverlapUnknown`, and every skip with its reason. The run takes about six minutes, the theorem suite between one and two, the refinement suite about one, the derivations suite about half a minute. From the repository root, after `lake build`:

```bash
node test/formal/lean-pi.ts formal/.lake/build/bin/pieval
```

## Building

With [elan](https://github.com/leanprover/elan) installed (it reads `lean-toolchain`), from this directory:

```bash
lake build
lake env lean scripts/AxiomCheck.lean
node ../test/formal/wfs-cases.ts
```

[`.github/workflows/formal.yml`](../.github/workflows/formal.yml) runs the same three steps, then the two comparisons above, on every pull request and every push to `main`, with the Lean release that `lean-toolchain` names, downloaded from GitHub and checked against its SHA-256.

A full `lake build` needs about 12 GB of memory. Lake builds as many modules at once as the Lean runtime has worker threads, and the heaviest example module, `ULFormal/Pi/ExamplesMT7Honest.lean`, takes about 10 GB alone. Measured on the workflow's runner, one module at a time peaked at 11.9 GB and four at once at about 21 GB, so the workflow sets `LEAN_NUM_THREADS=1`. Do the same for a local build, and on a machine with less memory leave the full build to the workflow.
