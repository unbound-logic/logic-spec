# `formal/` — Lean 4 proofs of the metatheory

A Lake package that proves results of [`spec/metatheory.md`](../spec/metatheory.md) in Lean 4, beside the TypeScript kernel and oracle, which remain the differential targets ([`formal-lean-sealing`](../docs/design-review.md#formal-lean-sealing)). It uses Lean's core library only (no Mathlib, no other dependency), and the toolchain is pinned in [`lean-toolchain`](lean-toolchain). No declaration of the package may depend on an axiom beyond `propext` and `Quot.sound`: not `sorryAx`, not `Classical.choice`, not the compiler trust of `native_decide`.

This package proves the statements below about Lean definitions. Whether such a statement matches a claim of `spec/` is a separate question, which the claim's own evidence label settles (`AGENTS.md` §2 item 5): a Lean theorem is not a `Proof:` of a claim until the maintainer has reviewed that its statement matches the claim.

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
| `scripts/AxiomCheck.lean` | Prints `#print axioms` for each theorem below and fails on any declaration of the package that depends on an axiom beyond `propext` and `Quot.sound`. |
| `scripts/test-wfs.sh`, `test/` | Runs `wfs` on each `test/*.json` and compares its output with the `.out` file beside it; malformed input must fail. |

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

Before `Π(Σ)` is translated in Lean, the evaluation engine is checked on its own. [`test/formal/lean-wfs.ts`](../test/formal/lean-wfs.ts) takes every seeded state of the differential suites `SUITES` and `UNDETERMINED_SUITE` ([`test/differential-states.ts`](../test/differential-states.ts)), has the oracle write out its own ground program and well-founded model (`PiModel.groundProgram` in [`test/oracle/pi-sigma.ts`](../test/oracle/pi-sigma.ts): the guarded clauses with their `not obs(B, A)`, and the rules for `coll` and `obs` that the oracle applies inside Γ), gives the program to `wfs`, and requires

- the Lean model to equal the oracle's atom by atom, for every `rec`, `live`, `coll`, `obs` and auxiliary atom, and
- the local status, the authority of each polarity, obstruction and the revision obligations read from the Lean model to equal the kernel's, for every slot of 𝔅(Σ) × U(Σ, Q).

A state whose program needs an ambiguous meet has no program (the kernel and the oracle both report the error) and is skipped. With `SUITES`, 290 of the 320 states have a program, of up to about 9,700 rules and 2,600 atoms (930,000 rules in all), and 12 of them have an undefined atom (436 of 319,000 atoms). `UNDETERMINED_SUITE`, whose states plant negation cycles, adds 85 states with a program of its 100 (291,000 rules), 74 of them with an undefined atom (7,529 of 101,000 atoms). The script reports the two apart and fails unless at least half of the programs of `UNDETERMINED_SUITE` have an undefined atom. The run takes about a minute. From the repository root, after `lake build`:

```bash
node test/formal/lean-wfs.ts formal/.lake/build/bin/wfs
```

`UL_FUZZ_MULTIPLIER` and `UL_FUZZ_SEED` act as in the differential suite. The comparison tests the oracle's evaluation, not its reading of item 14: the program is the oracle's own. The reading is checked by the three-way comparison of the Lean translation of `Π(Σ)` below.

## Phase 2: `Π(Σ)` in Lean

`ULFormal/Pi/` translates the evaluation program of item 14 into a `Program`, following item 14 and the clean-room oracle's readings A1–A42 ([`test/oracle/AMBIGUITIES.md`](../test/oracle/AMBIGUITIES.md)), which the doc comments cite where they apply.

| Module | Content |
| :--- | :--- |
| `ULFormal/Pi/Item.lean` | Items of G3, locally nameless: a handle position holds a handle or the de Bruijn index of an enclosing quantifier, which keeps no name for its variable, so two items that differ only in the names of their bound variables are equal (decided by the maintainer on 2026-11-29). `Item.open` instantiates a quantifier body; `Item.canon` lists every atom's roles in a fixed order. Names are values of one type `N`: strings in an executable, numbers in proofs. |
| `ULFormal/Pi/Boundary.lean` | `BoundaryAlgebra`, the interface through which `Π(Σ)` reads the boundaries: 𝔅(Σ), `⊥_B`, the declared boundaries, refinement, the three-valued overlap with its meet or an ambiguous meet, `Dom`, the native relations and the witnessed covers. It is plain data and states no law of item 4. |
| `ULFormal/Pi/State.lean` | The parts of Σ that `Π(Σ)` reads: base observations, incompatibilities, collapses, closed domains and the items of past transitions; the tracked items. |
| `ULFormal/Pi/Universe.lean` | `univ σ Q`, U(Σ, Q) grown by rounds within a bound, and `universeClosed`, which checks that it closed. |
| `ULFormal/Pi/Program.lean` | The rule instances of item 14's table, `pi σ Q`, and the checked entry point `evalPi`. |
| `ULFormal/Pi/Shape.lean` | The shape of the rules of `Π(Σ)` (below). |
| `ULFormal/Pi/MT1.lean` | MT-1 read for `Π(Σ)` (below). |
| `ULFormal/Pi/Facts.lean` | The rules of `Π(Σ)` with no positive premise and the instances they come from (below). |
| `ULFormal/Pi/Examples.lean` | States whose programs and models `decide` computes, a rule of a concrete program for each shape lemma with a premise, and a state that meets the premise of each MT-1 reading (`nonvacuous_*`). |
| `PiMain.lean` | The `pieval` executable (below). |

A requirement with several alternatives (`∨` by cover, and `∀` generic and `∃` exclusion over a constrained domain) stands for one rule instance per choice (A12), so the program has only `rec`, `live`, `coll` and `obs` atoms; the oracle compiles the same choices through auxiliary atoms. The Scoped Cut instances over a pair whose meet is ambiguous are left out of `pi`. `evalPi` reports one of them when both its `Live` premises are in `gamma (pi σ Q) []` (A31, A40); it also rejects an invalid state (A16), an algebra in which two boundaries of 𝔅(Σ) are known to overlap at a meet outside 𝔅(Σ) (item 4 makes that meet a declared boundary other than `⊥_B`, so a member of 𝔅(Σ): A1, A26), or an item that is not closed, and reports a universe that did not close within its bound rather than truncate it. Every program it returns is `pi σ Q` (`evalPi_ok`).

The shape lemmas hold for every state `σ` and list of items `U`; `pi σ Q` is `piOn σ (univ σ Q)`:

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
- Structural: `(B, -, ⊥)`, `(B, +, A → ⊥)` and `(B, -, A)` for a collapse `B ⊓ [A] = ⊥_B`, and `(D, +, t ≈_D t)` for `t ∈ Dom(D)`;
- `∀` generic or `∃` exclusion over a closed domain `D ≠ ⊥_B` whose `Dom(D)` is empty, true or false vacuously, grounded by the closure;
- or `∨` by cover or Cover-Gluing over an empty witnessed cover, which item 5's Non-Vacuity rules out for every boundary of 𝔅(Σ), so that `piOn_premise_free_of_nonVacuous` leaves it out.

Recorded theorems are not modelled (A15). `nonvacuous_premise_free` exhibits a premise-free rule from a closed empty domain, which is neither a base observation nor a structural axiom. The maintainer decided on 2026-11-29 that MT-1 (2) names this source: a record with no derivation from base observations, recorded theorems or structural axioms, or the closure of an empty domain (`∀` generic and `∃` exclusion over a closed `D` with empty `Dom(D)`), is false. Read so, part 2 is `pi_mt1_underivable_false` with `piOn_premise_free_of_nonVacuous`; MT-1 cites these theorems by `Proof:` and is `Proved` (`formal-lean-sealing`, *Claim labels*).

Parts 1 and 2 are the general theorems of phase 1 applied to `pi σ Q`; part 3 rests on `piOn_neg` and `piOn_obs`. `nonvacuous_pi_cycle_false` and `nonvacuous_pi_underivable_false` meet the premises of part 2 with `+(P → C)` and `+(C → P)` alone, and `nonvacuous_pi_collision_free` the premise of part 3 with a state that closes a domain; in `symmetric_undetermined` the premise fails and the model is not two-valued.

## Phase 2: the `pieval` executable and the three-way comparison

`pieval` reads Σ and `Q` as JSON on standard input, builds `Π(Σ)` with its own translation `evalPi`, computes the well-founded model with `wfs`, and prints it; by `evalPi_ok`, the theorems about `pi σ Q` hold of the program it evaluates.

```text
{"algebra": {"bounds", "bot", "declared", "refines", "meets", "handles", "native", "covers"},
 "observations", "incompatibilities", "collapses", "closedDomains", "history", "queries", "maxRules"?}
{"ok": {"boundaries": [...], "universe": [...], "rules": n, "values": ["ffttff", ...]}}
```

The algebra comes as tables: 𝔅(Σ), `⊥_B` and the declared boundaries, the refinement pairs, the overlap of every pair of 𝔅(Σ) (`overlap` with its meet, `disjoint`, `unknown` or `ambiguous`), the handles of every declared boundary, the native relations, and the witnessed covers; `pieval` refuses a table with a pair or a boundary missing. Items take the JSON form of the TypeScript kernel (`src/syntax.ts`), and a bound variable's name becomes the index of its binder. The universe is printed locally nameless (`{"bound": i}` or `{"handle": h}` at each handle position, no variable on a quantifier), and `values` holds one entry per slot, boundary by boundary in the order of `boundaries` and `universe`: six letters `t`, `f` or `u` for `rec(B, +, A)`, `rec(B, -, A)`, `live(B, +, A)`, `live(B, -, A)`, `coll(B, A)` and `obs(B, A)`. An error of `evalPi` prints `{"error": {"kind", "message", "cuts"?}}`, listing every Scoped Cut instance that needs an ambiguous meet; a program of more than `maxRules` rules is not evaluated and prints `{"skipped": …}`. Malformed input is reported on standard error with exit code 1.

[`test/formal/lean-pi.ts`](../test/formal/lean-pi.ts) gives every seeded state of `SUITES` and `UNDETERMINED_SUITE` to `pieval`, with the boundaries read from the kernel's boundary system, and requires

- U(Σ, Q) of Lean and of the oracle to be the same set of α-classes, and the `rec`, `live`, `coll` and `obs` values of every row of the oracle to equal those of the Lean slot of its α-class, and
- the local status, the authority of each polarity, obstruction and the revision obligations read from the Lean values to equal the kernel's, for every slot.

Items are matched by α-class, under a key that sorts each atom's roles itself, so the comparison holds both while no state holds two members of one α-class and once the oracle and the kernel identify α-equivalent items and the differential states include such members.

`pi` reads overlaps and meets only through `BoundaryAlgebra`, and `evalPi` checks only the meets that Scoped Cut needs. The three other places where item 14 needs a meet are outside `Π(Σ)`: judging a registered cover and a base change belong to the provider of the witnessed covers, here the oracle's ⊆-minimal witnessed covers, which the script checks equal to the kernel's; the reporting of `OverlapUnknown` reads the model. A state on which the kernel and the oracle stop at an ambiguous meet is compared by where the oracle stops:

- at a Scoped Cut instance: Lean must report the same error, with the oracle's pair among its instances;
- at the reporting of `OverlapUnknown`: Lean must find no Scoped Cut that needs an ambiguous meet;
- at judging a cover or at a base change: Lean has no covers to read, and the state is skipped.

A program of more than `UL_PI_MAX_RULES` rules (default 200,000) is skipped as well. The script prints every skip with its reason and fails when no state is compared, no atom is undefined, fewer than half of the compared states of `UNDETERMINED_SUITE` have an undefined atom, or no ambiguous Scoped Cut is matched. With `SUITES`, 290 of the 320 states agree (927,000 rules in all), 1 reports the same ambiguous Scoped Cut, 6 stop only at the reporting of `OverlapUnknown`, and 23 are skipped at a base change. Of the 100 states of `UNDETERMINED_SUITE`, 85 agree (290,000 rules), 74 of them with an undefined atom, 3 report the same ambiguous Scoped Cut, 4 stop only at the reporting of `OverlapUnknown`, and 8 are skipped at a base change. None exceeds the rule limit. The run takes about two and a half minutes. From the repository root, after `lake build`:

```bash
node test/formal/lean-pi.ts formal/.lake/build/bin/pieval
```

## Building

With [elan](https://github.com/leanprover/elan) installed (it reads `lean-toolchain`), from this directory:

```bash
lake build
lake env lean scripts/AxiomCheck.lean
bash scripts/test-wfs.sh
```

[`.github/workflows/formal.yml`](../.github/workflows/formal.yml) runs the same three steps, then the two comparisons above, on every pull request and every push to `main`, with the Lean release that `lean-toolchain` names, downloaded from GitHub and checked against its SHA-256.
