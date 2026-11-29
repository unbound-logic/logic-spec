# `formal/` — Lean 4 proofs of the metatheory

A Lake package that proves results of [`spec/metatheory.md`](../spec/metatheory.md) in Lean 4, beside the TypeScript kernel and oracle, which remain the differential targets ([`formal-lean-sealing`](../docs/design-review.md#formal-lean-sealing)). It uses Lean's core library only (no Mathlib, no other dependency), and the toolchain is pinned in [`lean-toolchain`](lean-toolchain). No declaration of the package may depend on an axiom beyond `propext` and `Quot.sound`: not `sorryAx`, not `Classical.choice`, not the compiler trust of `native_decide`.

This package proves the statements below about Lean definitions. Whether such a statement matches a claim of `spec/` is a separate question, which the claim's own evidence label settles (`AGENTS.md` §2 item 5): a Lean theorem is not a `Proof:` of a claim until the maintainer has reviewed that its statement matches the claim.

## Phase 1: MT-1 for finite ground normal programs

`Π(Σ)` of `spec/core.md` §5 item 14 is a finite ground normal program. Phase 1 proves MT-1 for every such program; the translation of `Π(Σ)` into a `Program` comes in phase 2.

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

Atoms are strings; `pos` and `neg` default to `[]`; each output list holds atoms of the program, sorted and without repetition. Malformed input is reported on standard error with exit code 1. It is meant for the three-way comparison of phase 2 with the TypeScript oracle and kernel. It computes with lists: its time is polynomial but steep (in the worst case about the cube of the number of rules, times their length), so large programs will need a faster implementation proved equal to this one.

## Building

With [elan](https://github.com/leanprover/elan) installed (it reads `lean-toolchain`), from this directory:

```bash
lake build
lake env lean scripts/AxiomCheck.lean
bash scripts/test-wfs.sh
```

[`.github/workflows/formal.yml`](../.github/workflows/formal.yml) runs the same three steps on every pull request and every push to `main`, with the Lean release that `lean-toolchain` names, downloaded from GitHub and checked against its SHA-256.
