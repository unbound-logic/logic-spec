import ULFormal.MT1
import ULFormal.Pi.Shape

/-!
# MT-1 for `Π(Σ)`

`spec/metatheory.md` MT-1 read for the program `pi σ Q` of `spec/core.md` §5 item 14, for every
state `σ` and query list `Q`. `ULFormal.MT1` proves the three parts for every finite ground normal
program; `pi σ Q` is one, so parts 1 and 2 apply as they stand, and part 3 applies through the shape
of `Π(Σ)`'s `obs` rules (`ULFormal.Pi.Shape`). `evalPi_ok` makes every program that `evalPi` returns
`pi σ Q`, so the theorems hold of the program the `pieval` executable evaluates.

Each theorem is proved for every stratified program `piOn₂ σ U₀ U`, whatever the strata `U₀` and
`U` (`piOn₂_mt1_*`), and read for `pi σ Q = piOn₂ σ (univ σ []) (univ σ Q)` as a corollary under its
own name. Reflection values are data of `σ` (`State.reflections`), each giving its item a
premise-free instance on every boundary (`reflInsts`), so the theorems cover them directly. The
stratified form also covers the reading the written proofs used before reflection values were
modelled, of `Π(Σ)` as `piOn₂ (σ.addObs extra) (univ σ []) (univ σ Q)`, where `extra` holds an
observation for each value and the strata are not those of `σ.addObs extra`
(`audit-reflection-reduction-strata`).

* **Part 1** — `pi_mt1_wfm_exists_unique`, `pi_mt1_alternating_fixpoint` and
  `pi_mt1_iteration_bound`: `Π(Σ)` has exactly one well-founded model, `wfs (pi σ Q)` computes
  it, and the computation reaches its fixpoints within `(pi σ Q).length` rounds, the number of
  rules of the ground instantiation.
* **Part 2** — `pi_mt1_cycle_false` and `pi_mt1_underivable_false`: atoms of `Π(Σ)` that support
  each other only through cycles are false, and so is an atom with no derivation from the facts of
  `Π(Σ)`. The facts are the rules with no positive premise; `ULFormal.Pi.Facts` proves which
  instances of item 14's table they come from (`piOn_premise_free`): under item 5's Non-Vacuity
  each is a base observation, a structural axiom, a recorded theorem in force that requires nothing,
  or the closure of an empty domain (`piOn_premise_free_of_nonVacuous`). So part 2 is MT-1 (2) in
  the wording the maintainer adopted on 2026-11-29, which adds "the closure of an empty domain" to
  the claim's list.
* **Part 3** — `pi_mt1_collision_free` (`piOn₂_mt1_collision_free`): if every `coll` atom is false
  in the well-founded model,
  the model is two-valued, every `obs` atom is false, and the model is the least model of
  `(pi σ Q).positive`. `piOn_neg_obs` makes every negative literal of `Π(Σ)` a `not obs(…)`
  literal, so `positive` deletes exactly the `not obs(…)` literals.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## Part 1 -/

/-- **MT-1 (1), existence and uniqueness**, for every stratified program `piOn₂ σ U₀ U`. -/
theorem piOn₂_mt1_wfm_exists_unique (σ : State N) (U₀ U : List (Item N)) :
    (∃ M, IsWFM (piOn₂ σ U₀ U) M) ∧
      ∀ M M', IsWFM (piOn₂ σ U₀ U) M → IsWFM (piOn₂ σ U₀ U) M' → M = M' :=
  mt1_wfm_exists_unique _

/-- **MT-1 (1) for `Π(Σ)`, existence and uniqueness.** -/
theorem pi_mt1_wfm_exists_unique (σ : State N) (Q : List (Item N)) :
    (∃ M, IsWFM (pi σ Q) M) ∧ ∀ M M', IsWFM (pi σ Q) M → IsWFM (pi σ Q) M' → M = M' :=
  piOn₂_mt1_wfm_exists_unique σ (univ σ []) (univ σ Q)

/-- **MT-1 (1), computation**, for every stratified program: the alternating fixpoint
`wfs (piOn₂ σ U₀ U)` is its well-founded model. -/
theorem piOn₂_mt1_alternating_fixpoint (σ : State N) (U₀ U : List (Item N)) :
    IsWFM (piOn₂ σ U₀ U) (wfsInterp (piOn₂ σ U₀ U)) ∧
      ∀ M, IsWFM (piOn₂ σ U₀ U) M → M = wfsInterp (piOn₂ σ U₀ U) :=
  mt1_alternating_fixpoint_is_wfm _

/-- **MT-1 (1) for `Π(Σ)`, computation.** The alternating fixpoint `wfs (pi σ Q)` is the
well-founded model of `Π(Σ)`. -/
theorem pi_mt1_alternating_fixpoint (σ : State N) (Q : List (Item N)) :
    IsWFM (pi σ Q) (wfsInterp (pi σ Q)) ∧ ∀ M, IsWFM (pi σ Q) M → M = wfsInterp (pi σ Q) :=
  piOn₂_mt1_alternating_fixpoint σ (univ σ []) (univ σ Q)

/-- **MT-1 (1), iteration bound**, for every stratified program `piOn₂ σ U₀ U`: Γ and Γ² reach
their fixpoints within as many rounds as it has rules, on lists of at most that many atoms
(`mt1_iteration_bound`). -/
theorem piOn₂_mt1_iteration_bound (σ : State N) (U₀ U : List (Item N)) :
    (∀ G : List (PiAtom N),
        (∃ i, i ≤ (piOn₂ σ U₀ U).length ∧
            gamma (piOn₂ σ U₀ U) G = chain (step (piOn₂ σ U₀ U) G) [] i) ∧
          step (piOn₂ σ U₀ U) G (gamma (piOn₂ σ U₀ U) G) ⊆ gamma (piOn₂ σ U₀ U) G ∧
          (gamma (piOn₂ σ U₀ U) G).length ≤ (piOn₂ σ U₀ U).length) ∧
      (∃ i, i ≤ (piOn₂ σ U₀ U).length ∧
          afpTrue (piOn₂ σ U₀ U) = chain (gamma2 (piOn₂ σ U₀ U)) [] i) ∧
        gamma2 (piOn₂ σ U₀ U) (afpTrue (piOn₂ σ U₀ U)) ⊆ afpTrue (piOn₂ σ U₀ U) :=
  mt1_iteration_bound _

/-- **MT-1 (1) for `Π(Σ)`, iteration bound.** Γ and Γ² reach their fixpoints within
`(pi σ Q).length` rounds on lists of at most `(pi σ Q).length` atoms: time polynomial in the size
of the ground instantiation (`mt1_iteration_bound`). -/
theorem pi_mt1_iteration_bound (σ : State N) (Q : List (Item N)) :
    (∀ G : List (PiAtom N),
        (∃ i, i ≤ (pi σ Q).length ∧ gamma (pi σ Q) G = chain (step (pi σ Q) G) [] i) ∧
          step (pi σ Q) G (gamma (pi σ Q) G) ⊆ gamma (pi σ Q) G ∧
          (gamma (pi σ Q) G).length ≤ (pi σ Q).length) ∧
      (∃ i, i ≤ (pi σ Q).length ∧ afpTrue (pi σ Q) = chain (gamma2 (pi σ Q)) [] i) ∧
        gamma2 (pi σ Q) (afpTrue (pi σ Q)) ⊆ afpTrue (pi σ Q) :=
  piOn₂_mt1_iteration_bound σ (univ σ []) (univ σ Q)

/-! ## Part 2 -/

/-- **MT-1 (2), mutual-support cycles**, for every stratified program: atoms each of whose rules
has a positive premise among them are false in the well-founded model. -/
theorem piOn₂_mt1_cycle_false {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) {A : PiAtom N → Prop} (hA : SelfSupported (piOn₂ σ U₀ U) A) :
    ∀ x, A x → M.fls x :=
  mt1_cycle_false hM hA

/-- **MT-1 (2) for `Π(Σ)`, mutual-support cycles.** Atoms of `Π(Σ)` each of whose rules has a
positive premise among them are false in the well-founded model. -/
theorem pi_mt1_cycle_false {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {A : PiAtom N → Prop} (hA : SelfSupported (pi σ Q) A) :
    ∀ x, A x → M.fls x :=
  piOn₂_mt1_cycle_false hM hA

/-- **MT-1 (2), anti-circularity**, for every stratified program: an atom with no derivation from
its facts, even with every `not obs(…)` literal read as satisfied, is false in the well-founded
model. -/
theorem piOn₂_mt1_underivable_false {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) {x : PiAtom N} (h : ¬ Derivable (piOn₂ σ U₀ U) [] x) :
    M.fls x :=
  mt1_underivable_false hM h

/-- **MT-1 (2) for `Π(Σ)`, anti-circularity.** An atom of `Π(Σ)` with no derivation from its facts,
even with every `not obs(…)` literal read as satisfied, is false in the well-founded model. -/
theorem pi_mt1_underivable_false {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {x : PiAtom N} (h : ¬ Derivable (pi σ Q) [] x) : M.fls x :=
  piOn₂_mt1_underivable_false hM h

/-! ## Part 3 -/

/-- Every negative literal of `Π(Σ)` is `not obs(B, A)`. -/
theorem piOn_neg_obs {σ : State N} {U : List (Item N)} {r : Rule (PiAtom N)} (h : r ∈ piOn σ U)
    {x : PiAtom N} (hx : x ∈ r.neg) : ∃ b a, x = .obs b a := by
  rcases piOn_neg h with hn | ⟨b, _, a, _, hn⟩
  · rw [hn] at hx
    cases hx
  · rw [hn, List.mem_singleton] at hx
    exact ⟨b, a, hx⟩

/-- With every `coll` atom false, every `obs` atom of a stratified program is false: each rule for
`obs(B, A)` is `obs(B, A) ← coll(B', A)` (`piOn_obs`). -/
theorem piOn₂_mt1_obs_false {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) (hcoll : ∀ b a, M.fls (.coll b a)) (b : N) (a : Item N) :
    M.fls (.obs b a) :=
  mt1_unsupported_false hM fun _ hr hh => by
    obtain ⟨b', _, _, hpos, _⟩ := piOn_obs (piOn₂_sub hr) hh
    exact Or.inl ⟨.coll b' a, by rw [hpos]; exact List.mem_singleton_self _, hcoll b' a⟩

/-- With every `coll` atom false, every `obs` atom of `Π(Σ)` is false. -/
theorem pi_obs_false {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) (hcoll : ∀ b a, M.fls (.coll b a)) (b : N) (a : Item N) :
    M.fls (.obs b a) :=
  piOn₂_mt1_obs_false hM hcoll b a

/-- **MT-1 (3), collision-free states**, for every stratified program `P = piOn₂ σ U₀ U`: if no
`coll` atom is true or undefined in the well-founded model, it is two-valued, every `obs` atom is
false, and its true atoms are those of the least model of `P` with every `not obs(…)` literal
deleted. -/
theorem piOn₂_mt1_collision_free {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧ (∀ x, M.tru x ↔ x ∈ leastModel (piOn₂ σ U₀ U)) ∧
      (∀ x, M.fls x ↔ x ∉ leastModel (piOn₂ σ U₀ U)) := by
  have hneg : ∀ r ∈ piOn₂ σ U₀ U, ∀ x ∈ r.neg, M.fls x := fun _ hr _ hx => by
    obtain ⟨b, a, rfl⟩ := piOn_neg_obs (piOn₂_sub hr) hx
    exact piOn₂_mt1_obs_false hM hcoll b a
  obtain ⟨h2, ht, hf⟩ := mt1_negated_atoms_false hM hneg
  exact ⟨h2, piOn₂_mt1_obs_false hM hcoll, ht, hf⟩

/-- **MT-1 (3) for `Π(Σ)`, collision-free states.** If no `coll` atom is true or undefined in the
well-founded model, it is two-valued, every `obs` atom is false, and its true atoms are those of
the least model of `Π(Σ)` with every `not obs(…)` literal deleted. -/
theorem pi_mt1_collision_free {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧ (∀ x, M.tru x ↔ x ∈ leastModel (pi σ Q)) ∧
      (∀ x, M.fls x ↔ x ∉ leastModel (pi σ Q)) :=
  piOn₂_mt1_collision_free hM hcoll

end ULFormal.Pi
