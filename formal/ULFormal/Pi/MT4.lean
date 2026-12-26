import ULFormal.Pi.Flow
import ULFormal.Pi.MT3
import ULFormal.Pi.Members

/-!
# MT-4 for `Π(Σ)`

`spec/metatheory.md` MT-4 read for the program `pi σ Q` of `spec/core.md` §5 item 14.

`BoundaryAlgebra` is plain data and states no law of items 4 and 5; the theorems below take the laws
they use as hypotheses, each stated over `𝔅(Σ)` so that a concrete algebra can be checked to meet
it by evaluation:

* `ReflOn`: `⊑` is reflexive on `𝔅(Σ)` (reading-obstruction-includes-self);
* `TransOn`: `⊑` is transitive on `𝔅(Σ)`;
* `MeetBelow`: the meet of two boundaries of `𝔅(Σ)` known to overlap refines both (item 4);
* `DisjointBelow`: no boundary of `𝔅(Σ)` refines two disjoint boundaries of `𝔅(Σ)` (item 4);
* `CellsBelow`: the cells of a witnessed cover of a boundary of `𝔅(Σ)` refine it (item 5,
  Refinement).

* **Part 1** — `pi_mt4_zero_leakage`: if `B₁` and `B₂` are disjoint, no rule of an inheritance
  instance (downward heredity) whose head lies on a sub-boundary `B' ⊑ B₁` has a premise on `B₂`, so
  the exclusion `B₂ ⊩⁻ A` is not inherited onto `B'` (the maintainer's ruling of 2026-12-05). It
  needs no law beyond `ReflOn` and `DisjointBelow`, and holds in every state.
* **Part 2** — `pi_mt4_local_non_obstruction`: `obs(B₁, A)` has no rule with the premise
  `coll(B₂, A)`, so a collision on `(B₂, A)` does not obstruct `(B₁, A)`.
* **No premise on a disjoint boundary** — `pi_mt4_no_premise_on_disjoint`, the support of Part 3:
  no rule of `Π(Σ)` at all whose head lies on a sub-boundary of `B₁` has a premise on `B₂`, unless a
  recorded theorem in force names a witnessed cover crossing `B₂` (`State.ThmCoversBelow`), the
  recorded theorems being chained (`State.ThmChained`). A theorem glued over a witnessed cover
  `{B₁, B₂} ▷ Z` and weakened onto `B₁` has a premise on `B₂`: that is a derivation, not inheritance,
  and Part 3 covers it.

  These are one-step statements about the rules of `Π(Σ)`; they do not exclude a record reaching
  `B₁` from `B₂` in several steps, through a common ancestor or a witnessed cover. Each is proved for
  every stratified program `piOn₂ σ U₀ U` (`piOn₂_mt4_zero_leakage`,
  `piOn₂_mt4_local_non_obstruction`, `piOn₂_mt4_no_premise_on_disjoint`) and read for `pi σ Q` as a
  corollary under its own name. Reflection values are data of `σ` (`State.reflections`), so these
  cover them directly; the stratified form also covers the earlier reading of a reflection value
  through `piOn₂ (σ.addObs extra) (univ σ []) (univ σ Q)` (`audit-reflection-reduction-strata`).
* **Part 3** — `piOn_mt4_selective_survival`, `piOn₂_mt4_selective_survival` for the stratified
  program, and `pi_mt4_selective_survival` over `U(Σ, ∅)` and `U(Σ, Q)`:
  MT-4 (3) as restated by the maintainer on 2026-11-30. `Σ₁` adds to `Σ₀` observations at or below
  `B₂`, `Σ₀` has no `Collision`, the universe has the same items, and no witnessed cover of a
  boundary not at or below `B₂` has a cell at or below `B₂` (`WitnessedBelow`, over item 5's
  judgment of witnessed covers). That premise gives both the covers `Π(Σ)` glues over
  (`CoversBelow`) and those a recorded theorem in force for `Σ₁` names (`State.ThmCoversBelow`).
  Two conditions of a valid `Σ` that `checkState` checks are hypotheses: every cover the provider
  lists is judged witnessed (`CoversWitnessed`, `checkState_coversWitnessed`), and the recorded
  theorems are chained (`State.ThmChained`, `checkState_chained`), which the proof checker
  guarantees. Then whatever rules of
  `Π(Σ₀)` whose heads lie on boundaries with no non-empty sub-boundary at or below `B₂` (`Clear`)
  derive is true for `Σ₀` and stays true for `Σ₁`. The proof is `piOn₂_addObs_local`: an atom other
  than `obs` that `Σ₁` newly derives lies at or below `B₂`, a theorem that `Σ₁` brings into force
  included, since it names an added observation and its boundary climbs to it, so `Σ₁` has no `Collision` elsewhere
  (`piOn₂_addObs_coll_false`), and no node of the derivation is obstructed.
  `pi_mt4_selective_survival_closed` meets the universe conditions when the items of the new
  observations already belong to `U(Σ₀, ∅)` and the universes are closed, as `evalPi` checks: the
  items are the same, though `univ` may list them in another order (`univ_addObs_sameMem`), and
  `Π(Σ)` and its well-founded model depend only on them (`piOn₂_congr`, `isWFM_congr`). It asks
  for `U(Σ₀, ∅)`, not `U(Σ₀, Q)`, by the maintainer's ruling of 2026-11-30: an observation of an
  item that was only queried moves it into the lower stratum, which changes the instances.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N]

namespace BoundaryAlgebra

/-- `⊑` is reflexive on `𝔅(Σ)` (reading-obstruction-includes-self). -/
def ReflOn (A : BoundaryAlgebra N) : Prop := ∀ b ∈ A.bounds, A.refines b b = true

/-- `⊑` is transitive on `𝔅(Σ)`. -/
def TransOn (A : BoundaryAlgebra N) : Prop :=
  ∀ a ∈ A.bounds, ∀ b ∈ A.bounds, ∀ c ∈ A.bounds,
    A.refines a b = true → A.refines b c = true → A.refines a c = true

/-- The meet of two boundaries of `𝔅(Σ)` known to overlap refines both (item 4). -/
def MeetBelow (A : BoundaryAlgebra N) : Prop :=
  ∀ b1 ∈ A.bounds, ∀ b2 ∈ A.bounds, ∀ m, A.meet b1 b2 = .overlap m →
    A.refines m b1 = true ∧ A.refines m b2 = true

/-- No boundary of `𝔅(Σ)` refines two disjoint boundaries of `𝔅(Σ)` (item 4). -/
def DisjointBelow (A : BoundaryAlgebra N) : Prop :=
  ∀ b1 ∈ A.bounds, ∀ b2 ∈ A.bounds, A.meet b1 b2 = .disjoint →
    ∀ c ∈ A.bounds, A.refines c b1 = true → A.refines c b2 = true → False

/-- The cells of a witnessed cover of a boundary of `𝔅(Σ)` refine it (item 5, Refinement). -/
def CellsBelow (A : BoundaryAlgebra N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.covers b, ∀ c ∈ cells, A.refines c b = true

/-- A minimal witnessed cover of `b` is the identity cover `{b}` or a witnessed cover of `b`. -/
theorem mem_minimalCovers {A : BoundaryAlgebra N} {b : N} {cells : List N}
    (h : cells ∈ A.minimalCovers b) : cells = [b] ∨ cells ∈ A.covers b := by
  unfold minimalCovers at h
  have h := (List.mem_filter.mp h).1
  cases hb : memB [b] (A.covers b) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr h

end BoundaryAlgebra

/-- Under the laws of items 4 and 5, a premise boundary `bp` that flows to a conclusion boundary
`bh` of `𝔅(Σ)` refines it, is refined by it, or is it. -/
theorem Flow.related {A : BoundaryAlgebra N} {bh bp : N} (hf : Flow A bh bp) (hbh : bh ∈ A.bounds)
    (hmeet : A.MeetBelow) (hcells : A.CellsBelow) :
    A.refines bp bh = true ∨ A.refines bh bp = true ∨ bp = bh := by
  cases hf with
  | same => exact Or.inr (Or.inr rfl)
  | down h => exact Or.inr (Or.inl h)
  | cut hb1 hb2 hm hbp =>
    have h := hmeet _ hb1 _ hb2 _ hm
    rcases hbp with rfl | rfl
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inl h.2)
  | cell hc hbp =>
    rcases BoundaryAlgebra.mem_minimalCovers hc with hc | hc
    · rw [hc, List.mem_singleton] at hbp
      exact Or.inr (Or.inr hbp)
    · exact Or.inl (hcells _ hbh _ hc _ hbp)

omit [DecidableEq N] in
/-- A climb whose end lies at or below `b₂` starts at or below `b₂`, when no cover of a boundary of
`𝔅(Σ)` it passes through has a cell at or below `b₂` without its boundary being so. A climb from a
boundary of `𝔅(Σ)` passes only through covers of boundaries of `𝔅(Σ)` (`Climb.mem`). -/
theorem Climb.start_below {A : BoundaryAlgebra N} {covs : List (N × List N)} {c e b₂ : N}
    (hcl : Climb A covs c e) (hc : c ∈ A.bounds) (hb₂ : b₂ ∈ A.bounds) (htrans : A.TransOn)
    (hcov : ∀ cv ∈ covs, cv.1 ∈ A.bounds → ∀ x ∈ cv.2, A.refines x b₂ = true →
      A.refines cv.1 b₂ = true)
    (h : A.refines e b₂ = true) : A.refines c b₂ = true := by
  revert h
  induction hcl with
  | refl => exact id
  | up hcd he hde ih => exact fun h => ih (htrans _ (hcd.mem hc) _ he _ hb₂ hde h)
  | cell hcd hmem hcell _ ih => exact fun h => ih (hcov _ hmem (hcd.mem hc) _ hcell h)

/-- No recorded theorem in force names a witnessed cover that crosses `b₂`: a cover of a boundary
of `𝔅(Σ)` not at or below `b₂` with a cell at or below `b₂`. It follows from MT-4 (3)'s cover
premise, which speaks of every witnessed cover (`BoundaryAlgebra.WitnessedBelow.thmCoversBelow`). -/
def State.ThmCoversBelow [Ord N] (σ : State N) (b₂ : N) : Prop :=
  ∀ t ∈ σ.theorems, t.inForce σ = true → ∀ cv ∈ t.covers, cv.1 ∈ σ.alg.bounds → ∀ c ∈ cv.2,
    σ.alg.refines c b₂ = true → σ.alg.refines cv.1 b₂ = true

/-- A recorded theorem in force one of whose premises lies at or below `b₂` lies there itself, when
it is chained and names no witnessed cover crossing `b₂`. -/
theorem RecordedTheorem.below [Ord N] {σ : State N} {t : RecordedTheorem N} {b₂ : N}
    (ht : t ∈ σ.theorems) (hf : t.inForce σ = true) (hchain : σ.ThmChained)
    (hcross : σ.ThmCoversBelow b₂) (htrans : σ.alg.TransOn) (hb₂ : b₂ ∈ σ.alg.bounds)
    (htb : t.b ∈ σ.alg.bounds) {pr : Prem N} (hpr : pr ∈ t.prems)
    (h : σ.alg.refines pr.b b₂ = true) : σ.alg.refines t.b b₂ = true :=
  (hchain t ht pr hpr).start_below htb hb₂ htrans (hcross t ht hf) h

section Disjoint

variable [Ord N] {σ : State N} {Q U₀ U : List (Item N)}

/-- Under the laws of items 4 and 5, a premise of a rule of a stratified program lies on a boundary
of `𝔅(Σ)` that refines the boundary `bh` of the rule's head, that `bh` refines, or on `bh` itself,
unless the rule is one of a recorded theorem in force, whose premises are the theorem's. -/
theorem piOn₂_premise_meets {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    (hmeet : σ.alg.MeetBelow) (hcells : σ.alg.CellsBelow)
    {y : PiAtom N} (hy : y ∈ r.pos) :
    σ.alg.refines y.bnd r.head.bnd = true ∨ σ.alg.refines r.head.bnd y.bnd = true ∨
      y.bnd = r.head.bnd ∨
      ∃ t ∈ σ.theorems, t.inForce σ = true ∧ r.head.bnd = t.b ∧ ∃ pr ∈ t.prems, y.bnd = pr.b := by
  have hhb := (piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)).1
  rcases piOn_pos_flow (piOn₂_sub hr) hy with hf | ⟨b, a, hh, _, hyb⟩ | ht
  · rcases hf.related hhb hmeet hcells with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [hh]
    exact Or.inl hyb
  · exact Or.inr (Or.inr (Or.inr ht))

/-- `piOn₂_premise_meets` for `Π(Σ)`. -/
theorem pi_premise_meets {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hmeet : σ.alg.MeetBelow) (hcells : σ.alg.CellsBelow)
    {y : PiAtom N} (hy : y ∈ r.pos) :
    σ.alg.refines y.bnd r.head.bnd = true ∨ σ.alg.refines r.head.bnd y.bnd = true ∨
      y.bnd = r.head.bnd ∨
      ∃ t ∈ σ.theorems, t.inForce σ = true ∧ r.head.bnd = t.b ∧ ∃ pr ∈ t.prems, y.bnd = pr.b :=
  piOn₂_premise_meets hr hmeet hcells hy

/-- **No premise on a disjoint boundary**, for every stratified program: if `B₁` and `B₂` are
disjoint boundaries of `𝔅(Σ)`, no rule whose head lies on a sub-boundary of `B₁` has a positive or
negative premise on `B₂`, unless a recorded theorem in force names a witnessed cover crossing `B₂`
(`State.ThmCoversBelow`), its theorems being chained. Such a theorem, glued over the cover and
weakened onto one cell, has a premise on another cell: a derivation, not inheritance, which MT-4 (3)
covers. This is the support of MT-4 (3); MT-4 (1) is `piOn₂_mt4_zero_leakage`. -/
theorem piOn₂_mt4_no_premise_on_disjoint (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    (hchain : σ.ThmChained) {b₁ b₂ : N} (hcross : σ.ThmCoversBelow b₂) (hb₁ : b₁ ∈ σ.alg.bounds)
    (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    (hh : σ.alg.refines r.head.bnd b₁ = true) : ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ := by
  have hhb := (piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)).1
  -- A boundary of `𝔅(Σ)` below `B₁` is not `B₂`, and no boundary below `B₁` refines `B₂`.
  have hnot : ∀ c ∈ σ.alg.bounds, σ.alg.refines c b₁ = true → σ.alg.refines c b₂ = true → False :=
    hdisj _ hb₁ _ hb₂ h12
  intro y hy hyb
  rcases List.mem_append.mp hy with hy | hy
  · have hyB := (piOn_atoms (piOn₂_sub hr) y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).1
    rcases piOn₂_premise_meets hr hmeet hcells hy with h | h | h | ⟨t, ht, hf, hhd, pr, hpr, hyp⟩
    · -- `B₂ ⊑ bh ⊑ B₁`.
      rw [hyb] at h hyB
      exact hnot b₂ hb₂ (htrans _ hb₂ _ hhb _ hb₁ h hh) (hrefl _ hb₂)
    · -- `bh ⊑ B₂` and `bh ⊑ B₁`.
      rw [hyb] at h
      exact hnot _ hhb hh h
    · rw [hyb] at h
      rw [← h] at hh
      exact hnot b₂ hb₂ hh (hrefl _ hb₂)
    · -- The theorem's premise lies on `B₂`, so its head lies at or below `B₂` and below `B₁`.
      rw [hhd] at hh hhb
      rw [hyp] at hyb
      have hp : σ.alg.refines pr.b b₂ = true := by rw [hyb]; exact hrefl _ hb₂
      exact hnot _ hhb hh (RecordedTheorem.below ht hf hchain hcross htrans hb₂ hhb hpr hp)
  · rcases piOn_neg (piOn₂_sub hr) with hn | ⟨b, p, a, hrh, hn⟩
    · rw [hn] at hy
      exact absurd hy List.not_mem_nil
    · rw [hn, List.mem_singleton] at hy
      subst hy
      rw [hrh] at hh hhb
      exact hnot b₂ hb₂ (hyb ▸ hh) (hrefl _ hb₂)

/-- **No premise on a disjoint boundary for `Π(Σ)`.** If `B₁` and `B₂` are disjoint boundaries of
`𝔅(Σ)`, no rule of `Π(Σ)` whose head lies on a sub-boundary of `B₁` has a positive or negative
premise on `B₂`, unless a recorded theorem in force names a witnessed cover crossing `B₂`. -/
theorem pi_mt4_no_premise_on_disjoint (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    (hchain : σ.ThmChained) {b₁ b₂ : N} (hcross : σ.ThmCoversBelow b₂) (hb₁ : b₁ ∈ σ.alg.bounds)
    (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hh : σ.alg.refines r.head.bnd b₁ = true) : ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ :=
  piOn₂_mt4_no_premise_on_disjoint hrefl htrans hmeet hdisj hcells hchain hcross hb₁ hb₂ h12 hr hh

omit [Ord N] in
/-- **MT-4 (1), zero negative leakage**, for every stratified program: if `B₁` and `B₂` are
disjoint boundaries of `𝔅(Σ)`, no rule of an inheritance instance (downward heredity) whose head
lies on a sub-boundary `B' ⊑ B₁` has a positive or negative premise on `B₂`. -/
theorem piOn₂_mt4_zero_leakage (hrefl : σ.alg.ReflOn) (hdisj : σ.alg.DisjointBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {i : Inst N} (hi : i ∈ heredityInsts σ.alg U)
    (hb' : σ.alg.refines i.b b₁ = true) {r : Rule (PiAtom N)}
    (hr : r ∈ instRules₂ σ.alg.bounds U₀ U i) : ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ := by
  have hnot : ∀ c ∈ σ.alg.bounds, σ.alg.refines c b₁ = true → σ.alg.refines c b₂ = true → False :=
    hdisj _ hb₁ _ hb₂ h12
  obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', hsub, hi⟩ := List.mem_flatMap.mp hi
  have ⟨hb'B, hbb'⟩ := List.mem_filter.mp hsub
  simp only [Bool.cond_eq_ite] at hi
  split at hi
  · cases hi
  obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
  have hb'' : σ.alg.refines b' b₁ = true := hb'
  obtain ⟨_, _, ps, hps, hr⟩ := mem_instRules.mp (instRules₂_sub hr)
  -- The one premise of an inheritance instance is the record `(b, p, a)` it inherits.
  have hps' : ∀ pr ∈ ps, pr.b = b := fun pr hpr => by
    obtain ⟨alts, halts, alt, halt, hx⟩ := mem_choices hps pr hpr
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp halts0
    rw [List.mem_singleton.mp (List.mem_filter.mp halt).1] at hx
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hpr0]
    rfl
  intro y hy hyb
  rcases List.mem_append.mp hy with hy | hy
  · have hyb' : y.bnd = b := by
      rcases hr with rfl | rfl
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        rw [Prem.recAtom_bnd]
        exact hps' pr hpr
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        exact hps' pr hpr
    rw [hyb'] at hyb
    subst hyb
    exact hnot b' hb'B hb'' hbb'
  · rcases hr with rfl | rfl
    · exact absurd hy List.not_mem_nil
    · rw [List.mem_singleton.mp hy] at hyb
      have hyb' : b' = b₂ := hyb
      subst hyb'
      exact hnot b' hb'B hb'' (hrefl _ hb'B)

/-- **MT-4 (1) for `Π(Σ)`, zero negative leakage.** If `B₁` and `B₂` are disjoint boundaries of
`𝔅(Σ)`, no rule of an inheritance instance of `Π(Σ)` whose head lies on a sub-boundary `B' ⊑ B₁` has
a positive or negative premise on `B₂`: the exclusion `B₂ ⊩⁻ A` is not inherited onto `B'`. -/
theorem pi_mt4_zero_leakage (hrefl : σ.alg.ReflOn) (hdisj : σ.alg.DisjointBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {i : Inst N} (hi : i ∈ heredityInsts σ.alg (univ σ Q))
    (hb' : σ.alg.refines i.b b₁ = true) {r : Rule (PiAtom N)}
    (hr : r ∈ instRules₂ σ.alg.bounds (univ σ []) (univ σ Q) i) :
    ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ :=
  piOn₂_mt4_zero_leakage hrefl hdisj hb₁ hb₂ h12 hi hb' hr

/-- The rules of an inheritance instance of `Π(Σ)` are rules of `Π(Σ)`. -/
theorem heredity_mem_pi {i : Inst N} (hi : i ∈ heredityInsts σ.alg (univ σ Q))
    {r : Rule (PiAtom N)}
    (hr : r ∈ instRules₂ σ.alg.bounds (univ σ []) (univ σ Q) i) : r ∈ pi σ Q := by
  refine mem_piOn₂.mpr (Or.inl ⟨i, ?_, hr⟩)
  unfold instances
  simp only [List.mem_append, hi, true_or, or_true]

/-- **MT-4 (2), local non-obstruction**, for every stratified program: `obs(B₁, A)` has no rule
with the premise `coll(B₂, A)` for a boundary `B₂` disjoint from `B₁`. -/
theorem piOn₂_mt4_local_non_obstruction (hrefl : σ.alg.ReflOn) (hdisj : σ.alg.DisjointBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {a : Item N} {r : Rule (PiAtom N)}
    (hr : r ∈ piOn₂ σ U₀ U) (hh : r.head = .obs b₁ a) : PiAtom.coll b₂ a ∉ r.pos := by
  obtain ⟨b', _, hbb', hpos, _⟩ := piOn_obs (piOn₂_sub hr) hh
  rw [hpos, List.mem_singleton]
  intro he
  cases he
  exact hdisj _ hb₁ _ hb₂ h12 _ hb₂ hbb' (hrefl _ hb₂)

/-- **MT-4 (2) for `Π(Σ)`, local non-obstruction.** `obs(B₁, A)` has no rule with the premise
`coll(B₂, A)` for a boundary `B₂` disjoint from `B₁`: a collision on `(B₂, A)` does not obstruct
`(B₁, A)`. -/
theorem pi_mt4_local_non_obstruction (hrefl : σ.alg.ReflOn) (hdisj : σ.alg.DisjointBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {a : Item N} {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hh : r.head = .obs b₁ a) : PiAtom.coll b₂ a ∉ r.pos :=
  piOn₂_mt4_local_non_obstruction hrefl hdisj hb₁ hb₂ h12 hr hh

end Disjoint

/-! ## Part 3 -/

/-- `bn` has no sub-boundary in `𝔅(Σ)` at or below `b₂`. `𝔅(Σ)` holds the non-empty boundaries
(reading-top-in-boundary-set), so `⊥_B` does not make the condition empty. -/
def BoundaryAlgebra.Clear (A : BoundaryAlgebra N) (b₂ bn : N) : Prop :=
  ∀ c ∈ A.bounds, A.refines c bn = true → A.refines c b₂ = true → False

/-- No witnessed cover of a boundary of `𝔅(Σ)` that is not at or below `b₂` has a cell at or below
`b₂`. -/
def BoundaryAlgebra.CoversBelow (A : BoundaryAlgebra N) (b₂ : N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.covers b, ∀ c ∈ cells, A.refines c b₂ = true → A.refines b b₂ = true

/-- **MT-4 (3)'s cover premise**, as `spec/metatheory.md` words it: no witnessed cover of a boundary
not at or below `b₂` has a cell at or below `b₂`. A witnessed cover of a boundary `b` of `𝔅(Σ)` is
a family of cells that item 5's judgment takes as one (`BoundaryAlgebra.witnessed`), so the premise
covers at once the covers `Π(Σ)` glues over (`WitnessedBelow.coversBelow`) and those a recorded
theorem in force names (`WitnessedBelow.thmCoversBelow`). -/
def BoundaryAlgebra.WitnessedBelow (A : BoundaryAlgebra N) (b₂ : N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells, A.witnessed b cells = true → ∀ c ∈ cells, A.refines c b₂ = true →
    A.refines b b₂ = true

omit [DecidableEq N] in
/-- The covers `Π(Σ)` glues over meet the premise, since every one is judged witnessed. -/
theorem BoundaryAlgebra.WitnessedBelow.coversBelow {A : BoundaryAlgebra N} {b₂ : N}
    (h : A.WitnessedBelow b₂) (hw : A.CoversWitnessed) : A.CoversBelow b₂ :=
  fun b hb cells hc => h b hb cells (hw b hb cells hc)

/-- The covers a recorded theorem in force names meet the premise, since a theorem is in force only
while every cover it names is witnessed. -/
theorem BoundaryAlgebra.WitnessedBelow.thmCoversBelow [Ord N] {σ : State N} {b₂ : N}
    (h : σ.alg.WitnessedBelow b₂) : σ.ThmCoversBelow b₂ := fun _ _ hf cv hcv hb =>
  h cv.1 hb cv.2 (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hf).2 cv hcv)

/-- `Σ` with the base observations `extra` added. -/
def State.addObs (σ : State N) (extra : List (Observation N)) : State N :=
  { σ with observations := σ.observations ++ extra }

/-- A premise boundary `bp` that flows to `bh` and lies at or below `b₂` puts `bh` at or below
`b₂`, under the laws used. -/
theorem Flow.below {A : BoundaryAlgebra N} {bh bp b₂ : N} (hf : Flow A bh bp) (hbh : bh ∈ A.bounds)
    (hbp : bp ∈ A.bounds) (hb₂ : b₂ ∈ A.bounds) (htrans : A.TransOn) (hmeet : A.MeetBelow)
    (hcov : A.CoversBelow b₂) (h : A.refines bp b₂ = true) : A.refines bh b₂ = true := by
  cases hf with
  | same => exact h
  | down hd => exact htrans _ hbh _ hbp _ hb₂ hd h
  | cut hb1 hb2 hm hp =>
    have hm' := hmeet _ hb1 _ hb2 _ hm
    rcases hp with rfl | rfl
    · exact htrans _ hbh _ hbp _ hb₂ hm'.1 h
    · exact htrans _ hbh _ hbp _ hb₂ hm'.2 h
  | cell hc hp =>
    rcases BoundaryAlgebra.mem_minimalCovers hc with rfl | hc
    · rw [List.mem_singleton] at hp
      subst hp
      exact h
    · exact hcov _ hbh _ hc _ hp h

section Survival

variable [Ord N] {σ : State N} {U : List (Item N)} {extra : List (Observation N)}

/-- A list one of whose members fails `p` has a member that fails `p`. -/
theorem exists_false_of_all_eq_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by cases h
  | x :: l, h => by
    cases hx : p x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · rw [List.all_cons, hx, Bool.true_and] at h
      obtain ⟨y, hy, hy'⟩ := exists_false_of_all_eq_false h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

omit [Ord N] in
/-- A recorded theorem in force stays in force when observations are added. -/
theorem RecordedTheorem.inForce_addObs {t : RecordedTheorem N} (h : t.inForce σ = true) :
    t.inForce (σ.addObs extra) = true := by
  unfold RecordedTheorem.inForce at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨List.all_eq_true.mpr fun o ho => ?_, h.2⟩
  have hmem : o ∈ σ.observations ++ extra :=
    List.mem_append_left _ (memB_iff.mp (List.all_eq_true.mp h.1 o ho))
  exact memB_iff.mpr hmem

omit [Ord N] in
/-- A recorded theorem that the added observations bring into force names one of them. -/
theorem RecordedTheorem.inForce_addObs_new {t : RecordedTheorem N}
    (h1 : t.inForce (σ.addObs extra) = true) (h0 : t.inForce σ = false) :
    ∃ o ∈ t.bases, o ∈ extra := by
  unfold RecordedTheorem.inForce at h1 h0
  rw [Bool.and_eq_true] at h1
  have hw : (t.covers.all fun c => σ.alg.witnessed c.1 c.2) = true := h1.2
  rw [hw, Bool.and_true] at h0
  obtain ⟨o, ho, hn⟩ := exists_false_of_all_eq_false h0
  refine ⟨o, ho, ?_⟩
  have hmem : o ∈ σ.observations ++ extra := memB_iff.mp (List.all_eq_true.mp h1.1 o ho)
  rcases List.mem_append.mp hmem with h | h
  · rw [memB_iff.mpr h] at hn
    cases hn
  · exact h

/-- The instances of `Σ` with `extra` added: those of `Σ`, the Base instances of `extra`, and the
recorded theorems in force once `extra` is added; the reflection values are those of `Σ`. -/
theorem instances_addObs :
    instances (σ.addObs extra) U =
      (baseInsts σ ++ extra.map fun o => ⟨o.b, o.p, o.item.canon, []⟩) ++ structuralInsts σ ++
        heredityInsts σ.alg U ++ U.flatMap (shapeInsts σ U) ++ incompInsts σ ++
        U.flatMap (equivInsts σ.alg U) ++ gluingInsts σ.alg U ++ thmInsts (σ.addObs extra) ++
        reflInsts σ := by
  simp only [instances, baseInsts, State.addObs, List.map_append]
  rfl

/-- The membership of `instances σ U`, spelled out. -/
theorem mem_instances_iff {i : Inst N} :
    i ∈ instances σ U ↔ (((((((i ∈ baseInsts σ ∨ i ∈ structuralInsts σ) ∨
        i ∈ heredityInsts σ.alg U) ∨ i ∈ U.flatMap (shapeInsts σ U)) ∨ i ∈ incompInsts σ) ∨
        i ∈ U.flatMap (equivInsts σ.alg U)) ∨ i ∈ gluingInsts σ.alg U) ∨ i ∈ thmInsts σ) ∨
        i ∈ reflInsts σ := by
  unfold instances
  simp only [List.mem_append]

/-- The rules `extra` adds are Base rules on the boundaries of its observations and the rules of the
recorded theorems it brings into force, which name one of its observations. -/
theorem mem_piOn_addObs {r : Rule (PiAtom N)} (h : r ∈ piOn (σ.addObs extra) U) :
    r ∈ piOn σ U ∨ (∃ o ∈ extra, r.head.bnd = o.b) ∨
      ∃ t ∈ σ.theorems, t.inForce (σ.addObs extra) = true ∧ r.head.bnd = t.b ∧
        ∃ o ∈ t.bases, o ∈ extra := by
  rw [mem_piOn] at h
  rcases h with ⟨i, hi, hr⟩ | h | h
  · rw [instances_addObs] at hi
    simp only [List.mem_append] at hi
    rcases hi with ((((((((hb | he) | hs) | hh) | hsh) | hinc) | heq) | hg) | hth) | hrf
    · exact Or.inl (mem_piOn.mpr (Or.inl ⟨i, mem_instances_iff.mpr (by simp only [hb, true_or]), hr⟩))
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, ps, _, hr⟩ := mem_instRules.mp hr
      exact Or.inr (Or.inl ⟨o, ho, by rcases hr with rfl | rfl <;> rfl⟩)
    rotate_left 6
    · obtain ⟨t, ht, hf1, rfl⟩ := mem_thmInsts.mp hth
      cases hf0 : t.inForce σ
      · refine Or.inr (Or.inr ⟨t, ht, hf1, ?_, RecordedTheorem.inForce_addObs_new hf1 hf0⟩)
        obtain ⟨_, _, ps, _, hr⟩ := mem_instRules.mp hr
        rcases hr with rfl | rfl <;> rfl
      · refine Or.inl (mem_piOn.mpr (Or.inl ⟨t.inst, mem_instances_iff.mpr ?_, hr⟩))
        simp only [(mem_thmInsts (σ := σ)).mpr ⟨t, ht, hf0, rfl⟩, or_true, true_or]
    all_goals refine Or.inl (mem_piOn.mpr (Or.inl ⟨i, mem_instances_iff.mpr ?_, hr⟩))
    · simp only [hrf, or_true]
    · simp only [hs, true_or, or_true]
    · simp only [hh, true_or, or_true]
    · simp only [hsh, true_or, or_true]
    · simp only [hinc, true_or, or_true]
    · simp only [heq, true_or, or_true]
    · simp only [hg, true_or, or_true]
  · exact Or.inl (mem_piOn.mpr (Or.inr (Or.inl h)))
  · exact Or.inl (mem_piOn.mpr (Or.inr (Or.inr h)))

/-- Adding observations keeps every rule. -/
theorem piOn_sub_addObs {r : Rule (PiAtom N)} (h : r ∈ piOn σ U) : r ∈ piOn (σ.addObs extra) U := by
  rw [mem_piOn] at h ⊢
  rcases h with ⟨i, hi, hr⟩ | h | h
  · refine Or.inl ⟨i, ?_, hr⟩
    rw [instances_addObs]
    rw [mem_instances_iff] at hi
    simp only [List.mem_append]
    rcases hi with (((((((hb | hs) | hh) | hsh) | hinc) | heq) | hg) | hth) | hrf
    · simp only [hb, true_or]
    · simp only [hs, true_or, or_true]
    · simp only [hh, true_or, or_true]
    · simp only [hsh, true_or, or_true]
    · simp only [hinc, true_or, or_true]
    · simp only [heq, true_or, or_true]
    · simp only [hg, true_or, or_true]
    · obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hth
      simp only [(mem_thmInsts (σ := σ.addObs extra)).mpr
        ⟨t, ht, RecordedTheorem.inForce_addObs hf, rfl⟩, true_or, or_true]
    · simp only [hrf, or_true]
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- `mem_piOn_addObs` for `piOn₂`: the lower stratum `U₀` is the same for both states. -/
theorem mem_piOn₂_addObs {U₀ : List (Item N)} {r : Rule (PiAtom N)}
    (h : r ∈ piOn₂ (σ.addObs extra) U₀ U) :
    r ∈ piOn₂ σ U₀ U ∨ (∃ o ∈ extra, r.head.bnd = o.b) ∨
      ∃ t ∈ σ.theorems, t.inForce (σ.addObs extra) = true ∧ r.head.bnd = t.b ∧
        ∃ o ∈ t.bases, o ∈ extra := by
  obtain ⟨h, hlow⟩ := mem_piOn₂_iff.mp h
  rcases mem_piOn_addObs h with h | h
  · exact Or.inl (piOn₂_mem h hlow)
  · exact Or.inr h

theorem piOn₂_sub_addObs {U₀ : List (Item N)} {r : Rule (PiAtom N)} (h : r ∈ piOn₂ σ U₀ U) :
    r ∈ piOn₂ (σ.addObs extra) U₀ U := by
  obtain ⟨h, hlow⟩ := mem_piOn₂_iff.mp h
  exact piOn₂_mem (piOn_sub_addObs h) hlow

/-- **Locality**, for `piOn₂`. -/
theorem piOn₂_addObs_local {U₀ : List (Item N)} (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hchain : σ.ThmChained) (hcross : (σ.addObs extra).ThmCoversBelow b₂)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true) {y : PiAtom N}
    (hy : Derivable (piOn₂ (σ.addObs extra) U₀ U) [] y) :
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn₂ σ U₀ U) [] y := by
  refine Derivable.least (S := fun y =>
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn₂ σ U₀ U) [] y) ?_ hy
  intro r hr _ ih hno hnb
  rcases mem_piOn₂_addObs hr with hr0 | ⟨o, ho, he⟩ | ⟨t, ht, hf, hhd, o, ho, hoe⟩
  · refine .rule r hr0 (fun _ _ h => nomatch h) fun y hy => ?_
    have hr1 := piOn₂_sub hr0
    have hbh := (piOn_atoms hr1 r.head (List.mem_cons_self ..)).1
    have hbp := (piOn_atoms hr1 y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).1
    refine ih y hy (fun b a he => piOn_obs_not_pos hr1 (he ▸ hy)) ?_
    cases hyb : σ.alg.refines y.bnd b₂
    · rfl
    · rcases piOn_pos_flow hr1 hy with hf | ⟨b, a, hh, _, _⟩ | ⟨t, ht, hf, hhd, pr, hpr, hyp⟩
      · rw [hf.below hbh hbp hb₂ htrans hmeet hcov hyb] at hnb
        cases hnb
      · exact absurd hh (hno b a)
      · -- A theorem of `Σ₀` stays in force for `Σ₁`, and its premise at or below `B₂` puts its
        -- head there.
        rw [hhd] at hnb hbh
        rw [hyp] at hyb
        have h := RecordedTheorem.below (σ := σ.addObs extra) ht
          (RecordedTheorem.inForce_addObs hf) hchain hcross htrans hb₂ hbh hpr hyb
        cases hnb.symm.trans h
  · rw [he, hextra o ho] at hnb
    cases hnb
  · -- A theorem that `Σ₁` brings into force names an added observation, at or below `B₂`.
    have hbh := (piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)).1
    rw [hhd] at hnb hbh
    have hpr : R o.b o.p o.item.canon ∈ t.prems :=
      List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)
    have h := RecordedTheorem.below (σ := σ.addObs extra) ht hf hchain hcross htrans hb₂ hbh hpr
      (hextra o hoe)
    cases hnb.symm.trans h

/-- **Locality.** Under the laws used, an atom other than `obs` that is derivable in `Π(Σ₁)`, read
with every `not obs(…)` satisfied, on a boundary not at or below `B₂` is derivable so in `Π(Σ₀)`,
when `Σ₁` adds to `Σ₀` only observations at or below `B₂`. -/
theorem piOn_addObs_local (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hchain : σ.ThmChained) (hcross : (σ.addObs extra).ThmCoversBelow b₂)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true) {y : PiAtom N}
    (hy : Derivable (piOn (σ.addObs extra) U) [] y) :
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn σ U) [] y := by
  rw [← piOn₂_self (σ.addObs extra) U] at hy
  rw [← piOn₂_self σ U]
  exact piOn₂_addObs_local htrans hmeet hcov hb₂ hchain hcross hextra hy

/-- With no `coll` atom true or undefined, every rule of a program whose rules are rules of
`Π(Σ)` survives the reduct by the atoms of its model that are not false, so its derivations with
every `not obs(…)` satisfied give true atoms. -/
theorem tru_of_collision_free {P : Program (PiAtom N)}
    (hP : ∀ r ∈ P, r ∈ piOn σ U) {M : Interp (PiAtom N)} (hM : IsWFM P M)
    (hcf : ∀ b a, M.fls (.coll b a)) {x : PiAtom N} (hx : Derivable P [] x) : M.tru x := by
  have hobs : ∀ b a, M.fls (.obs b a) := fun b a =>
    mt1_unsupported_false hM fun _ hr hh => by
      obtain ⟨b', _, _, hpos, _⟩ := piOn_obs (hP _ hr) hh
      exact Or.inl ⟨.coll b' a, by rw [hpos]; exact List.mem_singleton_self _, hcf b' a⟩
  have hall : ∀ r ∈ P, r.Allowed (wfs P).2 := fun r hr y hy hyK => by
    obtain ⟨b, a, rfl⟩ := piOn_neg_obs (hP r hr) hy
    have h := hobs b a
    rw [hM.eq_wfsInterp] at h
    exact h hyK
  exact hM.tru_iff_derivable.mpr (hx.of_allowed hall)

/-- With `Σ₀` collision-free, every rule of `Π(Σ₀)` survives the reduct by the atoms of its model
that are not false, so its derivations with every `not obs(…)` satisfied give true atoms. -/
theorem piOn_tru_of_collision_free {M : Interp (PiAtom N)} (hM : IsWFM (piOn σ U) M)
    (hcf : ∀ b a, M.fls (.coll b a)) {x : PiAtom N} (hx : Derivable (piOn σ U) [] x) : M.tru x :=
  tru_of_collision_free (fun _ h => h) hM hcf hx

/-- `piOn_addObs_coll_false` for `piOn₂`. -/
theorem piOn₂_addObs_coll_false {U₀ : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hchain : σ.ThmChained) (hcross : (σ.addObs extra).ThmCoversBelow b₂)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn₂ σ U₀ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn₂ (σ.addObs extra) U₀ U) M₁) {b : N} (hb : σ.alg.refines b b₂ = false)
    (a : Item N) : M₁.fls (.coll b a) := by
  have hfls : ¬ M₁.fls (.coll b a) → False := fun hn => by
    have hd := hM₁.derivable_of_not_fls hn
    have hd0 := piOn₂_addObs_local htrans hmeet hcov hb₂ hchain hcross hextra hd (fun _ _ h => nomatch h) hb
    exact hM₀.consistent _ (tru_of_collision_free (fun _ h => piOn₂_sub h) hM₀ hcf hd0) (hcf b a)
  rw [hM₁.eq_wfsInterp] at hfls ⊢
  exact fun hx => hfls fun hn => hn hx

/-- With `Σ₀` collision-free, `Σ₁` holds no `Collision` on a boundary that is not at or below
`B₂`. -/
theorem piOn_addObs_coll_false (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hchain : σ.ThmChained) (hcross : (σ.addObs extra).ThmCoversBelow b₂)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn σ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn (σ.addObs extra) U) M₁) {b : N} (hb : σ.alg.refines b b₂ = false)
    (a : Item N) : M₁.fls (.coll b a) := by
  rw [← piOn₂_self σ U] at hM₀
  rw [← piOn₂_self (σ.addObs extra) U] at hM₁
  exact piOn₂_addObs_coll_false htrans hmeet hcov hb₂ hchain hcross hextra hM₀ hcf hM₁ hb a

/-- **MT-4 (3) for `piOn₂`.** The statement of `piOn_mt4_selective_survival` below, for the
stratified program, when both states share the lower stratum `U₀` as well as the universe `U`. -/
theorem piOn₂_mt4_selective_survival {U₀ : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hwit : σ.alg.WitnessedBelow b₂)
    (hcw : σ.alg.CoversWitnessed) (hb₂ : b₂ ∈ σ.alg.bounds) (hchain : σ.ThmChained)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn₂ σ U₀ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn₂ (σ.addObs extra) U₀ U) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ piOn₂ σ U₀ U) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
  have hcov := hwit.coversBelow hcw
  have hcross : (σ.addObs extra).ThmCoversBelow b₂ := BoundaryAlgebra.WitnessedBelow.thmCoversBelow hwit
  -- Every `obs` atom on a node of `π` is false for `Σ₁`.
  have hobs : ∀ r ∈ π, ∀ y ∈ r.neg, M₁.fls y := fun r hr y hy => by
    rcases piOn_neg (piOn₂_sub (hπ r hr)) with hn | ⟨b, p, a, hh, hn⟩
    · rw [hn] at hy
      exact absurd hy List.not_mem_nil
    rw [hn, List.mem_singleton] at hy
    subst hy
    have hcl : σ.alg.Clear b₂ b := by
      have h := hclear r hr
      rw [hh] at h
      exact h
    refine mt1_unsupported_false hM₁ fun r' hr' hh' => ?_
    obtain ⟨b', hb', hbb', hpos, _⟩ := piOn_obs (piOn₂_sub hr') hh'
    refine Or.inl ⟨.coll b' a, by rw [hpos]; exact List.mem_singleton_self _, ?_⟩
    refine piOn₂_addObs_coll_false htrans hmeet hcov hb₂ hchain hcross hextra hM₀ hcf hM₁ ?_ a
    cases hb'₂ : σ.alg.refines b' b₂
    · rfl
    · exact absurd (hcl b' hb' hbb' hb'₂) id
  have hall : ∀ r ∈ π, r.Allowed (wfs (piOn₂ (σ.addObs extra) U₀ U)).2 := fun r hr y hy hyK => by
    have h := hobs r hr y hy
    rw [hM₁.eq_wfsInterp] at h
    exact h hyK
  refine ⟨tru_of_collision_free (fun _ h => piOn₂_sub h) hM₀ hcf ?_, hM₁.tru_iff_derivable.mpr ?_⟩
  · exact Derivable.least (S := Derivable (piOn₂ σ U₀ U) []) (fun r hr _ ih =>
      .rule r (hπ r hr) (fun _ _ h => nomatch h) ih) hx
  · exact Derivable.least
      (S := Derivable (piOn₂ (σ.addObs extra) U₀ U) (wfs (piOn₂ (σ.addObs extra) U₀ U)).2)
      (fun r hr _ ih => .rule r (piOn₂_sub_addObs (hπ r hr)) (hall r hr) ih) hx

/-- **MT-4 (3) for `Π(Σ)`, selective survival.** Let `Σ₁` add to `Σ₀` observations, of either
polarity, on boundaries at or below `B₂`, over the same universe `U`, and suppose the laws used
hold, no witnessed cover of a boundary not at or below `B₂` has a cell at or below `B₂`, and no
`coll` atom is true or undefined for `Σ₀`. Let `π` be rules of `Π(Σ₀)` whose heads (the nodes of a
provenance DAG) lie on boundaries with no non-empty sub-boundary at or below `B₂`. Every atom that `π`
derives, read with every `not obs(…)` satisfied, is true for `Σ₀` and stays true for `Σ₁`: a `Live`
record whose provenance DAG is such a `π` stays `Live`. -/
theorem piOn_mt4_selective_survival (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hwit : σ.alg.WitnessedBelow b₂) (hcw : σ.alg.CoversWitnessed)
    (hb₂ : b₂ ∈ σ.alg.bounds) (hchain : σ.ThmChained)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn σ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn (σ.addObs extra) U) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ piOn σ U) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
  rw [← piOn₂_self σ U] at hM₀ hπ
  rw [← piOn₂_self (σ.addObs extra) U] at hM₁
  exact piOn₂_mt4_selective_survival htrans hmeet hwit hcw hb₂ hchain hextra hM₀ hcf hM₁ hπ hclear hx

/-- Lower strata and universes with the same items give `piOn₂` the same rules. -/
theorem piOn₂_congr {U₀ U₀' U' : List (Item N)} (h₀ : SameMem U₀ U₀') (h : SameMem U U') :
    SameMem (piOn₂ σ U₀ U) (piOn₂ σ U₀' U') := fun r => by
  rw [mem_piOn₂_iff, mem_piOn₂_iff]
  constructor
  · rintro ⟨hr, hlow⟩
    exact ⟨(piOn_congr h σ r).mp hr, fun hh y hy => (h₀ _).mp (hlow ((h₀ _).mpr hh) y hy)⟩
  · rintro ⟨hr, hlow⟩
    exact ⟨(piOn_congr h σ r).mpr hr, fun hh y hy => (h₀ _).mpr (hlow ((h₀ _).mp hh) y hy)⟩

/-- **MT-4 (3) for `pi σ Q`.** The same over `U(Σ₀, Q)`, when `U(Σ₁, Q)` has the same items as
`U(Σ₀, Q)` and `U(Σ₁, ∅)` the same items as `U(Σ₀, ∅)`, in whatever order: `Π(Σ₁)` then has the
rules of `piOn₂ Σ₁ U(Σ₀, ∅) U(Σ₀, Q)` (`piOn₂_congr`) and so its well-founded model
(`isWFM_congr`). Queries are evaluated above `Σ`, so the lower stratum `U(Σ, ∅)` decides which
rule instances exist, and both states must share it. -/
theorem pi_mt4_selective_survival {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hwit : σ.alg.WitnessedBelow b₂)
    (hcw : σ.alg.CoversWitnessed) (hb₂ : b₂ ∈ σ.alg.bounds) (hchain : σ.ThmChained)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    (hU₀ : SameMem (univ (σ.addObs extra) []) (univ σ []))
    (hU : SameMem (univ (σ.addObs extra) Q) (univ σ Q))
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (pi σ Q) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (pi (σ.addObs extra) Q) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ pi σ Q) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
  have hM₁' := (isWFM_congr (piOn₂_congr (σ := σ.addObs extra) hU₀ hU)).mp hM₁
  exact piOn₂_mt4_selective_survival htrans hmeet hwit hcw hb₂ hchain hextra hM₀ hcf hM₁' hπ hclear hx

omit [DecidableEq N] [Ord N] in
theorem mem_tracked_addObs {x : Item N} :
    x ∈ (σ.addObs extra).tracked ↔ x ∈ σ.tracked ∨ x ∈ extra.map (·.item) := by
  simp only [State.tracked, State.addObs, List.map_append, List.mem_append, or_comm, or_left_comm]

/-- **The universe of `Σ₁` has the items of the universe of `Σ₀`** when the items of `extra` already
belong to `U(Σ₀, Q)` and both universes are closed, as `evalPi` checks. `univ` may list them in
another order: `dedupB` keeps the last occurrence of an item, so an observation that repeats one
moves it. -/
theorem univ_addObs_sameMem {Q : List (Item N)} (hc₀ : universeClosed σ Q = true)
    (hc₁ : universeClosed (σ.addObs extra) Q = true)
    (hitems : ∀ o ∈ extra, o.item.canon ∈ univ σ Q) :
    SameMem (univ (σ.addObs extra) Q) (univ σ Q) := by
  refine univ_sameMem rfl hc₀ hc₁ (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_roots.mp ha
    rcases List.mem_append.mp hx with hx | hx
    · rcases mem_tracked_addObs.mp hx with hx | hx
      · exact roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_left Q hx, rfl⟩)
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
        exact hitems o ho
    · exact roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_right _ hx, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := mem_roots.mp ha
    refine roots_sub_univ _ Q (mem_roots.mpr ⟨x, ?_, rfl⟩)
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left Q (mem_tracked_addObs.mpr (Or.inl hx))
    · exact List.mem_append_right _ hx

/-- **MT-4 (3) for `pi σ Q`, for states that `evalPi` accepts.** The same when the items of `extra`
already belong to `U(Σ₀, ∅)` and the four universes are closed, as `evalPi` checks: then
`U(Σ₁, ∅)` has the items of `U(Σ₀, ∅)` and `U(Σ₁, Q)` those of `U(Σ₀, Q)`
(`univ_addObs_sameMem`). The premise asks for `U(Σ₀, ∅)`, not `U(Σ₀, Q)`, by the maintainer's
ruling of 2026-11-30 on `audit-query-conservativity-cycles`: an observation of an item that was only
queried moves it into the lower stratum and changes which rule instances exist. The premise cannot
be weakened to `U(Σ₀, Q)`: `queriedAll_refutes` (`ULFormal.Pi.ExamplesMT4Q`) meets every other
premise with the item of an added observation in `U(Σ₀, Q)` only, and a query-level answer `Live`
for `Σ₀` is false for `Σ₁`, reclassified when its item enters `Σ`. The items of `Σ` keep
zero-leakage. With `Q = []` the two premises are one. -/
theorem pi_mt4_selective_survival_closed {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hwit : σ.alg.WitnessedBelow b₂)
    (hcw : σ.alg.CoversWitnessed) (hb₂ : b₂ ∈ σ.alg.bounds) (hchain : σ.ThmChained)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    (hitems : ∀ o ∈ extra, o.item.canon ∈ univ σ []) (hn₀ : universeClosed σ [] = true)
    (hn₁ : universeClosed (σ.addObs extra) [] = true) (hc₀ : universeClosed σ Q = true)
    (hc₁ : universeClosed (σ.addObs extra) Q = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (pi σ Q) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (pi (σ.addObs extra) Q) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ pi σ Q) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x :=
  pi_mt4_selective_survival htrans hmeet hwit hcw hb₂ hchain hextra (univ_addObs_sameMem hn₀ hn₁ hitems)
    (univ_addObs_sameMem hc₀ hc₁ fun o ho => univ_nil_sub hc₀ _ (hitems o ho)) hM₀ hcf hM₁ hπ
    hclear hx

end Survival

end ULFormal.Pi
