import ULFormal.Pi.Flow
import ULFormal.Pi.MT3
import ULFormal.Pi.Members

/-!
# MT-4 for `Π(Σ)`

`spec/metatheory.md` MT-4 read for the program `pi σ Q` of `spec/core.md` §5 item 14.

`BoundaryAlgebra` is plain data and states no law of items 4 and 5; the theorems below take the laws
they use as hypotheses, each stated over `𝔅(Σ)` so that a concrete algebra can be checked to meet
it by evaluation:

* `ReflOn`: `⊑` is reflexive on `𝔅(Σ)` (A18);
* `TransOn`: `⊑` is transitive on `𝔅(Σ)`;
* `MeetBelow`: the meet of two boundaries of `𝔅(Σ)` known to overlap refines both (item 4);
* `DisjointBelow`: no boundary of `𝔅(Σ)` refines two disjoint boundaries of `𝔅(Σ)` (item 4);
* `CellsBelow`: the cells of a witnessed cover of a boundary of `𝔅(Σ)` refine it (item 5,
  Refinement).

* **Parts 1 and 2** — `pi_mt4_no_premise_on_disjoint`: if `B₁` and `B₂` are disjoint, no rule of
  `Π(Σ)` whose head lies on a sub-boundary of `B₁` has a premise on `B₂`. Its readings are
  `pi_mt4_zero_leakage`, no record or authority on a sub-boundary of `B₁` is concluded from a
  premise on `B₂`, so the exclusion `B₂ ⊩⁻ A` is not inherited onto it; and
  `pi_mt4_local_non_obstruction`, `obs(B₁, A)` has no rule with the premise `coll(B₂, A)`, so a
  collision on `(B₂, A)` does not obstruct `(B₁, A)`. Both are one-step statements about the rules
  of `Π(Σ)` and hold in every state; they do not exclude a record reaching `B₁` from `B₂` in several
  steps, through a common ancestor or a witnessed cover. Each is proved for every stratified program
  `piOn₂ σ U₀ U` (`piOn₂_mt4_no_premise_on_disjoint`, `piOn₂_mt4_zero_leakage`,
  `piOn₂_mt4_local_non_obstruction`) and read for `pi σ Q` as a corollary under its own name, so the
  written proof covers a reflection value through
  `piOn₂ (σ.addObs extra) (univ σ []) (univ σ Q)` (`audit-reflection-reduction-strata`).
* **Part 3** — `piOn_mt4_selective_survival`, `piOn₂_mt4_selective_survival` for the stratified
  program, and `pi_mt4_selective_survival` over `U(Σ, ∅)` and `U(Σ, Q)`:
  MT-4 (3) as restated by the maintainer on 2026-11-30. `Σ₁` adds to `Σ₀` observations at or below
  `B₂`, `Σ₀` has no `Collision`, the universe has the same items, and no witnessed cover of a
  boundary not at or below `B₂` has a cell at or below `B₂` (`CoversBelow`). Then whatever rules of
  `Π(Σ₀)` whose heads lie on boundaries with no non-empty sub-boundary at or below `B₂` (`Clear`)
  derive is true for `Σ₀` and stays true for `Σ₁`. The proof is `piOn₂_addObs_local`: an atom other
  than `obs` that `Σ₁` newly derives lies at or below `B₂`, so `Σ₁` has no `Collision` elsewhere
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

/-- `⊑` is reflexive on `𝔅(Σ)` (A18). -/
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

section Disjoint

variable [Ord N] {σ : State N} {Q U₀ U : List (Item N)}

/-- Under the laws of items 4 and 5, a premise of a rule of a stratified program whose head lies on
a boundary `bh ⊑ B₁` lies on a boundary of `𝔅(Σ)` that shares a sub-boundary with `B₁`: the
boundary itself, when it refines `B₁`, or `bh`, which refines it. -/
theorem piOn₂_premise_meets {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    (hmeet : σ.alg.MeetBelow) (hcells : σ.alg.CellsBelow)
    {y : PiAtom N} (hy : y ∈ r.pos) :
    σ.alg.refines y.bnd r.head.bnd = true ∨ σ.alg.refines r.head.bnd y.bnd = true ∨
      y.bnd = r.head.bnd := by
  have hhb := (piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)).1
  rcases piOn_pos_flow (piOn₂_sub hr) hy with hf | ⟨b, a, hh, _, hyb⟩
  · exact hf.related hhb hmeet hcells
  · rw [hh]
    exact Or.inl hyb

/-- `piOn₂_premise_meets` for `Π(Σ)`. -/
theorem pi_premise_meets {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hmeet : σ.alg.MeetBelow) (hcells : σ.alg.CellsBelow)
    {y : PiAtom N} (hy : y ∈ r.pos) :
    σ.alg.refines y.bnd r.head.bnd = true ∨ σ.alg.refines r.head.bnd y.bnd = true ∨
      y.bnd = r.head.bnd :=
  piOn₂_premise_meets hr hmeet hcells hy

/-- **MT-4 (1) and (2), one step**, for every stratified program: if `B₁` and `B₂` are disjoint
boundaries of `𝔅(Σ)`, no rule whose head lies on a sub-boundary of `B₁` has a positive or negative
premise on `B₂`. -/
theorem piOn₂_mt4_no_premise_on_disjoint (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    (hh : σ.alg.refines r.head.bnd b₁ = true) : ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ := by
  have hhb := (piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)).1
  -- A boundary of `𝔅(Σ)` below `B₁` is not `B₂`, and no boundary below `B₁` refines `B₂`.
  have hnot : ∀ c ∈ σ.alg.bounds, σ.alg.refines c b₁ = true → σ.alg.refines c b₂ = true → False :=
    hdisj _ hb₁ _ hb₂ h12
  intro y hy hyb
  rcases List.mem_append.mp hy with hy | hy
  · have hyB := (piOn_atoms (piOn₂_sub hr) y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).1
    rcases piOn₂_premise_meets hr hmeet hcells hy with h | h | h
    · -- `B₂ ⊑ bh ⊑ B₁`.
      rw [hyb] at h hyB
      exact hnot b₂ hb₂ (htrans _ hb₂ _ hhb _ hb₁ h hh) (hrefl _ hb₂)
    · -- `bh ⊑ B₂` and `bh ⊑ B₁`.
      rw [hyb] at h
      exact hnot _ hhb hh h
    · rw [hyb] at h
      rw [← h] at hh
      exact hnot b₂ hb₂ hh (hrefl _ hb₂)
  · rcases piOn_neg (piOn₂_sub hr) with hn | ⟨b, p, a, hrh, hn⟩
    · rw [hn] at hy
      exact absurd hy List.not_mem_nil
    · rw [hn, List.mem_singleton] at hy
      subst hy
      rw [hrh] at hh hhb
      exact hnot b₂ hb₂ (hyb ▸ hh) (hrefl _ hb₂)

/-- **MT-4 (1) and (2) for `Π(Σ)`, one step.** If `B₁` and `B₂` are disjoint boundaries of `𝔅(Σ)`,
no rule of `Π(Σ)` whose head lies on a sub-boundary of `B₁` has a positive or negative premise on
`B₂`. -/
theorem pi_mt4_no_premise_on_disjoint (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hh : σ.alg.refines r.head.bnd b₁ = true) : ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ b₂ :=
  piOn₂_mt4_no_premise_on_disjoint hrefl htrans hmeet hdisj hcells hb₁ hb₂ h12 hr hh

/-- **MT-4 (1), zero negative leakage**, for every stratified program: no rule for a record or
authority on a sub-boundary `B' ⊑ B₁` has a premise on a boundary `B₂` disjoint from `B₁`. -/
theorem piOn₂_mt4_zero_leakage (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {b' : N} (hb' : σ.alg.refines b' b₁ = true) {p : Pol}
    {a : Item N} {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    (hh : r.head = .record b' p a ∨ r.head = .live b' p a) (q : Pol) (x : Item N) :
    PiAtom.record b₂ q x ∉ r.pos ∧ PiAtom.live b₂ q x ∉ r.pos := by
  have hbh : σ.alg.refines r.head.bnd b₁ = true := by
    rcases hh with hh | hh <;> rw [hh] <;> exact hb'
  have h := piOn₂_mt4_no_premise_on_disjoint hrefl htrans hmeet hdisj hcells hb₁ hb₂ h12 hr hbh
  exact ⟨fun hx => h _ (List.mem_append_left _ hx) rfl,
    fun hx => h _ (List.mem_append_left _ hx) rfl⟩

/-- **MT-4 (1) for `Π(Σ)`, zero negative leakage.** No rule for a record or authority on a
sub-boundary `B' ⊑ B₁` has a premise on a boundary `B₂` disjoint from `B₁`: in particular the
exclusion `B₂ ⊩⁻ A` is not inherited onto `B'`. -/
theorem pi_mt4_zero_leakage (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {b' : N} (hb' : σ.alg.refines b' b₁ = true) {p : Pol}
    {a : Item N} {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hh : r.head = .record b' p a ∨ r.head = .live b' p a) (q : Pol) (x : Item N) :
    PiAtom.record b₂ q x ∉ r.pos ∧ PiAtom.live b₂ q x ∉ r.pos :=
  piOn₂_mt4_zero_leakage hrefl htrans hmeet hdisj hcells hb₁ hb₂ h12 hb' hr hh q x

/-- **MT-4 (2), local non-obstruction**, for every stratified program: `obs(B₁, A)` has no rule
with the premise `coll(B₂, A)` for a boundary `B₂` disjoint from `B₁`. -/
theorem piOn₂_mt4_local_non_obstruction (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {a : Item N} {r : Rule (PiAtom N)}
    (hr : r ∈ piOn₂ σ U₀ U) (hh : r.head = .obs b₁ a) : PiAtom.coll b₂ a ∉ r.pos := by
  have hbh : σ.alg.refines r.head.bnd b₁ = true := by
    rw [hh]
    exact hrefl _ hb₁
  exact fun hx =>
    piOn₂_mt4_no_premise_on_disjoint hrefl htrans hmeet hdisj hcells hb₁ hb₂ h12 hr hbh _
      (List.mem_append_left _ hx) rfl

/-- **MT-4 (2) for `Π(Σ)`, local non-obstruction.** `obs(B₁, A)` has no rule with the premise
`coll(B₂, A)` for a boundary `B₂` disjoint from `B₁`: a collision on `(B₂, A)` does not obstruct
`(B₁, A)`. -/
theorem pi_mt4_local_non_obstruction (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hdisj : σ.alg.DisjointBelow) (hcells : σ.alg.CellsBelow)
    {b₁ b₂ : N} (hb₁ : b₁ ∈ σ.alg.bounds) (hb₂ : b₂ ∈ σ.alg.bounds)
    (h12 : σ.alg.meet b₁ b₂ = .disjoint) {a : Item N} {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q)
    (hh : r.head = .obs b₁ a) : PiAtom.coll b₂ a ∉ r.pos :=
  piOn₂_mt4_local_non_obstruction hrefl htrans hmeet hdisj hcells hb₁ hb₂ h12 hr hh

end Disjoint

/-! ## Part 3 -/

/-- `bn` has no sub-boundary in `𝔅(Σ)` at or below `b₂`. `𝔅(Σ)` holds the non-empty boundaries
(A1), so `⊥_B` does not make the condition empty. -/
def BoundaryAlgebra.Clear (A : BoundaryAlgebra N) (b₂ bn : N) : Prop :=
  ∀ c ∈ A.bounds, A.refines c bn = true → A.refines c b₂ = true → False

/-- No witnessed cover of a boundary of `𝔅(Σ)` that is not at or below `b₂` has a cell at or below
`b₂`. -/
def BoundaryAlgebra.CoversBelow (A : BoundaryAlgebra N) (b₂ : N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.covers b, ∀ c ∈ cells, A.refines c b₂ = true → A.refines b b₂ = true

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

/-- The instances of `Σ` with `extra` added: those of `Σ` and the Base instances of `extra`. -/
theorem instances_addObs :
    instances (σ.addObs extra) U =
      (baseInsts σ ++ extra.map fun o => ⟨o.b, o.p, o.item.canon, []⟩) ++ structuralInsts σ ++
        heredityInsts σ.alg U ++ U.flatMap (shapeInsts σ U) ++ incompInsts σ ++
        U.flatMap (equivInsts σ.alg U) ++ gluingInsts σ.alg U := by
  simp only [instances, baseInsts, State.addObs, List.map_append]
  rfl

/-- The rules `extra` adds are Base rules on the boundaries of its observations. -/
theorem mem_piOn_addObs {r : Rule (PiAtom N)} (h : r ∈ piOn (σ.addObs extra) U) :
    r ∈ piOn σ U ∨ ∃ o ∈ extra, r.head.bnd = o.b := by
  rw [mem_piOn] at h
  rcases h with ⟨i, hi, hr⟩ | h | h
  · rw [instances_addObs] at hi
    simp only [List.mem_append] at hi
    have hmem : i ∈ instances σ U ↔ ((((((i ∈ baseInsts σ ∨ i ∈ structuralInsts σ) ∨
        i ∈ heredityInsts σ.alg U) ∨ i ∈ U.flatMap (shapeInsts σ U)) ∨ i ∈ incompInsts σ) ∨
        i ∈ U.flatMap (equivInsts σ.alg U)) ∨ i ∈ gluingInsts σ.alg U) := by
      unfold instances
      simp only [List.mem_append]
    rcases hi with ((((((hb | he) | hs) | hh) | hsh) | hinc) | heq) | hg
    · exact Or.inl (mem_piOn.mpr (Or.inl ⟨i, hmem.mpr (by simp only [hb, true_or]), hr⟩))
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, ps, _, hr⟩ := mem_instRules.mp hr
      exact Or.inr ⟨o, ho, by rcases hr with rfl | rfl <;> rfl⟩
    all_goals refine Or.inl (mem_piOn.mpr (Or.inl ⟨i, hmem.mpr ?_, hr⟩))
    · simp only [hs, true_or, or_true]
    · simp only [hh, true_or, or_true]
    · simp only [hsh, true_or, or_true]
    · simp only [hinc, true_or, or_true]
    · simp only [heq, true_or, or_true]
    · simp only [hg, or_true]
  · exact Or.inl (mem_piOn.mpr (Or.inr (Or.inl h)))
  · exact Or.inl (mem_piOn.mpr (Or.inr (Or.inr h)))

/-- Adding observations keeps every rule. -/
theorem piOn_sub_addObs {r : Rule (PiAtom N)} (h : r ∈ piOn σ U) : r ∈ piOn (σ.addObs extra) U := by
  rw [mem_piOn] at h ⊢
  rcases h with ⟨i, hi, hr⟩ | h | h
  · refine Or.inl ⟨i, ?_, hr⟩
    rw [instances_addObs]
    unfold instances at hi
    simp only [List.mem_append] at hi ⊢
    rcases hi with (((((hb | hs) | hh) | hsh) | hinc) | heq) | hg
    · simp only [hb, true_or]
    · simp only [hs, true_or, or_true]
    · simp only [hh, true_or, or_true]
    · simp only [hsh, true_or, or_true]
    · simp only [hinc, true_or, or_true]
    · simp only [heq, true_or, or_true]
    · simp only [hg, or_true]
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- `mem_piOn_addObs` for `piOn₂`: the lower stratum `U₀` is the same for both states. -/
theorem mem_piOn₂_addObs {U₀ : List (Item N)} {r : Rule (PiAtom N)}
    (h : r ∈ piOn₂ (σ.addObs extra) U₀ U) : r ∈ piOn₂ σ U₀ U ∨ ∃ o ∈ extra, r.head.bnd = o.b := by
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
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true) {y : PiAtom N}
    (hy : Derivable (piOn₂ (σ.addObs extra) U₀ U) [] y) :
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn₂ σ U₀ U) [] y := by
  refine Derivable.least (S := fun y =>
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn₂ σ U₀ U) [] y) ?_ hy
  intro r hr _ ih hno hnb
  rcases mem_piOn₂_addObs hr with hr0 | ⟨o, ho, he⟩
  · refine .rule r hr0 (fun _ _ h => nomatch h) fun y hy => ?_
    have hr1 := piOn₂_sub hr0
    have hbh := (piOn_atoms hr1 r.head (List.mem_cons_self ..)).1
    have hbp := (piOn_atoms hr1 y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).1
    refine ih y hy (fun b a he => piOn_obs_not_pos hr1 (he ▸ hy)) ?_
    cases hyb : σ.alg.refines y.bnd b₂
    · rfl
    · rcases piOn_pos_flow hr1 hy with hf | ⟨b, a, hh, _, _⟩
      · rw [hf.below hbh hbp hb₂ htrans hmeet hcov hyb] at hnb
        cases hnb
      · exact absurd hh (hno b a)
  · rw [he, hextra o ho] at hnb
    cases hnb

/-- **Locality.** Under the laws used, an atom other than `obs` that is derivable in `Π(Σ₁)`, read
with every `not obs(…)` satisfied, on a boundary not at or below `B₂` is derivable so in `Π(Σ₀)`,
when `Σ₁` adds to `Σ₀` only observations at or below `B₂`. -/
theorem piOn_addObs_local (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true) {y : PiAtom N}
    (hy : Derivable (piOn (σ.addObs extra) U) [] y) :
    (∀ b a, y ≠ .obs b a) → σ.alg.refines y.bnd b₂ = false → Derivable (piOn σ U) [] y := by
  rw [← piOn₂_self (σ.addObs extra) U] at hy
  rw [← piOn₂_self σ U]
  exact piOn₂_addObs_local htrans hmeet hcov hb₂ hextra hy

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
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn₂ σ U₀ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn₂ (σ.addObs extra) U₀ U) M₁) {b : N} (hb : σ.alg.refines b b₂ = false)
    (a : Item N) : M₁.fls (.coll b a) := by
  have hfls : ¬ M₁.fls (.coll b a) → False := fun hn => by
    have hd := hM₁.derivable_of_not_fls hn
    have hd0 := piOn₂_addObs_local htrans hmeet hcov hb₂ hextra hd (fun _ _ h => nomatch h) hb
    exact hM₀.consistent _ (tru_of_collision_free (fun _ h => piOn₂_sub h) hM₀ hcf hd0) (hcf b a)
  rw [hM₁.eq_wfsInterp] at hfls ⊢
  exact fun hx => hfls fun hn => hn hx

/-- With `Σ₀` collision-free, `Σ₁` holds no `Collision` on a boundary that is not at or below
`B₂`. -/
theorem piOn_addObs_coll_false (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn σ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn (σ.addObs extra) U) M₁) {b : N} (hb : σ.alg.refines b b₂ = false)
    (a : Item N) : M₁.fls (.coll b a) := by
  rw [← piOn₂_self σ U] at hM₀
  rw [← piOn₂_self (σ.addObs extra) U] at hM₁
  exact piOn₂_addObs_coll_false htrans hmeet hcov hb₂ hextra hM₀ hcf hM₁ hb a

/-- **MT-4 (3) for `piOn₂`.** The statement of `piOn_mt4_selective_survival` below, for the
stratified program, when both states share the lower stratum `U₀` as well as the universe `U`. -/
theorem piOn₂_mt4_selective_survival {U₀ : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn₂ σ U₀ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn₂ (σ.addObs extra) U₀ U) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ piOn₂ σ U₀ U) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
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
    refine piOn₂_addObs_coll_false htrans hmeet hcov hb₂ hextra hM₀ hcf hM₁ ?_ a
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
    {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (piOn σ U) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (piOn (σ.addObs extra) U) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ piOn σ U) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
  rw [← piOn₂_self σ U] at hM₀ hπ
  rw [← piOn₂_self (σ.addObs extra) U] at hM₁
  exact piOn₂_mt4_selective_survival htrans hmeet hcov hb₂ hextra hM₀ hcf hM₁ hπ hclear hx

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
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    (hU₀ : SameMem (univ (σ.addObs extra) []) (univ σ []))
    (hU : SameMem (univ (σ.addObs extra) Q) (univ σ Q))
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (pi σ Q) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (pi (σ.addObs extra) Q) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ pi σ Q) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x := by
  have hM₁' := (isWFM_congr (piOn₂_congr (σ := σ.addObs extra) hU₀ hU)).mp hM₁
  exact piOn₂_mt4_selective_survival htrans hmeet hcov hb₂ hextra hM₀ hcf hM₁' hπ hclear hx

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
queried moves it into the lower stratum and changes which rule instances exist. That is a limit of
this proof, not a known counterexample. With `Q = []` the two premises are one. -/
theorem pi_mt4_selective_survival_closed {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) {b₂ : N} (hcov : σ.alg.CoversBelow b₂) (hb₂ : b₂ ∈ σ.alg.bounds)
    (hextra : ∀ o ∈ extra, σ.alg.refines o.b b₂ = true)
    (hitems : ∀ o ∈ extra, o.item.canon ∈ univ σ []) (hn₀ : universeClosed σ [] = true)
    (hn₁ : universeClosed (σ.addObs extra) [] = true) (hc₀ : universeClosed σ Q = true)
    (hc₁ : universeClosed (σ.addObs extra) Q = true)
    {M₀ M₁ : Interp (PiAtom N)} (hM₀ : IsWFM (pi σ Q) M₀) (hcf : ∀ b a, M₀.fls (.coll b a))
    (hM₁ : IsWFM (pi (σ.addObs extra) Q) M₁) {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ pi σ Q) (hclear : ∀ r ∈ π, σ.alg.Clear b₂ r.head.bnd)
    {x : PiAtom N} (hx : Derivable π [] x) : M₀.tru x ∧ M₁.tru x :=
  pi_mt4_selective_survival htrans hmeet hcov hb₂ hextra (univ_addObs_sameMem hn₀ hn₁ hitems)
    (univ_addObs_sameMem hc₀ hc₁ fun o ho => univ_nil_sub hc₀ _ (hitems o ho)) hM₀ hcf hM₁ hπ
    hclear hx

end Survival

end ULFormal.Pi
