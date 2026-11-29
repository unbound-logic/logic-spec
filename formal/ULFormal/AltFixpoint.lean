import ULFormal.Semantics

/-!
# The alternating fixpoint computes the well-founded model

The alternating fixpoint (Van Gelder 1989; Van Gelder, Ross and Schlipf 1991) iterates Γ² from the
empty set. Γ is antimonotone (`gamma_anti`), so Γ² is monotone and its iterates from `[]` grow; they
lie within the heads of `P`, so they stop growing within `P.length` rounds (`afpTrue_spec`). At the
limit `K`, the true atoms are `K` and the atoms that are not false are `U = Γ(K)`, with
`Γ(U) = K` (`gamma_wfs_snd`).

`wfs P` is that pair, an executable function: `#eval` and the `wfs` executable run it, and `decide`
evaluates it in the examples. `wfsInterp P` reads it as a three-valued interpretation, and
`wfsInterp_isWFM` shows that it is the well-founded model of `ULFormal.Semantics`: a fixpoint of
`W P` that lies below every fixpoint, consistent or not.
-/

namespace ULFormal

variable {α : Type} [DecidableEq α]

/-- Γ² = Γ ∘ Γ, monotone since Γ is antimonotone. -/
def gamma2 (P : Program α) (K : List α) : List α := gamma P (gamma P K)

theorem gamma2_mono (P : Program α) : ∀ K K' : List α, K ⊆ K' → gamma2 P K ⊆ gamma2 P K' :=
  fun _ _ h => gamma_anti P (gamma_anti P h)

theorem gamma2_sub_heads (P : Program α) : ∀ K : List α, gamma2 P K ⊆ heads P :=
  fun _ => gamma_sub_heads P _

/-- The true atoms of the alternating fixpoint: the least fixpoint of Γ², iterated from `[]` with as
many rounds of fuel as `P` has rules, stopping early once a round adds nothing. -/
def afpTrue (P : Program α) : List α := loop (gamma2 P) (heads P).length []

/-- **The alternating fixpoint** of `P`: the true atoms `K` and the atoms `Γ(K)` that are not
false. Every other atom is false, and the atoms of `Γ(K)` outside `K` are undefined. -/
def wfs (P : Program α) : List α × List α :=
  let K := afpTrue P
  (K, gamma P K)

/-- The alternating fixpoint read as a three-valued interpretation. -/
def wfsInterp (P : Program α) : Interp α where
  tru a := a ∈ (wfs P).1
  fls a := a ∉ (wfs P).2

theorem afpTrue_spec (P : Program α) :
    (∃ i, i ≤ (heads P).length ∧ afpTrue P = chain (gamma2 P) [] i) ∧
      gamma2 P (afpTrue P) ⊆ afpTrue P :=
  loop_spec (gamma2 P) (heads P) (gamma2_mono P) (gamma2_sub_heads P)

/-- `Γ(U) = K`: the alternating fixpoint has converged. -/
theorem gamma_wfs_snd (P : Program α) (a : α) : a ∈ gamma P (wfs P).2 ↔ a ∈ (wfs P).1 := by
  show a ∈ gamma2 P (afpTrue P) ↔ a ∈ afpTrue P
  constructor
  · exact fun h => (afpTrue_spec P).2 h
  · intro h
    obtain ⟨i, _, hi⟩ := (afpTrue_spec P).1
    rw [hi] at h ⊢
    exact chain_mono (gamma2_mono P) i h

/-- `K ⊆ U`: no atom is both true and false. -/
theorem wfs_fst_sub_snd (P : Program α) : (wfs P).1 ⊆ (wfs P).2 := by
  have hKU : afpTrue P ⊆ gamma P (gamma P (afpTrue P)) := fun a h => (gamma_wfs_snd P a).mpr h
  have key : ∀ i, chain (gamma2 P) [] i ⊆ gamma P (afpTrue P) := by
    intro i
    induction i with
    | zero => exact List.nil_subset _
    | succ i ih =>
      intro a ha
      exact gamma_anti P hKU (gamma_anti P (gamma_anti P ih) ha)
  obtain ⟨i, _, hi⟩ := (afpTrue_spec P).1
  intro a ha
  have ha' : a ∈ afpTrue P := ha
  rw [hi] at ha'
  exact key i ha'

/-- If every atom of `X` is true in `J`, the atoms outside `Γ(X)` form an unfounded set with
respect to `J`. -/
theorem unfounded_compl_gamma (P : Program α) (J : Interp α) (X : List α)
    (hX : ∀ a ∈ X, J.tru a) : Unfounded P J (fun a => a ∉ gamma P X) := by
  intro a ha r hr hhead
  rcases exists_or_forall (fun b => memB b X) r.neg with ⟨b, hb, hbX⟩ | hneg
  · exact Or.inr ⟨b, hb, hX b (memB_iff.mp hbX)⟩
  · have hA : r.Allowed X := fun b hb => memB_false.mp (hneg b hb)
    rcases exists_or_forall (fun b => !memB b (gamma P X)) r.pos with ⟨b, hb, hbG⟩ | hpos
    · exact Or.inl ⟨b, hb, Or.inr (not_mem_of_not_memB hbG)⟩
    · exfalso
      apply ha
      rw [← hhead]
      exact gamma_closed hr hA fun b hb => mem_of_not_memB_false (hpos b hb)

/-- If every atom outside `Y` is false in a fixpoint `J` of `W P`, every atom of `Γ(Y)` is true in
`J`. -/
theorem gamma_sub_tru (P : Program α) {J : Interp α} (hJ : W P J = J) (Y : List α)
    (hY : ∀ a, a ∉ Y → J.fls a) : ∀ a ∈ gamma P Y, J.tru a := by
  intro a ha
  refine (mem_gamma.mp ha).least (S := J.tru) ?_
  intro r hr hA hpos
  exact (tru_iff_of_fix hJ _).mpr ⟨r, hr, rfl, hpos, fun b hb => hY b (hA b hb)⟩

theorem wfsInterp_TP (P : Program α) (a : α) : TP P (wfsInterp P) a ↔ a ∈ (wfs P).1 := by
  constructor
  · rintro ⟨r, hr, rfl, hpos, hneg⟩
    apply (gamma_wfs_snd P r.head).mp
    exact gamma_closed hr hneg fun b hb => (gamma_wfs_snd P b).mpr (hpos b hb)
  · intro ha
    have hd := mem_gamma.mp ((gamma_wfs_snd P a).mpr ha)
    cases hd with
    | rule r hr hA hpos =>
      exact ⟨r, hr, rfl, fun b hb => (gamma_wfs_snd P b).mp (mem_gamma.mpr (hpos b hb)), hA⟩

theorem wfsInterp_GUS (P : Program α) (a : α) : GUS P (wfsInterp P) a ↔ a ∉ (wfs P).2 := by
  constructor
  · rintro ⟨A, hA, ha⟩ haU
    have key : ∀ x, Derivable P (wfs P).1 x → ¬ A x := by
      intro x hx
      induction hx with
      | rule r hr hAll hpos ih =>
        intro hAx
        rcases hA r.head hAx r hr rfl with ⟨b, hb, hfb | hAb⟩ | ⟨b, hb, htb⟩
        · exact hfb (mem_gamma.mpr (hpos b hb))
        · exact ih b hb hAb
        · exact hAll b hb htb
    exact key a (mem_gamma.mp haU) ha
  · intro ha
    exact ⟨_, unfounded_compl_gamma P (wfsInterp P) (wfs P).1 (fun _ hb => hb), ha⟩

/-- The alternating fixpoint is a fixpoint of `W P`. -/
theorem wfsInterp_fix (P : Program α) : W P (wfsInterp P) = wfsInterp P :=
  Interp.ext (fun a => wfsInterp_TP P a) (fun a => wfsInterp_GUS P a)

/-- The alternating fixpoint lies below every fixpoint of `W P` in the knowledge order. -/
theorem wfsInterp_least (P : Program α) (J : Interp α) (hJ : W P J = J) : wfsInterp P ≤ J := by
  have hfalse : ∀ X : List α, (∀ a ∈ X, J.tru a) → ∀ a, a ∉ gamma P X → J.fls a :=
    fun X hX a ha => (fls_iff_of_fix hJ a).mpr ⟨_, unfounded_compl_gamma P J X hX, ha⟩
  have hchain : ∀ i, ∀ a ∈ chain (gamma2 P) [] i, J.tru a := by
    intro i
    induction i with
    | zero => exact fun _ h => nomatch h
    | succ i ih => exact gamma_sub_tru P hJ _ (hfalse _ ih)
  obtain ⟨i, _, hi⟩ := (afpTrue_spec P).1
  have hK : ∀ a ∈ afpTrue P, J.tru a := by
    rw [hi]
    exact hchain i
  exact ⟨fun a ha => hK a ha, fun a ha => hfalse _ hK a ha⟩

/-- The alternating fixpoint is the well-founded model. -/
theorem wfsInterp_isWFM (P : Program α) : IsWFM P (wfsInterp P) :=
  ⟨wfsInterp_fix P, wfsInterp_least P⟩

theorem wfsInterp_consistent (P : Program α) : (wfsInterp P).Consistent :=
  fun _ ht hf => hf (wfs_fst_sub_snd P ht)

/-- Any well-founded model is the alternating fixpoint. -/
theorem IsWFM.eq_wfsInterp {P : Program α} {M : Interp α} (h : IsWFM P M) : M = wfsInterp P :=
  h.unique (wfsInterp_isWFM P)

theorem IsWFM.consistent {P : Program α} {M : Interp α} (h : IsWFM P M) : M.Consistent := by
  rw [h.eq_wfsInterp]
  exact wfsInterp_consistent P

/-- A truth value of the well-founded model. -/
inductive TruthValue where
  | tt
  | ff
  | undef
  deriving DecidableEq, Repr

/-- The truth value of `a` given the true atoms `w.1` and the atoms `w.2` that are not false. -/
def classify (w : List α × List α) (a : α) : TruthValue :=
  bif memB a w.1 then .tt else bif memB a w.2 then .undef else .ff

/-- The truth value of `a` in the alternating fixpoint of `P`, by evaluation. -/
def wfsValue (P : Program α) (a : α) : TruthValue := classify (wfs P) a

/-- Reading `wfsValue` in the well-founded model. -/
theorem IsWFM.of_wfsValue {P : Program α} {M : Interp α} (hM : IsWFM P M) (a : α) :
    (wfsValue P a = .tt → M.tru a) ∧ (wfsValue P a = .ff → M.fls a) ∧
      (wfsValue P a = .undef → ¬ M.tru a ∧ ¬ M.fls a) := by
  rw [hM.eq_wfsInterp]
  unfold wfsValue classify
  cases hK : memB a (wfs P).1 <;> cases hU : memB a (wfs P).2 <;>
    simp only [Bool.cond_true, Bool.cond_false, reduceCtorEq, false_implies, true_implies,
      and_true, true_and]
  · exact memB_false.mp hU
  · exact ⟨memB_false.mp hK, fun h => h (memB_iff.mp hU)⟩
  · exact absurd (wfs_fst_sub_snd P (memB_iff.mp hK)) (memB_false.mp hU)
  · exact memB_iff.mp hK

/-- Taking the least fixpoint among consistent interpretations only, as Van Gelder, Ross and
Schlipf do, defines the same model. -/
theorem isWFM_iff_least_consistent {P : Program α} {M : Interp α} :
    IsWFM P M ↔
      W P M = M ∧ M.Consistent ∧ ∀ J : Interp α, J.Consistent → W P J = J → M ≤ J := by
  constructor
  · intro h
    exact ⟨h.1, h.consistent, fun J _ hJ => h.2 J hJ⟩
  · rintro ⟨hfix, _, hleast⟩
    have e : M = wfsInterp P :=
      Interp.le_antisymm (hleast _ (wfsInterp_consistent P) (wfsInterp_fix P))
        (wfsInterp_least P M hfix)
    rw [e]
    exact wfsInterp_isWFM P

end ULFormal
