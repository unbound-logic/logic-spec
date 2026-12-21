import ULFormal.Pi.MT5
import ULFormal.Pi.MT6

/-!
# MT-8b for `Π(Σ)`

`spec/metatheory.md` MT-8b, Dependency Soundness of Recorded Theorems, read for the program of
`spec/core.md` §5 item 14 with its Theorem row (`thmInsts`).

The statement speaks of the record a recorded theorem supplies, while the well-founded model holds
atoms per slot. Item 14 gives each rule instance its own `live` rule,
`live(B, p, A) ← live(P) for every premise P, not obs(B, A)`, so the record the theorem supplies is
`Live` when that rule of the theorem's instance is a rule of the program and its body holds in the
model, every premise `Live` and `(B, A)` unobstructed (`ThmLive`). The kernel reads an entry so too
(`isEntryLive`: every premise `Live` on an unobstructed slot), and the comparison tests the two
readings against each other for every theorem it records. `ThmLive` names the theorem's being in
force explicitly: a theorem with no premise has the instance of a base observation with the same
conclusion, so the instance alone does not say which source supplies it.

* **Live only while** — `mt8b_live_only_while`, `pi_mt8b_live_only_while`: if the record a recorded
  theorem supplies is `Live`, every base observation the theorem names is in `G±`, the very
  observation, its id included, every cover it names is witnessed, and every ground it requires is
  `Live`.
* **A source of authority** — `mt8b_supplies`, `pi_mt8b_supplies`: in the well-founded model, the
  slot's `live` atom is then true; and the rule is a rule of `Π(Σ)` whenever the theorem is in force
  and its conclusion and premises lie in `𝔅(Σ) × U(Σ, Q)` (`pi_thm_liveRule_mem`), so `ThmLive` is no
  empty reading.
* **Order independence** — `pi_mt8b_order_independent`: a state that holds the same observations and
  the same items of past transitions in another order (`State.withObs`), as making the same
  observations in another order gives, has the same `Π(Σ)` up to the order of its rules, the same
  well-founded model and the same answer for every recorded theorem.

Lean proves these of every theorem record in every state, whatever produced it. That a record names
exactly what its derivation used is item 11, the proof checker's part, which Lean does not model.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-- The record the recorded theorem `t` supplies is `Live` in `M` for the program `P`: `t` is in
force, the `live` rule of its instance is a rule of `P`, and that rule's body holds in `M`, every
premise `Live` and `(B, A)` not obstructed. -/
def ThmLive (σ : State N) (P : Program (PiAtom N)) (M : Interp (PiAtom N))
    (t : RecordedTheorem N) : Prop :=
  t.inForce σ = true ∧ t.inst.liveRule t.prems ∈ P ∧ (∀ pr ∈ t.prems, M.tru pr.liveAtom) ∧
    M.fls (.obs t.b t.item.canon)

/-! ## Live only while -/

/-- **MT-8b, Live only while**, for any program and interpretation: if the record a recorded
theorem supplies is `Live`, every base observation it names is in `G±`, every cover it names is
witnessed, and every ground it requires is `Live`. -/
theorem mt8b_live_only_while {σ : State N} {P : Program (PiAtom N)} {M : Interp (PiAtom N)}
    {t : RecordedTheorem N} (h : ThmLive σ P M t) :
    (∀ o ∈ t.bases, o ∈ σ.observations) ∧ (∀ c ∈ t.covers, σ.alg.witnessed c.1 c.2 = true) ∧
      ∀ g ∈ t.grounds, M.tru (.live g.b g.p g.item.canon) := by
  obtain ⟨hf, _, hlive, _⟩ := h
  unfold RecordedTheorem.inForce at hf
  rw [Bool.and_eq_true] at hf
  refine ⟨fun o ho => memB_iff.mp (List.all_eq_true.mp hf.1 o ho),
    fun c hc => List.all_eq_true.mp hf.2 c hc, fun g hg => ?_⟩
  exact hlive (L g.b g.p g.item.canon) (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))

/-- **MT-8b for `Π(Σ)`, Live only while.** In every state, if the record a recorded theorem supplies
is `Live` in an interpretation of `Π(Σ)`, every base observation the theorem names is in `G±`, every
cover it names is witnessed, and every ground it requires is `Live`. -/
theorem pi_mt8b_live_only_while {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    {t : RecordedTheorem N} (h : ThmLive σ (pi σ Q) M t) :
    (∀ o ∈ t.bases, o ∈ σ.observations) ∧ (∀ c ∈ t.covers, σ.alg.witnessed c.1 c.2 = true) ∧
      ∀ g ∈ t.grounds, M.tru (.live g.b g.p g.item.canon) :=
  mt8b_live_only_while h

/-! ## A source of authority -/

/-- When the record a recorded theorem supplies is `Live` in the well-founded model, so is the
slot's `live` atom. -/
theorem mt8b_supplies {σ : State N} {P : Program (PiAtom N)} {M : Interp (PiAtom N)}
    (hM : IsWFM P M) {t : RecordedTheorem N} (h : ThmLive σ P M t) :
    M.tru (.live t.b t.p t.item.canon) := by
  obtain ⟨_, hr, hlive, hobs⟩ := h
  refine hM.tru_of_rule hr (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    exact hlive pr hpr
  · rw [List.mem_singleton.mp hy]
    exact hobs

/-- `mt8b_supplies` for `Π(Σ)`. -/
theorem pi_mt8b_supplies {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {t : RecordedTheorem N} (h : ThmLive σ (pi σ Q) M t) :
    M.tru (.live t.b t.p t.item.canon) :=
  mt8b_supplies hM h

/-- The `live` rule of a recorded theorem in force is a rule of the stratified program when its
conclusion and its premises lie in `𝔅(Σ) × U`, and in the lower stratum when its conclusion does. -/
theorem thm_liveRule_mem {σ : State N} {U₀ U : List (Item N)} {t : RecordedTheorem N}
    (ht : t ∈ σ.theorems) (hf : t.inForce σ = true) (hb : t.b ∈ σ.alg.bounds)
    (ha : t.item.canon ∈ U) (hprem : ∀ pr ∈ t.prems, pr.inRange σ.alg.bounds U = true)
    (hlow : t.item.canon ∈ U₀ → ∀ pr ∈ t.prems, pr.a ∈ U₀) :
    t.inst.liveRule t.prems ∈ piOn₂ σ U₀ U := by
  refine piOn₂_mem (mem_piOn.mpr (Or.inl ⟨t.inst, mem_instances_iff.mpr
    (Or.inl (Or.inr (mem_thmInsts.mpr ⟨t, ht, hf, rfl⟩))), mem_instRules.mpr ⟨hb, ha, t.prems, ?_,
      Or.inr rfl⟩⟩)) fun hh y hy => ?_
  · exact mem_choices_each hprem
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    exact hlow hh pr hpr

/-- `thm_liveRule_mem` for `Π(Σ)`: the `live` rule of a recorded theorem in force is a rule of
`Π(Σ)` when its conclusion and premises lie in `𝔅(Σ) × U(Σ, Q)`, and in `U(Σ, ∅)` when its
conclusion does. -/
theorem pi_thm_liveRule_mem {σ : State N} {Q : List (Item N)} {t : RecordedTheorem N}
    (ht : t ∈ σ.theorems) (hf : t.inForce σ = true) (hb : t.b ∈ σ.alg.bounds)
    (ha : t.item.canon ∈ univ σ Q)
    (hprem : ∀ pr ∈ t.prems, pr.inRange σ.alg.bounds (univ σ Q) = true)
    (hlow : t.item.canon ∈ univ σ [] → ∀ pr ∈ t.prems, pr.a ∈ univ σ []) :
    t.inst.liveRule t.prems ∈ pi σ Q :=
  thm_liveRule_mem ht hf hb ha hprem hlow

/-! ## Order independence -/

/-- `σ` with the observations `O` and the items of past transitions `H` in place of its own. -/
def State.withObs (σ : State N) (O : List (Observation N)) (H : List (Item N)) : State N :=
  { σ with observations := O, history := H }

omit [Ord N] in
/-- A recorded theorem is in force or not whatever the order of the observations. -/
theorem inForce_withObs {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (t : RecordedTheorem N) :
    t.inForce (σ.withObs O H) = t.inForce σ := by
  unfold RecordedTheorem.inForce State.withObs
  simp only [hO.memB_eq]

theorem instances_withObs {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (U : List (Item N)) :
    SameMem (instances (σ.withObs O H) U) (instances σ U) := by
  have hth : thmInsts (σ.withObs O H) = thmInsts σ := by
    unfold thmInsts
    simp only [inForce_withObs hO]
    rfl
  unfold instances
  rw [hth]
  exact (((((((((hO.map _).append (SameMem.refl _)).append (SameMem.refl _)).append
    (SameMem.refl _)).append (SameMem.refl _)).append (SameMem.refl _)).append
    (SameMem.refl _)).append (SameMem.refl _)).append (SameMem.refl _))

theorem piOn₂_withObs {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (U₀ U : List (Item N)) :
    SameMem (piOn₂ (σ.withObs O H) U₀ U) (piOn₂ σ U₀ U) := by
  unfold piOn₂
  exact (((instances_withObs hO U).flatMap _).append (SameMem.refl _)).append (SameMem.refl _)

omit [DecidableEq N] in
/-- `σ` with its observations and past items reordered only deletes from `σ`, in the sense of MT-6,
so `U(Σ, Q)` keeps its items (`univ_shrinks`). -/
theorem withObs_shrinks {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (hH : SameMem H σ.history) : (σ.withObs O H).Shrinks σ where
  alg := rfl
  covers := fun _ _ h => h
  witnessed := fun _ _ h => h
  theorems := fun _ h => h
  reflections := fun _ h => h
  observations := fun o h => (hO o).mp h
  incompatibilities := fun _ h => h
  collapses := fun _ h => h
  closed := fun _ h => h
  slotClosed := fun _ h => h
  tracked := fun x => by
    have ho : x ∈ O.map (·.item) ↔ x ∈ σ.observations.map (·.item) := (hO.map _) x
    simp only [State.mem_tracked, State.withObs]
    rw [ho, hH x]

/-- `Π(Σ)` for `σ` with its observations and past items reordered has the rules of `Π(Σ)` for `σ`. -/
theorem pi_withObs {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (hH : SameMem H σ.history) (Q : List (Item N)) :
    SameMem (pi (σ.withObs O H) Q) (pi σ Q) := by
  have hsh := withObs_shrinks hO hH
  exact (piOn₂_congr (σ := σ.withObs O H) (univ_shrinks hsh []) (univ_shrinks hsh Q)).trans
    (piOn₂_withObs hO _ _)

/-- **MT-8b for `Π(Σ)`, order independence.** Whether the record a recorded theorem supplies is
`Live` does not depend on the order in which the observations were made: a state that holds the same
observations and the same items of past transitions in another order gives every recorded theorem
the same answer in its well-founded model. -/
theorem pi_mt8b_order_independent {σ : State N} {O : List (Observation N)} {H : List (Item N)}
    (hO : SameMem O σ.observations) (hH : SameMem H σ.history) {Q : List (Item N)}
    {M M' : Interp (PiAtom N)} (hM : IsWFM (pi σ Q) M) (hM' : IsWFM (pi (σ.withObs O H) Q) M')
    (t : RecordedTheorem N) :
    ThmLive (σ.withObs O H) (pi (σ.withObs O H) Q) M' t ↔ ThmLive σ (pi σ Q) M t := by
  have hP := pi_withObs hO hH Q
  have hMM : M' = M := ((isWFM_congr hP).mp hM').unique hM
  subst hMM
  unfold ThmLive
  rw [inForce_withObs hO, hP]

end ULFormal.Pi
