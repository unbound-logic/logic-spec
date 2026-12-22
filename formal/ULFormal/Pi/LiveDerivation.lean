import ULFormal.Pi.MT3
import ULFormal.Pi.Examples

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-- A provenance DAG of a `Live` record in the model `M` of `P`, unfolded to a finite tree: a `live`
rule of `P` for it, whose own slot is not obstructed in `M`, with such a DAG for each premise. -/
inductive LiveDerivation (P : Program (PiAtom N)) (M : Interp (PiAtom N)) : N → Pol → Item N → Prop where
  | node (b : N) (p : Pol) (a : Item N) (ps : List (Prem N))
      (hr : (⟨.live b p a, ps.map Prem.liveAtom, [.obs b a]⟩ : Rule (PiAtom N)) ∈ P)
      (hobs : M.fls (.obs b a))
      (hps : ∀ pr ∈ ps, LiveDerivation P M pr.b pr.p pr.a) : LiveDerivation P M b p a

omit [DecidableEq N] [Ord N] in
/-- Every node of a `LiveDerivation` is `Live`, its root included. -/
theorem LiveDerivation.live {P : Program (PiAtom N)} {M : Interp (PiAtom N)} (hM : IsWFM P M) {b : N}
    {p : Pol} {a : Item N} (h : LiveDerivation P M b p a) : M.tru (.live b p a) := by
  induction h with
  | node b p a ps hr hobs _ ih =>
    refine hM.tru_of_rule hr (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
      exact ih pr hpr
    · rw [List.mem_singleton.mp hy]
      exact hobs

theorem piOn₂_liveDerivation_of_derivable {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    {K : List (PiAtom N)} (hK : ∀ x, x ∉ K → M.fls x) :
    ∀ {x : PiAtom N}, Derivable (piOn₂ σ U₀ U) K x →
      ∀ {b : N} {p : Pol} {a : Item N}, x = .live b p a → LiveDerivation (piOn₂ σ U₀ U) M b p a := by
  intro x h
  induction h with
  | rule r hr hallow _ ih =>
    intro b p a hx
    obtain ⟨ps, _, hps, hneg, _⟩ := piOn₂_live_twin hr hx
    refine .node b p a ps ?_ ?_ ?_
    · rcases r with ⟨hd, pos, neg⟩
      cases hx; cases hps; cases hneg
      exact hr
    · exact hK _ (hallow _ (by rw [hneg]; exact List.mem_singleton_self _))
    · intro pr hpr
      exact ih pr.liveAtom (by rw [hps]; exact List.mem_map_of_mem hpr) rfl

/-- **A record is `Live` exactly when it has a provenance DAG whose nodes are all `Live`** and
unobstructed, for every stratified program. -/
theorem piOn₂_live_iff_derivation {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) {b : N} {p : Pol} {a : Item N} :
    M.tru (.live b p a) ↔ LiveDerivation (piOn₂ σ U₀ U) M b p a := by
  refine ⟨fun h => piOn₂_liveDerivation_of_derivable (fun x hx => ?_) (hM.tru_iff_derivable.mp h) rfl,
    fun h => h.live hM⟩
  rw [hM.eq_wfsInterp]
  exact hx

/-- The same for `Π(Σ)`. -/
theorem pi_live_iff_derivation {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {b : N} {p : Pol} {a : Item N} :
    M.tru (.live b p a) ↔ LiveDerivation (pi σ Q) M b p a :=
  piOn₂_live_iff_derivation hM

/-! ## Non-vacuity, and what the condition on the slot itself excludes -/

section
open Examples

/-- **Non-vacuity of `pi_live_iff_derivation`.** In `closedAll` the universal on `⊤_B` and the one passed down to
boundary `1` are `Live`, so each has a DAG whose nodes are all `Live`; the latter has more than one node. -/
theorem nonvacuous_pi_live_iff_derivation {M : Interp (PiAtom Nat)} (hM : IsWFM (pi closedAll [allR]) M) :
    LiveDerivation (pi closedAll [allR]) M 0 .pos allR ∧ LiveDerivation (pi closedAll [allR]) M 1 .pos allR :=
  ⟨(pi_live_iff_derivation hM).mp ((hM.of_wfsValue _).1 (by decide)),
    (pi_live_iff_derivation hM).mp ((hM.of_wfsValue _).1 (by decide))⟩

/-- **A record without a `Live` DAG, whose slot is in no `Collision`.** In `inherited` the base record `+P` on
`⊤_B` is present and `(⊤_B, P)` is not in `Collision`; the collision on boundary `1` obstructs it, so it has no DAG
whose nodes are all `Live`. -/
theorem inherited_no_liveDerivation {M : Interp (PiAtom Nat)} (hM : IsWFM (pi inherited []) M) :
    M.tru (.record 0 .pos P) ∧ M.fls (.coll 0 P) ∧ ¬ LiveDerivation (pi inherited []) M 0 .pos P := by
  refine ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).2.1 (by decide), fun h => ?_⟩
  exact hM.consistent _ (h.live hM) (inherited_quarantined hM).2.2

end

end ULFormal.Pi
