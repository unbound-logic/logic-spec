import ULFormal.Pi.Upper

/-!
# MT-5 (2) without the proviso on `U(Σ, ∅)`

`pi_mt5_or_elim` of `ULFormal.Pi.MT5` takes a premise on `U(Σ, ∅)`: when `E` lies there, so do
`A ∨ C`, `A → E` and `C → E`, so that the `∨E` instance on `B` survives the stratification of
queries above `Σ`. This module proves MT-5 (2) without it, with the law `MeetSelf` (`B ⊓ B = B`,
`spec/core.md` §2 item 4) added to those of `pi_mt5_or_elim`, and the reading of reflection values
as values of stage-indexed reflections (`State.ReflItems`).

* When `E` lies outside the lower stratum, the premise holds vacuously and `piOn₂_mt5_or_elim`
  applies.
* When `E` lies in it, `A → E` and `C → E` do too: a conditional outside the lower stratum has no
  true record (`piOn₂_upper_imp_not_tru`), and both are `Live` on `B`. Then `∨E` is not needed. On
  each cell `Bᵢ`, the inherited `Live (Bᵢ, +, A → E)` and `Live (Bᵢ, +, A)` (or the same for `C`)
  fire Scoped Cut over the pair `(Bᵢ, Bᵢ)`, whose meet is `Bᵢ` (`MeetSelf`), and its premises lie in
  the lower stratum with its conclusion. `obs(Bᵢ, E)` is false because `obs(B, E)` is
  (`piOn₂_mt5_obs_false`). A ⊆-minimal cover inside `{Bᵢ}` (`exists_minimal_sub`) is `{B}`, whose
  cell is `B`, or fires Cover-Gluing over its cells (`piOn₂_gluing_live`).

`MeetSelf` is needed: `ExamplesMT5Q.meetNotSelf_values` gives a state that meets every other law and
premise, where `B ⊓ B` is a proper sub-boundary of `B` and `E` is not `Live` on the cell `B`.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N] {σ : State N} {U₀ U : List (Item N)}
  {M : Interp (PiAtom N)}

/-- Scoped Cut for `A → C` over the pair `(b1, b2)` whose meet is `m`. -/
theorem cut_mem {b1 b2 m : N} {x c : Item N} (hb1 : b1 ∈ σ.alg.bounds) (hb2 : b2 ∈ σ.alg.bounds)
    (hm : σ.alg.meet b1 b2 = .overlap m) (hxc : Item.imp x c ∈ U) :
    (⟨m, .pos, c, each [L b1 .pos x, L b2 .pos (.imp x c)]⟩ : Inst N) ∈ instances σ U := by
  apply mem_instances_of_shape hxc
  dsimp only [shapeInsts]
  refine List.mem_append.mpr (Or.inl ?_)
  unfold cutInsts
  refine List.mem_flatMap.mpr ⟨b1, hb1, List.mem_flatMap.mpr ⟨b2, hb2, ?_⟩⟩
  rw [hm]
  exact List.mem_singleton_self _

/-- **Scoped Cut on one boundary.** Under `MeetSelf`, `Live (c, +, A)` and `Live (c, +, A → E)` make
`live(c, +, E)` true when `obs(c, E)` is false, in the stratified program whose lower stratum holds
`A → E` when it holds `E`. -/
theorem piOn₂_cut_self_live (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (hlow : LowClosed σ U₀ U) {c : N} {x e : Item N} (hc : c ∈ σ.alg.bounds) (he : e ∈ U)
    (himp0 : e ∈ U₀ → Item.imp x e ∈ U₀) (hx : M.tru (.live c .pos x))
    (himp : M.tru (.live c .pos (.imp x e))) (hobs : M.fls (.obs c e)) :
    M.tru (.live c .pos e) := by
  have hxU := (piOn₂_range_of_tru hM hx).2
  have himpU := (piOn₂_range_of_tru hM himp).2
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U)
    (ps := [L c .pos x, L c .pos (.imp x e)])
    (fun pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact Prem.inRange_of hc hxU
      · rw [List.mem_singleton.mp hpr]
        exact Prem.inRange_of hc himpU)
  have hrule := (instRules_mem₂ (U₀ := U₀) (cut_mem hc hc (hself c hc) himpU) hc he hps
    fun h0 pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hlow _ (himp0 h0) x (List.mem_cons_self ..) hxU
      · rw [List.mem_singleton.mp hpr]
        exact himp0 h0).2
  refine hM.tru_of_rule hrule ?_ ?_
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · rw [List.mem_singleton.mp hz]
      exact himp
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact hobs

/-- **Cover-Gluing fires.** On a ⊆-minimal witnessed cover of `b` other than `{b}`, true
`live(Bᵢ, +, E)` on every cell and a false `obs(b, E)` make `live(b, +, E)` true. -/
theorem piOn₂_gluing_live (hM : IsWFM (piOn₂ σ U₀ U) M) {b : N} {cells : List N} {e : Item N}
    (hb : b ∈ σ.alg.bounds) (hcs : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b])
    (he : e ∈ U) (hcell : ∀ c ∈ cells, M.tru (.live c .pos e)) (hobs : M.fls (.obs b e)) :
    M.tru (.live b .pos e) := by
  have hQ : ∀ alts ∈ (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).usable
      σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt,
        M.tru pr.liveAtom ∧ pr.a = e := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts0
    have h := hcell c hc
    obtain ⟨hcB, _⟩ := piOn₂_range_of_tru hM h
    refine ⟨[L c .pos e], List.mem_filter.mpr ⟨List.mem_singleton_self _, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact Prem.inRange_of hcB he
    · intro pr hpr
      rw [List.mem_singleton.mp hpr]
      exact ⟨h, rfl⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  have hrule := (instRules_mem₂ (U₀ := U₀) (gluing_mem hb hcs hne he) hb he hps
    fun h0 pr hpr => by rw [(hall pr hpr).2]; exact h0).2
  refine hM.tru_of_rule hrule ?_ ?_
  · intro z hz
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
    exact (hall pr hpr).1
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact hobs

/-- **MT-5 (2) through Scoped Cut.** `piOn₂_mt5_or_elim` with `A → E` and `C → E` in the lower
stratum and no premise on `A ∨ C`: Scoped Cut on each cell and Cover-Gluing over a ⊆-minimal cover
inside the cells conclude what `∨E` on `B` would. -/
theorem piOn₂_mt5_or_elim_cut (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hself : σ.alg.MeetSelf) (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b : N}
    {cells : List N} {x y e : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U)
    (hxe0 : e ∈ U₀ → Item.imp x e ∈ U₀) (hye0 : e ∈ U₀ → Item.imp y e ∈ U₀) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) := by
  have hrefl := BoundaryAlgebra.reflOn_of_meetSelf hself hmeet
  have hb := (piOn₂_range_of_tru hM hor).1
  have hobsB := piOn₂_mt5_obs_false htrans hmeet hin hbelow hvalid hM hlow hb hcells hcell hxe hye
  have hcellE : ∀ c ∈ cells, M.tru (.live c .pos e) := by
    intro c hc
    have hcB : c ∈ σ.alg.bounds := by
      rcases hcell c hc with h | h
      · exact (piOn₂_range_of_tru hM h).1
      · exact (piOn₂_range_of_tru hM h).1
    have hcb : σ.alg.refines c b = true := by
      rcases BoundaryAlgebra.mem_allCovers.mp hcells with rfl | hcov
      · rw [List.mem_singleton.mp hc]
        exact hrefl b hb
      · exact hbelow b hb cells hcov c hc
    have hobsC := piOn₂_fls_obs_down hM htrans hobsB hb he hcB hcb
    rcases hcell c hc with hx | hy
    · exact piOn₂_cut_self_live hM hself hlow hcB he hxe0 hx (piOn₂_live_down hM htrans hxe hcB hcb)
        hobsC
    · exact piOn₂_cut_self_live hM hself hlow hcB he hye0 hy (piOn₂_live_down hM htrans hye hcB hcb)
        hobsC
  obtain ⟨cs, hcs, hsub⟩ := BoundaryAlgebra.exists_minimal_sub hcells
  rcases Decidable.em (cs = [b]) with rfl | hne
  · exact ⟨hcellE, hcellE b (hsub b (List.mem_singleton_self _))⟩
  · exact ⟨hcellE, piOn₂_gluing_live hM hb hcs hne he (fun c hc => hcellE c (hsub c hc)) hobsB⟩

/-- **MT-5 (2) for the stratified program, in full.** `piOn₂_mt5_or_elim` without the premise on
the lower stratum, under `MeetSelf`, for a lower stratum that holds the roots of `U(Σ, ∅)` and the
sub-items in `U` of its own items, and reflection values of stage-indexed reflections. -/
theorem piOn₂_mt5_or_elim_full (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hself : σ.alg.MeetSelf) (hreflI : σ.ReflItems) (hM : IsWFM (piOn₂ σ U₀ U) M)
    (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) := by
  have hlowImp : ∀ {z : Item N}, M.tru (.live b .pos (.imp z e)) → Item.imp z e ∈ U₀ := by
    intro z hz
    rcases Decidable.em (Item.imp z e ∈ U₀) with h | h
    · exact h
    · exact ((piOn₂_upper_imp_not_tru hM hself htrans hmeet hin hvalid hlow hroots hreflI h).2
        hz).elim
  rcases Decidable.em (e ∈ U₀) with he0 | he0
  · exact piOn₂_mt5_or_elim_cut htrans hmeet hin hbelow hvalid hself hM hlow hcells hcell hor hxe
      hye he (fun _ => hlowImp hxe) (fun _ => hlowImp hye)
  · exact piOn₂_mt5_or_elim htrans hmeet hin hbelow hvalid hM hlow hcells hcell hor hxe hye he
      fun h => absurd h he0

/-- **MT-5 (2), gluing, for the stratified program, in full.** `piOn₂_mt5_gluing` without the
premise on the lower stratum: on a ⊆-minimal witnessed cover other than `{B}`, the Cover-Gluing
instance over the cells has a rule in the stratified program whose premises are all true. -/
theorem piOn₂_mt5_gluing_full (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hself : σ.alg.MeetSelf) (hreflI : σ.ReflItems) (hM : IsWFM (piOn₂ σ U₀ U) M)
    (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b])
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U) :
    ∃ ps, (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps ∈ piOn₂ σ U₀ U ∧
      ∀ z ∈ ((⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps).pos,
        M.tru z := by
  have hb := (piOn₂_range_of_tru hM hor).1
  have hlive := (piOn₂_mt5_or_elim_full htrans hmeet hin hbelow hvalid hself hreflI hM hlow hroots
    (BoundaryAlgebra.allCovers_of_minimal hcells) hcell hor hxe hye he).1
  have hQ : ∀ alts ∈ (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).usable
      σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt,
        pr.live = true ∧ M.tru pr.liveAtom ∧ pr.a = e := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts0
    have h := hlive c hc
    obtain ⟨hcB, _⟩ := piOn₂_range_of_tru hM h
    refine ⟨[L c .pos e], List.mem_filter.mpr ⟨List.mem_singleton_self _, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact Prem.inRange_of hcB he
    · intro pr hpr
      rw [List.mem_singleton.mp hpr]
      exact ⟨rfl, h, rfl⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  refine ⟨ps, (instRules_mem₂ (gluing_mem hb hcells hne he) hb he hps
    fun h0 pr hpr => by rw [(hall pr hpr).2.2]; exact h0).1, ?_⟩
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  rw [Prem.recAtom_of_live (hall pr hpr).1]
  exact (hall pr hpr).2.1

/-- **MT-5 (2) for `pi σ Q`, in full.** Let `live(B, +, A ∨ C)` be true, grounded by a witnessed
cover `{Bᵢ} ▷ B` whose every cell carries a true `live(Bᵢ, +, A)` or `live(Bᵢ, +, C)`, and let
`live(B, +, A → E)` and `live(B, +, C → E)` be true. Then every cell acquires a true
`live(Bᵢ, +, E)`, and `live(B, +, E)` is true. The laws are those of `pi_mt5_or_elim` and
`MeetSelf`; `U(Σ, ∅)` and `U(Σ, Q)` are closed, as `evalPi` checks; and there is no premise on
`U(Σ, ∅)`. -/
theorem pi_mt5_or_elim_full {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow)
    (hvalid : σ.alg.Valid) (hself : σ.alg.MeetSelf) (hreflI : σ.ReflItems)
    (hn : universeClosed σ [] = true) (hclosed : universeClosed σ Q = true)
    (hM : IsWFM (pi σ Q) M) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) :=
  piOn₂_mt5_or_elim_full htrans hmeet hin hbelow hvalid hself hreflI hM (lowClosed_univ hn)
    (rootsIn_univ σ) hcells hcell hor hxe hye
    (mem_univ_of_imp hclosed (piOn₂_range_of_tru hM hxe).2)

/-- **MT-5 (2), gluing, for `pi σ Q`, in full.** `piOn₂_mt5_gluing_full` for the stratified
program over `U(Σ, ∅)` and `U(Σ, Q)`, both closed, as `evalPi` checks. -/
theorem pi_mt5_gluing_full {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow)
    (hvalid : σ.alg.Valid) (hself : σ.alg.MeetSelf) (hreflI : σ.ReflItems)
    (hn : universeClosed σ [] = true) (hclosed : universeClosed σ Q = true)
    (hM : IsWFM (pi σ Q) M) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b])
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) :
    ∃ ps, (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps ∈ pi σ Q ∧
      ∀ z ∈ ((⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps).pos,
        M.tru z :=
  piOn₂_mt5_gluing_full htrans hmeet hin hbelow hvalid hself hreflI hM (lowClosed_univ hn)
    (rootsIn_univ σ) hcells hne hcell hor hxe hye
    (mem_univ_of_imp hclosed (piOn₂_range_of_tru hM hxe).2)

end ULFormal.Pi
