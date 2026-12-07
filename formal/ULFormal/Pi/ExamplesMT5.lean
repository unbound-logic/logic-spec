import ULFormal.Pi.ExamplesMT9b
import ULFormal.Pi.MT5

/-!
# Examples for MT-5 of `Π(Σ)`

Small inquiry states, evaluated by `decide` as in `ULFormal.Pi.Examples`, each once
(`values_of_check`). Their `nonvacuous_*` theorems meet the premises of the MT-5 readings of
`ULFormal.Pi.MT5` with a conclusion that is not empty.

* `coverFive`: the disjoint cells `1` and `2` cover `⊤_B`; `3` lies above `2` and overlaps `1` at
  `4 = 1 ⊓ 3`, and `{4, 2} ▷ 3`. On it, `split` observes `+P` on cell `1` and `+C` on cell `2`, with
  the query `P ∨ C`. `∨` by the cover `{1, 2} ▷ ⊤_B` grounds `+(P ∨ C)` on `⊤_B`, though neither
  `+P` nor `+C` is recorded there; the base change of the cover to `3` is `{4, 2}`, which witnesses
  `+(P ∨ C)` on `3`, where neither is recorded either (`nonvacuous_base_change`).
* `glued`, over `coveredPair` of `ULFormal.Pi.ExamplesMT9b`: `+P` on cell `1`, `+C` on cell `2`,
  and `+(P → E)` and `+(C → E)` on `⊤_B`, with `P ∨ C` among the items of past transitions (a
  retracted observation, reading-past-transition-items), so that `P ∨ C` lies in `U(Σ, ∅)` with `E`. `∨E` makes `E` `Live` on
  `⊤_B` and on both cells (`nonvacuous_or_elim`), and Cover-Gluing over the cells fires
  (`nonvacuous_gluing`). Without that item, `P ∨ C` is only queried, the `∨E` instance on `⊤_B`
  is not in the stratified program, and `E` is still `Live` there through Scoped Cut on the cells
  and Cover-Gluing (`queried_or_elim_values`), which `pi_mt5_or_elim` does not prove and
  `pi_mt5_or_elim_full` does (`nonvacuous_or_elim_full` in `ULFormal.Pi.ExamplesMT5Q`).
* `invalidGlued`: `glued` over `invalidCover`, where `3 ⊑ ⊤_B` is disjoint from both cells of
  `{1, 2} ▷ ⊤_B`, so the cover is invalid, with `-E` on `3`. It is defined from `glued`, so it keeps
  `P ∨ C` among the items of past transitions, and `P ∨ C`, `P → E` and `C → E` lie in `U(Σ, ∅)`
  (`invalidGlued_lower`). Every premise of MT-5 (2) holds but Validity, and `E` is `Live` on both
  cells but obstructed on `⊤_B`: MT-5 (2) needs Validity (`invalidCover_obstructs`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-! Membership is shown through `memB`: `decide` on `∈` of a `Nat` or a list of them would bring
in `Classical.choice`. -/

/-- Truth values read off one evaluation of `wfsValue`. -/
theorem values_of_check {P : Program (PiAtom Nat)} {M : Interp (PiAtom Nat)} (hM : IsWFM P M)
    {ts fs : List (PiAtom Nat)}
    (h : ((ts.all fun a => wfsValue P a == .tt) && fs.all fun a => wfsValue P a == .ff) = true) :
    (∀ a ∈ ts, M.tru a) ∧ (∀ a ∈ fs, M.fls a) := by
  rw [Bool.and_eq_true] at h
  refine ⟨fun a ha => (hM.of_wfsValue a).1 ?_, fun a ha => (hM.of_wfsValue a).2.1 ?_⟩
  · have := List.all_eq_true.mp h.1 a ha
    revert this
    cases wfsValue P a <;> decide
  · have := List.all_eq_true.mp h.2 a ha
    revert this
    cases wfsValue P a <;> decide

/-! ## MT-5 (1) -/

/-- `⊤_B`; the disjoint cells `1` and `2`, which cover it; `3`, above `2`, which overlaps `1` at
`4 = 1 ⊓ 3`; and the witnessed cover `{4, 2} ▷ 3`. -/
def coverFive : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3, 4]
  bot := 99
  declared := fun n => n ≤ 4
  refines := fun a b => a == b || b == 0 || (a == 2 && b == 3) || (a == 4 && (b == 1 || b == 3))
  meet := fun a b =>
    if a = b then .overlap a
    else if b = 0 then .overlap a
    else if a = 0 then .overlap b
    else if (a = 2 && b = 3) || (a = 4 && (b = 1 || b = 3)) then .overlap a
    else if (b = 2 && a = 3) || (b = 4 && (a = 1 || a = 3)) then .overlap b
    else if (a = 1 && b = 3) || (a = 3 && b = 1) then .overlap 4
    else .disjoint
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun b => if b = 0 then [[1, 2]] else if b = 3 then [[4, 2]] else []
  witnessed := judgedBy fun b => if b = 0 then [[1, 2]] else if b = 3 then [[4, 2]] else []

/-- `coverFive` meets the laws of items 4 and 5 that MT-5 (1) takes as hypotheses. -/
theorem coverFive_laws :
    coverFive.TransOn ∧ coverFive.MeetBelow ∧ coverFive.MeetIn ∧ coverFive.DisjointBelow ∧
      coverFive.MeetStable ∧ coverFive.Valid := by
  refine ⟨?_, meetBelow_of_check (by decide), BoundaryAlgebra.meetIn_of_check (by decide), ?_,
    BoundaryAlgebra.meetStable_of_check (by decide), BoundaryAlgebra.valid_of_check (by decide)⟩
  · unfold BoundaryAlgebra.TransOn
    decide
  · unfold BoundaryAlgebra.DisjointBelow
    decide

/-- The query `P ∨ C`. -/
def orPC : Item Nat := .or P C

/-- `+P` on cell `1` and `+C` on cell `2`. -/
def split : State Nat := mkState coverFive [⟨1, .pos, P, 0⟩, ⟨2, .pos, C, 0⟩] [] []

theorem split_checked : (evalPi split [orPC]).isOk = true := by decide

theorem split_values :
    (([.live 1 .pos P, .live 2 .pos C, .live 0 .pos orPC] : List (PiAtom Nat)).all fun a =>
        wfsValue (pi split [orPC]) a == .tt) &&
      ([.record 0 .pos P, .record 0 .pos C, .record 3 .pos P, .record 3 .pos C] : List (PiAtom Nat)).all
        fun a => wfsValue (pi split [orPC]) a == .ff = true := by
  decide

/-- **Non-vacuity of `pi_mt5_base_change`.** The laws hold, and `+(P ∨ C)` on `⊤_B` is grounded by
the cover `{1, 2} ▷ ⊤_B`, while neither `+P` nor `+C` is recorded on `⊤_B` or on `3`. The base
change of the cover to `3` is `{4, 2}`, a ⊆-minimal witnessed cover of `3` whose instance of `∨` by
cover fires, and `+(P ∨ C)` is `Live` on `3`. -/
theorem split_closed_nil : universeClosed split [] = true := by decide

theorem nonvacuous_base_change {M : Interp (PiAtom Nat)} (hM : IsWFM (pi split [orPC]) M) :
    coverFive.baseChange [1, 2] 3 = [4, 2] ∧ [4, 2] ∈ coverFive.minimalCovers 3 ∧
      M.fls (.record 0 .pos P) ∧ M.fls (.record 0 .pos C) ∧ M.fls (.record 3 .pos P) ∧
      M.fls (.record 3 .pos C) ∧
      (∀ m ∈ coverFive.baseChange [1, 2] 3, M.tru (.live m .pos P) ∨ M.tru (.live m .pos C)) ∧
      (∃ cs ∈ coverFive.minimalCovers 3, (∀ c ∈ cs, c ∈ coverFive.baseChange [1, 2] 3) ∧
        ∃ ps, (orCoverInst 3 P C cs).recRule ps ∈ pi split [orPC] ∧
          ∀ z ∈ ((orCoverInst 3 P C cs).recRule ps).pos, M.tru z) ∧
      M.tru (.live 3 .pos orPC) := by
  obtain ⟨htrans, hmeet, hin, hdisj, hstable, hvalid⟩ := coverFive_laws
  obtain ⟨ht, hf⟩ := values_of_check hM split_values
  have hcells : ∀ c ∈ ([1, 2] : List Nat), M.tru (.live c .pos P) ∨ M.tru (.live c .pos C) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl (ht _ (by decide))
    · rw [List.mem_singleton.mp hc]
      exact Or.inr (ht _ (by decide))
  obtain ⟨_, hbc, hcs, hlive⟩ := pi_mt5_base_change (σ := split) htrans hmeet hin hdisj hstable
    hvalid split_closed_nil hM (b := 0) (b' := 3) (cells := [1, 2]) (memB_iff.mp (by decide)) hcells (ht _ (by decide))
    (memB_iff.mp (by decide)) (by decide) (by decide)
  exact ⟨by decide, memB_iff.mp (by decide), hf _ (by decide), hf _ (by decide), hf _ (by decide),
    hf _ (by decide), hbc, hcs, hlive⟩

/-! ## MT-5 (2) -/

/-- `coveredPair` meets the laws of items 4 and 5 that MT-5 (2) takes as hypotheses. -/
theorem coveredPair_mt5_laws :
    coveredPair.TransOn ∧ coveredPair.MeetBelow ∧ coveredPair.MeetIn ∧ coveredPair.CellsBelow ∧
      coveredPair.Valid := by
  refine ⟨?_, meetBelow_of_check (by decide), BoundaryAlgebra.meetIn_of_check (by decide), ?_,
    BoundaryAlgebra.valid_of_check (by decide)⟩
  · unfold BoundaryAlgebra.TransOn
    decide
  · unfold BoundaryAlgebra.CellsBelow
    decide

/-- `+P` on cell `1`, `+C` on cell `2`, `+(P → E)` and `+(C → E)` on `⊤_B`. -/
def gluedObs : List (Observation Nat) :=
  [⟨1, .pos, P, 0⟩, ⟨2, .pos, C, 0⟩, ⟨0, .pos, .imp P E, 0⟩, ⟨0, .pos, .imp C E, 0⟩]

/-- The records of `gluedObs`, with `P ∨ C` among the items of past transitions. -/
def glued : State Nat := { mkState coveredPair gluedObs [] [] with history := [orPC] }

theorem glued_checked : (evalPi glued [orPC]).isOk = true := by decide

theorem glued_closed : universeClosed glued [orPC] = true := by decide

theorem glued_closed_nil : universeClosed glued [] = true := by decide

/-- `P ∨ C`, `P → E` and `C → E` lie in `U(Σ, ∅)`. -/
theorem glued_lower : Item.or P C ∈ univ glued [] ∧ Item.imp P E ∈ univ glued [] ∧
    Item.imp C E ∈ univ glued [] :=
  ⟨memB_iff.mp (by decide), memB_iff.mp (by decide), memB_iff.mp (by decide)⟩

/-- **The query alone.** With `P ∨ C` only queried, `E` is still `Live` on both cells and on
`⊤_B`: by Scoped Cut on each cell, where `1 ⊓ 1 = 1` and `2 ⊓ 2 = 2`, and by Cover-Gluing over the
cells, though the `∨E` instance on `⊤_B` is not in the stratified program. -/
theorem queried_or_elim_values :
    ([.live 1 .pos E, .live 2 .pos E, .live 0 .pos E, .live 0 .pos orPC] : List (PiAtom Nat)).all
      (fun a => wfsValue (pi (mkState coveredPair gluedObs [] []) [orPC]) a == .tt) = true := by
  decide

theorem glued_values :
    (([.live 1 .pos P, .live 2 .pos C, .live 0 .pos orPC, .live 0 .pos (.imp P E),
          .live 0 .pos (.imp C E)] : List (PiAtom Nat)).all fun a =>
        wfsValue (pi glued [orPC]) a == .tt) &&
      ([.record 0 .pos P, .record 0 .pos C] : List (PiAtom Nat)).all
        fun a => wfsValue (pi glued [orPC]) a == .ff = true := by
  decide

theorem glued_cells {M : Interp (PiAtom Nat)} (hM : IsWFM (pi glued [orPC]) M) :
    ∀ c ∈ ([1, 2] : List Nat), M.tru (.live c .pos P) ∨ M.tru (.live c .pos C) := by
  obtain ⟨ht, _⟩ := values_of_check hM glued_values
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Or.inl (ht _ (by decide))
  · rw [List.mem_singleton.mp hc]
    exact Or.inr (ht _ (by decide))

/-- **Non-vacuity of `pi_mt5_or_elim`.** The laws hold, the universe is closed, and `+(P ∨ C)`,
`+(P → E)` and `+(C → E)` are `Live` on `⊤_B` through the cover `{1, 2} ▷ ⊤_B`, while neither `+P`
nor `+C` is recorded on `⊤_B`. `E` is `Live` on both cells and on `⊤_B`. -/
theorem nonvacuous_or_elim {M : Interp (PiAtom Nat)} (hM : IsWFM (pi glued [orPC]) M) :
    M.fls (.record 0 .pos P) ∧ M.fls (.record 0 .pos C) ∧
      (∀ c ∈ ([1, 2] : List Nat), M.tru (.live c .pos E)) ∧ M.tru (.live 0 .pos E) := by
  obtain ⟨htrans, hmeet, hin, hbelow, hvalid⟩ := coveredPair_mt5_laws
  obtain ⟨ht, hf⟩ := values_of_check hM glued_values
  obtain ⟨hcells, hlive⟩ := pi_mt5_or_elim (σ := glued) htrans hmeet hin hbelow hvalid
    glued_closed_nil glued_closed hM (b := 0) (cells := [1, 2]) (e := E) (memB_iff.mp (by decide))
    (glued_cells hM) (ht _ (by decide)) (ht _ (by decide)) (ht _ (by decide)) fun _ => glued_lower
  exact ⟨hf _ (by decide), hf _ (by decide), hcells, hlive⟩

/-- **Non-vacuity of `piOn₂_mt5_gluing`.** On `glued`, the Cover-Gluing instance for `E` over the
cover `{1, 2} ▷ ⊤_B` fires. -/
theorem nonvacuous_gluing {M : Interp (PiAtom Nat)} (hM : IsWFM (pi glued [orPC]) M) :
    ∃ ps, (⟨0, .pos, E, [1, 2].map fun c => [[L c .pos E]]⟩ : Inst Nat).recRule ps ∈
        pi glued [orPC] ∧
      ∀ z ∈ ((⟨0, .pos, E, [1, 2].map fun c => [[L c .pos E]]⟩ : Inst Nat).recRule ps).pos,
        M.tru z := by
  obtain ⟨htrans, hmeet, hin, hbelow, hvalid⟩ := coveredPair_mt5_laws
  obtain ⟨ht, _⟩ := values_of_check hM glued_values
  exact piOn₂_mt5_gluing (σ := glued) htrans hmeet hin hbelow hvalid hM
    (lowClosed_univ glued_closed_nil) (b := 0) (cells := [1, 2])
    (memB_iff.mp (by decide)) (by decide) (glued_cells hM) (ht _ (by decide)) (ht _ (by decide))
    (ht _ (by decide))
    (mem_univ_of_imp glued_closed (x := P) (memB_iff.mp (by decide))) fun _ => glued_lower

/-! ## Validity is needed -/

/-- `⊤_B` and the pairwise disjoint boundaries `1`, `2` and `3` below it, with the cover
`{1, 2} ▷ ⊤_B`, which `3` makes invalid. -/
def invalidCover : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3]
  bot := 99
  declared := fun n => n ≤ 3
  refines := fun a b => a == b || b == 0
  meet := fun a b =>
    if a = b then .overlap a
    else if a = 0 then .overlap b
    else if b = 0 then .overlap a
    else .disjoint
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun b => if b = 0 then [[1, 2]] else []
  witnessed := judgedBy fun b => if b = 0 then [[1, 2]] else []

/-- `invalidCover` meets every law that MT-5 (2) takes as a hypothesis but Validity. -/
theorem invalidCover_laws :
    invalidCover.TransOn ∧ invalidCover.MeetBelow ∧ invalidCover.MeetIn ∧
      invalidCover.CellsBelow ∧ ¬ invalidCover.Valid := by
  refine ⟨?_, meetBelow_of_check (by decide), BoundaryAlgebra.meetIn_of_check (by decide), ?_, ?_⟩
  · unfold BoundaryAlgebra.TransOn
    decide
  · unfold BoundaryAlgebra.CellsBelow
    decide
  · intro h
    obtain ⟨c, hc, m, hm⟩ := h 0 (memB_iff.mp (by decide)) [1, 2] (memB_iff.mp (by decide)) 3
      (memB_iff.mp (by decide)) (by decide)
    rcases List.mem_cons.mp hc with rfl | hc
    · have hd : invalidCover.meet 3 1 = .disjoint := by decide
      rw [hd] at hm
      cases hm
    · rw [List.mem_singleton.mp hc] at hm
      have hd : invalidCover.meet 3 2 = .disjoint := by decide
      rw [hd] at hm
      cases hm

/-- `glued` over `invalidCover`, with `-E` on `3`: the records of `glued`, and `P ∨ C` among the
items of past transitions. -/
def invalidGlued : State Nat :=
  { glued with alg := invalidCover, observations := glued.observations ++ [⟨3, .neg, E, 0⟩] }

theorem invalidGlued_checked : (evalPi invalidGlued [orPC]).isOk = true := by decide

theorem invalidGlued_closed : universeClosed invalidGlued [orPC] = true := by decide

theorem invalidGlued_closed_nil : universeClosed invalidGlued [] = true := by decide

/-- As in `glued`, `P ∨ C`, `P → E` and `C → E` lie in `U(Σ, ∅)`, so the premise of
`pi_mt5_or_elim` on `U(Σ, ∅)` holds and the `∨E` instance on `⊤_B` is in the stratified program. -/
theorem invalidGlued_lower : Item.or P C ∈ univ invalidGlued [] ∧
    Item.imp P E ∈ univ invalidGlued [] ∧ Item.imp C E ∈ univ invalidGlued [] :=
  ⟨memB_iff.mp (by decide), memB_iff.mp (by decide), memB_iff.mp (by decide)⟩

set_option maxHeartbeats 2000000 in
/-- **Validity is needed in MT-5 (2).** On `invalidGlued`, `+(P ∨ C)`, `+(P → E)` and `+(C → E)`
are `Live` on `⊤_B`, the cells of `{1, 2} ▷ ⊤_B` carry `Live P` and `Live C`, `E` is `Live` on
both cells, and `P ∨ C`, `P → E` and `C → E` lie in `U(Σ, ∅)` (`invalidGlued_lower`); but `+E` on
`⊤_B`, recorded by `∨E` and by Cover-Gluing over the cells, is inherited by `3`, collides there with
`-E`, and is obstructed, since `3` lies below no cell. -/
theorem invalidCover_obstructs :
    (([.live 1 .pos P, .live 2 .pos C, .live 0 .pos orPC, .live 0 .pos (.imp P E),
          .live 0 .pos (.imp C E), .live 1 .pos E, .live 2 .pos E, .record 0 .pos E,
          .coll 3 E] : List (PiAtom Nat)).all fun a =>
        wfsValue (pi invalidGlued [orPC]) a == .tt) &&
      ([.live 0 .pos E] : List (PiAtom Nat)).all
        fun a => wfsValue (pi invalidGlued [orPC]) a == .ff = true := by
  decide

end ULFormal.Pi.Examples
