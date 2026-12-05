import ULFormal.Pi.ExamplesMT34
import ULFormal.Pi.MT9b

/-!
# Examples for MT-9b of `Π(Σ)`

Small inquiry states, evaluated by `decide` as in `ULFormal.Pi.Examples`. Their `nonvacuous_*`
theorems meet the premises of the MT-9b readings of `ULFormal.Pi.MT9b` with a conclusion that is
not empty. All of them use `coveredPair`, in which the cells `1` and `2` are disjoint and cover
`⊤_B`:

* `agreeing`: `+P` on `⊤_B`, `-C` on cell `1` and `+C` on cell `2`, with the query `C ∨ ~C`. The
  valuations `splitVal` make `P` true on both cells and `C` true on cell `2` only. `∨` by the cover
  `{1, 2} ▷ ⊤_B` grounds `+(C ∨ ~C)` on `⊤_B`, and no `(B, A)` is in `Collision` (`pi_mt9b`).
  With the cell facts added, every item of the universe is decided on every cell
  (`piOn_mt9b_closure`).
* `glueClash`: `+C` on both cells and `-C` on `⊤_B`. Valuations with `C` true on both cells agree
  with every observation on a cell but not with the one on `⊤_B`, and `(1, C)` is in `Collision`.
  Hypothesis 4 must cover every boundary, not only the cells.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `⊤_B` and the disjoint cells `1` and `2` below it, with the witnessed cover `{1, 2} ▷ ⊤_B`. -/
def coveredPair : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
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

/-- The atomic cells of `coveredPair` are `1` and `2`. -/
theorem coveredPair_cells : atomicCells coveredPair = [1, 2] := by decide

theorem coveredPair_laws :
    coveredPair.ReflOn ∧ coveredPair.TransOn ∧ coveredPair.MeetBelow := by
  refine ⟨?_, ?_, meetBelow_of_check (by decide)⟩
  · unfold BoundaryAlgebra.ReflOn
    decide
  · unfold BoundaryAlgebra.TransOn
    decide

/-- `coveredPair` meets Coverage with the cells `1` and `2`. -/
theorem coveredPair_coverage : Coverage coveredPair [1, 2] := by
  refine ⟨fun c hc => memB_iff.mp ?_, by decide, by decide⟩
  have h : ∀ c ∈ ([1, 2] : List Nat), memB c coveredPair.bounds = true := by decide
  exact h c hc

/-- No cell of `[1, 2]` refines the other. -/
theorem coveredPair_atomic :
    ∀ c ∈ ([1, 2] : List Nat), ∀ c' ∈ ([1, 2] : List Nat), coveredPair.refines c' c = true →
      c' = c := by
  decide

/-- Valuations of the cells `1` and `2` from a table of nullary atoms: `≈` is identity of
positions, and an atom's value depends only on its relation. -/
def tableVal (tab : Nat → Nat → Bool) (c : Nat) : Item Nat → Bool
  | .atom rel _ => tab c rel
  | .equiv _ t u => decide (t = u)
  | _ => false

/-- Every table meets hypotheses 2 and 3 on `coveredPair`. -/
theorem tableVal_valuations (tab : Nat → Nat → Bool) :
    CellValuations coveredPair [1, 2] (tableVal tab) where
  perm := fun _ _ _ _ _ _ => rfl
  symm := fun _ _ _ t u h => by
    simp only [tableVal, decide_eq_true_eq] at h ⊢
    exact h.symm
  trans := fun _ _ _ t u w h1 h2 => by
    simp only [tableVal, decide_eq_true_eq] at h1 h2 ⊢
    exact h1.trans h2
  refl := fun _ _ _ _ _ _ _ => decide_eq_true rfl
  subst := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-! ## Agreeing bases -/

/-- `P` (relation `1`) holds on both cells, `C` (relation `2`) on cell `2` only. -/
def splitTab (c rel : Nat) : Bool := rel == 1 || (rel == 2 && c == 2)

/-- The valuations of `agreeing`. -/
def splitVal : Nat → Item Nat → Bool := tableVal splitTab

/-- The query `C ∨ ~C`. -/
def lemC : Item Nat := .or C (.flip C)

/-- `+P` on `⊤_B`, `-C` on cell `1` and `+C` on cell `2`. -/
def agreeing : State Nat :=
  mkState coveredPair [⟨0, .pos, P, 0⟩, ⟨1, .neg, C, 0⟩, ⟨2, .pos, C, 0⟩] [] []

theorem agreeing_checked : (evalPi agreeing [lemC]).isOk = true := by decide

theorem agreeing_agrees : Agrees agreeing [1, 2] splitVal where
  obs := by decide
  incomp := fun _ h => absurd h List.not_mem_nil
  coll := fun _ h => absurd h List.not_mem_nil
  thm := fun _ h => absurd h List.not_mem_nil
  refl := fun _ h => absurd h List.not_mem_nil

theorem agreeing_values :
    [.record 0 .pos lemC, .live 0 .pos lemC, .live 1 .pos (.flip C), .record 0 .pos C,
        .record 0 .neg C, .coll 1 C].map (wfsValue (pi agreeing [lemC])) =
      [.tt, .tt, .tt, .ff, .ff, .ff] := by
  decide

/-- **Non-vacuity of `pi_mt9b`.** The laws, Coverage, the valuations and agreement hold. `∨` by the
cover `{1, 2} ▷ ⊤_B` grounds `+(C ∨ ~C)` on `⊤_B` from `+~C` on cell `1` and `+C` on cell `2`, though
neither `+C` nor `-C` holds on `⊤_B`; the theorem makes that record sound on both cells, and the
model two-valued with no `Collision`. -/
theorem nonvacuous_mt9b {M : Interp (PiAtom Nat)} (hM : IsWFM (pi agreeing [lemC]) M) :
    M.tru (.record 0 .pos lemC) ∧ M.fls (.record 0 .pos C) ∧ M.fls (.record 0 .neg C) ∧
      RecSound coveredPair [1, 2] splitVal 0 .pos lemC ∧ (∀ b a, M.fls (.coll b a)) ∧
      M.TwoValued := by
  obtain ⟨_, htrans, hmeet⟩ := coveredPair_laws
  obtain ⟨hsound, hcoll, h2⟩ := pi_mt9b (σ := agreeing) htrans hmeet coveredPair_coverage
    (tableVal_valuations splitTab) agreeing_agrees hM
  have hlem : M.tru (.record 0 .pos lemC) := (hM.of_wfsValue _).1 (by decide)
  exact ⟨hlem, (hM.of_wfsValue _).2.1 (by decide), (hM.of_wfsValue _).2.1 (by decide),
    hsound 0 .pos lemC fun hf => hM.consistent _ hlem hf, hcoll, h2⟩

/-- The universe of `agreeing` and `C ∨ ~C`. -/
def agreeingU : List (Item Nat) := univ agreeing [lemC]

/-- `agreeing` with the cell facts of MT-9b (c). -/
def agreeingFacts : State Nat := agreeing.addObs (cellFacts coveredPair [1, 2] splitVal agreeingU agreeing.freshId)

theorem C_mem : C ∈ agreeingU := memB_iff.mp (by decide)

theorem lemC_mem : lemC ∈ agreeingU := memB_iff.mp (by decide)

/-- **Non-vacuity of `piOn_mt9b_closure`.** With the cell facts added over the universe of
`agreeing`, the facts decide `C` and `C ∨ ~C` on both cells, (a) still holds, and no `(B, A)` is in
`Collision`. -/
theorem nonvacuous_mt9b_closure {M : Interp (PiAtom Nat)} (hM : IsWFM (piOn agreeingFacts agreeingU) M) :
    M.tru (.record 1 .neg C) ∧ M.fls (.record 1 .pos C) ∧ M.tru (.record 2 .pos C) ∧
      M.fls (.record 2 .neg C) ∧ M.tru (.record 1 .pos lemC) ∧
      RecSound coveredPair [1, 2] splitVal 1 .pos lemC ∧ (∀ b a, M.fls (.coll b a)) ∧
      M.TwoValued := by
  obtain ⟨hrefl, htrans, hmeet⟩ := coveredPair_laws
  obtain ⟨hsound, hcoll, h2, hdec⟩ := piOn_mt9b_closure (σ := agreeing) hrefl htrans hmeet
    coveredPair_coverage coveredPair_atomic (tableVal_valuations splitTab) agreeing_agrees hM
  have hone : (1 : Nat) ∈ ([1, 2] : List Nat) := List.mem_cons_self ..
  have htwo : (2 : Nat) ∈ ([1, 2] : List Nat) := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  obtain ⟨h1C, h1C'⟩ := hdec 1 hone C C_mem C_mem
  obtain ⟨h2C, h2C'⟩ := hdec 2 htwo C C_mem C_mem
  obtain ⟨h1L, _⟩ := hdec 1 hone lemC lemC_mem lemC_mem
  exact ⟨h1C, h1C', h2C, h2C', h1L, hsound 1 .pos lemC fun hf => hM.consistent _ h1L hf, hcoll, h2⟩

/-! ## Agreement on the cells alone is not enough -/

/-- `C` holds on both cells. -/
def bothTab (_c rel : Nat) : Bool := rel == 2

/-- `+C` on both cells and `-C` on `⊤_B`. -/
def glueClash : State Nat :=
  mkState coveredPair [⟨1, .pos, C, 0⟩, ⟨2, .pos, C, 0⟩, ⟨0, .neg, C, 0⟩] [] []

theorem glueClash_checked : (evalPi glueClash []).isOk = true := by decide

/-- The valuations with `C` true on both cells agree with every observation on a cell, but not
with `-C` on `⊤_B`, and `(1, C)` is in `Collision`: hypothesis 4 needs every boundary. -/
theorem glueClash_collides {M : Interp (PiAtom Nat)} (hM : IsWFM (pi glueClash []) M) :
    (∀ o ∈ glueClash.observations, o.b ≠ 0 → ∀ c ∈ ([1, 2] : List Nat),
        coveredPair.refines c o.b = true →
          cellVal coveredPair (tableVal bothTab) c o.item = o.p.toBool) ∧
      ¬ Agrees glueClash [1, 2] (tableVal bothTab) ∧ M.tru (.coll 1 C) := by
  refine ⟨by decide, fun h => ?_, (hM.of_wfsValue _).1 (by decide)⟩
  have := h.obs ⟨0, .neg, C, 0⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _))) 1 (List.mem_cons_self ..) rfl
  cases this

end ULFormal.Pi.Examples
