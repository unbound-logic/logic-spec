import ULFormal.Pi.ExamplesMT5
import ULFormal.Pi.MT5Q

/-!
# Examples for MT-5 (2) without the proviso

Small inquiry states, evaluated by `decide` as in `ULFormal.Pi.ExamplesMT5`. Their `nonvacuous_*`
theorems meet the premises of the theorems of `ULFormal.Pi.Upper` and `ULFormal.Pi.MT5Q`.

* `queried`, over `coveredPair`: the records of `gluedObs` (`+P` on cell `1`, `+C` on cell `2`,
  `+(P → E)` and `+(C → E)` on `⊤_B`) with the query `P ∨ C` alone. `E` lies in `U(Σ, ∅)` and
  `P ∨ C` does not (`queried_strata`), so the premise of `pi_mt5_or_elim` on `U(Σ, ∅)` fails and the
  `∨E` instance on `⊤_B` is not in the stratified program. `pi_mt5_or_elim_full` still makes `E`
  `Live` on both cells and on `⊤_B` (`nonvacuous_or_elim_full`), and the Cover-Gluing instance over
  the cells fires (`nonvacuous_gluing_full`).
* `queriedImp`: `queried` with the queries `P ∨ C` and `C → P`. `C → P` lies in `U(Σ, Q)` and not
  in `U(Σ, ∅)`, and it has no true record on any boundary (`nonvacuous_upper_imp`).
* `notSelf`, over `meetNotSelf`: `⊤_B` and `1 ⊑ ⊤_B` with `⊤_B ⊓ ⊤_B = 1`, an algebra that meets
  every law `pi_mt5_or_elim_full` takes as a hypothesis but `MeetSelf` (`meetNotSelf_laws`); `+P`,
  `+(P → E)` and `+(C → E)` on `⊤_B`, with the query `P ∨ C`. Over the identity cover `{⊤_B}`, Scoped
  Cut concludes `+E` on `⊤_B ⊓ ⊤_B = 1`, and no rule concludes it on `⊤_B`, the cell itself: MT-5 (2)
  needs `MeetSelf` (`meetNotSelf_values`). `meetNotSelf` fails Meet-Stability as well, which
  `pi_mt5_or_elim_full` does not assume: with Validity, Meet-Stability would make `{1}` a witnessed
  cover of `⊤_B`, and Cover-Gluing over it would conclude `+E` on `⊤_B`.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-! ## `queried`: the query alone -/

/-- `coveredPair` meets `MeetSelf`. -/
theorem coveredPair_meetSelf : coveredPair.MeetSelf :=
  BoundaryAlgebra.meetSelf_of_check (by decide)

/-- The records of `gluedObs`, with `P ∨ C` only queried. -/
def queried : State Nat := mkState coveredPair gluedObs [] []

theorem queried_checked : (evalPi queried [orPC]).isOk = true := by decide

theorem queried_closed : universeClosed queried [orPC] = true := by decide

theorem queried_closed_nil : universeClosed queried [] = true := by decide

theorem queried_reflItems : queried.ReflItems := fun _ h => absurd h List.not_mem_nil

/-- `E` lies in `U(Σ, ∅)` and `P ∨ C` does not, so the premise of `pi_mt5_or_elim` on `U(Σ, ∅)`
fails. -/
theorem queried_strata : E ∈ univ queried [] ∧ orPC ∉ univ queried [] :=
  ⟨memB_iff.mp (by decide), memB_false.mp (by decide)⟩

theorem queried_values :
    ([.live 1 .pos P, .live 2 .pos C, .live 0 .pos orPC, .live 0 .pos (.imp P E),
        .live 0 .pos (.imp C E)] : List (PiAtom Nat)).all
      (fun a => wfsValue (pi queried [orPC]) a == .tt) = true := by
  decide

theorem queried_cells {M : Interp (PiAtom Nat)} (hM : IsWFM (pi queried [orPC]) M) :
    ∀ c ∈ ([1, 2] : List Nat), M.tru (.live c .pos P) ∨ M.tru (.live c .pos C) := by
  obtain ⟨ht, _⟩ := values_of_check (fs := []) hM (by rw [queried_values]; rfl)
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Or.inl (ht _ (by decide))
  · rw [List.mem_singleton.mp hc]
    exact Or.inr (ht _ (by decide))

/-- **Non-vacuity of `pi_mt5_or_elim_full`.** The laws hold, `MeetSelf` among them, the universes
are closed, and `+(P ∨ C)`, `+(P → E)` and `+(C → E)` are `Live` on `⊤_B` through the cover
`{1, 2} ▷ ⊤_B`; the premise of `pi_mt5_or_elim` on `U(Σ, ∅)` fails. `E` is `Live` on both cells and
on `⊤_B`. -/
theorem nonvacuous_or_elim_full {M : Interp (PiAtom Nat)} (hM : IsWFM (pi queried [orPC]) M) :
    ¬ (E ∈ univ queried [] → orPC ∈ univ queried []) ∧
      (∀ c ∈ ([1, 2] : List Nat), M.tru (.live c .pos E)) ∧ M.tru (.live 0 .pos E) := by
  obtain ⟨htrans, hmeet, hin, hbelow, hvalid⟩ := coveredPair_mt5_laws
  obtain ⟨ht, _⟩ := values_of_check (fs := []) hM (by rw [queried_values]; rfl)
  refine ⟨fun h => queried_strata.2 (h queried_strata.1), ?_⟩
  exact pi_mt5_or_elim_full (σ := queried) htrans hmeet hin hbelow hvalid coveredPair_meetSelf
    queried_reflItems queried_closed_nil queried_closed hM (b := 0) (cells := [1, 2]) (e := E)
    (memB_iff.mp (by decide)) (queried_cells hM) (ht _ (by decide)) (ht _ (by decide))
    (ht _ (by decide))

/-- **Non-vacuity of `pi_mt5_gluing_full`.** On `queried`, the Cover-Gluing instance for `E` over the
cover `{1, 2} ▷ ⊤_B` fires, with `P ∨ C` outside `U(Σ, ∅)`. -/
theorem nonvacuous_gluing_full {M : Interp (PiAtom Nat)} (hM : IsWFM (pi queried [orPC]) M) :
    orPC ∉ univ queried [] ∧
      ∃ ps, (⟨0, .pos, E, [1, 2].map fun c => [[L c .pos E]]⟩ : Inst Nat).recRule ps ∈
          pi queried [orPC] ∧
        ∀ z ∈ ((⟨0, .pos, E, [1, 2].map fun c => [[L c .pos E]]⟩ : Inst Nat).recRule ps).pos,
          M.tru z := by
  obtain ⟨htrans, hmeet, hin, hbelow, hvalid⟩ := coveredPair_mt5_laws
  obtain ⟨ht, _⟩ := values_of_check (fs := []) hM (by rw [queried_values]; rfl)
  exact ⟨queried_strata.2, pi_mt5_gluing_full (σ := queried) htrans hmeet hin hbelow hvalid
    coveredPair_meetSelf queried_reflItems queried_closed_nil queried_closed hM (b := 0)
    (cells := [1, 2]) (memB_iff.mp (by decide)) (by decide) (queried_cells hM) (ht _ (by decide))
    (ht _ (by decide)) (ht _ (by decide))⟩

/-! ## A query-level conditional -/

/-- The queries `P ∨ C` and `C → P`. -/
def queriesImp : List (Item Nat) := [orPC, .imp C P]

theorem queriedImp_closed : universeClosed queried queriesImp = true := by decide

/-- `C → P` lies in `U(Σ, Q)` and not in `U(Σ, ∅)`. -/
theorem queriedImp_strata : Item.imp C P ∈ univ queried queriesImp ∧
    Item.imp C P ∉ univ queried [] :=
  ⟨memB_iff.mp (by decide), memB_false.mp (by decide)⟩

/-- **Non-vacuity of `piOn₂_upper_imp_not_tru`.** On `queried` with the queries `P ∨ C` and
`C → P`, the laws hold, `U(Σ, ∅)` is closed and holds the roots, and the query-level conditional
`C → P` lies in `U(Σ, Q)` outside `U(Σ, ∅)`; it has no true record on `⊤_B`, whose cells carry `+C`
and `+P` respectively. -/
theorem nonvacuous_upper_imp {M : Interp (PiAtom Nat)} (hM : IsWFM (pi queried queriesImp) M) :
    Item.imp C P ∈ univ queried queriesImp ∧
      ¬ M.tru (.record 0 .pos (.imp C P)) ∧ ¬ M.tru (.live 0 .pos (.imp C P)) := by
  obtain ⟨htrans, hmeet, hin, _, hvalid⟩ := coveredPair_mt5_laws
  exact ⟨queriedImp_strata.1, piOn₂_upper_imp_not_tru (σ := queried) hM coveredPair_meetSelf htrans
    hmeet hin hvalid (lowClosed_univ queried_closed_nil) (rootsIn_univ queried) queried_reflItems
    queriedImp_strata.2⟩

/-! ## `MeetSelf` is needed -/

/-- `⊤_B` and `1 ⊑ ⊤_B`, every pair overlapping at `1`: `⊤_B ⊓ ⊤_B = 1`. -/
def meetNotSelf : BoundaryAlgebra Nat where
  bounds := [0, 1]
  bot := 99
  declared := fun n => n ≤ 1
  refines := fun a b => a == b || b == 0
  meet := fun _ _ => .overlap 1
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun _ => []
  witnessed := judgedBy fun _ => []

/-- `meetNotSelf` meets every law that `pi_mt5_or_elim_full` takes as a hypothesis but `MeetSelf`,
and fails Meet-Stability, which it does not take. -/
theorem meetNotSelf_laws :
    meetNotSelf.TransOn ∧ meetNotSelf.MeetBelow ∧ meetNotSelf.MeetIn ∧ meetNotSelf.CellsBelow ∧
      meetNotSelf.Valid ∧ ¬ meetNotSelf.MeetSelf ∧ meetNotSelf.meetStableB = false := by
  refine ⟨?_, meetBelow_of_check (by decide), BoundaryAlgebra.meetIn_of_check (by decide), ?_,
    BoundaryAlgebra.valid_of_check (by decide), fun h => ?_, by decide⟩
  · unfold BoundaryAlgebra.TransOn
    decide
  · unfold BoundaryAlgebra.CellsBelow
    decide
  · have h0 := h 0 (memB_iff.mp (by decide))
    have hm : meetNotSelf.meet 0 0 = .overlap 1 := rfl
    rw [hm] at h0
    cases h0

/-- `+P`, `+(P → E)` and `+(C → E)` on `⊤_B`. -/
def notSelf : State Nat :=
  mkState meetNotSelf [⟨0, .pos, P, 0⟩, ⟨0, .pos, .imp P E, 0⟩, ⟨0, .pos, .imp C E, 0⟩] [] []

theorem notSelf_checked : (evalPi notSelf [orPC]).isOk = true := by decide

theorem notSelf_closed : universeClosed notSelf [orPC] = true := by decide

theorem notSelf_closed_nil : universeClosed notSelf [] = true := by decide

/-- **`MeetSelf` is needed in MT-5 (2).** On `notSelf`, over the identity cover `{⊤_B}`, the cell
`⊤_B` carries `Live P`, and `+(P ∨ C)`, `+(P → E)` and `+(C → E)` are `Live` on `⊤_B`; `E` lies in
`U(Σ, ∅)` and `P ∨ C` does not. Scoped Cut on `⊤_B ⊓ ⊤_B = 1` makes `E` `Live` on `1`, but no rule
records `+E` on `⊤_B`, the cell itself. -/
theorem meetNotSelf_values :
    E ∈ univ notSelf [] ∧ orPC ∉ univ notSelf [] ∧
      ((([.live 0 .pos P, .live 0 .pos orPC, .live 0 .pos (.imp P E), .live 0 .pos (.imp C E),
          .live 1 .pos E] : List (PiAtom Nat)).all fun a =>
        wfsValue (pi notSelf [orPC]) a == .tt) &&
      ([.record 0 .pos E] : List (PiAtom Nat)).all
        fun a => wfsValue (pi notSelf [orPC]) a == .ff) = true :=
  ⟨memB_iff.mp (by decide), memB_false.mp (by decide), by decide⟩

end ULFormal.Pi.Examples
