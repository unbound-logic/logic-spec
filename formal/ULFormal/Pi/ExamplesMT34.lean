import ULFormal.Pi.Examples
import ULFormal.Pi.MT3
import ULFormal.Pi.MT4

/-!
# Examples for MT-3 and MT-4 of `Π(Σ)`

Small inquiry states, evaluated by `decide` as in `ULFormal.Pi.Examples`, whose `nonvacuous_*`
theorems meet the premises of the MT-3 and MT-4 readings of `ULFormal.Pi.MT3` and
`ULFormal.Pi.MT4` with a conclusion that is not empty:

* `botBase`: `+P` and `+(P → ⊥)` on `⊤_B`, a base that is not admissible. `live(⊤_B, +, ⊥)` has a
  rule and is undefined, not false, yet it is not true (MT-3 (2)).
* `collides`: `+P` and `-P` on `⊤_B`, and the query `C`. `(⊤_B, P)` is in `Collision`, the record
  of `+P` has a derivation with no collision atom, and `C` has no record (MT-3 (1)).
* `disjointKeep`: over `disjointPair`, a lawful algebra in which the boundaries `1` and `2` are
  disjoint, `+P` on `1` and both `+P` and `-P` on `2`. `(2, P)` is in `Collision` and obstructs
  `⊤_B`, while `+P` on `1` stays `Live` and `1` holds no record of `-P` (MT-4 (1) and (2)).
* `survive₀`: `+P` and `+(P → C)` on `1` and `+P` on `2`, collision-free; adding `-P` on `2` makes
  `(2, P)` collide and obstructs `⊤_B`, while `live(1, +, C)` stays true (MT-4 (3)).
* `upstream₀` and `ancestor₀`: the two states that refute MT-4 (3) as first stated, with its node
  condition "no node above `B₂`" met.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-! ## MT-3 (2): non-witnessing of `⊥` -/

/-- `+P` and `+(P → ⊥)` on `⊤_B`: Modus Ponens reaches `⊥`, so the base is not admissible. -/
def botBase : State Nat := mkState topOnly [⟨0, .pos, P, 0⟩, ⟨0, .pos, .imp P .bot, 0⟩] [] []

theorem botBase_checked : (evalPi botBase []).isOk = true := by decide

theorem botBase_values :
    [.record 0 .pos .bot, .live 0 .pos .bot, .coll 0 .bot].map (wfsValue (pi botBase [])) =
      [.undef, .undef, .undef] := by
  decide

/-- **Non-vacuity of `pi_mt3_bot_not_live`.** `Π(Σ)` has a rule for `live(⊤_B, +, ⊥)` and the atom
is not false, so the premises of a rule for it are possible; the theorem still rules out that it
is true. -/
theorem nonvacuous_bot_not_live {M : Interp (PiAtom Nat)} (hM : IsWFM (pi botBase []) M) :
    (∃ r ∈ pi botBase [], r.head = .live 0 .pos .bot) ∧ ¬ M.fls (.live 0 .pos .bot) ∧
      ¬ M.tru (.live 0 .pos .bot) := by
  refine ⟨?_, ((hM.of_wfsValue _).2.2 (by decide)).2, pi_mt3_bot_not_live (by decide) hM 0⟩
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi botBase []).any (fun r => decide (r.head = .live 0 .pos .bot)) = true by decide)
  exact ⟨r, hr, of_decide_eq_true hh⟩

/-! ## MT-3 (1): non-explosion -/

/-- `+P` and `-P` on `⊤_B`, and the query `C`. -/
def collides : State Nat := mkState topOnly [⟨0, .pos, P, 0⟩, ⟨0, .neg, P, 0⟩] [] []

theorem collides_checked : (evalPi collides [C]).isOk = true := by decide

theorem collides_values :
    [.coll 0 P, .obs 0 P, .record 0 .pos P, .live 0 .pos P, .record 0 .pos C, .record 0 .neg C].map
      (wfsValue (pi collides [C])) = [.tt, .tt, .tt, .ff, .ff, .ff] := by
  decide

/-- **Non-vacuity of `pi_mt3_non_explosion`.** `(⊤_B, P)` is in `Collision`; the record of `+P` is
present and has a derivation by `recordRules`, in which no collision atom occurs; and the queried
item `C` has no record of either polarity. -/
theorem nonvacuous_non_explosion {M : Interp (PiAtom Nat)} (hM : IsWFM (pi collides [C]) M) :
    M.tru (.coll 0 P) ∧ Derivable (recordRules (pi collides [C])) [] (.record 0 .pos P) ∧
      M.fls (.record 0 .pos C) ∧ M.fls (.record 0 .neg C) := by
  have hP : M.tru (.record 0 .pos P) := (hM.of_wfsValue _).1 (by decide)
  exact ⟨(hM.of_wfsValue _).1 (by decide),
    pi_mt3_non_explosion hM rfl fun hf => hM.consistent _ hP hf,
    (hM.of_wfsValue _).2.1 (by decide), (hM.of_wfsValue _).2.1 (by decide)⟩

/-! ## MT-4 (1) and (2): disjoint boundaries -/

/-- `⊤_B` and the boundaries `1` and `2` below it, which are disjoint. -/
def disjointPair : BoundaryAlgebra Nat where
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
  covers := fun _ => []

/-- `MeetBelow` read as a check over `𝔅(Σ)`. -/
def meetBelowB (A : BoundaryAlgebra Nat) : Bool :=
  A.bounds.all fun b1 => A.bounds.all fun b2 => match A.meet b1 b2 with
    | .overlap m => A.refines m b1 && A.refines m b2
    | _ => true

theorem meetBelow_of_check {A : BoundaryAlgebra Nat} (h : meetBelowB A = true) : A.MeetBelow := by
  intro b1 hb1 b2 hb2 m hm
  have h := List.all_eq_true.mp (List.all_eq_true.mp h b1 hb1) b2 hb2
  simp only [hm, Bool.and_eq_true] at h
  exact h

/-- `disjointPair` meets the laws of items 4 and 5 that the MT-4 theorems take as hypotheses. -/
theorem disjointPair_laws :
    disjointPair.ReflOn ∧ disjointPair.TransOn ∧ disjointPair.MeetBelow ∧
      disjointPair.DisjointBelow ∧ disjointPair.CellsBelow := by
  refine ⟨?_, ?_, meetBelow_of_check (by decide), ?_, ?_⟩
  · unfold BoundaryAlgebra.ReflOn
    decide
  · unfold BoundaryAlgebra.TransOn
    decide
  · unfold BoundaryAlgebra.DisjointBelow
    decide
  · unfold BoundaryAlgebra.CellsBelow
    decide

/-- `+P` on boundary `1`, and `+P` and `-P` on boundary `2`. -/
def disjointKeep : State Nat := mkState disjointPair [⟨1, .pos, P, 0⟩, ⟨2, .pos, P, 0⟩, ⟨2, .neg, P, 0⟩] [] []

theorem disjointKeep_checked : (evalPi disjointKeep []).isOk = true := by decide

theorem disjointKeep_values :
    [.coll 2 P, .obs 2 P, .obs 0 P, .record 1 .pos P, .live 1 .pos P, .record 1 .neg P, .obs 1 P].map
      (wfsValue (pi disjointKeep [])) = [.tt, .tt, .tt, .tt, .tt, .ff, .ff] := by
  decide

theorem disjointKeep_disjoint : disjointKeep.alg.meet 1 2 = .disjoint := by decide

/-- Membership in `𝔅(Σ)` by a term: `decide` on `∈` would bring in `Classical.choice`. -/
theorem one_mem : (1 : Nat) ∈ disjointPair.bounds :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem two_mem : (2 : Nat) ∈ disjointPair.bounds :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- A state with no recorded theorem meets `State.ThmChained`. -/
theorem noThm_chained {σ : State Nat} (h : σ.theorems = []) : σ.ThmChained := fun t ht => by
  rw [h] at ht
  exact absurd ht List.not_mem_nil

/-- A state with no recorded theorem names no cover crossing any boundary. -/
theorem noThm_coversBelow {σ : State Nat} (h : σ.theorems = []) (b₂ : Nat) : σ.ThmCoversBelow b₂ :=
  fun t ht => by
    rw [h] at ht
    exact absurd ht List.not_mem_nil

/-- **Non-vacuity of `pi_mt4_no_premise_on_disjoint`.** The laws hold, `1` and `2` are disjoint,
and `live(1, +, P)` has a rule with a premise; none of its premises lies on `2`. -/
theorem nonvacuous_no_premise_on_disjoint :
    ∃ r ∈ pi disjointKeep [], r.head = .live 1 .pos P ∧ r.pos ≠ [] ∧
      ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ 2 := by
  obtain ⟨hrefl, htrans, hmeet, hdisj, hcells⟩ := disjointPair_laws
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi disjointKeep []).any
        (fun r => decide (r.head = .live 1 .pos P) && !r.pos.isEmpty) = true by decide)
  rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hh
  have hh1 : r.head = .live 1 .pos P := of_decide_eq_true hh.1
  refine ⟨r, hr, hh1, hh.2, ?_⟩
  exact pi_mt4_no_premise_on_disjoint hrefl htrans hmeet hdisj hcells (noThm_chained rfl)
    (noThm_coversBelow rfl 2) one_mem two_mem disjointKeep_disjoint hr (by rw [hh1]; decide)

/-- **Non-vacuity of `pi_mt4_zero_leakage`.** `2 ⊩⁻ P` holds and boundary `1` has an inheritance
rule for `rec(1, -, P)`, which takes no premise on `2`; the record is false. -/
theorem nonvacuous_zero_leakage {M : Interp (PiAtom Nat)} (hM : IsWFM (pi disjointKeep []) M) :
    M.tru (.record 2 .neg P) ∧ M.fls (.record 1 .neg P) ∧
      ∃ i ∈ heredityInsts disjointKeep.alg (univ disjointKeep []),
        ∃ r ∈ instRules₂ disjointKeep.alg.bounds (univ disjointKeep []) (univ disjointKeep []) i,
          r ∈ pi disjointKeep [] ∧ r.head = .record 1 .neg P ∧ r.pos ≠ [] ∧
            ∀ y ∈ r.pos ++ r.neg, y.bnd ≠ 2 := by
  obtain ⟨hrefl, _, _, hdisj, _⟩ := disjointPair_laws
  obtain ⟨i, hi, hh⟩ := List.any_eq_true.mp
    (show (heredityInsts disjointKeep.alg (univ disjointKeep [])).any (fun i => decide (i.b = 1) &&
        (instRules₂ disjointKeep.alg.bounds (univ disjointKeep []) (univ disjointKeep []) i).any
          (fun r => decide (r.head = .record 1 .neg P) && !r.pos.isEmpty)) = true by decide)
  rw [Bool.and_eq_true] at hh
  have hib : i.b = 1 := of_decide_eq_true hh.1
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp hh.2
  rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hh
  have hh1 : r.head = .record 1 .neg P := of_decide_eq_true hh.1
  refine ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).2.1 (by decide), i, hi, r, hr,
    heredity_mem_pi hi hr, hh1, hh.2, ?_⟩
  exact pi_mt4_zero_leakage hrefl hdisj (b₁ := 1) one_mem two_mem disjointKeep_disjoint hi
    (by rw [hib]; decide) hr

/-- **Non-vacuity of `pi_mt4_local_non_obstruction`.** `(2, P)` is in `Collision` and `obs(1, P)`
has a rule, which does not take `coll(2, P)`; `obs(1, P)` is false and `+P` on `1` stays `Live`. -/
theorem nonvacuous_local_non_obstruction {M : Interp (PiAtom Nat)}
    (hM : IsWFM (pi disjointKeep []) M) :
    M.tru (.coll 2 P) ∧ M.fls (.obs 1 P) ∧ M.tru (.live 1 .pos P) ∧
      ∃ r ∈ pi disjointKeep [], r.head = .obs 1 P ∧ PiAtom.coll 2 P ∉ r.pos := by
  obtain ⟨hrefl, _, _, hdisj, _⟩ := disjointPair_laws
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi disjointKeep []).any (fun r => decide (r.head = .obs 1 P)) = true by decide)
  have hh1 : r.head = .obs 1 P := of_decide_eq_true hh
  refine ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).2.1 (by decide),
    (hM.of_wfsValue _).1 (by decide), r, hr, hh1, ?_⟩
  exact pi_mt4_local_non_obstruction hrefl hdisj one_mem two_mem disjointKeep_disjoint hr hh1

/-! ## MT-4 (3): selective survival -/

/-- `+P` and `+(P → C)` on boundary `1`, and `+P` on boundary `2`. -/
def survive₀ : State Nat :=
  mkState disjointPair [⟨1, .pos, P, 0⟩, ⟨1, .pos, .imp P C, 0⟩, ⟨2, .pos, P, 0⟩] [] []

/-- `Σ₁` adds `-P` on boundary `2`. -/
def surviveExtra : List (Observation Nat) := [⟨2, .neg, P, 0⟩]

/-- The item of `-P` belongs to a universe that holds `P`. -/
theorem surviveExtra_items {σ : State Nat} (h : memB P (univ σ []) = true) :
    ∀ o ∈ surviveExtra, o.item.canon ∈ univ σ [] := fun o ho => by
  rw [List.mem_singleton.mp ho]
  exact memB_iff.mp h

theorem survive_checked :
    (evalPi survive₀ []).isOk = true ∧ (evalPi (survive₀.addObs surviveExtra) []).isOk = true := by
  decide

/-- `Σ₁` has a `Collision` on `(2, P)`, which obstructs `(⊤_B, P)`; `C` on `1` stays `Live`. -/
theorem survive_values :
    [.coll 2 P, .obs 0 P, .live 1 .pos C].map (wfsValue (pi (survive₀.addObs surviveExtra) [])) =
      [.tt, .tt, .tt] := by
  decide

/-- The rules of `Π(Σ₀)` whose heads lie on boundary `1`, none of whose non-empty sub-boundaries
lies at or below `2`. -/
def survivePi : Program (PiAtom Nat) := (pi survive₀ []).filter fun r => r.head.bnd == 1

/-- **Non-vacuity of `pi_mt4_selective_survival_closed`.** `Σ₀` is collision-free, `Σ₁` adds
`-P` on `2`, which collides there and obstructs `⊤_B`, and `live(1, +, C)`, derived by Scoped Cut on
`1` from rules whose heads lie on `1`, is true for `Σ₀` and stays true for `Σ₁`. -/
theorem nonvacuous_selective_survival {M₀ M₁ : Interp (PiAtom Nat)}
    (hM₀ : IsWFM (pi survive₀ []) M₀) (hM₁ : IsWFM (pi (survive₀.addObs surviveExtra) []) M₁) :
    M₁.tru (.coll 2 P) ∧ M₁.tru (.obs 0 P) ∧ M₀.tru (.live 1 .pos C) ∧
      M₁.tru (.live 1 .pos C) := by
  obtain ⟨_, htrans, hmeet, _, _⟩ := disjointPair_laws
  have hwit : survive₀.alg.WitnessedBelow 2 := fun _ _ _ h => nomatch h
  have hcw : survive₀.alg.CoversWitnessed := fun _ _ _ h => nomatch h
  have hclear : survive₀.alg.Clear 2 1 := by
    unfold BoundaryAlgebra.Clear
    decide
  have hx : Derivable survivePi [] (.live 1 .pos C) :=
    mem_gamma.mp (memB_iff.mp
      (show memB (PiAtom.live 1 .pos C) (gamma survivePi []) = true by decide))
  have h := pi_mt4_selective_survival_closed (σ := survive₀) htrans hmeet hwit hcw two_mem
    (noThm_chained rfl) (by decide)
    (surviveExtra_items (by decide)) (by decide) (by decide) (by decide) (by decide) hM₀
    (coll_false_of_check hM₀ (by decide)) hM₁ (π := survivePi)
    (fun r hr => (List.mem_filter.mp hr).1)
    (fun r hr => by
      have h1 : r.head.bnd = 1 := Nat.eq_of_beq_eq_true (List.mem_filter.mp hr).2
      rw [h1]
      exact hclear)
    hx
  exact ⟨(hM₁.of_wfsValue _).1 (by decide), (hM₁.of_wfsValue _).1 (by decide), h.1, h.2⟩

/-! ### When the repeated observation reorders the universe -/

/-- The observations of `survive₀` in another order: `+P` on boundaries `1` and `2`, then `+(P → C)`
on `1`. -/
def reorder₀ : State Nat :=
  mkState disjointPair [⟨1, .pos, P, 0⟩, ⟨2, .pos, P, 0⟩, ⟨1, .pos, .imp P C, 0⟩] [] []

/-- `-P` on `2` repeats the item `P`. `dedupB` keeps the last occurrence of an item, so the roots go
from `[P, P → C, ⊥]` to `[P → C, P, ⊥]`, and `univ` lists the same items in another order. -/
theorem reorder_univ :
    (evalPi reorder₀ []).isOk = true ∧ (evalPi (reorder₀.addObs surviveExtra) []).isOk = true ∧
      roots reorder₀ [] = [P, .imp P C, .bot] ∧
      roots (reorder₀.addObs surviveExtra) [] = [.imp P C, P, .bot] ∧
      univ (reorder₀.addObs surviveExtra) [] ≠ univ reorder₀ [] := by
  decide

/-- The rules of `Π(Σ₀)` whose heads lie on boundary `1`. -/
def reorderPi : Program (PiAtom Nat) := (pi reorder₀ []).filter fun r => r.head.bnd == 1

/-- **Non-vacuity of `pi_mt4_selective_survival_closed` when `univ` reorders.** The same as
`nonvacuous_selective_survival` for `reorder₀`, whose universe `Σ₁` lists in another order
(`reorder_univ`), so that the list equality `univ Σ₁ [] = univ Σ₀ []` fails. -/
theorem nonvacuous_selective_survival_reordered {M₀ M₁ : Interp (PiAtom Nat)}
    (hM₀ : IsWFM (pi reorder₀ []) M₀) (hM₁ : IsWFM (pi (reorder₀.addObs surviveExtra) []) M₁) :
    M₁.tru (.coll 2 P) ∧ M₁.tru (.obs 0 P) ∧ M₀.tru (.live 1 .pos C) ∧
      M₁.tru (.live 1 .pos C) := by
  obtain ⟨_, htrans, hmeet, _, _⟩ := disjointPair_laws
  have hwit : reorder₀.alg.WitnessedBelow 2 := fun _ _ _ h => nomatch h
  have hcw : reorder₀.alg.CoversWitnessed := fun _ _ _ h => nomatch h
  have hclear : reorder₀.alg.Clear 2 1 := by
    unfold BoundaryAlgebra.Clear
    decide
  have hx : Derivable reorderPi [] (.live 1 .pos C) :=
    mem_gamma.mp (memB_iff.mp
      (show memB (PiAtom.live 1 .pos C) (gamma reorderPi []) = true by decide))
  have h := pi_mt4_selective_survival_closed (σ := reorder₀) htrans hmeet hwit hcw two_mem
    (noThm_chained rfl) (by decide)
    (surviveExtra_items (by decide)) (by decide) (by decide) (by decide) (by decide) hM₀
    (coll_false_of_check hM₀ (by decide)) hM₁ (π := reorderPi)
    (fun r hr => (List.mem_filter.mp hr).1)
    (fun r hr => by
      have h1 : r.head.bnd = 1 := Nat.eq_of_beq_eq_true (List.mem_filter.mp hr).2
      rw [h1]
      exact hclear)
    hx
  exact ⟨(hM₁.of_wfsValue _).1 (by decide), (hM₁.of_wfsValue _).1 (by decide), h.1, h.2⟩

/-! ## MT-4 (3) as first stated fails

The first statement of MT-4 (3) asked only that the provenance DAG have no node on a boundary above
`B₂`. Two states refute it; `docs/design-review.md` records them. -/

/-- `0 = ⊤_B`, `1 = B_mid`, `2 = B₁ ⊑ B_mid`, `3 = B₂`, and `4 = B_mid ⊓ B₂`; `B₁` and `B₂` are
disjoint. -/
def upstreamRefines (a b : Nat) : Bool :=
  a == b || b == 0 || (a == 2 && b == 1) || (a == 4 && (b == 1 || b == 3))

def upstreamAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3, 4]
  bot := 99
  declared := fun n => n ≤ 4
  refines := upstreamRefines
  meet := fun a b =>
    if a = b then .overlap a
    else if upstreamRefines a b then .overlap a
    else if upstreamRefines b a then .overlap b
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then .overlap 4
    else .disjoint
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun _ => []

/-- `Σ₀`: `+P` on `B_mid`. -/
def upstream₀ : State Nat := mkState upstreamAlg [⟨1, .pos, P, 0⟩] [] []

/-- **An upstream node that overlaps `B₂`.** `Σ₀` is collision-free and `live(B₁, +, P)` holds by
heredity from `B_mid`, through nodes on `B_mid` and `B₁`, neither above `B₂`. `Σ₁` adds `-P` on
`B₂`; it collides with the inherited `+P` on `B_mid ⊓ B₂`, which obstructs `B_mid`, and
`live(B₁, +, P)` becomes false. -/
theorem upstream_counterexample :
    upstreamAlg.meet 2 3 = .disjoint ∧ upstreamAlg.refines 3 1 = false ∧
      upstreamAlg.refines 3 2 = false ∧ (evalPi upstream₀ []).isOk = true ∧
      collUnsupported (pi upstream₀ []) = true ∧
      wfsValue (pi upstream₀ []) (.live 2 .pos P) = .tt ∧
      wfsValue (pi (upstream₀.addObs [⟨3, .neg, P, 0⟩]) []) (.live 2 .pos P) = .ff := by
  decide

/-- `⊤_B`, and the disjoint boundaries `1 = B₁` and `2 = B₂`; `Dom(⊤_B) = {5}`. -/
def ancestorAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n ≤ 2
  refines := fun a b => a == b || b == 0
  meet := fun a b =>
    if a = b then .overlap a
    else if a = 0 then .overlap b
    else if b = 0 then .overlap a
    else .disjoint
  handles := fun d => if d = 0 then [5] else []
  native := fun _ _ => false
  covers := fun _ => []

/-- `E`. -/
def E : Item Nat := .atom 6 []

/-- `∀(x : ⊤_B ⊓ [E]) R(r: x)`. -/
def allE : Item Nat := .quantC .all 0 (.atom 3 [(4, .bvar 0)]) E

/-- `Σ₀`: `+(P ∨ C)`, `+(P → E)`, `+(C → E)` and `-E` on `⊤_B`, `-∀(x : ⊤_B ⊓ [E]) R(r: x)` on
`B₁`, and `CloseDomain(⊤_B)`. -/
def ancestor₀ : State Nat :=
  mkState ancestorAlg
    [⟨0, .pos, .or P C, 0⟩, ⟨0, .pos, .imp P E, 0⟩, ⟨0, .pos, .imp C E, 0⟩, ⟨0, .neg, E, 0⟩, ⟨1, .neg, allE, 0⟩]
    [] [0]

/-- **A record removed on a common ancestor.** In `Σ₀`, `∨E` grounds `+E` on `⊤_B`, which collides
with `-E`, so `live(⊤_B, -, E)` is false, and `live(B₁, -, ∀…)` holds from its Base node alone.
`Σ₁` adds `-(P ∨ C)` on `B₂`; the collision on `(B₂, P ∨ C)` obstructs `(⊤_B, P ∨ C)`, so `∨E` no
longer fires, `-E` becomes `Live`, `∀` generic grounds `+∀…` on `⊤_B`, heredity carries it onto
`B₁`, and `live(B₁, -, ∀…)` becomes false. `Σ₀` is not collision-free. -/
theorem ancestor_counterexample₀ :
    [.live 1 .neg allE, .coll 0 E, .live 0 .neg E, .record 1 .pos allE].map
      (wfsValue (pi ancestor₀ [])) = [.tt, .tt, .ff, .ff] := by
  decide

theorem ancestor_counterexample₁ :
    [.live 1 .neg allE, .coll 0 E, .live 0 .neg E, .record 1 .pos allE].map
      (wfsValue (pi (ancestor₀.addObs [⟨2, .neg, .or P C, 0⟩]) [])) = [.ff, .ff, .tt, .tt] := by
  decide

theorem ancestor_checked : (evalPi ancestor₀ []).isOk = true := by decide

end ULFormal.Pi.Examples
