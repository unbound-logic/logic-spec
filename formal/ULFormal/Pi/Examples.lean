import ULFormal.AltFixpoint
import ULFormal.Pi.MT1
import ULFormal.Pi.Facts

/-!
# Examples of `Π(Σ)`

Small inquiry states whose programs `pi` builds and whose well-founded models `wfs` computes, both
evaluated by `decide` in Lean's kernel. Names are natural numbers: boundary `0` is `⊤_B`, and the
relations, roles and handles have numbers of their own in each instance.

* `symmetric`: two observations that an incompatibility makes exclude each other; the conflict
  reads `Collision` with `Undetermined` authority on both sides (item 14, Reporting).
* `inherited`: opposite records on `⊤_B` and on a sub-boundary collide on the sub-boundary by
  downward heredity, and the collision obstructs the record of `⊤_B` (item 8, Meet Collision).
* `closedAll`: `∀` generic over a closed domain grounds the universal from its instances.
* `alphaVariants`: `+∀(x : D) P(x)` and `-∀(y : D) P(y)` are one item ([[lean-binder-encoding]]), so
  they collide.
* `ambiguousCut` and `ambiguousUnused`: a Scoped Cut over a pair with an ambiguous meet is an error
  when its `Live` premises hold in `Γ(∅)` (reading-ambiguous-meet-error and reading-cut-needs-ambiguous-meet) and not otherwise.

The `nonvacuous_*` theorems apply the shape lemmas of `ULFormal.Pi.Shape` to rules of these
programs, so their premises are satisfiable, and meet the premises of the MT-1 readings of
`ULFormal.Pi.MT1`:

* `cycle`: `+(P → C)` and `+(C → P)` alone support `P` and `C` only through each other, so their
  records are false (MT-1 (2)).
* `closedAll` has no `coll` atom true or undefined, so its model is two-valued and every `obs`
  atom is false (MT-1 (3)); `symmetric` shows the premise is needed, with `coll(⊤_B, P)` and
  `live(⊤_B, +, P)` undefined.
* `vacuous`: `∀(x : 1) R(r: x)` over the closed boundary `1`, whose `Dom` is empty, is grounded by
  a rule with no premise, from the closure alone (`ULFormal.Pi.Facts`).
* `slotVacuous`: the same universal, with no closure of `1` but a slot closure of the universal, is
  grounded the same way, from the slot closure alone (`nonvacuous_premise_free_slot`).
* `bottomSlot`: a slot closure listed for `⊥_B` grounds nothing, since item 14's side condition
  `D ≠ ⊥_B` guards it too (`bottom_slot_grounds_nothing`; reading-bottom-closure-ignored).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

/-- Item 5's judgment that takes exactly the listed covers of each boundary as witnessed, in any
order of their cells, so that every listed cover is judged witnessed (`unwitnessedCover`). -/
def judgedBy (covers : Nat → List (List Nat)) (b : Nat) (cells : List Nat) : Bool :=
  (covers b).any fun c => subB c cells && subB cells c

/-- One boundary, `⊤_B`, with no handle. -/
def topOnly : BoundaryAlgebra Nat where
  bounds := [0]
  bot := 99
  declared := fun n => n == 0
  refines := fun a b => a == b
  meet := fun a b => if a = b then .overlap a else .unknown
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun _ => []

/-- `⊤_B` and the boundaries `1` and `2` below it, whose meet is ambiguous; `Dom(⊤_B)` is
`{5, 6}`. -/
def threeBounds : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
  refines := fun a b => a == b || b == 0
  meet := fun a b =>
    if a = b then .overlap a
    else if a = 0 then .overlap b
    else if b = 0 then .overlap a
    else .ambiguous
  handles := fun d => if d = 0 then [5, 6] else []
  native := fun _ _ => false
  covers := fun _ => []

/-- The nullary atoms `P` and `C`. -/
def P : Item Nat := .atom 1 []
def C : Item Nat := .atom 2 []

/-- `∀(x : ⊤_B) R(r: x)`. -/
def allR : Item Nat := .quant .all 0 (.atom 3 [(4, .bvar 0)])

/-- `∀(y : ⊤_B) R(r: y)`: the same item as `allR`, since a binder keeps no name. -/
def allR' : Item Nat := .quant .all 0 (.atom 3 [(4, .bvar 0)])

theorem allR'_eq : allR' = allR := rfl

/-- A state with no closure, history or collapse. -/
def mkState (alg : BoundaryAlgebra Nat) (obs : List (Observation Nat))
    (inc : List (Incompatibility Nat)) (closed : List Nat) : State Nat where
  alg := alg
  observations := obs
  incompatibilities := inc
  collapses := []
  closed := closed
  history := []

/-! ## A symmetric conflict -/

/-- `+P` and `+C` on `⊤_B` with `P ⊥ C`. -/
def symmetric : State Nat := mkState topOnly [⟨0, .pos, P, 0⟩, ⟨0, .pos, C, 0⟩] [⟨0, P, C⟩] []

theorem symmetric_checked : (evalPi symmetric []).isOk = true := by decide

theorem symmetric_values :
    [.record 0 .pos P, .live 0 .pos P, .record 0 .neg P, .coll 0 P, .obs 0 P].map
      (wfsValue (pi symmetric [])) = [.tt, .undef, .undef, .undef, .undef] := by
  decide

/-- The record of `+P` is present, its authority `Undetermined`, and `(⊤_B, P)` in `Collision`
since `coll(⊤_B, P)` is undefined. -/
theorem symmetric_undetermined {M : Interp (PiAtom Nat)} (hM : IsWFM (pi symmetric []) M) :
    M.tru (.record 0 .pos P) ∧ (¬ M.tru (.live 0 .pos P) ∧ ¬ M.fls (.live 0 .pos P)) ∧
      ¬ M.fls (.coll 0 P) :=
  ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).2.2 (by decide),
    ((hM.of_wfsValue _).2.2 (by decide)).2⟩

/-! ## Downward heredity obstructs upward -/

/-- `+P` on `⊤_B` and `-P` on boundary `1 ⊑ ⊤_B`. -/
def inherited : State Nat := mkState threeBounds [⟨0, .pos, P, 0⟩, ⟨1, .neg, P, 0⟩] [] []

theorem inherited_checked : (evalPi inherited []).isOk = true := by decide

theorem inherited_values :
    [.coll 1 P, .coll 0 P, .obs 0 P, .record 0 .pos P, .live 0 .pos P, .live 2 .pos P].map
      (wfsValue (pi inherited [])) = [.tt, .ff, .tt, .tt, .ff, .ff] := by
  decide

/-- The record of `+P` on `⊤_B` is present and `Quarantined`, obstructed by the collision on the
sub-boundary `1`; the record it passes down to boundary `2` is quarantined as well. -/
theorem inherited_quarantined {M : Interp (PiAtom Nat)} (hM : IsWFM (pi inherited []) M) :
    M.tru (.coll 1 P) ∧ M.tru (.record 0 .pos P) ∧ M.fls (.live 0 .pos P) :=
  ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).1 (by decide),
    (hM.of_wfsValue _).2.1 (by decide)⟩

/-! ## `∀` generic over a closed domain -/

/-- `+R(r: 5)` and `+R(r: 6)` on `⊤_B`, `CloseDomain(⊤_B)`, and the query `∀(x : ⊤_B) R(r: x)`. -/
def closedAll : State Nat :=
  mkState threeBounds [⟨0, .pos, .atom 3 [(4, .fvar 5)], 0⟩, ⟨0, .pos, .atom 3 [(4, .fvar 6)], 1⟩] [] [0]

theorem closedAll_checked : (evalPi closedAll [allR]).isOk = true := by decide

theorem closedAll_values :
    [.live 0 .pos allR, .live 1 .pos allR].map (wfsValue (pi closedAll [allR])) = [.tt, .tt] := by
  decide

/-! ## Two names for one bound variable -/

/-- `+∀(x : ⊤_B) R(r: x)` and `-∀(y : ⊤_B) R(r: y)` on `⊤_B`. -/
def alphaVariants : State Nat := mkState topOnly [⟨0, .pos, allR, 0⟩, ⟨0, .neg, allR', 0⟩] [] []

theorem alphaVariants_collide : wfsValue (pi alphaVariants []) (.coll 0 allR) = .tt := by decide

/-! ## Ambiguous meets -/

/-- `+P` on boundary `1` and `+(P → C)` on boundary `2`, whose meet is ambiguous. -/
def ambiguousCut : State Nat := mkState threeBounds [⟨1, .pos, P, 0⟩, ⟨2, .pos, .imp P C, 0⟩] [] []

/-- Whether `evalPi` reports a Scoped Cut over an ambiguous pair, from `b1` to `b2`. -/
def ambiguousAt (b1 b2 : Nat) : Except (PiError Nat) (Program (PiAtom Nat)) → Bool
  | .error (.ambiguousMeet cs) => cs.any fun c => decide (c.b1 = b1) && decide (c.b2 = b2)
  | _ => false

theorem ambiguousCut_error : ambiguousAt 1 2 (evalPi ambiguousCut []) = true := by decide

/-- The same pair with `P → C` only queried: the instance can never fire, so the meet is not
needed. -/
def ambiguousUnused : State Nat := mkState threeBounds [⟨1, .pos, P, 0⟩] [] []

theorem ambiguousUnused_checked : (evalPi ambiguousUnused [.imp P C]).isOk = true := by decide

/-- `threeBounds` with the meet of `1` and `2` placed at `7`, which is not a boundary of `𝔅(Σ)`. -/
def meetElsewhere : BoundaryAlgebra Nat :=
  { threeBounds with
    meet := fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then .overlap 7 else threeBounds.meet a b }

/-- Whether `evalPi` reports a known overlap at a meet outside `𝔅(Σ)`. -/
def meetOutsideB : Except (PiError Nat) (Program (PiAtom Nat)) → Bool
  | .error (.meetOutside _ _ m) => decide (m = 7)
  | _ => false

/-- Such an algebra describes no valid `Σ` and is rejected (reading-top-in-boundary-set, reading-invalid-states-rejected and reading-overlap-from-meet-status). -/
theorem meetElsewhere_rejected : meetOutsideB (evalPi (mkState meetElsewhere [] [] []) []) = true := by
  decide

/-! ## Non-vacuity of the shape lemmas -/

/-- A rule of `Π(Σ)` with a negative body, as `piOn_neg` and `piOn_live` describe. -/
theorem nonvacuous_live :
    ∃ r ∈ pi inherited [], r.head = .live 0 .pos P ∧ r.neg = [.obs 0 P] := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi inherited []).any (fun r => decide (r.head = .live 0 .pos P)) = true by decide)
  have hh : r.head = .live 0 .pos P := of_decide_eq_true hh
  exact ⟨r, hr, hh, piOn_live (pi_sub hr) hh⟩

/-- An `obs` rule from a proper sub-boundary, as `piOn_obs` describes. -/
theorem nonvacuous_obs :
    ∃ r ∈ pi inherited [], r.head = .obs 0 P ∧ r.pos = [.coll 1 P] := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi inherited []).any
        (fun r => decide (r.head = .obs 0 P) && decide (r.pos = [.coll 1 P])) = true by decide)
  rw [Bool.and_eq_true] at hh
  exact ⟨r, hr, of_decide_eq_true hh.1, of_decide_eq_true hh.2⟩

/-- A `coll` rule, as `piOn_coll` describes. -/
theorem nonvacuous_coll :
    ∃ r ∈ pi inherited [], r.head = .coll 1 P ∧ r.pos = [.record 1 .pos P, .record 1 .neg P] := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi inherited []).any (fun r => decide (r.head = .coll 1 P)) = true by decide)
  have hh : r.head = .coll 1 P := of_decide_eq_true hh
  exact ⟨r, hr, hh, (piOn_coll (pi_sub hr) hh).1⟩

/-! ## Non-vacuity of the MT-1 readings -/

/-- `+(P → C)` and `+(C → P)` on `⊤_B`, and nothing else. -/
def cycle : State Nat := mkState topOnly [⟨0, .pos, .imp P C, 0⟩, ⟨0, .pos, .imp C P, 0⟩] [] []

theorem cycle_checked : (evalPi cycle []).isOk = true := by decide

/-- The atoms of the cycle. -/
def cycleAtoms : List (PiAtom Nat) := [.record 0 .pos C, .live 0 .pos C, .record 0 .pos P, .live 0 .pos P]

/-- **Non-vacuity of `pi_mt1_cycle_false`.** Every rule for an atom of the cycle has a positive
premise in it, so `rec(⊤_B, +, C)` is false. -/
theorem nonvacuous_pi_cycle_false {M : Interp (PiAtom Nat)} (hM : IsWFM (pi cycle []) M) :
    M.fls (.record 0 .pos C) := by
  have hchk : (pi cycle []).all (fun r => !memB r.head cycleAtoms || r.pos.any (memB · cycleAtoms))
      = true := by decide
  refine pi_mt1_cycle_false hM (A := (· ∈ cycleAtoms)) ?_ _ (by decide)
  intro x hx r hr hh
  have h := List.all_eq_true.mp hchk r hr
  rw [hh, memB_iff.mpr hx, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨y, hy, hy'⟩ := h
  exact ⟨y, hy, memB_iff.mp hy'⟩

/-- **Non-vacuity of `pi_mt1_underivable_false`.** `rec(⊤_B, +, P)` has no derivation from the
facts of `Π(Σ)`. -/
theorem nonvacuous_pi_underivable_false {M : Interp (PiAtom Nat)} (hM : IsWFM (pi cycle []) M) :
    M.fls (.record 0 .pos P) :=
  pi_mt1_underivable_false hM fun hd =>
    memB_false.mp (show memB (PiAtom.record 0 .pos P) (leastModel (pi cycle [])) = false by decide)
      (mem_leastModel.mpr hd)

/-- Whether every rule for a `coll` atom has a premise outside the possibly true atoms of `wfs`. -/
def collUnsupported (P : Program (PiAtom Nat)) : Bool :=
  P.all fun r => match r.head with
    | .coll _ _ => r.pos.any fun x => !memB x (wfs P).2
    | _ => true

theorem coll_false_of_check {P : Program (PiAtom Nat)} {M : Interp (PiAtom Nat)} (hM : IsWFM P M)
    (h : collUnsupported P = true) (b : Nat) (a : Item Nat) : M.fls (.coll b a) := by
  refine mt1_unsupported_false hM fun r hr hh => Or.inl ?_
  have h := List.all_eq_true.mp h r hr
  rw [hh] at h
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp h
  refine ⟨x, hx, ?_⟩
  rw [hM.eq_wfsInterp]
  exact memB_false.mp (Bool.not_eq_true' _ ▸ hx')

set_option maxRecDepth 8192 in
/-- **Non-vacuity of `pi_mt1_collision_free`.** No `coll` atom of `closedAll` is true or
undefined, so its model is two-valued and no `obs` atom is true. -/
theorem nonvacuous_pi_collision_free {M : Interp (PiAtom Nat)} (hM : IsWFM (pi closedAll [allR]) M) :
    M.TwoValued ∧ ∀ b a, M.fls (.obs b a) :=
  have h := pi_mt1_collision_free hM (coll_false_of_check hM (by decide))
  ⟨h.1, h.2.1⟩

/-! ## A premise-free rule from a closed empty domain -/

/-- `∀(x : 1) R(r: x)`: boundary `1` has no handle in `threeBounds`. -/
def allR1 : Item Nat := .quant .all 1 (.atom 3 [(4, .bvar 0)])

/-- `CloseDomain(1)` and the query `∀(x : 1) R(r: x)`, and nothing else. -/
def vacuous : State Nat := mkState threeBounds [] [] [1]

theorem vacuous_checked : (evalPi vacuous [allR1]).isOk = true := by decide

/-- The universal is grounded, and `Live`, on every boundary. -/
theorem vacuous_values :
    [.record 0 .pos allR1, .live 0 .pos allR1, .record 2 .pos allR1].map
      (wfsValue (pi vacuous [allR1])) = [.tt, .tt, .tt] := by
  decide

/-- **Non-vacuity of `piOn_premise_free`.** `Π(Σ)` has a rule with no premise for
`rec(⊤_B, +, ∀(x : 1) R(r: x))`, and it comes from a source of `FactSource`, here `∀` generic over a
closed empty domain: neither a base observation nor a structural axiom. -/
theorem nonvacuous_premise_free :
    ∃ r ∈ pi vacuous [allR1], r.head = .record 0 .pos allR1 ∧ r.pos = [] ∧
      ∃ i : Inst Nat, FactSource vacuous i ∧ (r = i.recRule [] ∨ r = i.liveRule []) := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi vacuous [allR1]).any
        (fun r => decide (r.head = .record 0 .pos allR1) && decide (r.pos = [])) = true by decide)
  rw [Bool.and_eq_true] at hh
  have hp : r.pos = [] := of_decide_eq_true hh.2
  have hcov : ∀ b ∈ vacuous.alg.bounds, [] ∉ vacuous.alg.covers b := fun _ _ h => nomatch h
  obtain ⟨i, hs, _, _, hri⟩ := piOn_premise_free_of_nonVacuous hcov (pi_sub hr) hp
  exact ⟨r, hr, of_decide_eq_true hh.1, hp, i, hs, hri⟩

/-! ## A premise-free rule from a slot closure -/

/-- `CloseSlot(1, ∀(x : 1) R(r: x))` and nothing else: no closure of `1`. -/
def slotVacuous : State Nat := { mkState threeBounds [] [] [] with slotClosed := [(1, allR1)] }

/-- **Non-vacuity of `piOn_premise_free` for a slot closure.** `Π(Σ)` has a rule with no premise
for `rec(⊤_B, +, ∀(x : 1) R(r: x))` with no closure of `1`, and it comes from a source of
`FactSource`, here `∀` generic over an empty domain with a slot closure of the universal. -/
theorem nonvacuous_premise_free_slot :
    ∃ r ∈ pi slotVacuous [allR1], r.head = .record 0 .pos allR1 ∧ r.pos = [] ∧
      ∃ i : Inst Nat, FactSource slotVacuous i ∧ (r = i.recRule [] ∨ r = i.liveRule []) := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi slotVacuous [allR1]).any
        (fun r => decide (r.head = .record 0 .pos allR1) && decide (r.pos = [])) = true by decide)
  rw [Bool.and_eq_true] at hh
  have hp : r.pos = [] := of_decide_eq_true hh.2
  have hcov : ∀ b ∈ slotVacuous.alg.bounds, [] ∉ slotVacuous.alg.covers b := fun _ _ h => nomatch h
  obtain ⟨i, hs, _, _, hri⟩ := piOn_premise_free_of_nonVacuous hcov (pi_sub hr) hp
  exact ⟨r, hr, of_decide_eq_true hh.1, hp, i, hs, hri⟩

/-! ## A slot closure of `⊥_B` grounds nothing -/

/-- `∀(x : ⊥_B) R(r: x)`: `⊥_B` is `99` in `threeBounds`, with no handle. -/
def allBot : Item Nat := .quant .all 99 (.atom 3 [(4, .bvar 0)])

/-- `CloseSlot(⊥_B, ∀(x : ⊥_B) R(r: x))` and nothing else. -/
def bottomSlot : State Nat := { mkState threeBounds [] [] [] with slotClosed := [(99, allBot)] }

/-- Whether an atom is a `+` record of `allBot`, on any boundary. -/
def posRecOfAllBot : PiAtom Nat → Bool
  | .record _ .pos a => decide (a = allBot)
  | _ => false

/-- **A slot closure listed for `⊥_B` is ignored** (reading-bottom-closure-ignored). The side
condition `D ≠ ⊥_B` of item 14 guards the slot closure too, so `Π(Σ)` has no rule with no premise
for a `+` record of `∀(x : ⊥_B) R(r: x)`, on any boundary. -/
theorem bottom_slot_grounds_nothing :
    ∀ r ∈ pi bottomSlot [allBot], ∀ b, r.head = .record b .pos allBot → r.pos ≠ [] := by
  intro r hr b hh hp
  have h : (!(posRecOfAllBot r.head && r.pos.isEmpty)) = true := List.all_eq_true.mp
    (show (pi bottomSlot [allBot]).all (fun r => !(posRecOfAllBot r.head && r.pos.isEmpty)) = true by
      decide) r hr
  have hb : posRecOfAllBot (.record b .pos allBot) = true := by
    show decide (allBot = allBot) = true
    exact decide_eq_true rfl
  rw [hh, hp, hb] at h
  exact absurd h (by decide)

end ULFormal.Pi.Examples
