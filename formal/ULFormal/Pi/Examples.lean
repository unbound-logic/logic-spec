import ULFormal.AltFixpoint
import ULFormal.Pi.Shape

/-!
# Examples of `Π(Σ)`

Small inquiry states whose programs `pi` builds and whose well-founded models `wfs` computes, both
evaluated by `decide` in Lean's kernel. Names are natural numbers: boundary `0` is `⊤_B`, and the
relations, roles and handles have numbers of their own in each example.

* `symmetric`: two observations that an incompatibility makes exclude each other; the conflict
  reads `Collision` with `Undetermined` authority on both sides (item 14, Reporting).
* `inherited`: opposite records on `⊤_B` and on a sub-boundary collide on the sub-boundary by
  downward heredity, and the collision obstructs the record of `⊤_B` (item 8, Meet Collision).
* `closedAll`: `∀` generic over a closed domain grounds the universal from its instances.
* `alphaVariants`: `+∀(x : D) P(x)` and `-∀(y : D) P(y)` are one item (`formal-lean-sealing`), so
  they collide.
* `ambiguousCut` and `ambiguousUnused`: a Scoped Cut over a pair with an ambiguous meet is an error
  when its `Live` premises hold in `Γ(∅)` (A31, A40) and not otherwise.

The `nonvacuous_*` theorems apply the shape lemmas of `ULFormal.Pi.Shape` to rules of these
programs, so their premises are satisfiable.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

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
def symmetric : State Nat := mkState topOnly [⟨0, .pos, P⟩, ⟨0, .pos, C⟩] [⟨0, P, C⟩] []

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
def inherited : State Nat := mkState threeBounds [⟨0, .pos, P⟩, ⟨1, .neg, P⟩] [] []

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
  mkState threeBounds [⟨0, .pos, .atom 3 [(4, .fvar 5)]⟩, ⟨0, .pos, .atom 3 [(4, .fvar 6)]⟩] [] [0]

theorem closedAll_checked : (evalPi closedAll [allR]).isOk = true := by decide

theorem closedAll_values :
    [.live 0 .pos allR, .live 1 .pos allR].map (wfsValue (pi closedAll [allR])) = [.tt, .tt] := by
  decide

/-! ## Two names for one bound variable -/

/-- `+∀(x : ⊤_B) R(r: x)` and `-∀(y : ⊤_B) R(r: y)` on `⊤_B`. -/
def alphaVariants : State Nat := mkState topOnly [⟨0, .pos, allR⟩, ⟨0, .neg, allR'⟩] [] []

theorem alphaVariants_collide : wfsValue (pi alphaVariants []) (.coll 0 allR) = .tt := by decide

/-! ## Ambiguous meets -/

/-- `+P` on boundary `1` and `+(P → C)` on boundary `2`, whose meet is ambiguous. -/
def ambiguousCut : State Nat := mkState threeBounds [⟨1, .pos, P⟩, ⟨2, .pos, .imp P C⟩] [] []

/-- Whether `evalPi` reports a Scoped Cut over an ambiguous pair, from `b1` to `b2`. -/
def ambiguousAt (b1 b2 : Nat) : Except (PiError Nat) (Program (PiAtom Nat)) → Bool
  | .error (.ambiguousMeet cs) => cs.any fun c => decide (c.b1 = b1) && decide (c.b2 = b2)
  | _ => false

theorem ambiguousCut_error : ambiguousAt 1 2 (evalPi ambiguousCut []) = true := by decide

/-- The same pair with `P → C` only queried: the instance can never fire, so the meet is not
needed. -/
def ambiguousUnused : State Nat := mkState threeBounds [⟨1, .pos, P⟩] [] []

theorem ambiguousUnused_checked : (evalPi ambiguousUnused [.imp P C]).isOk = true := by decide

/-- `threeBounds` with the meet of `1` and `2` placed at `7`, which is not a boundary of `𝔅(Σ)`. -/
def meetElsewhere : BoundaryAlgebra Nat :=
  { threeBounds with
    meet := fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then .overlap 7 else threeBounds.meet a b }

/-- Whether `evalPi` reports a known overlap at a meet outside `𝔅(Σ)`. -/
def meetOutsideB : Except (PiError Nat) (Program (PiAtom Nat)) → Bool
  | .error (.meetOutside _ _ m) => decide (m = 7)
  | _ => false

/-- Such an algebra describes no valid `Σ` and is rejected (A1, A16, A26). -/
theorem meetElsewhere_rejected : meetOutsideB (evalPi (mkState meetElsewhere [] [] []) []) = true := by
  decide

/-! ## Non-vacuity of the shape lemmas -/

/-- A rule of `Π(Σ)` with a negative body, as `piOn_neg` and `piOn_live` describe. -/
theorem nonvacuous_live :
    ∃ r ∈ pi inherited [], r.head = .live 0 .pos P ∧ r.neg = [.obs 0 P] := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi inherited []).any (fun r => decide (r.head = .live 0 .pos P)) = true by decide)
  have hh : r.head = .live 0 .pos P := of_decide_eq_true hh
  exact ⟨r, hr, hh, piOn_live hr hh⟩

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
  exact ⟨r, hr, hh, (piOn_coll hr hh).1⟩

end ULFormal.Pi.Examples
