import ULFormal.Pi.Examples
import ULFormal.Pi.MT6

/-!
# Examples for MT-6 of `Π(Σ)`

Small inquiry states, evaluated by `decide` as in `ULFormal.Pi.Examples`. The counterexample of
MT-6 (3), and `nonvacuous_*` theorems that meet the premises of the MT-6 readings of
`ULFormal.Pi.MT6` with a conclusion that is not empty:

* `observeRetract` and `retractObserve`: `Observe⁺(⊤_B, P, w); Retract(w)` ends with `(⊤_B, P)`
  `Open`, while `Retract(w); Observe⁺(⊤_B, P, w)` leaves it `Grounded` (MT-6 (3)).
* `quarantined`: `+P [gp]`, `-P [gn]` and `+(P → C)` on `⊤_B`, so `(⊤_B, P)` is in `Collision`.
  `rec(⊤_B, +, C)` is false there and present after `Retract(gn)`, and is derivable in `Π⁺` before
  it (MT-6 (1)). In `reinstated`, `Retract(gn)` of it, no opposite record is derivable in `Π⁺`,
  `(⊤_B, P)` is `Grounded` and `+P [gp]` is `Live`, and `live(⊤_B, +, C)` is true through slots
  with no derivable conflict (MT-6 (2)).
* `unconflicted`: `Withdraw` of the incompatibility of `symmetric` makes `live(⊤_B, +, P)`, which
  was undefined, true (MT-6 (1)).
* `coverDropped`: withdrawing the cover `{1, 2} ▷ ⊤_B` makes `{1, 2, 3}` minimal, so the program
  after holds a rule that the program before does not; the record it concludes is still derivable
  in `Π⁺` before (MT-6 (1), the domination case).
* `groundedOnce`: `+P [gP]` alone; after `Retract(gP)` no record of `(⊤_B, P)` is derivable in `Π⁺`
  and `(⊤_B, P)` is `Open` (the particular case of MT-6 (1)).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-! ## Derivability in `Π⁺` read off one evaluation of `gamma` -/

theorem derivable_of_gamma {P : Program (PiAtom Nat)} {x : PiAtom Nat}
    (h : memB x (gamma P []) = true) : Derivable P [] x :=
  mem_gamma.mp (memB_iff.mp h)

theorem not_derivable_of_gamma {P : Program (PiAtom Nat)} {x : PiAtom Nat}
    (h : memB x (gamma P []) = false) : ¬ Derivable P [] x := fun hd => by
  have hm := memB_iff.mpr (mem_gamma.mpr hd)
  rw [h] at hm
  exact Bool.false_ne_true hm

/-- The premise of MT-6 (2) read off one evaluation: no record `(B', -, a)` with `B' ⊑ b` is
derivable in `Π⁺`. -/
theorem noOpposite_of_check {σ : State Nat} {Q : List (Item Nat)} {b : Nat} {a : Item Nat}
    (h : σ.alg.bounds.all (fun b' =>
      !σ.alg.refines b' b || !memB (.record b' .neg a) (gamma (pi σ Q) [])) = true) :
    ∀ b' ∈ σ.alg.bounds, σ.alg.refines b' b = true →
      ¬ Derivable (pi σ Q) [] (.record b' .neg a) := by
  intro b' hb' hr hd
  have hc := List.all_eq_true.mp h b' hb'
  rw [hr, memB_iff.mpr (mem_gamma.mpr hd)] at hc
  exact absurd hc (by decide)

/-- `true` exactly on the atoms that are not `coll` atoms. -/
def notColl : PiAtom Nat → Bool
  | .coll _ _ => false
  | _ => true

/-- When no `coll` atom is derivable in `Π⁺`, every slot is safe in the sense of MT-6 (2). -/
theorem safe_of_check {σ : State Nat} {Q : List (Item Nat)} {π : Program (PiAtom Nat)}
    (h : (gamma (pi σ Q) []).all notColl = true) :
    ∀ r ∈ π, ∀ b a, PiAtom.obs b a ∈ r.neg → ∀ b' ∈ σ.alg.bounds,
      σ.alg.refines b' b = true → ¬ Derivable (pi σ Q) [] (.coll b' a) :=
  fun _ _ _ _ _ _ _ _ hd => Bool.false_ne_true (List.all_eq_true.mp h _ (mem_gamma.mpr hd))

theorem topOnly_refl : topOnly.ReflOn := by
  unfold BoundaryAlgebra.ReflOn
  decide

/-! ## MT-6 (3): Vertical Non-Commutativity -/

/-- No observation on `⊤_B`. -/
def emptyTop : State Nat := mkState topOnly [] [] []

/-- `+P` on `⊤_B`; `Observe⁺` gives it the position `w = 0`, the number of observations of
`emptyTop`. -/
def gP : Observation Nat := ⟨0, .pos, P, 0⟩

/-- `+P [gP]` alone on `⊤_B`. -/
def groundedOnce : State Nat := emptyTop.observe gP

/-- `Observe⁺(⊤_B, P, w); Retract(w)`. -/
def observeRetract : State Nat := groundedOnce.retract 0

/-- `Retract(w); Observe⁺(⊤_B, P, w)`: the first step names no observation and changes nothing. -/
def retractObserve : State Nat := (emptyTop.retract 0).observe gP

theorem observeRetract_checked : (evalPi observeRetract []).isOk = true := by decide

theorem retractObserve_checked : (evalPi retractObserve []).isOk = true := by decide

theorem vertical_values :
    [.record 0 .pos P, .record 0 .neg P, .coll 0 P].map (wfsValue (pi observeRetract [])) =
        [.ff, .ff, .ff] ∧
      [.record 0 .pos P, .record 0 .neg P, .coll 0 P, .live 0 .pos P].map
        (wfsValue (pi retractObserve [])) = [.tt, .ff, .ff, .tt] := by
  decide

/-- `(⊤_B, P)` is `Open` after `Observe⁺; Retract` and `Grounded`, with `+P` `Live`, after
`Retract; Observe⁺`. -/
theorem vertical_readings {M₀ M₁ : Interp (PiAtom Nat)} (hM₀ : IsWFM (pi observeRetract []) M₀)
    (hM₁ : IsWFM (pi retractObserve []) M₁) :
    (M₀.fls (.record 0 .pos P) ∧ M₀.fls (.record 0 .neg P) ∧ M₀.fls (.coll 0 P)) ∧
      (M₁.tru (.record 0 .pos P) ∧ M₁.fls (.record 0 .neg P) ∧ M₁.fls (.coll 0 P) ∧
        M₁.tru (.live 0 .pos P)) :=
  ⟨⟨(hM₀.of_wfsValue _).2.1 (by decide), (hM₀.of_wfsValue _).2.1 (by decide),
      (hM₀.of_wfsValue _).2.1 (by decide)⟩,
    ⟨(hM₁.of_wfsValue _).1 (by decide), (hM₁.of_wfsValue _).2.1 (by decide),
      (hM₁.of_wfsValue _).2.1 (by decide), (hM₁.of_wfsValue _).1 (by decide)⟩⟩

/-- **MT-6 (3).** `Observe⁺(B, A, w); Retract(w)` and `Retract(w); Observe⁺(B, A, w)`, with `w`
the position `Observe⁺` gives the observation, can give an atom different values. -/
theorem pi_mt6_vertical_non_commutative :
    ∃ (σ : State Nat) (o : Observation Nat) (x : PiAtom Nat),
      wfsValue (pi ((σ.observe o).retract σ.observations.length) []) x ≠
        wfsValue (pi ((σ.retract σ.observations.length).observe o) []) x :=
  ⟨emptyTop, gP, .record 0 .pos P, by decide⟩

/-! ## MT-6 (1): Pure Cancellation -/

/-- `+P [gp]`, `-P [gn]` and `+(P → C)` on `⊤_B`; `gn` is at position `1`. -/
def quarantined : State Nat :=
  mkState topOnly [⟨0, .pos, P, 0⟩, ⟨0, .neg, P, 0⟩, ⟨0, .pos, .imp P C, 0⟩] [] []

/-- `Retract(gn)(quarantined)`. -/
def reinstated : State Nat := quarantined.retract 1

theorem quarantined_checked : (evalPi quarantined []).isOk = true := by decide

theorem reinstated_checked : (evalPi reinstated []).isOk = true := by decide

theorem quarantined_values :
    [.coll 0 P, .record 0 .pos P, .record 0 .neg P, .live 0 .pos P, .record 0 .pos C].map
      (wfsValue (pi quarantined [])) = [.tt, .tt, .tt, .ff, .ff] := by
  decide

theorem reinstated_values :
    [.coll 0 P, .record 0 .pos P, .record 0 .neg P, .live 0 .pos P, .record 0 .pos C,
        .live 0 .pos C].map (wfsValue (pi reinstated [])) = [.ff, .tt, .ff, .tt, .tt, .tt] := by
  decide

/-- **Non-vacuity of `pi_mt6_retract_reveal_only`.** `rec(⊤_B, +, C)` is false in `quarantined`
and present after `Retract(gn)`; the theorem gives its derivation in `Π⁺(quarantined)`. The record
is revealed, not created. -/
theorem nonvacuous_retract_reveal_only {M M' : Interp (PiAtom Nat)}
    (hM : IsWFM (pi quarantined []) M) (hM' : IsWFM (pi reinstated []) M') :
    M.fls (.record 0 .pos C) ∧ M'.tru (.record 0 .pos C) ∧
      Derivable (pi quarantined []) [] (.record 0 .pos C) := by
  have ht : M'.tru (.record 0 .pos C) := (hM'.of_wfsValue _).1 (by decide)
  exact ⟨(hM.of_wfsValue _).2.1 (by decide), ht, pi_mt6_retract_reveal_only quarantined 1 hM' ht⟩

/-- `Withdraw(P ⊥ C)(symmetric)`. -/
def unconflicted : State Nat := symmetric.withdraw (.incompatibility 0)

theorem unconflicted_checked : (evalPi unconflicted []).isOk = true := by decide

/-- **Non-vacuity of `pi_mt6_reveal_only` under `Withdraw`.** `live(⊤_B, +, P)` is undefined in
`symmetric` and true after the incompatibility is withdrawn; it is derivable in `Π⁺(symmetric)`. -/
theorem nonvacuous_withdraw_reveal_only {M M' : Interp (PiAtom Nat)}
    (hM : IsWFM (pi symmetric []) M) (hM' : IsWFM (pi unconflicted []) M') :
    (¬ M.tru (.live 0 .pos P) ∧ ¬ M.fls (.live 0 .pos P)) ∧ M'.tru (.live 0 .pos P) ∧
      Derivable (pi symmetric []) [] (.live 0 .pos P) := by
  have ht : M'.tru (.live 0 .pos P) := (hM'.of_wfsValue _).1 (by decide)
  exact ⟨(hM.of_wfsValue _).2.2 (by decide), ht,
    pi_mt6_reveal_only (withdraw_shrinks symmetric (.incompatibility 0)) hM'
      fun hf => hM'.consistent _ ht hf⟩

/-- `⊤_B` and the disjoint cells `1`, `2` and `3` below it, with the witnessed covers
`{1, 2} ▷ ⊤_B` and `{1, 2, 3} ▷ ⊤_B`; the second is not minimal. -/
def coverTriple : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2 || n == 3
  refines := fun a b => a == b || b == 0
  meet := fun a b =>
    if a = b then .overlap a
    else if a = 0 then .overlap b
    else if b = 0 then .overlap a
    else .disjoint
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun b => if b = 0 then [[1, 2], [1, 2, 3]] else []
  witnessed := judgedBy fun b => if b = 0 then [[1, 2], [1, 2, 3]] else []

/-- `+P` on each of the cells `1`, `2` and `3`. -/
def coverState : State Nat :=
  mkState coverTriple [⟨1, .pos, P, 0⟩, ⟨2, .pos, P, 0⟩, ⟨3, .pos, P, 0⟩] [] []

/-- `Withdraw` of the cover `{1, 2} ▷ ⊤_B`. -/
def dropPair : Constraint Nat := .covers fun _ cells => cells != [1, 2]

def coverDropped : State Nat := coverState.withdraw dropPair

theorem coverState_checked : (evalPi coverState []).isOk = true := by decide

theorem coverDropped_checked : (evalPi coverDropped []).isOk = true := by decide

/-- **Non-vacuity of `pi_mt6_withdraw_reveal_only` beyond inclusion of programs.** After
`{1, 2} ▷ ⊤_B` is withdrawn, `{1, 2, 3}` is minimal, and its Cover-Gluing rule for
`rec(⊤_B, +, P)` takes `live(3, +, P)`, which no rule of `Π(coverState)` for that head takes: the
program after is not a sub-program of the program before. The record is still derivable in
`Π⁺(coverState)`, through the minimal sub-cover `{1, 2}`. -/
theorem nonvacuous_cover_withdraw {M' : Interp (PiAtom Nat)} (hM' : IsWFM (pi coverDropped []) M') :
    (∃ r ∈ pi coverDropped [], r.head = .record 0 .pos P ∧ PiAtom.live 3 .pos P ∈ r.pos) ∧
      (∀ r ∈ pi coverState [], r.head = .record 0 .pos P → PiAtom.live 3 .pos P ∉ r.pos) ∧
      M'.tru (.record 0 .pos P) ∧ Derivable (pi coverState []) [] (.record 0 .pos P) := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi coverDropped []).any
        (fun r => decide (r.head = .record 0 .pos P) && memB (.live 3 .pos P) r.pos) = true by
      decide)
  rw [Bool.and_eq_true] at hh
  have hall : (pi coverState []).all
      (fun r => !decide (r.head = .record 0 .pos P) || !memB (.live 3 .pos P) r.pos) = true := by
    decide
  have ht : M'.tru (.record 0 .pos P) := (hM'.of_wfsValue _).1 (by decide)
  refine ⟨⟨r, hr, of_decide_eq_true hh.1, memB_iff.mp hh.2⟩, ?_, ht,
    pi_mt6_withdraw_reveal_only coverState dropPair hM' ht⟩
  intro r hr hh hm
  have hc := List.all_eq_true.mp hall r hr
  rw [decide_eq_true hh, memB_iff.mpr hm] at hc
  exact absurd hc (by decide)

/-- **Non-vacuity of `pi_mt6_open_unless_derivable`, the particular case of MT-6 (1).**
`(⊤_B, P)` is `Grounded` in `groundedOnce` solely via `gP`. After `Retract(gP)`, `P` stays tracked
and no record of `(⊤_B, P)` is derivable in `Π⁺`, so the theorem makes `(⊤_B, P)` `Open`. -/
theorem nonvacuous_retract_open {M M' : Interp (PiAtom Nat)} (hM : IsWFM (pi groundedOnce []) M)
    (hM' : IsWFM (pi observeRetract []) M') :
    M.tru (.record 0 .pos P) ∧ P ∈ univ observeRetract [] ∧
      (∀ p, ¬ Derivable (pi observeRetract []) [] (.record 0 p P)) ∧
      (M'.fls (.coll 0 P) ∧ M'.fls (.record 0 .pos P) ∧ M'.fls (.record 0 .neg P)) := by
  have hno : ∀ p, ¬ Derivable (pi observeRetract []) [] (.record 0 p P) := by
    intro p
    cases p <;> exact not_derivable_of_gamma (by decide)
  refine ⟨(hM.of_wfsValue _).1 (by decide), memB_iff.mp (by decide), hno, ?_⟩
  rcases pi_mt6_open_unless_derivable hM' 0 P with ⟨p, hp⟩ | h
  · exact absurd hp (hno p)
  · exact h

/-! ## MT-6 (2): Quarantine Reinstatement -/

/-- **Non-vacuity of `pi_mt6_reinstatement`.** `(⊤_B, P)` is in `Collision` in `quarantined`. In
`reinstated = Retract(gn)(quarantined)` no record `(B', -, P)` with `B' ⊑ ⊤_B` is derivable in
`Π⁺`, and the theorem makes `(⊤_B, P)` `Grounded` and `+P [gp]` `Live`. -/
theorem nonvacuous_reinstatement {M M' : Interp (PiAtom Nat)} (hM : IsWFM (pi quarantined []) M)
    (hM' : IsWFM (pi reinstated []) M') :
    (M.tru (.coll 0 P) ∧ M.fls (.live 0 .pos P)) ∧
      (∀ b' ∈ reinstated.alg.bounds, reinstated.alg.refines b' 0 = true →
        ¬ Derivable (pi reinstated []) [] (.record b' .neg P)) ∧
      M'.tru (.record 0 .pos P) ∧ M'.fls (.record 0 .neg P) ∧ M'.fls (.coll 0 P) ∧
        M'.tru (.live 0 .pos P) := by
  have hno : ∀ b' ∈ reinstated.alg.bounds, reinstated.alg.refines b' 0 = true →
      ¬ Derivable (pi reinstated []) [] (.record b' .neg P) :=
    noOpposite_of_check (by decide)
  exact ⟨⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).2.1 (by decide)⟩, hno,
    pi_mt6_reinstatement (o := gP) hM' topOnly_refl (List.mem_cons_self ..) rfl
      (List.mem_cons_self ..) hno⟩

/-- **Non-vacuity of `pi_mt6_true_through_safe_slots`.** No `coll` atom is derivable in
`Π⁺(reinstated)`, so every slot of `Π(reinstated)` is safe, and `live(⊤_B, +, C)`, derived from
`+P [gp]` and `+(P → C)`, is true. -/
theorem nonvacuous_true_through_safe_slots {M' : Interp (PiAtom Nat)}
    (hM' : IsWFM (pi reinstated []) M') :
    Derivable (pi reinstated []) [] (.live 0 .pos C) ∧ M'.tru (.live 0 .pos C) := by
  have hx : Derivable (pi reinstated []) [] (.live 0 .pos C) := derivable_of_gamma (by decide)
  exact ⟨hx, pi_mt6_true_through_safe_slots hM' (fun _ hr => hr)
    (safe_of_check (σ := reinstated) (Q := []) (by decide)) hx⟩

end ULFormal.Pi.Examples
