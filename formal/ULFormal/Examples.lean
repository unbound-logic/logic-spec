import ULFormal.MT1

/-!
# Examples and non-vacuity witnesses

Small programs whose well-founded models are computed by `decide`, which evaluates `wfs` in Lean's
kernel. Each theorem of `ULFormal.MT1` that has a premise is applied here to a program that
satisfies the premise non-trivially (the `nonvacuous_*` theorems), so the premise is not
unsatisfiable; and `evenLoop_negated_atom_not_false` shows that the premise of part 3 can fail.
-/

namespace ULFormal.Examples

/-- Atoms of the examples. -/
inductive Atom where
  | p
  | q
  | r
  | s
  deriving DecidableEq, Repr

open Atom

variable {α : Type} [DecidableEq α]

/-- Decides, by evaluation, that every atom under `not` in `P` is false in the alternating
fixpoint. -/
def negatedFalseB (P : Program α) : Bool := P.all fun r => r.neg.all fun b => !memB b (wfs P).2

theorem negated_false_of_check {P : Program α} {M : Interp α} (hM : IsWFM P M)
    (h : negatedFalseB P = true) : ∀ r ∈ P, ∀ b ∈ r.neg, M.fls b := by
  rw [hM.eq_wfsInterp]
  intro r hr b hb
  exact not_mem_of_not_memB (List.all_eq_true.mp (List.all_eq_true.mp h r hr) b hb)

theorem not_derivable_of_check {P : Program α} {a : α} (h : memB a (leastModel P) = false) :
    ¬ Derivable P [] a :=
  fun hd => memB_false.mp h (mem_leastModel.mpr hd)

/-! ## Loops through negation: undefined atoms -/

/-- `p ← not q`, `q ← not p`. -/
def evenLoop : Program Atom := [⟨p, [], [q]⟩, ⟨q, [], [p]⟩]

theorem evenLoop_values : [p, q].map (wfsValue evenLoop) = [.undef, .undef] := by decide

/-- An even loop through negation leaves both atoms undefined. -/
theorem evenLoop_undefined {M : Interp Atom} (hM : IsWFM evenLoop M) :
    (¬ M.tru p ∧ ¬ M.fls p) ∧ (¬ M.tru q ∧ ¬ M.fls q) :=
  ⟨(hM.of_wfsValue p).2.2 (by decide), (hM.of_wfsValue q).2.2 (by decide)⟩

/-- The premise of MT-1 (3) fails for the even loop: `q` occurs under `not` and is not false. -/
theorem evenLoop_negated_atom_not_false {M : Interp Atom} (hM : IsWFM evenLoop M) :
    ¬ ∀ r ∈ evenLoop, ∀ b ∈ r.neg, M.fls b :=
  fun h => (evenLoop_undefined hM).2.2 (h ⟨p, [], [q]⟩ (List.mem_cons.mpr (Or.inl rfl)) q
    (List.mem_singleton.mpr rfl))

/-- `p ← not p`. -/
def oddLoop : Program Atom := [⟨p, [], [p]⟩]

theorem oddLoop_undefined {M : Interp Atom} (hM : IsWFM oddLoop M) : ¬ M.tru p ∧ ¬ M.fls p :=
  (hM.of_wfsValue p).2.2 (by decide)

/-! ## MT-1 (2): positive loops are false -/

/-- `p ← q`, `q ← p`. -/
def positiveLoop : Program Atom := [⟨p, [q], []⟩, ⟨q, [p], []⟩]

theorem positiveLoop_selfSupported : SelfSupported positiveLoop fun x => x = p ∨ x = q := by
  intro _ _ r hr _
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨q, List.mem_singleton.mpr rfl, Or.inr rfl⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨p, List.mem_singleton.mpr rfl, Or.inl rfl⟩
  nomatch hr

/-- **Non-vacuity of `mt1_cycle_false` and `mt1_unfounded_false`.** `{p, q}` supports itself only
through the cycle, so both atoms are false. -/
theorem nonvacuous_cycle_false {M : Interp Atom} (hM : IsWFM positiveLoop M) :
    M.fls p ∧ M.fls q :=
  ⟨mt1_cycle_false hM positiveLoop_selfSupported p (Or.inl rfl),
    mt1_cycle_false hM positiveLoop_selfSupported q (Or.inr rfl)⟩

theorem positiveLoop_values : [p, q].map (wfsValue positiveLoop) = [.ff, .ff] := by decide

/-- `p ← q`, `q ← p`, `r ← not p`. -/
def guardedLoop : Program Atom := [⟨p, [q], []⟩, ⟨q, [p], []⟩, ⟨r, [], [p]⟩]

/-- **Non-vacuity of `mt1_underivable_false`.** `p` has no derivation even with `not` ignored, so it
is false; `r`, which needs `not p`, is then true. -/
theorem nonvacuous_underivable_false {M : Interp Atom} (hM : IsWFM guardedLoop M) :
    M.fls p ∧ M.fls q ∧ M.tru r :=
  ⟨mt1_underivable_false hM (not_derivable_of_check (by decide)),
    mt1_underivable_false hM (not_derivable_of_check (by decide)),
    (hM.of_wfsValue r).1 (by decide)⟩

/-- `r`, `p ← not r`. -/
def blocked : Program Atom := [⟨r, [], []⟩, ⟨p, [], [r]⟩]

/-- **Non-vacuity of `mt1_unsupported_false`.** The only rule for `p` needs `not r`, and `r` is
true. -/
theorem nonvacuous_unsupported_false {M : Interp Atom} (hM : IsWFM blocked M) : M.fls p := by
  have hr : M.tru r := (hM.of_wfsValue r).1 (by decide)
  refine mt1_unsupported_false hM fun rule hrule hh => ?_
  rcases List.mem_cons.mp hrule with rfl | hrule
  · nomatch hh
  rcases List.mem_cons.mp hrule with rfl | hrule
  · exact Or.inr ⟨r, List.mem_singleton.mpr rfl, hr⟩
  nomatch hrule

/-! ## MT-1 (3): two-valued models and least models -/

/-- A definite program: `p`, `q ← p`, `r ← q, s`, `s ← r`. -/
def definite : Program Atom := [⟨p, [], []⟩, ⟨q, [p], []⟩, ⟨r, [q, s], []⟩, ⟨s, [r], []⟩]

theorem definite_leastModel :
    [p, q, r, s].map (fun a => memB a (leastModel definite)) = [true, true, false, false] := by
  decide

/-- A definite program's well-founded model is two-valued and equals its least model. -/
theorem definite_wfm_is_leastModel {M : Interp Atom} (hM : IsWFM definite M) :
    M.TwoValued ∧ ∀ a, M.tru a ↔ a ∈ leastModel definite :=
  have h := mt1_negated_atoms_false hM (negated_false_of_check hM (by decide))
  ⟨h.1, h.2.1⟩

/-- `p ← not q`, `r ← p`, `q ← s`; `s` has no rule. -/
def stratified : Program Atom := [⟨p, [], [q]⟩, ⟨r, [p], []⟩, ⟨q, [s], []⟩]

/-- **Non-vacuity of `mt1_negated_atoms_false`.** `stratified` has a negative literal, and its
negated atom `q` is false in the well-founded model; so the model is two-valued and equals the
least model `{p, r}` of `p`, `r ← p`, `q ← s`. -/
theorem nonvacuous_negated_atoms_false {M : Interp Atom} (hM : IsWFM stratified M) :
    (∃ rule ∈ stratified, rule.neg ≠ []) ∧ (∀ rule ∈ stratified, ∀ b ∈ rule.neg, M.fls b) ∧
      M.TwoValued ∧ M.tru p ∧ M.tru r ∧ M.fls q ∧ M.fls s := by
  have hneg := negated_false_of_check hM (by decide)
  obtain ⟨htwo, htru, hfls⟩ := mt1_negated_atoms_false hM hneg
  refine ⟨⟨⟨p, [], [q]⟩, List.mem_cons.mpr (Or.inl rfl), fun h => nomatch h⟩, hneg, htwo,
    (htru p).mpr ?_, (htru r).mpr ?_, (hfls q).mpr ?_, (hfls s).mpr ?_⟩
  · exact memB_iff.mp (by decide)
  · exact memB_iff.mp (by decide)
  · exact memB_false.mp (by decide)
  · exact memB_false.mp (by decide)

/-- **Non-vacuity of `mt1_negated_atoms_unsupported`.** The only rule for the negated atom `q` is
`q ← s`, and `s`, which has no rule, is false. -/
theorem nonvacuous_negated_atoms_unsupported {M : Interp Atom} (hM : IsWFM stratified M) :
    ∀ rule ∈ stratified, ∀ b ∈ rule.neg, M.fls b := by
  have hs : M.fls s := mt1_unsupported_false hM fun rule hrule hh => by
    rcases List.mem_cons.mp hrule with rfl | hrule
    · nomatch hh
    rcases List.mem_cons.mp hrule with rfl | hrule
    · nomatch hh
    rcases List.mem_cons.mp hrule with rfl | hrule
    · nomatch hh
    nomatch hrule
  refine (mt1_negated_atoms_unsupported hM fun rule hrule b hb rule' hrule' hh => ?_).1
  rcases List.mem_cons.mp hrule with rfl | hrule
  · rcases List.mem_singleton.mp hb with rfl
    rcases List.mem_cons.mp hrule' with rfl | hrule'
    · nomatch hh
    rcases List.mem_cons.mp hrule' with rfl | hrule'
    · nomatch hh
    rcases List.mem_cons.mp hrule' with rfl | hrule'
    · exact ⟨s, List.mem_singleton.mpr rfl, hs⟩
    nomatch hrule'
  rcases List.mem_cons.mp hrule with rfl | hrule
  · nomatch hb
  rcases List.mem_cons.mp hrule with rfl | hrule
  · nomatch hb
  nomatch hrule

end ULFormal.Examples
