import ULFormal.ND.Chained

/-!
# A witness for the chaining of admitted derivations

A non-vacuity witness for each theorem of `ND/Chained.lean` with a premise (`nonvacuous_*`): the
theorem applied to a concrete algebra, `Env`, derivation and state that meet every premise, the
derivation evaluated by the kernel's own reduction (`decide +kernel`).

The algebra is that of `crossState` (`ULFormal/Pi/ExamplesThm.lean`): `⊤_B` (`0`) is covered by the
disjoint cells `1` and `2`, and the cover is judged witnessed. The `Env` reads it, with the `Live`
ground `+P` on `1` by the base observation with id `10` and on `2` by the one with id `11`. The
derivation is that of `crossThm`: it grounds `+P` on both cells by those observations, glues them
over `{1, 2} ▷ ⊤_B` and weakens the result onto `1`. Its recorded theorem lies on `1` and has a
premise on the disjoint `2`, which the climb reaches through the cover of `⊤_B`.
-/

namespace ULFormal.ND.ExamplesChained

open ULFormal.Pi ULFormal.ND

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The item `P`. -/
def P : Item Nat := .atom 3 []

/-- `⊤_B` (`0`) and the disjoint cells `1` and `2` below it, with the cover `{1, 2} ▷ ⊤_B` judged
witnessed in either order of its cells. -/
def alg : BoundaryAlgebra Nat where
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
  witnessed := fun b cells => b == 0 && (cells == [1, 2] || cells == [2, 1])

theorem alg_meetIn : alg.MeetIn := BoundaryAlgebra.meetIn_of_check (by decide)

theorem alg_meetBelow : alg.MeetBelow := BoundaryAlgebra.meetBelow_of_check (by decide)

/-- The overlap of the boundary system as the checker reads it (`meetStatus`). -/
def meetS : MeetStatus Nat → MeetS Nat
  | .overlap m => .overlap m
  | .disjoint => .disjoint
  | .unknown => .unknown
  | .ambiguous => .unknown

theorem meetS_overlap {s : MeetStatus Nat} {m : Nat} (h : meetS s = .overlap m) :
    s = .overlap m := by
  cases s with
  | overlap m' =>
    simp only [meetS, MeetS.overlap.injEq] at h
    rw [h]
  | disjoint => simp [meetS] at h
  | unknown => simp [meetS] at h
  | ambiguous => simp [meetS] at h

/-- What the checker reads of `alg`, with the `Live` grounds `+P` on `1` (base id `10`) and on `2`
(base id `11`). -/
def env : Env Nat where
  declared b := memB b alg.bounds
  refines := alg.refines
  meet a b := meetS (alg.meet a b)
  witnessed := alg.witnessed
  admissible _ _ := false
  native _ _ := false
  handle _ := false
  stateHandle _ := false
  live b p a :=
    if p == .pos && a == P then
      if b == 1 then some [10] else if b == 2 then some [11] else none
    else none
  refl _ := .undetermined
  monotone := true
  collisionFree := true

theorem env_reads : env.Reads alg where
  declared _ h := memB_iff.mp h
  refines _ _ h := h
  meet _ _ _ h := meetS_overlap h

/-- `+P` grounded on `1` by id `10` and on `2` by id `11`, glued over `{1, 2} ▷ ⊤_B`, weakened onto
`1`: the derivation of `crossThm`. -/
def deriv : Proof Nat :=
  .weaken (.glue 0 P (.ccons 1 (.liveGround 1 .pos P (some 10))
    (.ccons 2 (.liveGround 2 .pos P (some 11)) .cnil))) 1

/-- What `deriv` concludes: `+P` on `1`, naming both base observations and requiring both grounds. -/
def concl : Concl Nat := ⟨1, .pos, P, [10, 11], [⟨1, .pos, P⟩, ⟨2, .pos, P⟩]⟩

theorem deriv_check : check env .core [] [] deriv = .ok concl := by decide +kernel

theorem deriv_admitted : admitDerivation env .core deriv = .ok concl := by decide +kernel

/-- The derivation uses the cover `{1, 2} ▷ ⊤_B`. -/
theorem deriv_covers : deriv.covers = [(0, [1, 2])] := by decide

/-- **`check_chained` with every premise met.** The conclusion lies on `1`, and its ground on the
disjoint `2` is reached through the cover of `⊤_B`. -/
theorem nonvacuous_check_chained :
    concl.b = 1 ∧ alg.meet 1 2 = .disjoint ∧
      ∃ g ∈ concl.grounds, g.b = 2 ∧ Climb alg deriv.covers concl.b g.b := by
  obtain ⟨-, hg, -⟩ := check_chained env_reads alg_meetIn alg_meetBelow deriv_check
  exact ⟨rfl, by decide, ⟨2, .pos, P⟩, by decide, rfl, hg _ (by decide)⟩

/-- `+P` on `1`, with id `10`. -/
def obsEven : Observation Nat := ⟨1, .pos, P, 10⟩

/-- `+P` on `2`, with id `11`. -/
def obsOdd : Observation Nat := ⟨2, .pos, P, 11⟩

/-- The checker names each observation by its id. -/
theorem bases_named : BasesNamed env id concl [obsEven, obsOdd] := by
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · refine ⟨List.mem_cons_self, fun b p a ids h hi => ?_⟩
    simp only [env] at h
    split at h
    · split at h
      · rename_i hb
        exact (Nat.eq_of_beq_eq_true hb).symm
      · split at h
        · cases h
          exact absurd (List.mem_singleton.mp hi) (by decide)
        · cases h
    · cases h
  · rw [List.mem_singleton.mp ho]
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun b p a ids h hi => ?_⟩
    simp only [env] at h
    split at h
    · split at h
      · cases h
        exact absurd (List.mem_singleton.mp hi) (by decide)
      · split at h
        · rename_i hb
          exact (Nat.eq_of_beq_eq_true hb).symm
        · cases h
    · cases h

/-- The theorem `recordTheorem` records from `deriv`, naming `obsEven` and `obsOdd`. -/
def thm : RecordedTheorem Nat := recordOf concl deriv [obsEven, obsOdd]

/-- **`recordOf_chained` with every premise met.** The theorem lies on `1`, and the record of
`obsOdd`, one of its premises, lies on the disjoint `2`, which the climb reaches. -/
theorem nonvacuous_recordOf_chained :
    thm.b = 1 ∧ alg.meet 1 2 = .disjoint ∧
      ∃ pr ∈ thm.prems, pr.b = 2 ∧ Climb alg thm.covers thm.b pr.b := by
  have h := recordOf_chained env_reads alg_meetIn alg_meetBelow deriv_admitted bases_named
  have hpr : R 2 .pos P.canon ∈ thm.prems :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  exact ⟨rfl, by decide, _, hpr, rfl, h _ hpr⟩

/-- `obsEven`, `obsOdd` and `thm`, on `alg`. -/
def state : State Nat where
  alg := alg
  observations := [obsEven, obsOdd]
  incompatibilities := []
  collapses := []
  closed := []
  history := []
  theorems := [thm]

/-- `evalPi` accepts `state`: its theorem passes `checkState`, the chaining among its checks. -/
theorem state_checked : (evalPi state []).isOk = true := by decide +kernel

/-- **`State.thmChained_of_admitted` with every premise met**: the theorem of `state` was admitted
against `alg`, which the state's algebra keeps. -/
theorem nonvacuous_thmChained_of_admitted : state.ThmChained := by
  refine State.thmChained_of_admitted fun t ht => ?_
  rw [List.mem_singleton.mp ht]
  exact ⟨alg, alg_meetIn, alg_meetBelow,
    ⟨env, .core, deriv, concl, id, env_reads, deriv_admitted, bases_named, rfl⟩,
    ⟨fun _ h => h, fun _ _ _ _ h => h⟩⟩

end ULFormal.ND.ExamplesChained
