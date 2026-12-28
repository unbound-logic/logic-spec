import ULFormal.ND.Chained

/-!
# A witness for the chaining of admitted derivations

Non-vacuity witnesses (`nonvacuous_*`) for `check_chained`, `recordOf_chained` and
`State.thmChained_of_admitted`, the last twice: each theorem applied to a concrete algebra, `Env`,
derivation and state that meet every premise, the derivation evaluated by the kernel's own reduction
(`decide +kernel`). `verify_chained`, `admitDerivation_chained`, `recorded_chained`,
`Climb.covs_sub` and `Climb.mono` are met inside them.

The algebra is that of `crossState` (`ULFormal/Pi/ExamplesThm.lean`): `⊤_B` (`0`) is covered by the
disjoint cells `1` and `2`, and the cover is judged witnessed. The `Env` reads it, with the `Live`
ground `+P` on `1` by the base observation with id `10` and on `2` by the one with id `11`. The
derivation is that of `crossThm`: it grounds `+P` on both cells by those observations, glues them
over `{1, 2} ▷ ⊤_B` and weakens the result onto `1`. Its recorded theorem lies on `1` and has a
premise on the disjoint `2`, which the climb reaches through the cover of `⊤_B`.

The second witness of `State.thmChained_of_admitted` writes the cells of that cover as `2, 1`
(`derivK`) and records the theorem in the kernel's shape, with the base observations by identifier
and the cells of the cover sorted (`thmK`), so the record is not `recordOf`'s. Its state's algebra
has a boundary `3` below `1` besides (`grownAlg`): it keeps `alg`, against which the theorem
was admitted, and is larger.

`recordOf_own` is the record of a derivation that introduces identities of a handle and of variables, and a
reflection.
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

/-- Each of `obsEven` and `obsOdd` is a `Live` entry only on its own slot. -/
theorem obs_live_slot : ∀ o ∈ [obsEven, obsOdd],
    ∀ b p a ids, env.live b p a = some ids → id o.id ∈ ids → o.b = b := by
  intro o ho b p a ids h hi
  simp only [env] at h
  rcases List.mem_cons.mp ho with rfl | ho
  · split at h
    · split at h
      · rename_i hb
        exact (Nat.eq_of_beq_eq_true hb).symm
      · split at h
        · cases h
          exact absurd (List.mem_singleton.mp hi) (by decide)
        · cases h
    · cases h
  · obtain rfl := List.mem_singleton.mp ho
    split at h
    · split at h
      · cases h
        exact absurd (List.mem_singleton.mp hi) (by decide)
      · split at h
        · rename_i hb
          exact (Nat.eq_of_beq_eq_true hb).symm
        · cases h
    · cases h

/-- The checker names each observation by its id. -/
theorem bases_named : BasesNamed env id concl [obsEven, obsOdd] := by
  intro o ho
  refine ⟨?_, obs_live_slot o ho⟩
  rcases List.mem_cons.mp ho with rfl | ho
  · exact List.mem_cons_self
  · rw [List.mem_singleton.mp ho]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The theorem `recordTheorem` records from `deriv`, naming `obsEven` and `obsOdd`. -/
def thm : RecordedTheorem Nat := recordOf env .core concl deriv [obsEven, obsOdd]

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
  exact ⟨alg, alg_meetIn, alg_meetBelow, recordOf_admitted env_reads deriv_admitted bases_named,
    ⟨fun _ h => h, fun _ _ _ _ h => h⟩⟩

/-! ## A record in the kernel's shape, on a larger algebra -/

/-- `deriv` with the cells of its cover written in the other order, `2` before `1`. -/
def derivK : Proof Nat :=
  .weaken (.glue 0 P (.ccons 2 (.liveGround 2 .pos P (some 11))
    (.ccons 1 (.liveGround 1 .pos P (some 10)) .cnil))) 1

/-- What `derivK` concludes: its identifiers and grounds in the order of its cells. -/
def conclK : Concl Nat := ⟨1, .pos, P, [11, 10], [⟨2, .pos, P⟩, ⟨1, .pos, P⟩]⟩

theorem derivK_admitted : admitDerivation env .core derivK = .ok conclK := by decide +kernel

/-- `derivK` uses the cover `{2, 1} ▷ ⊤_B`, its cells unsorted. -/
theorem derivK_covers : derivK.covers = [(0, [2, 1])] := by decide

/-- The checker names each observation by its id. -/
theorem basesK_named : BasesNamed env id conclK [obsEven, obsOdd] := by
  intro o ho
  refine ⟨?_, obs_live_slot o ho⟩
  rcases List.mem_cons.mp ho with rfl | ho
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [List.mem_singleton.mp ho]
    exact List.mem_cons_self

/-- The theorem the kernel records from `derivK`: its base observations by identifier, its grounds
in another order than the conclusion's, and the cells of its cover sorted (`coversUsed`). -/
def thmK : RecordedTheorem Nat :=
  ⟨1, .pos, P, [obsEven, obsOdd], [⟨1, .pos, P⟩, ⟨2, .pos, P⟩], [(0, [1, 2])], []⟩

/-- `thmK` is not the record `recordOf` gives, which keeps the cells as `derivK` writes them. -/
theorem thmK_ne : thmK ≠ recordOf env .core conclK derivK thmK.bases := fun h =>
  absurd (congrArg RecordedTheorem.covers h) (by decide)

/-- `alg` with a boundary `3` below the cell `1`. -/
def grownAlg : BoundaryAlgebra Nat where
  bounds := alg.bounds ++ [3]
  bot := 99
  declared := fun n => alg.declared n || n == 3
  refines := fun a b => alg.refines a b || (a == 3 && b == 1)
  meet := fun a b =>
    if a = b then .overlap a
    else if a = 0 then .overlap b
    else if b = 0 then .overlap a
    else if a = 3 ∧ b = 1 then .overlap 3
    else if a = 1 ∧ b = 3 then .overlap 3
    else .disjoint
  handles := alg.handles
  native := alg.native
  covers := alg.covers
  witnessed := alg.witnessed

/-- `grownAlg` keeps the boundaries of `alg` and the refinements among them. -/
theorem grownAlg_keeps : grownAlg.Keeps alg :=
  ⟨fun _ hb => List.mem_append_left _ hb, fun b _ b' _ h => by
    show (alg.refines b b' || (b == 3 && b' == 1)) = true
    rw [h]
    rfl⟩

/-- `obsEven`, `obsOdd` and `thmK`, on `grownAlg`. -/
def grown : State Nat where
  alg := grownAlg
  observations := [obsEven, obsOdd]
  incompatibilities := []
  collapses := []
  closed := []
  history := []
  theorems := [thmK]

/-- `evalPi` accepts `grown`. -/
theorem grown_checked : (evalPi grown []).isOk = true := by decide +kernel

/-- **`State.thmChained_of_admitted` with a record in the kernel's shape, on a larger algebra.** The
theorem of `grown` was admitted against `alg`, which `grown`'s algebra keeps but is not, and is
not the record `recordOf` gives. -/
theorem nonvacuous_kernel_record_chained :
    grown.alg.bounds ≠ alg.bounds ∧ thmK ≠ recordOf env .core conclK derivK thmK.bases ∧
      grown.ThmChained := by
  refine ⟨fun h => absurd h (by decide), thmK_ne, State.thmChained_of_admitted fun t ht => ?_⟩
  rw [List.mem_singleton.mp ht]
  refine ⟨alg, alg_meetIn, alg_meetBelow,
    ⟨env, .core, derivK, conclK, id, env_reads, derivK_admitted, basesK_named, rfl, ?_, ?_⟩,
    grownAlg_keeps⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · rw [List.mem_singleton.mp hg]
      exact ⟨_, List.mem_cons_self, rfl⟩
  · rw [derivK_covers]
    intro cv hcv
    rw [List.mem_singleton.mp hcv]
    refine ⟨[1, 2], List.mem_singleton.mpr rfl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_singleton.mp hx]
      exact List.mem_cons_self

/-! ## What a derivation introduces -/

/-- `env` with the handle `20` in every domain, where the reflection of `+P` on `1` at stage `0` has no value
that holds. -/
def envOwn : Env Nat :=
  { env with admissible := fun _ h => h == 20, handle := fun h => h == 20, refl := fun _ => .value false }

/-- `Refl(1 ⊩+ P)` at stage `0`. -/
def reflP : Item Nat := .refl 0 (some 0) 1 (.pol .pos) P

/-- `t ≈₀ t`. -/
def same (t : Term Nat) : Item Nat := .equiv 0 t t

/-- A derivation of `(∀(x : 1) x ≈₀ x) ∧ 20 ≈₀ 20 ∧ ¬Refl(1 ⊩+ P)`. It opens `∃(x : 2) x ≈₀ x` with the
variable `8`, takes `20 ≈₀ 20 ∧ 8 ≈₀ 8`, and keeps the left side. -/
def derivOwn : Proof Nat :=
  .andI (.andI (.allI 0 1 7 (same (.bvar 0)) none none (.eqRefl 0 7))
    (.exE (.exI 20 2 (same (.bvar 0)) none (.eqRefl 0 20)) 8 9 none
      (.andE (.andI (.eqRefl 0 20) (.eqRefl 0 8)) .left)))
    (.flipI (.reflI 0 reflP))

/-- What `derivOwn` concludes. It requires no ground and names no observation. -/
def conclOwn : Concl Nat :=
  ⟨0, .pos, .and (.and (.quant .all 1 (same (.bvar 0))) (same (.fvar 20))) (.flip reflP), [], []⟩

theorem derivOwn_admitted : admitDerivation envOwn .core derivOwn = .ok conclOwn := by decide +kernel

/-- **What a recorded theorem keeps of its derivation.** The theorem of `derivOwn` requires nothing, and it
names what its proof introduced: the identity of the variable of `∀I` with its domain `1`, that of `20`, that of
the variable of `∃E` with the domain `2` that the existential has, and the reflection with the polarity of its
value. -/
theorem recordOf_own :
    (recordOf envOwn .core conclOwn derivOwn []).grounds = [] ∧
      (recordOf envOwn .core conclOwn derivOwn []).own =
        [.over 0 1, .ground ⟨0, .pos, same (.fvar 20)⟩, .ground ⟨0, .pos, same (.fvar 20)⟩, .over 0 2,
          .ground ⟨0, .neg, reflP⟩] :=
  ⟨rfl, rfl⟩

end ULFormal.ND.ExamplesChained
