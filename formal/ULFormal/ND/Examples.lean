import ULFormal.ND.MT8a
import ULFormal.ND.NJ
import ULFormal.Pi.MT8a
import ULFormal.Pi.Examples

/-!
# The checker model on the MT-8a reproductions, and a witness for each premise

The reproductions repro-cut-needs-known-overlap, repro-refl-intro-excluded-middle, repro-closed-bottom-under-no-gluts and repro-ex-falso-separates-minimal of the review of MT-8a, evaluated by the kernel's own reduction
(`decide +kernel`) on small environments over `Nat` names, each a named theorem. Each is the outcome
`verifyDerivation` or `admitVerifiedDerivation` gives for the same derivation;
`test/formal/lean-pi.ts` compares the two on these reproductions, on their own states, and on
random derivations.

Then a non-vacuity witness for each theorem of MT-8a with a premise (`nonvacuous_*`): the theorem
applied to a concrete environment, derivation or state that meets every premise.

Names: boundary `B = 0`, a second boundary `D = 4`, relations `S = 1`, `Z = 2` ("MoonIsCheese"),
`P = 3`; assumption identifiers from `10`.
-/

namespace ULFormal.ND.Examples

open ULFormal.Pi ULFormal.ND

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

def B : Nat := 0
def D : Nat := 4
def S : Item Nat := .atom 1 []
def Z : Item Nat := .atom 2 []
def P : Item Nat := .atom 3 []

/-- The reflection `Refl_0@Σk(B ⊩⁺ S())`. -/
def R (k : Nat) : Item Nat := .refl 0 (some k) B (.pol .pos) S

/-- One declared boundary `B` (and, for repro-cut-needs-known-overlap, `D`) refining only itself; `meet B B = B`; `meet B D`
as given. Live grounds `+P` and `+((S → S) → ⊥)` on `B`, `+S` on `D`; `R 0` decided false and
`R 1` true; the mode precondition holds. -/
def env (mBD : MeetS Nat) : Env Nat where
  declared b := b == B || b == D
  refines a b := a == b && (a == B || a == D)
  meet a b :=
    if a == B && b == B then .overlap B
    else if a == D && b == D then .overlap D
    else mBD
  witnessed _ _ := false
  admissible _ _ := false
  native _ _ := false
  handle _ := false
  stateHandle _ := false
  live b p a :=
    if b == B && p == .pos && (a == P || a == .imp (.imp S S) .bot) then some []
    else if b == D && p == .pos && a == S then some []
    else none
  refl r := if r == R 0 then .value false else if r == R 1 then .value true else .undetermined
  monotone := true
  collisionFree := true

def env₀ : Env Nat := env .disjoint

/-! ## repro-refl-intro-excluded-middle: `refl-intro` decides a reflection; a ground decides its atom -/

/-- `R ∨ ~R` for the reflection `R 1`, which holds: `∨I` on `refl-intro`. -/
theorem r3_refl_lem_true : verify env₀ .min (.orI (.reflI B (R 1)) .left (.flip (R 1))) =
    .ok ⟨B, .pos, .or (R 1) (.flip (R 1)), [], []⟩ := by decide +kernel

/-- `R ∨ ~R` for the reflection `R 0`, which fails: `refl-intro` gives `-R`, `~I` gives `+~R`. -/
theorem r3_refl_lem_false : verify env₀ .min (.orI (.flipI (.reflI B (R 0))) .right (R 0)) =
    .ok ⟨B, .pos, .or (R 0) (.flip (R 0)), [], []⟩ := by decide +kernel

/-- `((R → ⊥) → ⊥) → R` for `R 1`, in `UL-Minimal`. -/
theorem r3_refl_dne : verify env₀ .min (.impI B 10 (.imp (.imp (R 1) .bot) .bot) (.reflI B (R 1))) =
    .ok ⟨B, .pos, .imp (.imp (.imp (R 1) .bot) .bot) (R 1), [], []⟩ := by decide +kernel

/-- `P ∨ ~P` by `∨I` from the `Live` ground `+P`. -/
def pLem : Proof Nat := .orI (.liveGround B .pos P none) .left (.flip P)

/-- What `pLem` concludes. -/
def pLemC : Concl Nat := ⟨B, .pos, .or P (.flip P), [], [⟨B, .pos, P⟩]⟩

/-- `P ∨ ~P` from the `Live` ground `+P`. -/
theorem r3_p_lem : verify env₀ .min pLem = .ok pLemC := by decide +kernel

/-- An undetermined reflection is refused. -/
theorem r3_undetermined_refused : verify env₀ .min (.reflI B (R 2)) = .error .groundNotLive := by
  decide +kernel

/-! ## repro-closed-bottom-under-no-gluts: a closed `+⊥` under `No-Gluts`, then `⊥E` -/

/-- `→E(→I(S ⊢ S), live-ground +((S → S) → ⊥))`. -/
def closedBot : Proof Nat :=
  .impE (.impI B 10 S (.assume 10 B)) (.liveGround B .pos (.imp (.imp S S) .bot) none)

theorem r5_closed_bot : verify env₀ .min closedBot =
    .ok ⟨B, .pos, .bot, [], [⟨B, .pos, .imp (.imp S S) .bot⟩]⟩ := by decide +kernel

/-- Verified, not admitted: `recordTheorem` refuses a positive `⊥`. -/
theorem r5_closed_bot_unrecordable :
    admitDerivation env₀ .min closedBot = .error .unrecordableTheorem := by decide +kernel

theorem r5_efq : verify env₀ .int (.efq closedBot Z) =
    .ok ⟨B, .pos, Z, [], [⟨B, .pos, .imp (.imp S S) .bot⟩]⟩ := by decide +kernel

/-- Verified, not admitted. -/
theorem r5_efq_not_admitted : admitDerivation env₀ .int (.efq closedBot Z) = .error .modeOnlyRule := by
  decide +kernel

/-! ## repro-ex-falso-separates-minimal: the separation by `⊥E` -/

/-- `→I(⊥ ⊢ ⊥E Z)`. -/
def efqZ : Proof Nat := .impI B 10 .bot (.efq (.assume 10 B) Z)

/-- What `efqZ` concludes, from no ground. -/
def efqC : Concl Nat := ⟨B, .pos, .imp .bot Z, [], []⟩

theorem r6_min_refused : verify env₀ .min efqZ = .error .exFalsoDisallowed := by decide +kernel
theorem r6_core_refused : verify env₀ .core efqZ = .error .exFalsoDisallowed := by decide +kernel
theorem r6_int : verify env₀ .int efqZ = .ok efqC := by decide +kernel
theorem r6_int_not_admitted : admitDerivation env₀ .int efqZ = .error .modeOnlyRule := by
  decide +kernel

/-! ## repro-cut-needs-known-overlap: a scoped Cut still needs its two boundaries known to overlap -/

/-- `→E` of `+S` on `D` with `S → S` on `B`. -/
def cut : Proof Nat := .impE (.liveGround D .pos S none) (.impI B 10 S (.assume 10 B))

theorem r2_disjoint_refused : verify (env .disjoint) .min cut = .error .disjointMeet := by
  decide +kernel
theorem r2_unknown_refused : verify (env .unknown) .min cut = .error .unknownMeet := by
  decide +kernel
theorem r2_overlap : verify (env (.overlap B)) .min cut =
    .ok ⟨B, .pos, S, [], [⟨D, .pos, S⟩]⟩ := by decide +kernel

/-! ## Non-vacuity witnesses of MT-8a for the checker -/

/-- The one ground of `pLem` names `P`, not `S`. -/
theorem pLemC_grounds : ∀ g ∈ pLemC.grounds, g.item.namesRel 1 = false := by decide +kernel

/-- **Non-vacuity of `verify_derives`.** -/
theorem nonvacuous_verify_derives : Derives env₀ .min [] [] B .pos (.or P (.flip P)) [⟨B, .pos, P⟩] :=
  verify_derives r3_p_lem

/-- **Non-vacuity of `verify_sound`.** `pLem` is accepted in `UL-Minimal`; `M₁ 1`, which forces
everything but `S`, decides the reflections as `env₀` does and forces the ground `+P`. -/
theorem nonvacuous_verify_sound : Forces (M₁ 1) () .pos (erase (.or P (.flip P))) :=
  verify_sound r3_p_lem (M₁ 1) nofun (M₁_refl env₀ 1)
    (fun g hg w => by
      simp only [pLemC, List.mem_singleton] at hg
      subst hg
      exact safe_forces 1 (erase P) (by decide +kernel) .pos w) ()

/-- **Non-vacuity of `chk_mt8a_no_lem`.** `pLem`, accepted in `UL-Minimal` from a ground that names
no `S`, is not `S ∨ ~S`. `r3_p_lem` shows the premise on grounds is needed. -/
theorem nonvacuous_chk_mt8a_no_lem : ¬ (pLemC.p = .pos ∧ pLemC.item = .or S (.flip S)) :=
  chk_mt8a_no_lem r3_p_lem nofun [] pLemC_grounds

/-- **Non-vacuity of `chk_mt8a_no_dne`.** -/
theorem nonvacuous_chk_mt8a_no_dne :
    ¬ (pLemC.p = .pos ∧ pLemC.item = .imp (.imp (.imp S .bot) .bot) S) :=
  chk_mt8a_no_dne r3_p_lem nofun [] pLemC_grounds

/-- **Non-vacuity of `chk_mt8a_no_efq`.** -/
theorem nonvacuous_chk_mt8a_no_efq : ¬ (pLemC.p = .pos ∧ pLemC.item = .imp .bot S) :=
  chk_mt8a_no_efq r3_p_lem nofun [] pLemC_grounds

/-- The assumption `(S → ⊥) → ⊥` on `B`, cited. -/
def dneC : Concl Nat := ⟨B, .pos, .imp (.imp S .bot) .bot, [], []⟩

theorem dne_assumed :
    check env₀ .min [(10, (B, .imp (.imp S .bot) .bot))] [] (.assume 10 B) = .ok dneC := by
  decide +kernel

/-- **Non-vacuity of `chk_mt8a_no_dne_open`.** From the assumption `(S → ⊥) → ⊥`, the derivation
that cites it is accepted in `UL-Minimal` from no ground, and it does not conclude `S`. -/
theorem nonvacuous_chk_mt8a_no_dne_open : ¬ (dneC.p = .pos ∧ dneC.item = S) :=
  chk_mt8a_no_dne_open dne_assumed nofun (by decide +kernel)

/-- **Non-vacuity of `chk_mt8a_int_no_lem`.** `efqZ` is accepted in `UL-Intuitionistic` from no
ground, and it is not `S ∨ ~S`. -/
theorem nonvacuous_chk_mt8a_int_no_lem : ¬ (efqC.p = .pos ∧ efqC.item = .or S (.flip S)) :=
  chk_mt8a_int_no_lem r6_int rfl 1 []

/-- **Non-vacuity of `chk_mt8a_int_no_wlem`.** -/
theorem nonvacuous_chk_mt8a_int_no_wlem :
    ¬ (efqC.p = .pos ∧ efqC.item = .or S (.imp S .bot)) :=
  chk_mt8a_int_no_wlem r6_int rfl 1 []

/-- **Non-vacuity of `chk_mt8a_int_no_dne`.** -/
theorem nonvacuous_chk_mt8a_int_no_dne :
    ¬ (efqC.p = .pos ∧ efqC.item = .imp (.imp (.imp S .bot) .bot) S) :=
  chk_mt8a_int_no_dne r6_int rfl 1 []

/-- **Non-vacuity of `chk_mt8a_efq`.** `env₀` meets every premise for `B` and `Z`. -/
theorem nonvacuous_chk_mt8a_efq : verify env₀ .int (efqNode B 10 Z) = .ok efqC :=
  chk_mt8a_efq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `pLem` is admitted in `UL-Minimal`. -/
theorem pLem_admitted : admitDerivation env₀ .min pLem = .ok pLemC := by decide +kernel

/-- **Non-vacuity of `chk_mt8a_admit_no_exfalso`.** -/
theorem nonvacuous_chk_mt8a_admit_no_exfalso : pLem.usesExFalso = false :=
  chk_mt8a_admit_no_exfalso pLem_admitted

/-- `S → S` in `NJ_min`. -/
theorem njTaut : NJ env₀ false [] [] [] (.imp S S) :=
  .impI (by unfold Item.wf; decide +kernel) (.hyp (List.mem_cons_self ..))

/-- `⊥ → Z` in `NJ`, by `⊥E`. -/
theorem njEfq : NJ env₀ true [] [] [] (.imp .bot Z) :=
  .impI (by unfold Item.wf; decide +kernel)
    (.efq rfl (by unfold Item.wf; decide +kernel) (.hyp (List.mem_cons_self ..)))

/-- **Non-vacuity of `nj_simulation`.** `env₀` meets every premise for `B`, with no handle of Σ. -/
theorem nonvacuous_nj_simulation :
    ∃ n, check env₀ .min (toCtx id B []) [] n = .ok ⟨B, .pos, .imp S S, [], []⟩ ∧
      ∀ a ∈ n.introduced, a.wf env₀ :=
  nj_simulation njTaut (name := id) (B := B) (m := .min) (fun _ _ h => h) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ h => (Bool.false_ne_true h).elim) nofun

/-- **Non-vacuity of `nj_verify`.** `⊥ → Z` in `NJ`, verified in `UL-Intuitionistic`. -/
theorem nonvacuous_nj_verify : ∃ n, verify env₀ .int n = .ok efqC :=
  nj_verify njEfq (name := id) (B := B) (m := .int) (fun _ _ h => h) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ h => (Bool.false_ne_true h).elim) (fun _ => rfl)
    (.inr (by decide +kernel))

/-! ## Non-vacuity witnesses of MT-8a part 1

`closedAll` of `ULFormal/Pi/Examples.lean`: `+R(r: 5)` and `+R(r: 6)` on `⊤_B`, `CloseDomain(⊤_B)`,
and the query `∀(x : ⊤_B) R(r: x)`. -/

/-- The item `R(r: 5)`. -/
def r5 : Item Nat := .atom 3 [(4, .fvar 5)]

/-- The well-founded model of `closedAll`. -/
abbrev closedAllModel : Interp (PiAtom Nat) := wfsInterp (pi Pi.Examples.closedAll [Pi.Examples.allR])

theorem closedAllModel_isWFM : IsWFM (pi Pi.Examples.closedAll [Pi.Examples.allR]) closedAllModel :=
  wfsInterp_isWFM _

set_option maxRecDepth 8192 in
/-- `closedAll` has `No-Gluts`: no `coll` atom of its model is true or undefined. -/
theorem closedAll_noGluts : ∀ b a, closedAllModel.fls (.coll b a) :=
  Pi.Examples.coll_false_of_check closedAllModel_isWFM (by decide)

/-- **Non-vacuity of `pi_mt8a_live_iff_record`.** -/
theorem nonvacuous_pi_mt8a_live_iff_record :
    closedAllModel.tru (.live 0 .pos r5) ↔ closedAllModel.tru (.record 0 .pos r5) :=
  pi_mt8a_live_iff_record closedAllModel_isWFM closedAll_noGluts 0 .pos r5

/-- **Non-vacuity of `pi_mt8a_no_quarantine`.** -/
theorem nonvacuous_pi_mt8a_no_quarantine :
    closedAllModel.TwoValued ∧ (∀ b a, closedAllModel.fls (.obs b a)) ∧
      ∀ b p a, closedAllModel.tru (.record b p a) → closedAllModel.tru (.live b p a) :=
  pi_mt8a_no_quarantine closedAllModel_isWFM closedAll_noGluts

set_option maxRecDepth 8192 in
/-- **Non-vacuity of `pi_mt8a_fires`.** The base rule of `+R(r: 5)` on `⊤_B` has no premise, so it
fires: the record is present and `Live`. -/
theorem nonvacuous_pi_mt8a_fires :
    closedAllModel.tru (.record 0 .pos r5) ∧ closedAllModel.tru (.live 0 .pos r5) := by
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi Pi.Examples.closedAll [Pi.Examples.allR]).any
        (fun r => decide (r.head = .record 0 .pos r5) && decide (r.pos = [])) = true by decide)
  rw [Bool.and_eq_true] at hh
  have hp : r.pos = [] := of_decide_eq_true hh.2
  exact pi_mt8a_fires closedAllModel_isWFM closedAll_noGluts hr (of_decide_eq_true hh.1)
    (by rw [hp]; exact fun _ h => nomatch h)

/-- **Non-vacuity of `pi_mt8a_no_pos_bot`.** Every boundary of `closedAll` refines itself. -/
theorem nonvacuous_pi_mt8a_no_pos_bot : ¬ closedAllModel.tru (.record 0 .pos .bot) :=
  pi_mt8a_no_pos_bot (by decide) closedAllModel_isWFM closedAll_noGluts 0

end ULFormal.ND.Examples
