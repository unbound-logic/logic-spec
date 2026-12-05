import ULFormal.Pi.MT2

/-!
# Examples for MT-2

Decided instances of the formation check `checkDefs` and of the model of `ULFormal.Pi.DefSem`,
with names, boundaries and handles as numbers. `A` is the atom `10`, `Z` the atom `11`, `B` the
boundary `20` and `D` the domain `21`; `F1` is a frame with the one point `B`, in which `A` is
verified and every other item read from `base` is neither verified nor refuted.

* **The four vectors of MT-2 are refused with the kernel's labels:** `K := K → Z`
  (`left-of-implies`), `K(1) := Refl_1(B ⊩⁺ K) → Z` (`stratification-violation`),
  `K := (~K) → Z` (`polarity-flip`, which the kernel names before the antecedent) and
  `K := ∀(y : D ⊓ [K]) Z` (`boundary-promotion`). Vectors 1, 2 and 4 have no model in `F1`, where
  `Z` is unverified (`v1_no_model`, `v2_no_model`, `v4_no_model`); vector 3 has one in every frame
  (`v3_model`): the check refuses more than the semantics needs.
* **Cross-stage reflection** `K0(0) := A`, `K1(1) := Refl_0(B ⊩⁺ K0) → Z` is admitted with
  minimum level 1, and its model in `F1` verifies `K0` and leaves `K1` unverified.
* **Positive cycles** `Stream := A ∧ Stream` and `E := A ∨ O`, `O := E ∧ A` are admitted; the
  model takes the least solution, so `Stream` is unverified and `E`, `O` are verified.
* **G1.** `X(1) := Refl_0(B ⊩⁻ Y)`, `Y(0) := X` meets `LevelStratified` and `StrictlyPositive`, is
  refused because `Y`'s level is below its body's (CORE-3's level cover), and has no model in any
  frame whose points include `B` (`g1_no_model`): the level cover is needed.
* **The Liar** `K := ~K` is refused; every frame has a model in which `K` is neither verified nor
  refuted (`liar_gap_model`), and in every model `K` is verified exactly where it is refuted
  (`liar_no_two_valued`).
* **A domain constraint** `K := ∃(y : D ⊓ [K]) Z` is refused, and has a model in every frame, with
  `K` refuted and unverified (`exC_model`).
-/

namespace ULFormal.Pi.Defs.Examples

open ULFormal ULFormal.Pi ULFormal.Pi.Defs

/-- The atom `A`. -/
def A : Item Nat := .atom 10 []

/-- The atom `Z`. -/
def Z : Item Nat := .atom 11 []

/-- The boundary `B`. -/
def B : Nat := 20

/-- The domain `D`. -/
def D : Nat := 21

/-- The stage-less reflection `Refl_k(B ⊩^p t)`. -/
def rf (k : Nat) (p : Pol) (t : Item Nat) : Item Nat := .refl k none B (.pol p) t

/-- A frame with the one point `B`, a domain of one handle, and `A` verified. -/
def F1 : Frame Nat where
  pts := [B]
  le := fun _ _ => true
  dom := fun _ => [30]
  base := fun i _ p => decide (i = A) && decide (p = .pos)
  statusName := fun _ _ => 0

/-! ## The four vectors -/

/-- Vector 1, Curry: `K := K → Z`. -/
def v1 : List (Def Nat) := [⟨0, 0, .imp (.ref 0) Z⟩]

/-- Vector 2: `K(1) := Refl_1(B ⊩⁺ K) → Z`. -/
def v2 : List (Def Nat) := [⟨0, 1, .imp (rf 1 .pos (.ref 0)) Z⟩]

/-- Vector 3: `K := (~K) → Z`. -/
def v3 : List (Def Nat) := [⟨0, 0, .imp (.flip (.ref 0)) Z⟩]

/-- Vector 4: `K := ∀(y : D ⊓ [K]) Z`. -/
def v4 : List (Def Nat) := [⟨0, 0, .quantC .all D Z (.ref 0)⟩]

example : checkDefs [] v1 = .error .leftOfImplies := rfl
example : checkDefs [] v2 = .error .stratification := rfl
example : checkDefs [] v3 = .error .polarityFlip := rfl
example : checkDefs [] v4 = .error .boundaryPromotion := rfl

theorem v1_no_model : ∀ M, ¬ Model F1 v1 M := by
  intro M hM
  have h := hM _ (List.mem_singleton.mpr rfl) B (List.mem_singleton.mpr rfl) .pos
  simp [ev, F1, v1, Z, A, B, instItem, defined, names, memB] at h

theorem v2_no_model : ∀ M, ¬ Model F1 v2 M := by
  intro M hM
  have h := hM _ (List.mem_singleton.mpr rfl) B (List.mem_singleton.mpr rfl) .pos
  simp [ev, rf, F1, v2, Z, A, B, instItem, defined, names, memB] at h

theorem v3_model (F : Frame Nat) : Model F v3 fun _ _ p => decide (p = .pos) := by
  intro d hd w _ p
  rw [List.mem_singleton.mp hd]
  cases p <;> simp [ev, v3, defined, names, memB, Pol.opp]

theorem v4_no_model : ∀ M, ¬ Model F1 v4 M := by
  intro M hM
  have h := hM _ (List.mem_singleton.mpr rfl) B (List.mem_singleton.mpr rfl) .pos
  simp [ev, F1, v4, Z, A, B, instItem, defined, names, memB] at h

/-! ## Admitted systems and their models -/

/-- Cross-stage reflection: `K0(0) := A`, `K1(1) := Refl_0(B ⊩⁺ K0) → Z`. -/
def crossStage : List (Def Nat) := [⟨3, 0, A⟩, ⟨4, 1, .imp (rf 0 .pos (.ref 3)) Z⟩]

example : checkDefs [] crossStage = .ok 1 := rfl
example : model F1 crossStage 3 B .pos = true := by decide
example : model F1 crossStage 4 B .pos = false := by decide
example : model F1 crossStage 4 B .neg = false := by decide

/-- `Stream := A ∧ Stream`. -/
def stream : List (Def Nat) := [⟨5, 0, .and A (.ref 5)⟩]

example : checkDefs [] stream = .ok 0 := rfl
example : model F1 stream 5 B .pos = false := by decide

/-- `E := A ∨ O`, `O := E ∧ A`. -/
def evenOdd : List (Def Nat) := [⟨6, 0, .or A (.ref 7)⟩, ⟨7, 0, .and (.ref 6) A⟩]

example : checkDefs [] evenOdd = .ok 0 := rfl
example : model F1 evenOdd 6 B .pos = true := by decide
example : model F1 evenOdd 7 B .pos = true := by decide

/-! ## G1: the level cover is needed -/

/-- `X(1) := Refl_0(B ⊩⁻ Y)`, `Y(0) := X`. -/
def g1 : List (Def Nat) := [⟨1, 1, rf 0 .neg (.ref 2)⟩, ⟨2, 0, .ref 1⟩]

example : checkDefs [] g1 = .error .stratification := rfl

theorem g1_stratified : LevelStratified [] g1 := by
  unfold LevelStratified; decide

theorem g1_positive : StrictlyPositive g1 := strictlyPositive_iff.mpr (by decide)

theorem g1_not_cover : ¬ LevelCover [] g1 := by
  unfold LevelCover; decide

theorem g1_no_model (F : Frame Nat) (hB : B ∈ F.pts) : ∀ M, ¬ Model F g1 M := by
  intro M hM
  have h1 := hM _ (List.mem_cons_self ..) B hB .neg
  have h2 := hM _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) B hB .neg
  simp only [ev, rf] at h1 h2
  have hd : ∀ n, defined g1 n = decide (n = 1 ∨ n = 2) := by
    intro n; simp [defined, names, memB, g1]
  simp only [hd] at h1 h2
  rw [h2] at h1
  cases h : M 1 B .neg <;> simp [h] at h1

/-! ## The Liar and a domain constraint -/

/-- `K := ~K`. -/
def liar : List (Def Nat) := [⟨0, 0, .flip (.ref 0)⟩]

example : checkDefs [] liar = .error .polarityFlip := rfl

theorem liar_gap_model (F : Frame Nat) : Model F liar fun _ _ _ => false := by
  intro d hd w _ p
  rw [List.mem_singleton.mp hd]
  cases p <;> simp [ev, liar, defined, names, memB]

theorem liar_no_two_valued (F : Frame Nat) (M : Val Nat) (hM : Model F liar M) {w : Nat}
    (hw : w ∈ F.pts) : M 0 w .pos = M 0 w .neg := by
  have h := hM _ (List.mem_singleton.mpr rfl) w hw .pos
  simpa [ev, liar, defined, names, memB, Pol.opp] using h

/-- `K := ∃(y : D ⊓ [K]) Z`. -/
def exC : List (Def Nat) := [⟨0, 0, .quantC .ex D Z (.ref 0)⟩]

example : checkDefs [] exC = .error .boundaryPromotion := rfl

theorem exC_model (F : Frame Nat) : Model F exC fun _ _ p => decide (p = .neg) := by
  intro d hd w _ p
  rw [List.mem_singleton.mp hd]
  cases p <;> simp [ev, exC, defined, names, memB]

end ULFormal.Pi.Defs.Examples
