import ULFormal.Finite

/-!
# Finite ground normal programs and the operator Γ

A rule `head ← pos₁, …, posₘ, not neg₁, …, not negₖ` has a positive and a negative body, and a
program is a finite list of rules. `Π(Σ)` of `spec/core.md` §5 item 14 is such a program once it is
ground (item 14, Universe); this file knows nothing of `Π(Σ)` and treats any finite ground normal
program.

`gamma P N` is Γ_P(N), the least model of the Gelfond–Lifschitz reduct `P^N`: the rules whose
negative body avoids `N`, with their negative bodies deleted. It is computed by iterating the
reduct's immediate consequence operator `step` from `[]` with `loop`, and characterized
independently of that iteration by `Derivable`: `mem_gamma` shows that an atom is in `gamma P N`
exactly when it has a finite derivation by the rules of `P^N`.
-/

namespace ULFormal

/-- A ground normal rule `head ← pos₁, …, posₘ, not neg₁, …, not negₖ`. -/
structure Rule (α : Type) where
  head : α
  pos : List α
  neg : List α
  deriving Repr

/-- A finite ground normal program. -/
abbrev Program (α : Type) := List (Rule α)

variable {α : Type} [DecidableEq α]

/-- The heads of the rules of `P`. Every atom that `P` can derive is among them, and their number,
the number of rules, bounds every iteration of this library. -/
def heads (P : Program α) : List α := P.map Rule.head

omit [DecidableEq α] in
theorem length_heads (P : Program α) : (heads P).length = P.length := List.length_map _

omit [DecidableEq α] in
theorem head_mem_heads {P : Program α} {r : Rule α} (hr : r ∈ P) : r.head ∈ heads P :=
  List.mem_map.mpr ⟨r, hr, rfl⟩

/-- `r` survives in the reduct `P^N`: no atom of its negative body lies in `N`. -/
def Rule.Allowed (r : Rule α) (N : List α) : Prop := ∀ b ∈ r.neg, b ∉ N

/-- Decides `Rule.Allowed`. -/
def Rule.allowedB (r : Rule α) (N : List α) : Bool := r.neg.all fun b => !memB b N

theorem Rule.allowedB_iff {r : Rule α} {N : List α} : r.allowedB N = true ↔ r.Allowed N := by
  unfold Rule.allowedB Rule.Allowed
  rw [List.all_eq_true]
  constructor
  · intro h b hb hbN
    have hb' := h b hb
    rw [memB_iff.mpr hbN] at hb'
    cases hb'
  · intro h b hb
    rw [memB_false.mpr (h b hb)]
    rfl

/-- One application of the immediate consequence operator of the reduct `P^N` to `S`: the heads of
the rules of `P^N` whose positive body lies in `S`. -/
def step (P : Program α) (N S : List α) : List α :=
  P.filterMap fun r => bif r.allowedB N && subB r.pos S then some r.head else none

theorem mem_step {P : Program α} {N S : List α} {a : α} :
    a ∈ step P N S ↔ ∃ r ∈ P, r.Allowed N ∧ r.pos ⊆ S ∧ r.head = a := by
  unfold step
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases hA : r.allowedB N <;> cases hS : subB r.pos S <;> rw [hA, hS] at h <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
    exact ⟨r, hr, Rule.allowedB_iff.mp hA, subB_iff.mp hS, Option.some.inj h⟩
  · rintro ⟨r, hr, hA, hS, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [Rule.allowedB_iff.mpr hA, subB_iff.mpr hS]
    rfl

theorem step_mono (P : Program α) (N : List α) :
    ∀ S T : List α, S ⊆ T → step P N S ⊆ step P N T := by
  intro S T h a ha
  obtain ⟨r, hr, hA, hS, rfl⟩ := mem_step.mp ha
  exact mem_step.mpr ⟨r, hr, hA, fun b hb => h (hS hb), rfl⟩

theorem step_sub_heads (P : Program α) (N : List α) : ∀ S : List α, step P N S ⊆ heads P := by
  intro S a ha
  obtain ⟨r, hr, _, _, rfl⟩ := mem_step.mp ha
  exact head_mem_heads hr

/-- A finite derivation of an atom by the rules of the reduct `P^N`. -/
inductive Derivable (P : Program α) (N : List α) : α → Prop where
  | rule (r : Rule α) : r ∈ P → r.Allowed N → (∀ b ∈ r.pos, Derivable P N b) →
      Derivable P N r.head

/-- Γ_P(N): the least model of the reduct `P^N`, computed by iterating `step` from `[]`, with as
many steps of fuel as `P` has rules. -/
def gamma (P : Program α) (N : List α) : List α := loop (step P N) (heads P).length []

theorem gamma_spec (P : Program α) (N : List α) :
    (∃ i, i ≤ (heads P).length ∧ gamma P N = chain (step P N) [] i) ∧
      step P N (gamma P N) ⊆ gamma P N :=
  loop_spec (step P N) (heads P) (step_mono P N) (step_sub_heads P N)

theorem chain_step_derivable (P : Program α) (N : List α) :
    ∀ i, ∀ a ∈ chain (step P N) [] i, Derivable P N a
  | 0 => fun _ h => nomatch h
  | i + 1 => by
      intro a ha
      obtain ⟨r, hr, hA, hS, rfl⟩ := mem_step.mp ha
      exact .rule r hr hA fun b hb => chain_step_derivable P N i b (hS hb)

/-- Γ_P(N) is closed under the rules of the reduct `P^N`. -/
theorem gamma_closed {P : Program α} {N : List α} {r : Rule α} (hr : r ∈ P) (hA : r.Allowed N)
    (hS : r.pos ⊆ gamma P N) : r.head ∈ gamma P N :=
  (gamma_spec P N).2 (mem_step.mpr ⟨r, hr, hA, hS, rfl⟩)

/-- **Γ is the least model of the reduct.** An atom is in `gamma P N` exactly when it has a finite
derivation by the rules of `P^N`. -/
theorem mem_gamma {P : Program α} {N : List α} {a : α} : a ∈ gamma P N ↔ Derivable P N a := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := (gamma_spec P N).1
    rw [hi] at h
    exact chain_step_derivable P N i a h
  · intro h
    induction h with
    | rule r hr hA _ ih => exact gamma_closed hr hA ih

omit [DecidableEq α] in
/-- Derivations by `P^N` stay inside every set closed under the rules of `P^N`. -/
theorem Derivable.least {P : Program α} {N : List α} {S : α → Prop}
    (hS : ∀ r ∈ P, r.Allowed N → (∀ b ∈ r.pos, S b) → S r.head) {a : α}
    (h : Derivable P N a) : S a := by
  induction h with
  | rule r hr hA _ ih => exact hS r hr hA ih

omit [DecidableEq α] in
theorem Derivable.mem_heads {P : Program α} {N : List α} {a : α} (h : Derivable P N a) :
    a ∈ heads P := by
  cases h with
  | rule r hr _ _ => exact head_mem_heads hr

omit [DecidableEq α] in
/-- A larger `N` deletes more rules from the reduct. -/
theorem Derivable.anti {P : Program α} {N N' : List α} (hN : N ⊆ N') {a : α}
    (h : Derivable P N' a) : Derivable P N a := by
  induction h with
  | rule r hr hA _ ih => exact .rule r hr (fun b hb hbN => hA b hb (hN hbN)) ih

/-- Γ is antimonotone. -/
theorem gamma_anti (P : Program α) {N N' : List α} (hN : N ⊆ N') : gamma P N' ⊆ gamma P N :=
  fun _ h => mem_gamma.mpr ((mem_gamma.mp h).anti hN)

theorem gamma_sub_heads (P : Program α) (N : List α) : gamma P N ⊆ heads P :=
  fun _ h => (mem_gamma.mp h).mem_heads

omit [DecidableEq α] in
/-- Where every rule of `P` survives the reduct by `N`, `N` deletes nothing. -/
theorem Derivable.of_allowed {P : Program α} {N N' : List α}
    (hall : ∀ r ∈ P, r.Allowed N) {a : α} (h : Derivable P N' a) : Derivable P N a := by
  induction h with
  | rule r hr _ _ ih => exact .rule r hr (hall r hr) ih

end ULFormal
