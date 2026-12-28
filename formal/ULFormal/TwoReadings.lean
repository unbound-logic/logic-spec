import ULFormal.AltFixpoint

/-!
# One fixpoint over two programs: the evidence settles, everything contests

`E` holds the rules that rest on the evidence, `A` every rule. `settled E A` is the least fixpoint of
`K ↦ Γ_E(Γ_A(K))`, `possible E A = Γ_A(settled E A)`, and `certain E A P = Γ_P(possible E A)`.
-/

namespace ULFormal

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem Derivable.mono_prog {P P' : Program α} (hP : ∀ r ∈ P, r ∈ P') {N : List α} {a : α}
    (h : Derivable P N a) : Derivable P' N a := by
  induction h with
  | rule r hr hA _ ih => exact .rule r (hP r hr) hA ih

/-- Γ grows with its program. -/
theorem gamma_mono_prog {P P' : Program α} (hP : ∀ r ∈ P, r ∈ P') (N : List α) :
    gamma P N ⊆ gamma P' N :=
  fun _ h => mem_gamma.mpr ((mem_gamma.mp h).mono_prog hP)

/-- One round: what `E` derives while every `not` is read against all that `A` derives over `K`. -/
def settleStep (E A : Program α) (K : List α) : List α := gamma E (gamma A K)

/-- What is settled: the least fixpoint of `settleStep`, by the iteration `loop`. -/
def settled (E A : Program α) : List α := loop (settleStep E A) (heads E).length []

/-- What is possible: all that `A` derives when `not` fails on what is settled alone. -/
def possible (E A : Program α) : List α := gamma A (settled E A)

/-- What is certain: all that `P` derives when `not` fails on everything possible. -/
def certain (E A P : Program α) : List α := gamma P (possible E A)

theorem settleStep_mono (E A : Program α) : ∀ K K' : List α, K ⊆ K' →
    settleStep E A K ⊆ settleStep E A K' :=
  fun _ _ h => gamma_anti E (gamma_anti A h)

theorem settled_spec (E A : Program α) :
    (∃ i, i ≤ (heads E).length ∧ settled E A = chain (settleStep E A) [] i) ∧
      settleStep E A (settled E A) ⊆ settled E A :=
  loop_spec (settleStep E A) (heads E) (settleStep_mono E A) (fun _ => gamma_sub_heads E _)

/-- Fewer rules that settle and more that contest: each round gives less. -/
theorem settleStep_shrink {E E' A A' : Program α} (hE : ∀ r ∈ E', r ∈ E) (hA : ∀ r ∈ A, r ∈ A')
    {K K' : List α} (hK : K' ⊆ K) : settleStep E' A' K' ⊆ settleStep E A K :=
  fun _ h =>
    gamma_anti E (fun _ g => gamma_anti A' hK (gamma_mono_prog hA K g))
      (gamma_mono_prog hE (gamma A' K') h)

/-- What a pre-fixpoint of a larger step holds, `settled` does not leave. -/
theorem settled_sub {E A : Program α} {X : List α}
    (h : ∀ K : List α, K ⊆ X → settleStep E A K ⊆ X) : settled E A ⊆ X := by
  obtain ⟨i, hb, hi⟩ := (settled_spec E A).1
  rw [hi]
  clear hi hb
  induction i with
  | zero => intro _ hx; exact nomatch hx
  | succ i ih => exact h _ ih

/-- **One-way.** An addition that takes rules out of `E` and puts rules into `A` settles nothing new, -/
theorem settled_oneWay {E E' A A' : Program α} (hE : ∀ r ∈ E', r ∈ E) (hA : ∀ r ∈ A, r ∈ A') :
    settled E' A' ⊆ settled E A :=
  settled_sub fun _ hK _ h => (settled_spec E A).2 (settleStep_shrink hE hA hK h)

/-- and takes nothing possible away. -/
theorem possible_oneWay {E E' A A' : Program α} (hE : ∀ r ∈ E', r ∈ E) (hA : ∀ r ∈ A, r ∈ A') :
    possible E A ⊆ possible E' A' :=
  fun _ h => gamma_anti A' (settled_oneWay hE hA) (gamma_mono_prog hA _ h)

/-- What is certain grows only through a new rule of `P`. -/
theorem certain_oneWay {E E' A A' : Program α} (P : Program α) (hE : ∀ r ∈ E', r ∈ E)
    (hA : ∀ r ∈ A, r ∈ A') : certain E' A' P ⊆ certain E A P :=
  gamma_anti P (possible_oneWay hE hA)

/-- **What an addition can make certain.** When every rule that speaks for the request after the addition is
a rule of before or one of `L`, all that is certain after it follows by the rules of before and `L`, against
what was possible before it. -/
theorem certain_added {E E' A A' P P' L : Program α} (hE : ∀ r ∈ E', r ∈ E) (hA : ∀ r ∈ A, r ∈ A')
    (hP : ∀ r ∈ P', r ∈ P ++ L) : certain E' A' P' ⊆ gamma (P ++ L) (possible E A) :=
  fun _ h => gamma_anti (P ++ L) (possible_oneWay hE hA) (gamma_mono_prog hP _ h)

/-- **No loosening**, for `E ⊆ P ⊆ A`: what is settled is true in the well-founded model of `P`, -/
theorem settled_sub_true {E A P : Program α} (hE : ∀ r ∈ E, r ∈ P) (hA : ∀ r ∈ P, r ∈ A) :
    settled E A ⊆ (wfs P).1 :=
  settled_sub fun _ hK _ h => (afpTrue_spec P).2 (settleStep_shrink hE hA hK h)

/-- what is not false there is possible, -/
theorem notFalse_sub_possible {E A P : Program α} (hE : ∀ r ∈ E, r ∈ P) (hA : ∀ r ∈ P, r ∈ A) :
    (wfs P).2 ⊆ possible E A :=
  fun _ h => gamma_anti A (settled_sub_true hE hA) (gamma_mono_prog hA _ h)

/-- and what is certain is true there. -/
theorem certain_sub_true {E A P : Program α} (hE : ∀ r ∈ E, r ∈ P) (hA : ∀ r ∈ P, r ∈ A) :
    certain E A P ⊆ (wfs P).1 :=
  fun a h => (gamma_wfs_snd P a).mp (gamma_anti P (notFalse_sub_possible hE hA) h)

/-! ## No loosening on the atoms of `P`, when `P'` has rules outside them

`P'` speaks for the request and may hold rules that `P` has not. When what it derives over a set `V` that
holds every atom of `P` is derived by `P` as well, the readings of `E ⊆ P' ⊆ A` say nothing over `V` that
the well-founded model of `P` does not. -/

omit [DecidableEq α] in
/-- `not` read against another set that holds no more of the negated atoms. -/
theorem Derivable.anti_on {P : Program α} {N N' : List α}
    (hN : ∀ r ∈ P, ∀ y ∈ r.neg, y ∈ N → y ∈ N') {a : α} (h : Derivable P N' a) : Derivable P N a := by
  induction h with
  | rule r hr hA _ ih => exact .rule r hr (fun b hb hbN => hA b hb (hN r hr b hb hbN)) ih

/-- What every round keeps, `settled` has. -/
theorem settled_within {E A : Program α} {S : α → Prop}
    (h : ∀ K : List α, (∀ a ∈ K, S a) → ∀ a ∈ settleStep E A K, S a) : ∀ a ∈ settled E A, S a := by
  obtain ⟨i, hb, hi⟩ := (settled_spec E A).1
  rw [hi]
  clear hi hb
  induction i with
  | zero => intro _ hx; exact nomatch hx
  | succ i ih => exact h _ ih

/-- What `P'` derives over `V`, `P` derives, whenever `not` is read against atoms of `H` among which are
all that `P'` derives against every list of atoms of `H`. -/
def DerivesWithin (H : List α) (V : α → Prop) (P P' : Program α) : Prop :=
  ∀ X : List α, X ⊆ H → (∀ a, (∀ K : List α, K ⊆ H → Derivable P' K a) → a ∈ X) →
    ∀ a, V a → Derivable P' X a → Derivable P X a

section On

variable {V : α → Prop} {E A P P' : Program α}

/-- A set that holds over `V` only what is true leaves possible all that is not false, when the rules of
`P` are rules of `A` and negate only atoms of `V`. -/
theorem notFalse_sub_gamma (hA : ∀ r ∈ P, r ∈ A) (hneg : ∀ r ∈ P, ∀ y ∈ r.neg, V y) {K : List α}
    (hK : ∀ a ∈ K, V a → a ∈ (wfs P).1) : (wfs P).2 ⊆ gamma A K := fun _ h =>
  mem_gamma.mpr (((mem_gamma.mp h).anti_on fun r hr y hy hyK => hK y hyK (hneg r hr y hy)).mono_prog hA)

/-- Under `DerivesWithin`, and for a set `K` of heads of `A` that leaves possible all that is not false in
the model of `P`: what `P'`, whose rules are rules of `A`, derives over `V` against what `A` derives from
`K` is true. -/
theorem derives_sub_true (hP : ∀ r ∈ P', r ∈ A) (hdom : DerivesWithin (heads A) V P P') {K : List α}
    (hK : K ⊆ heads A) (h : (wfs P).2 ⊆ gamma A K) {a : α} (ha : V a)
    (hd : Derivable P' (gamma A K) a) : a ∈ (wfs P).1 :=
  (gamma_wfs_snd P a).mp (mem_gamma.mpr ((hdom _ (gamma_sub_heads A K)
    (fun _ hx => mem_gamma.mpr ((hx K hK).mono_prog hP)) a ha hd).anti h))

variable (hE : ∀ r ∈ E, r ∈ P') (hP : ∀ r ∈ P', r ∈ A) (hA : ∀ r ∈ P, r ∈ A)
  (hneg : ∀ r ∈ P, ∀ y ∈ r.neg, V y) (hdom : DerivesWithin (heads A) V P P')
include hE hP hA hneg hdom

/-- **No loosening over `V`**: what is settled there is true in the well-founded model of `P`, -/
theorem settled_true_on : ∀ a ∈ settled E A, a ∈ heads A ∧ (V a → a ∈ (wfs P).1) :=
  settled_within fun _ hK _ h =>
    have h' := (mem_gamma.mp h).mono_prog hE
    ⟨(h'.mono_prog hP).mem_heads, fun ha => derives_sub_true hP hdom (fun a ha => (hK a ha).1)
      (notFalse_sub_gamma hA hneg fun a ha => (hK a ha).2) ha h'⟩

/-- what is not false there is possible, -/
theorem notFalse_possible_on : (wfs P).2 ⊆ possible E A :=
  notFalse_sub_gamma hA hneg fun a ha => (settled_true_on hE hP hA hneg hdom a ha).2

/-- and what is certain over `V` is true there. -/
theorem certain_true_on : ∀ a ∈ certain E A P', V a → a ∈ (wfs P).1 := fun _ h ha =>
  derives_sub_true hP hdom (fun a ha => (settled_true_on hE hP hA hneg hdom a ha).1)
    (notFalse_possible_on hE hP hA hneg hdom) ha (mem_gamma.mp h)

end On

/-- With nothing added the readings are the two halves of the well-founded model. -/
theorem settled_self (P : Program α) : settled P P = (wfs P).1 := rfl
theorem possible_self (P : Program α) : possible P P = (wfs P).2 := rfl

end ULFormal
