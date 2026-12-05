import ULFormal.Semantics
import ULFormal.Pi.Program

/-!
# `U(Σ, Q)`, `Π(Σ)` and the well-founded model depend only on members

`univ`, `pi` and `wfs` compute with lists, while the specification speaks of sets: `U(Σ, Q)` is a
set of items and `Π(Σ)` a set of rules. The lists can differ in order: `dedupB` keeps the last
occurrence of an item and `State.addObs` appends observations, so an observation that repeats an
item already observed can move it, and `univ` then lists the same items in another order. This file
shows that no theorem depends on that order (`SameMem`: two lists with the same members).

* **The well-founded model** — `isWFM_congr`: programs with the same rules have the same
  well-founded models, since `TP`, `Unfounded` and so `W` read a program only through membership.
* **`Π(Σ)`** — `piOn_congr`: universes with the same items give programs with the same rules. Each
  rule instance is built from one item of the universe, or tests membership in it through `memB`,
  so the rules themselves, premise lists included, do not depend on the order.
* **`U(Σ, Q)`** — `univ_sub_of_closed` and `univ_sub_univ`: every item of `univ σ Q` lies in every
  set that holds the roots and is closed under `succs`, and a closed `univ σ Q` is such a set. So a
  closed universe is the least such set, and two closed universes whose roots lie in each other
  have the same items (`univ_sameMem`). `evalPi` refuses a universe that is not closed
  (`PiError.notConverged`).
-/

namespace ULFormal

variable {α β γ : Type}

/-- `x` and `y` have the same members. -/
def SameMem (x y : List α) : Prop := ∀ a, a ∈ x ↔ a ∈ y

namespace SameMem

theorem refl (x : List α) : SameMem x x := fun _ => Iff.rfl

theorem symm {x y : List α} (h : SameMem x y) : SameMem y x := fun a => (h a).symm

theorem trans {x y z : List α} (h₁ : SameMem x y) (h₂ : SameMem y z) : SameMem x z :=
  fun a => (h₁ a).trans (h₂ a)

theorem append {x x' y y' : List α} (hx : SameMem x x') (hy : SameMem y y') :
    SameMem (x ++ y) (x' ++ y') := fun a => by
  simp only [List.mem_append]
  exact or_congr (hx a) (hy a)

theorem flatMap {x y : List α} (h : SameMem x y) (f : α → List β) :
    SameMem (x.flatMap f) (y.flatMap f) := fun b => by
  simp only [List.mem_flatMap]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, (h a).mp ha, hb⟩, fun ⟨a, ha, hb⟩ => ⟨a, (h a).mpr ha, hb⟩⟩

theorem flatMap_congr {x : List α} {f g : α → List β} (h : ∀ a ∈ x, SameMem (f a) (g a)) :
    SameMem (x.flatMap f) (x.flatMap g) := fun b => by
  simp only [List.mem_flatMap]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, ha, (h a ha b).mp hb⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, (h a ha b).mpr hb⟩⟩

theorem map {x y : List α} (h : SameMem x y) (f : α → β) : SameMem (x.map f) (y.map f) :=
  fun b => by
    simp only [List.mem_map]
    exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, (h a).mp ha, hb⟩, fun ⟨a, ha, hb⟩ => ⟨a, (h a).mpr ha, hb⟩⟩

theorem filterMap {x y : List α} (h : SameMem x y) (f : α → Option β) :
    SameMem (x.filterMap f) (y.filterMap f) := fun b => by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, (h a).mp ha, hb⟩, fun ⟨a, ha, hb⟩ => ⟨a, (h a).mpr ha, hb⟩⟩

theorem memB_eq [DecidableEq α] {x y : List α} (h : SameMem x y) (a : α) : memB a x = memB a y :=
  Bool.eq_iff_iff.mpr ⟨fun hx => memB_iff.mpr ((h a).mp (memB_iff.mp hx)),
    fun hy => memB_iff.mpr ((h a).mpr (memB_iff.mp hy))⟩

end SameMem

/-! ## The well-founded model reads a program only through membership -/

section Congr

variable {P P' : Program α} (h : SameMem P P')
include h

theorem TP_congr : TP P = TP P' := by
  have h' : ∀ r, r ∈ P ↔ r ∈ P' := h
  funext I a
  simp only [TP, h']

theorem Unfounded_congr : Unfounded P = Unfounded P' := by
  have h' : ∀ r, r ∈ P ↔ r ∈ P' := h
  funext I A
  simp only [Unfounded, h']

theorem GUS_congr : GUS P = GUS P' := by
  funext I a
  simp only [GUS, Unfounded_congr h]

/-- Programs with the same rules have the same `W`. -/
theorem W_congr : W P = W P' := by
  funext I
  simp only [W, TP_congr h, GUS_congr h]

end Congr

/-- **Programs with the same rules have the same well-founded models.** -/
theorem isWFM_congr {P P' : Program α} (h : SameMem P P') {M : Interp α} :
    IsWFM P M ↔ IsWFM P' M := by
  unfold IsWFM
  rw [W_congr h]

namespace Pi

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## `Π(Σ)` depends only on the members of the universe -/

section Rules

variable {U U' : List (Item N)} (h : SameMem U U')
include h

omit [Ord N] in
theorem inRange_congr (Bs : List N) : Prem.inRange Bs U = Prem.inRange Bs U' := by
  funext pr
  unfold Prem.inRange
  rw [h.memB_eq]

omit [Ord N] in
theorem instRules_congr (Bs : List N) : instRules Bs U = instRules Bs U' := by
  funext i
  unfold instRules Inst.usable
  rw [inRange_congr h, h.memB_eq]

omit [Ord N] in
theorem heredityInsts_congr (A : BoundaryAlgebra N) :
    SameMem (heredityInsts A U) (heredityInsts A U') := by
  unfold heredityInsts
  refine SameMem.flatMap_congr fun b _ => SameMem.flatMap_congr fun b' _ => ?_
  cases decide (b' = b)
  · exact h.flatMap _
  · exact SameMem.refl _

omit [Ord N] in
theorem orElimInsts_congr (Bs : List N) (x y : Item N) :
    SameMem (orElimInsts Bs U x y) (orElimInsts Bs U' x y) := by
  unfold orElimInsts
  simp only [h.memB_eq]
  exact (h.filterMap _).flatMap _

theorem shapeInsts_congr (σ : State N) (a : Item N) :
    SameMem (shapeInsts σ U a) (shapeInsts σ U' a) := by
  cases a with
  | or x y => exact (SameMem.refl _).append (orElimInsts_congr h _ x y)
  | _ => exact SameMem.refl _

theorem equivInsts_congr (A : BoundaryAlgebra N) (a : Item N) :
    SameMem (equivInsts A U a) (equivInsts A U' a) := by
  cases a with
  | equiv d l r =>
    dsimp only [equivInsts]
    refine (((SameMem.refl _).append (SameMem.refl _)).append ((h.filterMap _).flatMap _)).append ?_
    cases decide (l = r)
    · unfold congruenceInsts
      exact h.flatMap _
    · exact SameMem.refl _
  | _ => exact SameMem.refl _

omit [Ord N] in
theorem gluingInsts_congr (A : BoundaryAlgebra N) :
    SameMem (gluingInsts A U) (gluingInsts A U') := by
  unfold gluingInsts
  refine SameMem.flatMap_congr fun b _ => SameMem.flatMap_congr fun cells _ => ?_
  cases decide (cells = [b])
  · exact h.flatMap _
  · exact SameMem.refl _

theorem instances_congr (σ : State N) : SameMem (instances σ U) (instances σ U') := by
  unfold instances
  refine ((((((((SameMem.refl _).append (heredityInsts_congr h _)).append ?_).append
    (SameMem.refl _)).append ?_).append (gluingInsts_congr h _)).append (SameMem.refl _)).append
    (SameMem.refl _))
  · exact (h.flatMap _).trans (SameMem.flatMap_congr fun a _ => shapeInsts_congr h σ a)
  · exact (h.flatMap _).trans (SameMem.flatMap_congr fun a _ => equivInsts_congr h _ a)

/-- **Universes with the same items give `Π(Σ)` the same rules.** -/
theorem piOn_congr (σ : State N) : SameMem (piOn σ U) (piOn σ U') := by
  unfold piOn
  rw [instRules_congr h]
  refine (((instances_congr h σ).flatMap _).append ?_).append ?_
  · unfold collRules
    exact SameMem.flatMap_congr fun _ _ => h.map _
  · unfold obsRules
    exact SameMem.flatMap_congr fun _ _ => h.flatMap _

end Rules

/-! ## `U(Σ, Q)` is the least set that holds the roots and is closed under `succs` -/

theorem mem_addNew_iff {x y : List α} [DecidableEq α] {a : α} :
    a ∈ addNew x y ↔ a ∈ x ∨ a ∈ y := by
  induction y generalizing x with
  | nil => simp [addNew]
  | cons b y ih =>
    unfold addNew
    cases hb : memB b x with
    | true =>
      have hbx := memB_iff.mp hb
      simp only [Bool.cond_true, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ hbx)
        · exact Or.inr h
    | false =>
      simp only [Bool.cond_false, ih, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_dedupB [DecidableEq α] {a : α} {l : List α} : a ∈ dedupB l ↔ a ∈ l := by
  induction l generalizing a with
  | nil => exact Iff.rfl
  | cons b l ih =>
    unfold dedupB
    cases hb : memB b (dedupB l) with
    | true =>
      have hbl : b ∈ l := ih.mp (memB_iff.mp hb)
      simp only [Bool.cond_true, List.mem_cons, ih]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hbl) id⟩
    | false => simp only [Bool.cond_false, List.mem_cons, ih]

theorem mem_roots {σ : State N} {Q : List (Item N)} {a : Item N} :
    a ∈ roots σ Q ↔ ∃ x ∈ σ.tracked ++ Q, x.canon = a := by
  unfold roots
  rw [mem_dedupB, List.mem_map]

theorem mem_growU {A : BoundaryAlgebra N} {H : List N} {U : List (Item N)} {a : Item N} :
    a ∈ growU A H U ↔ a ∈ U ∨ ∃ b ∈ U, a ∈ succs A H b := by
  unfold growU
  rw [mem_addNew_iff, List.mem_flatMap]

/-- `loop f` stays within a set that its start lies in and `f` keeps. -/
theorem loop_within [DecidableEq α] {f : List α → List α} {S : α → Prop}
    (hf : ∀ x, (∀ a ∈ x, S a) → ∀ a ∈ f x, S a) :
    ∀ k x, (∀ a ∈ x, S a) → ∀ a ∈ loop f k x, S a
  | 0, _, hx => hx
  | k + 1, x, hx => by
    unfold loop
    cases subB (f x) x
    · exact loop_within hf k (f x) (hf x hx)
    · exact hx

/-- `loop f` keeps its start when `f` does. -/
theorem sub_loop [DecidableEq α] {f : List α → List α} (hf : ∀ x, x ⊆ f x) : ∀ k x, x ⊆ loop f k x
  | 0, _ => fun _ h => h
  | k + 1, x => by
    unfold loop
    cases subB (f x) x
    · exact fun a ha => sub_loop hf k (f x) (hf x ha)
    · exact fun _ h => h

theorem roots_sub_univ (σ : State N) (Q : List (Item N)) : roots σ Q ⊆ univ σ Q :=
  sub_loop (fun _ _ ha => mem_growU.mpr (Or.inl ha)) _ _

/-- **Every item of `univ σ Q` lies in every set that holds the roots and is closed under
`succs`.** -/
theorem univ_sub_of_closed {σ : State N} {Q : List (Item N)} {S : Item N → Prop}
    (hroots : ∀ a ∈ roots σ Q, S a)
    (hclosed : ∀ a, S a → ∀ b ∈ succs σ.alg σ.alg.allHandles a, S b) :
    ∀ a ∈ univ σ Q, S a :=
  loop_within (fun _ hx a ha => by
    rcases mem_growU.mp ha with ha | ⟨b, hb, hab⟩
    · exact hx a ha
    · exact hclosed b (hx b hb) a hab) _ _ hroots

/-- A closed `univ σ Q` is closed under `succs`. -/
theorem univ_closed {σ : State N} {Q : List (Item N)} (hc : universeClosed σ Q = true) :
    ∀ a ∈ univ σ Q, ∀ b ∈ succs σ.alg σ.alg.allHandles a, b ∈ univ σ Q :=
  fun a ha _ hb => subB_iff.mp hc (mem_growU.mpr (Or.inr ⟨a, ha, hb⟩))

/-- **A universe grown from roots that lie in a closed universe lies in it.** -/
theorem univ_sub_univ {σ σ' : State N} {Q Q' : List (Item N)} (halg : σ'.alg = σ.alg)
    (hc : universeClosed σ Q = true) (hroots : ∀ a ∈ roots σ' Q', a ∈ univ σ Q) :
    ∀ a ∈ univ σ' Q', a ∈ univ σ Q :=
  univ_sub_of_closed hroots fun a ha b hb => univ_closed hc a ha b (halg ▸ hb)

/-- **`U(Σ, ∅)` lies in a closed `U(Σ, Q)`.** -/
theorem univ_nil_sub {σ : State N} {Q : List (Item N)} (hc : universeClosed σ Q = true) :
    ∀ a ∈ univ σ [], a ∈ univ σ Q :=
  univ_sub_univ rfl hc fun a ha => by
    obtain ⟨x, hx, rfl⟩ := mem_roots.mp ha
    rw [List.append_nil] at hx
    exact roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_left Q hx, rfl⟩)

/-- **Two closed universes over one algebra whose roots lie in each other have the same items.** In
particular `U(Σ, Q)` depends only on the members of its roots. -/
theorem univ_sameMem {σ σ' : State N} {Q Q' : List (Item N)} (halg : σ'.alg = σ.alg)
    (hc : universeClosed σ Q = true) (hc' : universeClosed σ' Q' = true)
    (hr : ∀ a ∈ roots σ' Q', a ∈ univ σ Q) (hr' : ∀ a ∈ roots σ Q, a ∈ univ σ' Q') :
    SameMem (univ σ' Q') (univ σ Q) := fun a =>
  ⟨univ_sub_univ halg hc hr a, univ_sub_univ halg.symm hc' hr' a⟩

end Pi

end ULFormal
