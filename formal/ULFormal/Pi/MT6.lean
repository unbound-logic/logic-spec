import ULFormal.Pi.Cover

/-!
# MT-6 for `Π(Σ)`

`spec/metatheory.md` MT-6 read for the program of `spec/core.md` §5 item 14. Its three parts:

* **Part 1, Pure Cancellation.** `State.retract` and `State.withdraw` model `Retract(g)` and
  `Withdraw(c)` (item 7). Lean's `State` carries no identifiers, so they name the observation or the
  constraint by its position; a position past the end names nothing and leaves the state as it was,
  as the kernel's `retract` of an unknown identifier does. A retracted observation and a withdrawn
  incompatibility or collapse leave their items in `history`, so they stay tracked (reading-past-transition-items and reading-withdrawn-constraints).
  `BoundaryAlgebra.covers` holds the witnessed covers, so `Withdraw` of a cover keeps a sub-family
  of them (`Constraint.covers`): the witnessed covers are the valid registered covers closed under
  Axioms 2–4 of item 5, each judged against the boundaries alone, so a smaller registry witnesses
  fewer covers. Each transition only deletes (`State.Shrinks`: `retract_shrinks`,
  `withdraw_shrinks`), and `U(Σ, Q)` keeps its items (`univ_shrinks`, with no closedness
  hypothesis). Every rule of the program after the transition is a rule before it, except where a
  withdrawn cover lets a larger cover become minimal; that cover contains a minimal cover of the
  state before, whose instance concludes the same from fewer premises (`instances_dominated`). So
  derivability with every `not obs(…)` literal read as satisfied, the relaxation `Π⁺`, can only
  shrink (`piOn₂_derivable_shrinks`), and every atom true or undefined after the transition is
  derivable in `Π⁺` before it (`piOn₂_mt6_reveal_only`; `pi_mt6_retract_reveal_only` and
  `pi_mt6_withdraw_reveal_only` for present records). The particular case is MT-1 (2) for the state
  after: a slot with no record derivable in `Π⁺` is `Open` (`piOn₂_mt6_open_unless_derivable`).
* **Part 2, Quarantine Reinstatement**, a claim about the single state `Σ' = Retract(g⁻)(Σ)`, proved
  for every state: an atom derivable by rules whose `not obs(B'', A'')` literals each have
  `coll(B''', A'')` underivable in `Π⁺` for every `B''' ⊑ B''` is true
  (`piOn₂_mt6_true_through_safe_slots`), and with no `(B', -, A)`, `B' ⊑ B`, derivable in `Π⁺`, the
  slot of a base observation `+A [g⁺]` is `Grounded` and `+A [g⁺]` is `Live`
  (`piOn₂_mt6_reinstatement`).
* **Part 3, Vertical Non-Commutativity**, is the counterexample `pi_mt6_vertical_non_commutative` of
  `ULFormal.Pi.ExamplesMT6`.

The results are stated for `piOn₂ σ U₀ U` with any strata `U₀` and `U`, and the forms for
`pi σ Q = piOn₂ σ U(Σ, ∅) U(Σ, Q)` follow. Reflection values are data of `Σ`
(`State.reflections`), and `Retract` and `Withdraw` keep them (`State.Shrinks.reflections`), which
reads Part 1's premise that both stages give every reflection the same values. Before they were
modelled, the written proof read them as base facts over the strata of the state they belong to:
with `Σ*` holding them as base observations, `Π(Σ)` is `piOn₂ Σ* U(Σ, ∅) U(Σ, Q)`, not `pi Σ* Q`,
whose strata may differ when a reflection item is only queried. `piOn₂_mt6_reveal_only_addObs` is
Part 1 for those programs, when both states hold the same values. A recorded theorem stays in `Σ` through `Retract` and `Withdraw`, and is in force after one only
if it was before (`State.Shrinks.inForce`): retracting an observation it names or withdrawing a cover
it names takes it out of force, so its instance only disappears.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-! ## The transitions -/

/-- `Retract(g)` for the base observation at position `i` of `G±`: it no longer supplies a Base
record, and its item joins the items of past transitions, so it stays tracked (reading-past-transition-items). -/
def State.retract (σ : State N) (i : Nat) : State N :=
  { σ with
    observations := σ.observations.eraseIdx i
    history := σ.history ++ σ.observations[i]?.toList.map (·.item)
    historyOn := σ.historyOn ++ σ.observations[i]?.toList.map fun o => (o.b, o.item) }

/-- A constraint of `C_B` that `Withdraw` names (item 7): an incompatibility, a structural collapse,
a closure or a slot closure by its position, or the witnessed covers that stay witnessed once a
cover is withdrawn, `keep b cells` for each witnessed cover `cells` of `b`, which also judges the
covers that recorded theorems name (`BoundaryAlgebra.witnessed`). -/
inductive Constraint (N : Type) where
  | incompatibility (i : Nat)
  | collapse (i : Nat)
  | closure (i : Nat)
  | slotClosure (i : Nat)
  | covers (keep : N → List N → Bool)

/-- `Withdraw(c)`: the constraint is no longer in force; the items an incompatibility or a collapse
names join the items of past transitions, and a closure, a slot closure or a cover names none
(reading-withdrawn-constraints). -/
def State.withdraw (σ : State N) : Constraint N → State N
  | .incompatibility i =>
    { σ with
      incompatibilities := σ.incompatibilities.eraseIdx i
      history := σ.history ++ σ.incompatibilities[i]?.toList.flatMap fun c => [c.left, c.right]
      historyOn :=
        σ.historyOn ++ σ.incompatibilities[i]?.toList.flatMap fun c => [(c.b, c.left), (c.b, c.right)] }
  | .collapse i =>
    { σ with
      collapses := σ.collapses.eraseIdx i
      history := σ.history ++ σ.collapses[i]?.toList.flatMap fun c => [c.item, .imp c.item .bot]
      historyOn :=
        σ.historyOn ++ σ.collapses[i]?.toList.flatMap fun c => [(c.b, c.item), (c.b, .imp c.item .bot)] }
  | .closure i => { σ with closed := σ.closed.eraseIdx i }
  | .slotClosure i => { σ with slotClosed := σ.slotClosed.eraseIdx i }
  | .covers keep =>
    { σ with
      alg := { σ.alg with
        covers := fun b => (σ.alg.covers b).filter (keep b)
        witnessed := fun b cells => σ.alg.witnessed b cells && keep b cells } }

/-- `Observe±(B, A, w)`: the base observation `o` is added. -/
def State.observe (σ : State N) (o : Observation N) : State N := σ.addObs [o]

/-- **`σ'` only deletes from `σ`**: the same boundary algebra but for a sub-family of its witnessed
covers, a subset of each of the observations, incompatibilities, collapses, closures, slot
closures, recorded theorems and reflection values, and the same tracked items. -/
structure State.Shrinks [Ord N] (σ' σ : State N) : Prop where
  alg : σ'.alg = { σ.alg with covers := σ'.alg.covers, witnessed := σ'.alg.witnessed }
  covers : ∀ b, ∀ cells ∈ σ'.alg.covers b, cells ∈ σ.alg.covers b
  witnessed : ∀ b cells, σ'.alg.witnessed b cells = true → σ.alg.witnessed b cells = true
  theorems : ∀ t ∈ σ'.theorems, t ∈ σ.theorems
  reflections : ∀ v ∈ σ'.reflections, v ∈ σ.reflections
  observations : ∀ o ∈ σ'.observations, o ∈ σ.observations
  incompatibilities : ∀ c ∈ σ'.incompatibilities, c ∈ σ.incompatibilities
  collapses : ∀ c ∈ σ'.collapses, c ∈ σ.collapses
  closed : ∀ d ∈ σ'.closed, d ∈ σ.closed
  slotClosed : ∀ p ∈ σ'.slotClosed, p ∈ σ.slotClosed
  tracked : SameMem σ'.tracked σ.tracked

/-! ## Each transition only deletes -/

section Shrinks

variable [Ord N]

omit [Ord N] in
theorem State.mem_tracked {σ : State N} {x : Item N} :
    x ∈ σ.tracked ↔ x ∈ σ.observations.map (·.item) ∨
      x ∈ σ.incompatibilities.flatMap (fun c => [c.left, c.right]) ∨
      x ∈ σ.collapses.flatMap (fun c => [c.item, .imp c.item .bot]) ∨ x ∈ σ.history ∨
      x ∈ [Item.bot] ∨ x ∈ σ.theorems.flatMap RecordedTheorem.items := by
  simp only [State.tracked, List.mem_append, or_assoc]

theorem mem_of_mem_getElem?_toList {α : Type} {l : List α} {i : Nat} {a : α}
    (h : a ∈ l[i]?.toList) : a ∈ l := by
  cases hl : l[i]? with
  | none => rw [hl] at h; exact absurd h List.not_mem_nil
  | some b =>
    rw [hl] at h
    rw [List.mem_singleton.mp h]
    exact List.mem_of_getElem? hl

/-- A member of `l` stays after erasing position `i`, or is what that position held. (Core's
`List.mem_eraseIdx_iff_getElem?` depends on `Classical.choice`.) -/
theorem mem_eraseIdx_or {α : Type} {a : α} :
    ∀ {l : List α} {i : Nat}, a ∈ l → a ∈ l.eraseIdx i ∨ a ∈ l[i]?.toList
  | b :: t, 0, h => by
    rw [List.eraseIdx_cons_zero, List.getElem?_cons_zero]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr (List.mem_singleton_self _)
    · exact Or.inl h
  | b :: t, i + 1, h => by
    rw [List.eraseIdx_cons_succ, List.getElem?_cons_succ]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
    · rcases mem_eraseIdx_or (i := i) h with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inr h))
      · exact Or.inr h

/-- Erasing a position and appending what it held keeps the members of a `flatMap`. -/
theorem sameMem_eraseIdx_flatMap {α β : Type} (l : List α) (i : Nat) (f : α → List β) :
    SameMem ((l.eraseIdx i).flatMap f ++ l[i]?.toList.flatMap f) (l.flatMap f) := fun x => by
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
    · exact ⟨a, List.mem_of_mem_eraseIdx ha, hx⟩
    · exact ⟨a, mem_of_mem_getElem?_toList ha, hx⟩
  · rintro ⟨a, ha, hx⟩
    rcases mem_eraseIdx_or (i := i) ha with ha | ha
    · exact Or.inl ⟨a, ha, hx⟩
    · exact Or.inr ⟨a, ha, hx⟩

theorem sameMem_eraseIdx_map {α β : Type} (l : List α) (i : Nat) (f : α → β) :
    SameMem ((l.eraseIdx i).map f ++ l[i]?.toList.map f) (l.map f) := fun x => by
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
    · exact ⟨a, List.mem_of_mem_eraseIdx ha, hx⟩
    · exact ⟨a, mem_of_mem_getElem?_toList ha, hx⟩
  · rintro ⟨a, ha, hx⟩
    rcases mem_eraseIdx_or (i := i) ha with ha | ha
    · exact Or.inl ⟨a, ha, hx⟩
    · exact Or.inr ⟨a, ha, hx⟩

/-- **`Retract(g)` only deletes**, and its item stays tracked. -/
theorem retract_shrinks (σ : State N) (i : Nat) : (σ.retract i).Shrinks σ where
  alg := rfl
  covers := fun _ _ h => h
  witnessed := fun _ _ h => h
  theorems := fun _ h => h
  reflections := fun _ h => h
  observations := fun _ h => List.mem_of_mem_eraseIdx h
  incompatibilities := fun _ h => h
  collapses := fun _ h => h
  closed := fun _ h => h
  slotClosed := fun _ h => h
  tracked := fun x => by
    have e := sameMem_eraseIdx_map σ.observations i (·.item) x
    simp only [State.mem_tracked, State.retract, List.mem_append] at e ⊢
    constructor
    · rintro (h | h | h | (h | h) | h)
      · exact Or.inl (e.mp (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (e.mp (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (h | h | h | h | h)
      · rcases e.mpr h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **`Withdraw(c)` only deletes**, and the items it names stay tracked. -/
theorem withdraw_shrinks (σ : State N) : ∀ c : Constraint N, (σ.withdraw c).Shrinks σ
  | .incompatibility i => {
      alg := rfl
      covers := fun _ _ h => h
      witnessed := fun _ _ h => h
      theorems := fun _ h => h
      reflections := fun _ h => h
      observations := fun _ h => h
      incompatibilities := fun _ h => List.mem_of_mem_eraseIdx h
      collapses := fun _ h => h
      closed := fun _ h => h
      slotClosed := fun _ h => h
      tracked := fun x => by
        have e := sameMem_eraseIdx_flatMap σ.incompatibilities i (fun c => [c.left, c.right]) x
        simp only [State.mem_tracked, State.withdraw, List.mem_append] at e ⊢
        constructor
        · rintro (h | h | h | (h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl (e.mp (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl (e.mp (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · rintro (h | h | h | h | h)
          · exact Or.inl h
          · rcases e.mpr h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))) }
  | .collapse i => {
      alg := rfl
      covers := fun _ _ h => h
      witnessed := fun _ _ h => h
      theorems := fun _ h => h
      reflections := fun _ h => h
      observations := fun _ h => h
      incompatibilities := fun _ h => h
      collapses := fun _ h => List.mem_of_mem_eraseIdx h
      closed := fun _ h => h
      slotClosed := fun _ h => h
      tracked := fun x => by
        have e := sameMem_eraseIdx_flatMap σ.collapses i (fun c => [c.item, .imp c.item .bot]) x
        simp only [State.mem_tracked, State.withdraw, List.mem_append] at e ⊢
        constructor
        · rintro (h | h | h | (h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl (e.mp (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl (e.mp (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · rintro (h | h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rcases e.mpr h with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))) }
  | .closure _ => {
      alg := rfl
      covers := fun _ _ h => h
      witnessed := fun _ _ h => h
      theorems := fun _ h => h
      reflections := fun _ h => h
      observations := fun _ h => h
      incompatibilities := fun _ h => h
      collapses := fun _ h => h
      closed := fun _ h => List.mem_of_mem_eraseIdx h
      slotClosed := fun _ h => h
      tracked := SameMem.refl _ }
  | .slotClosure _ => {
      alg := rfl
      covers := fun _ _ h => h
      witnessed := fun _ _ h => h
      theorems := fun _ h => h
      reflections := fun _ h => h
      observations := fun _ h => h
      incompatibilities := fun _ h => h
      collapses := fun _ h => h
      closed := fun _ h => h
      slotClosed := fun _ h => List.mem_of_mem_eraseIdx h
      tracked := SameMem.refl _ }
  | .covers _ => {
      alg := rfl
      covers := fun _ _ h => (List.mem_filter.mp h).1
      witnessed := fun _ _ h => (Bool.and_eq_true _ _).mp h |>.1
      theorems := fun _ h => h
      reflections := fun _ h => h
      observations := fun _ h => h
      incompatibilities := fun _ h => h
      collapses := fun _ h => h
      closed := fun _ h => h
      slotClosed := fun _ h => h
      tracked := SameMem.refl _ }

/-- **Shrinking survives adding the same observations to both states**, as the values of reflection
items are added when both states give each reflection the same value. -/
theorem State.Shrinks.addObs {σ' σ : State N} (h : σ'.Shrinks σ) (extra : List (Observation N)) :
    (σ'.addObs extra).Shrinks (σ.addObs extra) where
  alg := h.alg
  covers := h.covers
  witnessed := h.witnessed
  theorems := h.theorems
  reflections := h.reflections
  observations := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact List.mem_append_left _ (h.observations o ho)
    · exact List.mem_append_right _ ho
  incompatibilities := h.incompatibilities
  collapses := h.collapses
  closed := h.closed
  slotClosed := h.slotClosed
  tracked := fun x => by
    rw [mem_tracked_addObs, mem_tracked_addObs, h.tracked x]

end Shrinks

/-! ## `U(Σ, Q)` keeps its items -/

section Universe

variable [DecidableEq N]

theorem nodup_dedupB {α : Type} [DecidableEq α] : ∀ l : List α, (dedupB l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    unfold dedupB
    cases h : memB a (dedupB l) with
    | true => exact nodup_dedupB l
    | false => exact List.nodup_cons.mpr ⟨memB_false.mp h, nodup_dedupB l⟩

theorem foldl_add_erase {α : Type} [DecidableEq α] (f : α → Nat) {a : α} :
    ∀ {l : List α} (k : Nat), a ∈ l →
      l.foldl (fun n x => n + f x) k = (l.erase a).foldl (fun n x => n + f x) (k + f a)
  | b :: l, k, h => by
    cases decEq b a with
    | isTrue e =>
      subst e
      rw [List.erase_cons_head]
      rfl
    | isFalse e =>
      have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.erase_cons_tail (by simpa using e), List.foldl_cons, List.foldl_cons,
        foldl_add_erase f (k + f b) ha, Nat.add_right_comm]

/-- Core's `List.mem_erase_of_ne` depends on `Classical.choice`. -/
theorem mem_erase_of_ne' {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ l.erase a
  | b :: t, h => by
    cases decEq b a with
    | isTrue e =>
      subst e
      rw [List.erase_cons_head]
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hne
      · exact h
    | isFalse e =>
      rw [List.erase_cons_tail (by simpa using e)]
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (mem_erase_of_ne' hne h))

/-- In a duplicate-free list, erasing `a` leaves no `a`. (Core's `List.Nodup.mem_erase_iff`
depends on `Classical.choice`.) -/
theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l.erase a → x ≠ a
  | b :: t, d, h => by
    obtain ⟨hbt, dt⟩ := List.nodup_cons.mp d
    cases decEq b a with
    | isTrue e =>
      subst e
      rw [List.erase_cons_head] at h
      intro e'
      apply hbt
      rw [← e']
      exact h
    | isFalse e =>
      rw [List.erase_cons_tail (by simpa using e)] at h
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ e
      · exact ne_of_mem_erase_nodup dt h

/-- Two duplicate-free lists with the same members have the same sum. -/
theorem foldl_add_sameMem {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l₁ l₂ : List α} (k : Nat), l₁.Nodup → l₂.Nodup → SameMem l₁ l₂ →
      l₁.foldl (fun n x => n + f x) k = l₂.foldl (fun n x => n + f x) k
  | [], [], _, _, _, _ => rfl
  | [], b :: _, _, _, _, h => absurd ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) List.not_mem_nil
  | a :: t, l₂, k, d₁, d₂, h => by
    have ha : a ∈ l₂ := (h a).mp (List.mem_cons.mpr (Or.inl rfl))
    rw [List.foldl_cons, foldl_add_erase f k ha]
    obtain ⟨hat, dt⟩ := List.nodup_cons.mp d₁
    refine foldl_add_sameMem f (k + f a) dt (List.Nodup.erase a d₂) fun x => ?_
    constructor
    · intro hx
      refine mem_erase_of_ne' (fun e => hat ?_) ((h x).mp (List.mem_cons.mpr (Or.inr hx)))
      rw [← e]
      exact hx
    · intro hx
      rcases List.mem_cons.mp ((h x).mpr (List.mem_of_mem_erase hx)) with e | hx'
      · exact absurd e (ne_of_mem_erase_nodup d₂ hx)
      · exact hx'

theorem subB_congr {α : Type} [DecidableEq α] {x x' y y' : List α} (hx : SameMem x x')
    (hy : SameMem y y') : subB x y = subB x' y' :=
  Bool.eq_iff_iff.mpr
    ⟨fun h => subB_iff.mpr fun a ha => (hy a).mp (subB_iff.mp h ((hx a).mpr ha)),
      fun h => subB_iff.mpr fun a ha => (hy a).mpr (subB_iff.mp h ((hx a).mp ha))⟩

/-- `loop f` gives lists with the same members from starts with the same members, when `f` does. -/
theorem loop_congr {α : Type} [DecidableEq α] {f : List α → List α}
    (hf : ∀ x y, SameMem x y → SameMem (f x) (f y)) :
    ∀ k x y, SameMem x y → SameMem (loop f k x) (loop f k y)
  | 0, _, _, h => h
  | k + 1, x, y, h => by
    unfold loop
    rw [subB_congr (hf x y h) h]
    cases subB (f y) y
    · exact loop_congr hf k (f x) (f y) (hf x y h)
    · exact h

variable [Ord N]

theorem growU_congr {A : BoundaryAlgebra N} {H : List N} {x y : List (Item N)} (h : SameMem x y) :
    SameMem (growU A H x) (growU A H y) := fun a => by
  rw [mem_growU, mem_growU]
  constructor
  · rintro (ha | ⟨b, hb, hab⟩)
    · exact Or.inl ((h a).mp ha)
    · exact Or.inr ⟨b, (h b).mp hb, hab⟩
  · rintro (ha | ⟨b, hb, hab⟩)
    · exact Or.inl ((h a).mpr ha)
    · exact Or.inr ⟨b, (h b).mpr hb, hab⟩

variable {σ' σ : State N}

theorem roots_shrinks (h : σ'.Shrinks σ) (Q : List (Item N)) : SameMem (roots σ' Q) (roots σ Q) :=
  fun a => by
    rw [mem_roots, mem_roots]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left Q ((h.tracked x).mp hx)
      · exact List.mem_append_right _ hx
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left Q ((h.tracked x).mpr hx)
      · exact List.mem_append_right _ hx

theorem State.Shrinks.growU_eq (h : σ'.Shrinks σ) :
    growU σ'.alg σ'.alg.allHandles = growU σ.alg σ.alg.allHandles := by
  rw [h.alg]
  rfl

/-- **`U(Σ, Q)` keeps its items** across a transition that only deletes: its roots have the same
members, so the same fuel, and `univ` grows them alike. No closedness hypothesis is needed. -/
theorem univ_shrinks (h : σ'.Shrinks σ) (Q : List (Item N)) : SameMem (univ σ' Q) (univ σ Q) := by
  unfold univ
  have hfuel : universeFuel σ' Q = universeFuel σ Q :=
    foldl_add_sameMem Item.size 1 (nodup_dedupB _) (nodup_dedupB _) (roots_shrinks h Q)
  rw [h.growU_eq, hfuel]
  exact loop_congr (fun _ _ => growU_congr) _ _ _ (roots_shrinks h Q)

end Universe

/-! ## Every rule after the transition is dominated by a rule before it -/

/-- `i₀` concludes what `i` concludes from some of the requirements of `i`. -/
def Inst.Below (i₀ i : Inst N) : Prop :=
  i₀.b = i.b ∧ i₀.p = i.p ∧ i₀.a = i.a ∧ ∀ alts ∈ i₀.reqs, alts ∈ i.reqs

theorem Inst.Below.refl (i : Inst N) : i.Below i := ⟨rfl, rfl, rfl, fun _ h => h⟩

/-- Each choice meets each requirement with one of its alternatives. -/
theorem choices_pick {α : Type} :
    ∀ {L : List (List (List α))} {ps : List α}, ps ∈ choices L →
      ∀ alts ∈ L, ∃ alt ∈ alts, ∀ x ∈ alt, x ∈ ps
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, _, h, alts, halts => by
    obtain ⟨alt, halt, hps⟩ := List.mem_flatMap.mp h
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hps
    rcases List.mem_cons.mp halts with rfl | halts
    · exact ⟨alt, halt, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨alt', h1, h2⟩ := choices_pick hqs alts halts
      exact ⟨alt', h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩

/-- A choice for more requirements contains a choice for fewer. -/
theorem choices_restrict {α : Type} :
    ∀ {L L' : List (List (List α))} {ps' : List α}, (∀ alts ∈ L, alts ∈ L') → ps' ∈ choices L' →
      ∃ ps ∈ choices L, ∀ x ∈ ps, x ∈ ps'
  | [], _, _, _, _ => ⟨[], List.mem_singleton_self _, fun _ h => absurd h List.not_mem_nil⟩
  | alts :: _, _, _, hL, h => by
    obtain ⟨alt, halt, hsub⟩ := choices_pick h alts (hL alts (List.mem_cons.mpr (Or.inl rfl)))
    obtain ⟨ps, hps, hsub'⟩ := choices_restrict (fun a ha => hL a (List.mem_cons.mpr (Or.inr ha))) h
    refine ⟨alt ++ ps, List.mem_flatMap.mpr ⟨alt, halt, List.mem_map.mpr ⟨ps, hps, rfl⟩⟩,
      fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hsub x hx
    · exact hsub' x hx

section Domination

variable [DecidableEq N] [Ord N] {σ' σ : State N}

omit [DecidableEq N] in
theorem State.Shrinks.bounds (h : σ'.Shrinks σ) : σ'.alg.bounds = σ.alg.bounds := by
  rw [h.alg]

omit [DecidableEq N] in
theorem State.Shrinks.handles (h : σ'.Shrinks σ) : σ'.alg.handles = σ.alg.handles := by
  rw [h.alg]

omit [DecidableEq N] in
theorem State.Shrinks.bot (h : σ'.Shrinks σ) : σ'.alg.bot = σ.alg.bot := by
  rw [h.alg]

omit [DecidableEq N] in
theorem State.Shrinks.subs (h : σ'.Shrinks σ) : σ'.alg.subs = σ.alg.subs := by
  rw [h.alg]
  rfl

theorem State.Shrinks.heredity (h : σ'.Shrinks σ) (U : List (Item N)) :
    heredityInsts σ'.alg U = heredityInsts σ.alg U := by
  rw [h.alg]
  rfl

omit [DecidableEq N] in
theorem State.Shrinks.cut (h : σ'.Shrinks σ) (x c : Item N) :
    cutInsts σ'.alg x c = cutInsts σ.alg x c := by
  rw [h.alg]
  rfl

theorem State.Shrinks.equiv (h : σ'.Shrinks σ) (U : List (Item N)) (a : Item N) :
    equivInsts σ'.alg U a = equivInsts σ.alg U a := by
  rw [h.alg]
  rfl

omit [DecidableEq N] in
theorem State.Shrinks.obsRules (h : σ'.Shrinks σ) (U : List (Item N)) :
    obsRules σ'.alg U = obsRules σ.alg U := by
  rw [h.alg]
  rfl

theorem State.Shrinks.closedD (h : σ'.Shrinks σ) (d : N) :
    (memB d σ'.closed && !decide (d = σ'.alg.bot)) = true →
      (memB d σ.closed && !decide (d = σ.alg.bot)) = true := by
  rw [h.bot, Bool.and_eq_true, Bool.and_eq_true]
  exact fun ⟨hd, hb⟩ => ⟨memB_iff.mpr (h.closed d (memB_iff.mp hd)), hb⟩

/-- A shrink can only turn the gate of the enumerative rules off: it keeps no closure and no slot
closure that `σ` lacks, and the same `⊥_B`. -/
theorem State.Shrinks.gate (h : σ'.Shrinks σ) (k : QKind) (d : N) (a : Item N) :
    quantGate σ' k d a = true → quantGate σ k d a = true := by
  have hs : σ'.slotD d a = true → σ.slotD d a = true := fun hs => by
    unfold State.slotD at hs ⊢
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hs
    exact List.any_eq_true.mpr ⟨p, h.slotClosed p hp, hpe⟩
  have hc : memB d σ'.closed = true → memB d σ.closed = true := fun hd =>
    memB_iff.mpr (h.closed d (memB_iff.mp hd))
  cases k
  · show ((memB d σ'.closed || σ'.slotD d a) && !decide (d = σ'.alg.bot)) = true →
      ((memB d σ.closed || σ.slotD d a) && !decide (d = σ.alg.bot)) = true
    rw [h.bot, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    exact fun ⟨hd, hb⟩ => ⟨hd.imp hc hs, hb⟩
  · show (memB d σ'.closed && !decide (d = σ'.alg.bot)) = true →
      (memB d σ.closed && !decide (d = σ.alg.bot)) = true
    rw [h.bot, Bool.and_eq_true, Bool.and_eq_true]
    exact fun ⟨hd, hb⟩ => ⟨hc hd, hb⟩

/-- **A minimal witnessed cover after a cover withdrawal contains a minimal witnessed cover
before it.** It is the identity cover or a witnessed cover of `σ'`, so a cover that `σ` reads, and
every such cover contains a minimal one (`exists_minimal_sub`). -/
theorem State.Shrinks.minimalCovers_below (h : σ'.Shrinks σ) {b : N} {cells' : List N}
    (hc : cells' ∈ σ'.alg.minimalCovers b) :
    ∃ cells ∈ σ.alg.minimalCovers b, ∀ c ∈ cells, c ∈ cells' := by
  rcases BoundaryAlgebra.mem_allCovers.mp (BoundaryAlgebra.allCovers_of_minimal hc) with rfl | hc'
  · exact BoundaryAlgebra.exists_minimal_sub (BoundaryAlgebra.identity_mem_allCovers _ _)
  · exact BoundaryAlgebra.exists_minimal_sub
      (BoundaryAlgebra.mem_allCovers.mpr (Or.inr (h.covers b _ hc')))

omit [DecidableEq N] [Ord N] in
/-- The quantifier instances without a closure are among those with it. -/
theorem quantInsts_mono {b : N} {a : Item N} {k : QKind} {c c' : Bool}
    {ws : List (Item N × Option (Item N))} (hc : c = true → c' = true) {i : Inst N}
    (hi : i ∈ quantInsts b a k c ws) : i ∈ quantInsts b a k c' ws := by
  cases c with
  | true => rw [hc rfl]; exact hi
  | false =>
    cases c' with
    | false => exact hi
    | true =>
      cases k <;>
        simp only [quantInsts, Bool.cond_false, Bool.cond_true, List.append_nil,
          List.mem_append] at hi ⊢ <;>
        exact Or.inl hi

/-- The instances keyed by the shape of an item: each instance of `σ'` has one of `σ` below it. -/
theorem State.Shrinks.shapeInsts_below (h : σ'.Shrinks σ) {U : List (Item N)} {a : Item N}
    {i : Inst N} (hi : i ∈ shapeInsts σ' U a) : ∃ i₀ ∈ shapeInsts σ U a, i₀.Below i := by
  have hB := h.bounds
  have hH := h.handles
  have hC := h.cut
  cases a with
  | flip x =>
    refine ⟨i, ?_, Inst.Below.refl i⟩
    simp only [shapeInsts, hB] at hi ⊢
    exact hi
  | and x y =>
    refine ⟨i, ?_, Inst.Below.refl i⟩
    simp only [shapeInsts, hB] at hi ⊢
    exact hi
  | imp x c =>
    refine ⟨i, ?_, Inst.Below.refl i⟩
    simp only [shapeInsts, hB, hC] at hi ⊢
    exact hi
  | quant k d body =>
    simp only [shapeInsts, hB, hH] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact ⟨i, List.mem_flatMap.mpr ⟨b, hb, quantInsts_mono (h.gate k d (.quant k d body)) hi⟩,
      Inst.Below.refl i⟩
  | quantC k d body δ =>
    simp only [shapeInsts, hB, hH] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact ⟨i, List.mem_flatMap.mpr ⟨b, hb, quantInsts_mono (h.gate k d (.quantC k d body δ)) hi⟩,
      Inst.Below.refl i⟩
  | or x y =>
    simp only [shapeInsts, hB, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_singleton] at hi ⊢
    rcases hi with ⟨b, hb, ⟨cells', hc, rfl⟩ | rfl⟩ | hi
    · obtain ⟨cells, hcs, hsub⟩ := h.minimalCovers_below hc
      refine ⟨⟨b, .pos, .or x y, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩,
        Or.inl ⟨b, hb, Or.inl ⟨cells, hcs, rfl⟩⟩, rfl, rfl, rfl, fun alts halts => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts
      exact List.mem_map.mpr ⟨c, hsub c hc, rfl⟩
    · exact ⟨_, Or.inl ⟨b, hb, Or.inr rfl⟩, Inst.Below.refl _⟩
    · exact ⟨i, Or.inr hi, Inst.Below.refl i⟩
  | atom _ _ => simp only [shapeInsts] at hi; exact absurd hi List.not_mem_nil
  | equiv _ _ _ => simp only [shapeInsts] at hi; exact absurd hi List.not_mem_nil
  | bot => simp only [shapeInsts] at hi; exact absurd hi List.not_mem_nil
  | refl _ _ _ _ _ => simp only [shapeInsts] at hi; exact absurd hi List.not_mem_nil
  | ref _ => simp only [shapeInsts] at hi; exact absurd hi List.not_mem_nil

omit [Ord N] in
theorem mem_gluingInsts {A : BoundaryAlgebra N} {U : List (Item N)} {i : Inst N} :
    i ∈ gluingInsts A U ↔ ∃ b ∈ A.bounds, ∃ cells ∈ A.minimalCovers b, cells ≠ [b] ∧
      ∃ a ∈ U, ∃ p ∈ pols, i = ⟨b, p, a, cells.map fun c => [[L c p a]]⟩ := by
  unfold gluingInsts
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, cells, hc, hi⟩
    cases hd : decide (cells = [b]) with
    | true => simp only [hd, Bool.cond_true] at hi; exact absurd hi List.not_mem_nil
    | false =>
      simp only [hd, Bool.cond_false, List.mem_flatMap, List.mem_map] at hi
      obtain ⟨a, ha, p, hp, rfl⟩ := hi
      exact ⟨b, hb, cells, hc, of_decide_eq_false hd, a, ha, p, hp, rfl⟩
  · rintro ⟨b, hb, cells, hc, hne, a, ha, p, hp, rfl⟩
    refine ⟨b, hb, cells, hc, ?_⟩
    simp only [decide_eq_false hne, Bool.cond_false, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, p, hp, rfl⟩

/-- Cover-Gluing: an instance of `σ'` has one of `σ` below it, unless the minimal cover of `σ`
inside its cover is the identity `{B}`, which has no Gluing instance; then its own `Live`
conclusion is among its premises. -/
theorem State.Shrinks.gluing_dominated (h : σ'.Shrinks σ) {U : List (Item N)} {i : Inst N}
    (hi : i ∈ gluingInsts σ'.alg U) :
    (∃ i₀ ∈ gluingInsts σ.alg U, i₀.Below i) ∨ [[L i.b i.p i.a]] ∈ i.reqs := by
  obtain ⟨b, hb, cells', hc, _, a, ha, p, hp, rfl⟩ := mem_gluingInsts.mp hi
  obtain ⟨cells, hcs, hsub⟩ := h.minimalCovers_below hc
  cases decEq cells [b] with
  | isTrue e =>
    subst e
    exact Or.inr (List.mem_map.mpr ⟨b, hsub b (List.mem_singleton_self b), rfl⟩)
  | isFalse e =>
    refine Or.inl ⟨⟨b, p, a, cells.map fun c => [[L c p a]]⟩,
      mem_gluingInsts.mpr ⟨b, h.bounds ▸ hb, cells, hcs, e, a, ha, p, hp, rfl⟩, rfl, rfl, rfl,
      fun alts halts => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts
    exact List.mem_map.mpr ⟨c, hsub c hc, rfl⟩

theorem mem_instances {σ : State N} {U : List (Item N)} {i : Inst N} :
    i ∈ instances σ U ↔ i ∈ baseInsts σ ∨ i ∈ structuralInsts σ ∨ i ∈ heredityInsts σ.alg U ∨
      (∃ a ∈ U, i ∈ shapeInsts σ U a) ∨ i ∈ incompInsts σ ∨ (∃ a ∈ U, i ∈ equivInsts σ.alg U a) ∨
      i ∈ gluingInsts σ.alg U ∨ i ∈ thmInsts σ ∨ i ∈ reflInsts σ := by
  simp only [instances, List.mem_append, List.mem_flatMap, or_assoc]

/-- An instance of `σ'` is dominated in `σ`: an instance of `σ` lies below it, or its own `Live`
conclusion is among its premises. -/
def Dominated (σ : State N) (U : List (Item N)) (i : Inst N) : Prop :=
  (∃ i₀ ∈ instances σ U, i₀.Below i) ∨ [[L i.b i.p i.a]] ∈ i.reqs

/-- A recorded theorem in force after a transition that only deletes was in force before it. -/
theorem State.Shrinks.inForce (h : σ'.Shrinks σ) {t : RecordedTheorem N} (hf : t.inForce σ' = true) :
    t.inForce σ = true := by
  unfold RecordedTheorem.inForce at hf ⊢
  rw [Bool.and_eq_true] at hf ⊢
  refine ⟨List.all_eq_true.mpr fun o ho => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
  · exact memB_iff.mpr (h.observations o (memB_iff.mp (List.all_eq_true.mp hf.1 o ho)))
  · exact h.witnessed _ _ (List.all_eq_true.mp hf.2 c hc)

/-- **Every instance after a transition that only deletes is dominated by the instances before
it.** -/
theorem State.Shrinks.instances_dominated (h : σ'.Shrinks σ) {U : List (Item N)} {i : Inst N}
    (hi : i ∈ instances σ' U) : Dominated σ U i := by
  rcases mem_instances.mp hi with hi | hi | hi | ⟨a, ha, hi⟩ | hi | ⟨a, ha, hi⟩ | hi | hi | hi
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact Or.inl ⟨_, mem_instances.mpr (Or.inl (List.mem_map.mpr ⟨o, h.observations o ho, rfl⟩)),
      Inst.Below.refl _⟩
  · refine Or.inl ⟨i, mem_instances.mpr (Or.inr (Or.inl ?_)), Inst.Below.refl i⟩
    unfold structuralInsts at hi ⊢
    rw [h.bounds] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ hi
    · obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, h.collapses c hc, hi⟩)
  · rw [h.heredity] at hi
    exact Or.inl ⟨i, mem_instances.mpr (Or.inr (Or.inr (Or.inl hi))), Inst.Below.refl i⟩
  · obtain ⟨i₀, hi₀, hb⟩ := h.shapeInsts_below hi
    exact Or.inl ⟨i₀, mem_instances.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, hi₀⟩)))), hb⟩
  · refine Or.inl ⟨i, mem_instances.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))),
      Inst.Below.refl i⟩
    unfold incompInsts at hi ⊢
    obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
    rw [h.subs] at hi
    exact List.mem_flatMap.mpr ⟨c, h.incompatibilities c hc, hi⟩
  · rw [h.equiv] at hi
    exact Or.inl ⟨i, mem_instances.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, hi⟩)))))), Inst.Below.refl i⟩
  · rcases h.gluing_dominated hi with ⟨i₀, hi₀, hb⟩ | hs
    · exact Or.inl ⟨i₀, mem_instances.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl hi₀))))))), hb⟩
    · exact Or.inr hs
  · obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hi
    exact Or.inl ⟨t.inst, mem_instances.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (mem_thmInsts.mpr ⟨t, h.theorems t ht, h.inForce hf, rfl⟩))))))))),
      Inst.Below.refl _⟩
  · refine Or.inl ⟨i, mem_instances.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ?_)))))))), Inst.Below.refl i⟩
    unfold reflInsts at hi ⊢
    rw [h.bounds] at hi
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨v, h.reflections v hv, rfl⟩⟩

omit [Ord N] in
/-- The rules of an instance below another conclude the same from fewer premises. -/
theorem instRules_below {i₀ i : Inst N} (hb : i₀.Below i) {Bs : List N} {U : List (Item N)}
    {r : Rule (PiAtom N)} (hr : r ∈ instRules Bs U i) :
    ∃ r₀ ∈ instRules Bs U i₀, r₀.head = r.head ∧ ∀ y ∈ r₀.pos, y ∈ r.pos := by
  obtain ⟨hib, hia, ps, hps, hr⟩ := mem_instRules.mp hr
  have husable : ∀ alts ∈ i₀.usable Bs U, alts ∈ i.usable Bs U := fun alts halts => by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp halts
    exact List.mem_map.mpr ⟨a0, hb.2.2.2 a0 ha0, rfl⟩
  obtain ⟨ps₀, hps₀, hsub⟩ := choices_restrict husable hps
  obtain ⟨eb, ep, ea, _⟩ := hb
  have hpos : ∀ f : Prem N → PiAtom N, ∀ y ∈ ps₀.map f, y ∈ ps.map f := fun f y hy => by
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (hsub pr hpr)
  rcases hr with rfl | rfl
  · refine ⟨i₀.recRule ps₀, mem_instRules.mpr ⟨eb ▸ hib, ea ▸ hia, ps₀, hps₀, Or.inl rfl⟩, ?_,
      hpos _⟩
    simp only [Inst.recRule, eb, ep, ea]
  · refine ⟨i₀.liveRule ps₀, mem_instRules.mpr ⟨eb ▸ hib, ea ▸ hia, ps₀, hps₀, Or.inr rfl⟩, ?_,
      hpos _⟩
    simp only [Inst.liveRule, eb, ep, ea]

omit [Ord N] in
theorem instRules₂_below {i₀ i : Inst N} (hb : i₀.Below i) {Bs : List N} {U₀ U : List (Item N)}
    {r : Rule (PiAtom N)} (hr : r ∈ instRules₂ Bs U₀ U i) :
    ∃ r₀ ∈ instRules₂ Bs U₀ U i₀, r₀.head = r.head ∧ ∀ y ∈ r₀.pos, y ∈ r.pos := by
  unfold instRules₂ at hr ⊢
  rw [hb.2.2.1]
  cases hm : memB i.a U₀ <;> simp only [hm, Bool.cond_true, Bool.cond_false] at hr ⊢ <;>
    exact instRules_below hb hr

omit [Ord N] in
theorem instRules₂_exists {i : Inst N} {Bs : List N} {U₀ U : List (Item N)} {r : Rule (PiAtom N)}
    (hr : r ∈ instRules₂ Bs U₀ U i) : ∃ U' : List (Item N), r ∈ instRules Bs U' i := by
  unfold instRules₂ at hr
  cases hm : memB i.a U₀ <;> simp only [hm, Bool.cond_true, Bool.cond_false] at hr
  · exact ⟨_, hr⟩
  · exact ⟨_, hr⟩

omit [Ord N] in
/-- An instance whose own `Live` conclusion is a requirement has `live` of it among the premises
of each of its rules. -/
theorem instRules₂_own_live {i : Inst N} (hself : [[L i.b i.p i.a]] ∈ i.reqs) {Bs : List N}
    {U₀ U : List (Item N)} {r : Rule (PiAtom N)} (hr : r ∈ instRules₂ Bs U₀ U i) :
    PiAtom.live i.b i.p i.a ∈ r.pos ∧
      (r.head = .record i.b i.p i.a ∨ r.head = .live i.b i.p i.a) := by
  obtain ⟨U', hr⟩ := instRules₂_exists hr
  obtain ⟨hib, hia, ps, hps, hr⟩ := mem_instRules.mp hr
  have hkeep : [[L i.b i.p i.a]] ∈ i.usable Bs U' := by
    refine List.mem_map.mpr ⟨_, hself, ?_⟩
    have hin : Prem.inRange Bs U' (L i.b i.p i.a) = true := by
      simp only [Prem.inRange, L, memB_iff.mpr hib, memB_iff.mpr hia, Bool.and_self]
    simp only [List.filter, List.all, hin, Bool.and_self]
  obtain ⟨alt, halt, hsub⟩ := choices_pick hps _ hkeep
  rw [List.mem_singleton.mp halt] at hsub
  have hL := hsub _ (List.mem_singleton_self _)
  rcases hr with rfl | rfl
  · exact ⟨List.mem_map_of_mem (f := Prem.recAtom) hL, Or.inl rfl⟩
  · exact ⟨List.mem_map_of_mem (f := Prem.liveAtom) hL, Or.inr rfl⟩

/-- **Every rule of `Π(σ')` is dominated in `Π(σ)`**, over any strata: its conclusion is derivable
in `Π⁺(σ)` once its premises are. -/
theorem State.Shrinks.piOn₂_dominated (h : σ'.Shrinks σ) {U₀ U : List (Item N)}
    {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ' U₀ U)
    (hpos : ∀ y ∈ r.pos, Derivable (piOn₂ σ U₀ U) [] y) : Derivable (piOn₂ σ U₀ U) [] r.head := by
  have hnil : ∀ r : Rule (PiAtom N), r.Allowed [] := fun _ _ _ => List.not_mem_nil
  rcases mem_piOn₂.mp hr with ⟨i, hi, hri⟩ | hc | ho
  · rw [h.bounds] at hri
    rcases h.instances_dominated hi with ⟨i₀, hi₀, hb⟩ | hself
    · obtain ⟨r₀, hr₀, hhead, hsub⟩ := instRules₂_below hb hri
      rw [← hhead]
      exact Derivable.rule r₀ (mem_piOn₂.mpr (Or.inl ⟨i₀, hi₀, hr₀⟩)) (hnil r₀)
        fun y hy => hpos y (hsub y hy)
    · obtain ⟨hlive, hhead⟩ := instRules₂_own_live hself hri
      rcases hhead with hh | hh
      · rw [hh]
        exact piOn₂_record_of_live (hpos _ hlive) rfl
      · rw [hh]
        exact hpos _ hlive
  · rw [h.bounds] at hc
    exact Derivable.rule r (mem_piOn₂.mpr (Or.inr (Or.inl hc))) (hnil r) hpos
  · rw [h.obsRules] at ho
    exact Derivable.rule r (mem_piOn₂.mpr (Or.inr (Or.inr ho))) (hnil r) hpos

end Domination

/-! ## Derivability in `Π⁺` -/

theorem _root_.ULFormal.Derivable.of_dominated {α : Type} {P P' : Program α} {K : List α}
    (hdom : ∀ r ∈ P', (∀ y ∈ r.pos, Derivable P [] y) → Derivable P [] r.head) {x : α}
    (hx : Derivable P' K x) : Derivable P [] x := by
  induction hx with
  | rule r hr _ _ ih => exact hdom r hr ih

theorem _root_.ULFormal.Derivable.of_sub {α : Type} {P P' : Program α} {K : List α}
    (hsub : ∀ r ∈ P', r ∈ P) {x : α} (hx : Derivable P' K x) : Derivable P K x := by
  induction hx with
  | rule r hr ha _ ih => exact Derivable.rule r (hsub r hr) ha ih

section Relaxation

variable [DecidableEq N] [Ord N] {σ' σ : State N}

/-- **Derivability in `Π⁺` only shrinks** along a transition that only deletes, over any strata. -/
theorem piOn₂_derivable_shrinks (h : σ'.Shrinks σ) {U₀ U : List (Item N)} {x : PiAtom N}
    (hx : Derivable (piOn₂ σ' U₀ U) [] x) : Derivable (piOn₂ σ U₀ U) [] x :=
  hx.of_dominated fun _ hr => h.piOn₂_dominated hr

/-- The same for `pi σ Q`: `U(Σ', ∅)` and `U(Σ', Q)` have the items of `U(Σ, ∅)` and `U(Σ, Q)`
(`univ_shrinks`), so `Π(σ')` has the rules of `piOn₂ σ' U(Σ, ∅) U(Σ, Q)` (`piOn₂_congr`). -/
theorem pi_derivable_shrinks (h : σ'.Shrinks σ) (Q : List (Item N)) {x : PiAtom N}
    (hx : Derivable (pi σ' Q) [] x) : Derivable (pi σ Q) [] x := by
  have hc := piOn₂_congr (σ := σ') (univ_shrinks h []) (univ_shrinks h Q)
  exact piOn₂_derivable_shrinks h (hx.of_sub fun r hr => (hc r).mp hr)

/-! ## Part 1: Pure Cancellation -/

/-- **MT-6 (1), over any strata.** After a transition that only deletes, every atom true or
undefined in the well-founded model is derivable in `Π⁺` of the state before it: the transition
reveals what a conflict suppressed, but creates nothing. -/
theorem piOn₂_mt6_reveal_only (h : σ'.Shrinks σ) {U₀ U : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ σ' U₀ U) M') {x : PiAtom N} (hx : ¬ M'.fls x) :
    Derivable (piOn₂ σ U₀ U) [] x :=
  piOn₂_derivable_shrinks h (hM'.derivable_of_not_fls hx)

/-- **MT-6 (1) for `pi σ Q`.** -/
theorem pi_mt6_reveal_only (h : σ'.Shrinks σ) {Q : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (pi σ' Q) M') {x : PiAtom N} (hx : ¬ M'.fls x) : Derivable (pi σ Q) [] x :=
  pi_derivable_shrinks h Q (hM'.derivable_of_not_fls hx)

/-- **MT-6 (1), `Retract(g)`.** Every record present in `Retract(g)(Σ)` is derivable in `Π⁺(Σ)`. -/
theorem pi_mt6_retract_reveal_only (σ : State N) (i : Nat) {Q : List (Item N)}
    {M' : Interp (PiAtom N)} (hM' : IsWFM (pi (σ.retract i) Q) M') {b : N} {p : Pol}
    {a : Item N} (hx : M'.tru (.record b p a)) : Derivable (pi σ Q) [] (.record b p a) :=
  pi_mt6_reveal_only (retract_shrinks σ i) hM' fun hf => hM'.consistent _ hx hf

/-- **MT-6 (1), `Withdraw(c)`.** Every record present in `Withdraw(c)(Σ)` is derivable in
`Π⁺(Σ)`. -/
theorem pi_mt6_withdraw_reveal_only (σ : State N) (c : Constraint N) {Q : List (Item N)}
    {M' : Interp (PiAtom N)} (hM' : IsWFM (pi (σ.withdraw c) Q) M') {b : N} {p : Pol}
    {a : Item N} (hx : M'.tru (.record b p a)) : Derivable (pi σ Q) [] (.record b p a) :=
  pi_mt6_reveal_only (withdraw_shrinks σ c) hM' fun hf => hM'.consistent _ hx hf

/-- **MT-6 (1) with reflection values.** With `Σ*` holding the reflection values of `Σ` as base
observations `extra`, `Π(Σ)` is `piOn₂ Σ* U(Σ, ∅) U(Σ, Q)`. When `σ'` shrinks `σ` and both give
every reflection the same values, `σ'.addObs extra` shrinks `σ.addObs extra`
(`State.Shrinks.addObs`), and over the strata of `σ'`, which have the items of those of `σ`, every
atom true or undefined is derivable in `Π⁺` of `piOn₂ (σ.addObs extra) U(Σ, ∅) U(Σ, Q)`. -/
theorem piOn₂_mt6_reveal_only_addObs (h : σ'.Shrinks σ) (extra : List (Observation N))
    {Q : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ (σ'.addObs extra) (univ σ' []) (univ σ' Q)) M') {x : PiAtom N}
    (hx : ¬ M'.fls x) : Derivable (piOn₂ (σ.addObs extra) (univ σ []) (univ σ Q)) [] x := by
  have hc := piOn₂_congr (σ := σ'.addObs extra) (univ_shrinks h []) (univ_shrinks h Q)
  exact piOn₂_mt6_reveal_only (h.addObs extra) ((isWFM_congr hc).mp hM') hx

/-- **MT-6 (1), the particular case, over any strata** (MT-1 (2) for the state after): `(B, A)` is
`Open`, with no `Collision` and no present record, unless a record of it is derivable in `Π⁺`. -/
theorem piOn₂_mt6_open_unless_derivable {U₀ U : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ σ' U₀ U) M') (b : N) (a : Item N) :
    (∃ p, Derivable (piOn₂ σ' U₀ U) [] (.record b p a)) ∨
      (M'.fls (.coll b a) ∧ M'.fls (.record b .pos a) ∧ M'.fls (.record b .neg a)) := by
  cases hp : memB (PiAtom.record b .pos a) (gamma (piOn₂ σ' U₀ U) []) with
  | true => exact Or.inl ⟨.pos, mem_gamma.mp (memB_iff.mp hp)⟩
  | false =>
    cases hn : memB (PiAtom.record b .neg a) (gamma (piOn₂ σ' U₀ U) []) with
    | true => exact Or.inl ⟨.neg, mem_gamma.mp (memB_iff.mp hn)⟩
    | false =>
      have fp := mt1_underivable_false hM' fun hd => memB_false.mp hp (mem_gamma.mpr hd)
      have fn := mt1_underivable_false hM' fun hd => memB_false.mp hn (mem_gamma.mpr hd)
      refine Or.inr ⟨mt1_unsupported_false hM' fun r hr hh => ?_, fp, fn⟩
      obtain ⟨hpos, _⟩ := piOn_coll (piOn₂_sub hr) hh
      exact Or.inl ⟨.record b .pos a, by rw [hpos]; exact List.mem_cons.mpr (Or.inl rfl), fp⟩

/-- **MT-6 (1), the particular case, for `pi σ Q`.** -/
theorem pi_mt6_open_unless_derivable {Q : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (pi σ' Q) M') (b : N) (a : Item N) :
    (∃ p, Derivable (pi σ' Q) [] (.record b p a)) ∨
      (M'.fls (.coll b a) ∧ M'.fls (.record b .pos a) ∧ M'.fls (.record b .neg a)) :=
  piOn₂_mt6_open_unless_derivable hM' b a

/-! ## Part 2: Quarantine Reinstatement -/

/-- With every `coll(B', A)` false for `B' ⊑ B`, `obs(B, A)` is false: its rules are
`obs(B, A) ← coll(B', A)` (`piOn_obs`). -/
theorem piOn₂_obs_false {U₀ U : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ σ' U₀ U) M') {b : N} {a : Item N}
    (h : ∀ b' ∈ σ'.alg.bounds, σ'.alg.refines b' b = true → M'.fls (.coll b' a)) :
    M'.fls (.obs b a) :=
  mt1_unsupported_false hM' fun r hr hh => by
    obtain ⟨b', hb', hrf, hpos, _⟩ := piOn_obs (piOn₂_sub hr) hh
    exact Or.inl ⟨.coll b' a, by rw [hpos]; exact List.mem_singleton_self _, h b' hb' hrf⟩

/-- **MT-6 (2), the general part, over any strata.** An atom derivable by rules of `Π(Σ')` whose
`not obs(B'', A'')` literals each have `coll(B''', A'')` underivable in `Π⁺(Σ')` for every
`B''' ⊑ B''` is true in the well-founded model. -/
theorem piOn₂_mt6_true_through_safe_slots {U₀ U : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ σ' U₀ U) M') {π : Program (PiAtom N)}
    (hπ : ∀ r ∈ π, r ∈ piOn₂ σ' U₀ U)
    (hsafe : ∀ r ∈ π, ∀ b a, PiAtom.obs b a ∈ r.neg → ∀ b' ∈ σ'.alg.bounds,
      σ'.alg.refines b' b = true → ¬ Derivable (piOn₂ σ' U₀ U) [] (.coll b' a))
    {x : PiAtom N} (hx : Derivable π [] x) : M'.tru x := by
  induction hx with
  | rule r hr _ _ ih =>
    refine hM'.tru_of_rule (hπ r hr) ih fun y hy => ?_
    obtain ⟨b, a, rfl⟩ := piOn_neg_obs (piOn₂_sub (hπ r hr)) hy
    exact piOn₂_obs_false hM' fun b' hb' hrf =>
      mt1_underivable_false hM' (hsafe r hr b a hy b' hb' hrf)

/-- **MT-6 (2), the general part, for `pi σ Q`.** -/
theorem pi_mt6_true_through_safe_slots {Q : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (pi σ' Q) M') {π : Program (PiAtom N)} (hπ : ∀ r ∈ π, r ∈ pi σ' Q)
    (hsafe : ∀ r ∈ π, ∀ b a, PiAtom.obs b a ∈ r.neg → ∀ b' ∈ σ'.alg.bounds,
      σ'.alg.refines b' b = true → ¬ Derivable (pi σ' Q) [] (.coll b' a))
    {x : PiAtom N} (hx : Derivable π [] x) : M'.tru x :=
  piOn₂_mt6_true_through_safe_slots hM' hπ hsafe hx

/-- The `rec` and `live` rules of an instance with no requirement whose conclusion lies in
`𝔅(Σ) × U` are rules of `piOn₂ σ U₀ U`, whatever the strata. -/
theorem piOn₂_nil_rules {U₀ U : List (Item N)} {i : Inst N} (hi : i ∈ instances σ' U)
    (hb : i.b ∈ σ'.alg.bounds) (ha : i.a ∈ U) (hr : i.reqs = []) :
    i.recRule [] ∈ piOn₂ σ' U₀ U ∧ i.liveRule [] ∈ piOn₂ σ' U₀ U := by
  have hc : ∀ U' : List (Item N), ([] : List (Prem N)) ∈ choices (i.usable σ'.alg.bounds U') :=
    fun U' => by
      unfold Inst.usable
      rw [hr]
      exact List.mem_singleton_self _
  have key : i.recRule [] ∈ instRules₂ σ'.alg.bounds U₀ U i ∧
      i.liveRule [] ∈ instRules₂ σ'.alg.bounds U₀ U i := by
    unfold instRules₂
    cases hm : memB i.a U₀ <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact ⟨mem_instRules.mpr ⟨hb, ha, [], hc U, Or.inl rfl⟩,
        mem_instRules.mpr ⟨hb, ha, [], hc U, Or.inr rfl⟩⟩
    · have ha' : i.a ∈ U.filter fun a => memB a U₀ := List.mem_filter.mpr ⟨ha, hm⟩
      exact ⟨mem_instRules.mpr ⟨hb, ha', [], hc _, Or.inl rfl⟩,
        mem_instRules.mpr ⟨hb, ha', [], hc _, Or.inr rfl⟩⟩
  exact ⟨mem_piOn₂.mpr (Or.inl ⟨i, hi, key.1⟩), mem_piOn₂.mpr (Or.inl ⟨i, hi, key.2⟩)⟩

/-- **MT-6 (2), over any strata.** Let `+A [g⁺]` be a base observation of `Σ'` on a boundary `B` of
`𝔅(Σ')`, with `A` in the universe. If no record `(B', -, A)` with `B' ⊑ B` is derivable in
`Π⁺(Σ')`, then `(B, A)` is `Grounded`, with no `Collision`, and `+A [g⁺]` is `Live`. -/
theorem piOn₂_mt6_reinstatement {U₀ U : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (piOn₂ σ' U₀ U) M') (hrefl : σ'.alg.ReflOn) {o : Observation N}
    (ho : o ∈ σ'.observations) (hp : o.p = .pos) (hb : o.b ∈ σ'.alg.bounds)
    (ha : o.item.canon ∈ U)
    (hno : ∀ b' ∈ σ'.alg.bounds, σ'.alg.refines b' o.b = true →
      ¬ Derivable (piOn₂ σ' U₀ U) [] (.record b' .neg o.item.canon)) :
    M'.tru (.record o.b .pos o.item.canon) ∧ M'.fls (.record o.b .neg o.item.canon) ∧
      M'.fls (.coll o.b o.item.canon) ∧ M'.tru (.live o.b .pos o.item.canon) := by
  have hi : (⟨o.b, o.p, o.item.canon, []⟩ : Inst N) ∈ instances σ' U :=
    mem_instances.mpr (Or.inl (List.mem_map.mpr ⟨o, ho, rfl⟩))
  obtain ⟨hrec, hlive⟩ := piOn₂_nil_rules (U₀ := U₀) hi hb ha rfl
  have hcoll : ∀ b' ∈ σ'.alg.bounds, σ'.alg.refines b' o.b = true →
      M'.fls (.coll b' o.item.canon) := fun b' hb' hrf =>
    mt1_unsupported_false hM' fun r hr hh => by
      obtain ⟨hpos, _⟩ := piOn_coll (piOn₂_sub hr) hh
      exact Or.inl ⟨.record b' .neg o.item.canon,
        by rw [hpos]; exact List.mem_cons.mpr (Or.inr (List.mem_singleton_self _)),
        mt1_underivable_false hM' (hno b' hb' hrf)⟩
  have hnil : ∀ y ∈ ([] : List (Prem N)).map Prem.recAtom, M'.tru y :=
    fun _ hy => absurd hy List.not_mem_nil
  have hnil' : ∀ y ∈ ([] : List (Prem N)).map Prem.liveAtom, M'.tru y :=
    fun _ hy => absurd hy List.not_mem_nil
  refine ⟨?_, mt1_underivable_false hM' (hno o.b hb (hrefl o.b hb)),
    hcoll o.b hb (hrefl o.b hb), ?_⟩
  · have := hM'.tru_of_rule hrec hnil fun _ hy => absurd hy List.not_mem_nil
    rw [← hp]
    exact this
  · have := hM'.tru_of_rule hlive hnil' fun y hy => by
      rw [List.mem_singleton.mp hy]
      exact piOn₂_obs_false hM' hcoll
    rw [← hp]
    exact this

/-- The item of an observation of `σ` belongs to `U(Σ, Q)`. -/
theorem observation_mem_univ {o : Observation N}
    (ho : o ∈ σ'.observations) (Q : List (Item N)) : o.item.canon ∈ univ σ' Q :=
  roots_sub_univ σ' Q (mem_roots.mpr ⟨o.item, List.mem_append_left Q
    (State.mem_tracked.mpr (Or.inl (List.mem_map.mpr ⟨o, ho, rfl⟩))), rfl⟩)

/-- **MT-6 (2) for `pi σ Q`.** With `Σ' = Retract(g⁻)(Σ)` in particular. -/
theorem pi_mt6_reinstatement {Q : List (Item N)} {M' : Interp (PiAtom N)}
    (hM' : IsWFM (pi σ' Q) M') (hrefl : σ'.alg.ReflOn) {o : Observation N}
    (ho : o ∈ σ'.observations) (hp : o.p = .pos) (hb : o.b ∈ σ'.alg.bounds)
    (hno : ∀ b' ∈ σ'.alg.bounds, σ'.alg.refines b' o.b = true →
      ¬ Derivable (pi σ' Q) [] (.record b' .neg o.item.canon)) :
    M'.tru (.record o.b .pos o.item.canon) ∧ M'.fls (.record o.b .neg o.item.canon) ∧
      M'.fls (.coll o.b o.item.canon) ∧ M'.tru (.live o.b .pos o.item.canon) :=
  piOn₂_mt6_reinstatement hM' hrefl ho hp hb (observation_mem_univ ho Q) hno

end Relaxation

end ULFormal.Pi
