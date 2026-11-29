/-!
# Finite sets as lists

A `List α` stands for the finite set of its elements: only membership matters, so order and
repetition are irrelevant, and `x ⊆ y` is `List.Subset`. Membership and inclusion are decided by
the Boolean tests `memB` and `subB` defined here, whose correctness proofs use no classical axiom.

The file also holds the counting argument behind every iteration bound of this library: a chain
`[] ⊆ f [] ⊆ f (f []) ⊆ …` of subsets of a fixed list `bound`, produced by a monotone `f`, stops
growing after at most `bound.length` steps (`chain_bound`). `loop` iterates `f` with that many
steps as fuel and stops early once `f x ⊆ x`; `loop_spec` shows that its result is reached by the
chain and is closed under `f`.
-/

namespace ULFormal

/-- Every element of `l` passes the Boolean test `p`, or some element fails it. -/
theorem exists_or_forall {α : Type} (p : α → Bool) :
    ∀ l : List α, (∃ a ∈ l, p a = true) ∨ (∀ a ∈ l, p a = false)
  | [] => Or.inr fun _ h => nomatch h
  | x :: l => by
      cases hx : p x with
      | true => exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩
      | false =>
        rcases exists_or_forall p l with ⟨a, ha, hpa⟩ | h
        · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inr ha), hpa⟩
        · refine Or.inr fun a ha => ?_
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hx
          · exact h a ha

variable {α : Type} [DecidableEq α]

/-- Decides membership of `a` in the finite set `l`. -/
def memB (a : α) : List α → Bool
  | [] => false
  | b :: l => decide (a = b) || memB a l

theorem memB_iff {a : α} : ∀ {l : List α}, memB a l = true ↔ a ∈ l
  | [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | b :: l => by
      show (decide (a = b) || memB a l) = true ↔ a ∈ b :: l
      rw [List.mem_cons, Bool.or_eq_true, decide_eq_true_iff, memB_iff]

theorem memB_false {a : α} {l : List α} : memB a l = false ↔ a ∉ l := by
  constructor
  · intro h hm
    rw [memB_iff.mpr hm] at h
    cases h
  · intro h
    cases hb : memB a l with
    | false => rfl
    | true => exact absurd (memB_iff.mp hb) h

theorem not_mem_of_not_memB {a : α} {l : List α} (h : (!memB a l) = true) : a ∉ l := by
  apply memB_false.mp
  cases hm : memB a l with
  | false => rfl
  | true => rw [hm] at h; cases h

theorem mem_of_not_memB_false {a : α} {l : List α} (h : (!memB a l) = false) : a ∈ l := by
  apply memB_iff.mp
  cases hm : memB a l with
  | true => rfl
  | false => rw [hm] at h; cases h

/-- Decides `x ⊆ y`. -/
def subB (x y : List α) : Bool := x.all fun a => memB a y

theorem subB_iff {x y : List α} : subB x y = true ↔ x ⊆ y := by
  unfold subB
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact memB_iff.mp (h a ha)
  · intro h a ha
    exact memB_iff.mpr (h ha)

/-- A witness that `x ⊈ y`. -/
theorem exists_not_mem_of_subB_false {x y : List α} (h : subB x y = false) : ∃ a ∈ x, a ∉ y := by
  rcases exists_or_forall (fun a => !memB a y) x with ⟨a, ha, hm⟩ | hall
  · refine ⟨a, ha, memB_false.mp ?_⟩
    cases hma : memB a y with
    | false => rfl
    | true => rw [hma] at hm; cases hm
  · have hsub : subB x y = true := subB_iff.mpr fun b hb => by
      have hb' := hall b hb
      cases hmb : memB b y with
      | true => exact memB_iff.mp hmb
      | false => rw [hmb] at hb'; cases hb'
    rw [h] at hsub
    cases hsub

/-- `l` without repetitions, keeping the last occurrence of each element. -/
def dedupB : List α → List α
  | [] => []
  | a :: l => bif memB a (dedupB l) then dedupB l else a :: dedupB l

/-- `x` followed by the elements of `y` that are not in it, each once. -/
def addNew (x : List α) : List α → List α
  | [] => x
  | a :: y => bif memB a x then addNew x y else addNew (x ++ [a]) y

/-! ## Counting and chains -/

/-- The number of positions of `l` whose element lies in `S`. -/
def countIn (l S : List α) : Nat := (l.filter fun a => memB a S).length

theorem countIn_le (l S : List α) : countIn l S ≤ l.length := List.length_filter_le _ _

theorem countIn_mono {S T : List α} (h : S ⊆ T) : ∀ l : List α, countIn l S ≤ countIn l T
  | [] => Nat.le_refl _
  | x :: l => by
      have ih := countIn_mono h l
      unfold countIn at ih ⊢
      cases hS : memB x S <;> cases hT : memB x T <;>
        simp only [List.filter, hS, hT, List.length_cons]
      · exact ih
      · exact Nat.le_succ_of_le ih
      · exact absurd (h (memB_iff.mp hS)) (memB_false.mp hT)
      · exact Nat.succ_le_succ ih

theorem countIn_lt {S T : List α} (h : S ⊆ T) {a : α} (hT : a ∈ T) (hS : a ∉ S) :
    ∀ l : List α, a ∈ l → countIn l S < countIn l T
  | [] => fun ha => nomatch ha
  | x :: l => by
      intro ha
      have hmono := countIn_mono h l
      unfold countIn at hmono ⊢
      rcases List.mem_cons.mp ha with rfl | ha
      · simp only [List.filter, memB_false.mpr hS, memB_iff.mpr hT, List.length_cons]
        exact Nat.lt_succ_of_le hmono
      · have ih := countIn_lt h hT hS l ha
        unfold countIn at ih
        cases hxS : memB x S <;> cases hxT : memB x T <;>
          simp only [List.filter, hxS, hxT, List.length_cons]
        · exact ih
        · exact Nat.lt_succ_of_lt ih
        · exact absurd (h (memB_iff.mp hxS)) (memB_false.mp hxT)
        · exact Nat.succ_lt_succ ih

/-- The chain `x0, f x0, f (f x0), …`. -/
def chain (f : List α → List α) (x0 : List α) : Nat → List α
  | 0 => x0
  | k + 1 => f (chain f x0 k)

omit [DecidableEq α] in
theorem chain_mono {f : List α → List α} (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) :
    ∀ k, chain f [] k ⊆ chain f [] (k + 1)
  | 0 => List.nil_subset _
  | k + 1 => hmono _ _ (chain_mono hmono k)

omit [DecidableEq α] in
/-- Once the chain of a monotone `f` stops growing, it stays put. -/
theorem chain_stays {f : List α → List α} (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) {x0 : List α}
    {j : Nat} (hj : chain f x0 (j + 1) ⊆ chain f x0 j) :
    ∀ d, chain f x0 (j + d + 1) ⊆ chain f x0 (j + d)
  | 0 => hj
  | d + 1 => hmono _ _ (chain_stays hmono hj d)

/-- **Iteration bound.** The chain from `[]` of a monotone `f` whose values lie within `bound`
stops growing within `bound.length` steps. -/
theorem chain_bound (f : List α → List α) (bound : List α)
    (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) (hsub : ∀ x, f x ⊆ bound) :
    chain f [] (bound.length + 1) ⊆ chain f [] bound.length := by
  have key : ∀ k, (∃ j, j < k ∧ chain f [] (j + 1) ⊆ chain f [] j) ∨
      k ≤ countIn bound (chain f [] k) := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with ⟨j, hj, hs⟩ | hle
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hs⟩
      · cases h : subB (chain f [] (k + 1)) (chain f [] k) with
        | true => exact Or.inl ⟨k, Nat.lt_succ_self k, subB_iff.mp h⟩
        | false =>
          obtain ⟨a, ha, hna⟩ := exists_not_mem_of_subB_false h
          have hlt := countIn_lt (chain_mono hmono k) ha hna bound (hsub (chain f [] k) ha)
          exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt))
  rcases key (bound.length + 1) with ⟨j, hj, hs⟩ | hle
  · have hd := chain_stays hmono hs (bound.length - j)
    have e : j + (bound.length - j) = bound.length := by omega
    rw [e] at hd
    exact hd
  · exact absurd (Nat.le_trans hle (countIn_le _ _)) (Nat.not_succ_le_self _)

/-- Iterates `f` from `x` at most `k` times, stopping as soon as `f x ⊆ x`. -/
def loop (f : List α → List α) : Nat → List α → List α
  | 0, x => x
  | k + 1, x => bif subB (f x) x then x else loop f k (f x)

theorem loop_chain (f : List α → List α) (x0 : List α) :
    ∀ k j, ∃ m, m ≤ k ∧ loop f k (chain f x0 j) = chain f x0 (j + m) ∧
      (m = k ∨ chain f x0 (j + m + 1) ⊆ chain f x0 (j + m))
  | 0, _ => ⟨0, Nat.le_refl _, rfl, Or.inl rfl⟩
  | k + 1, j => by
      show ∃ m, m ≤ k + 1 ∧ (bif subB (chain f x0 (j + 1)) (chain f x0 j) then chain f x0 j
          else loop f k (chain f x0 (j + 1))) = chain f x0 (j + m) ∧ _
      cases h : subB (chain f x0 (j + 1)) (chain f x0 j) with
      | true => exact ⟨0, Nat.zero_le _, rfl, Or.inr (subB_iff.mp h)⟩
      | false =>
        obtain ⟨m, hm, he, hs⟩ := loop_chain f x0 k (j + 1)
        have e : j + 1 + m = j + (m + 1) := by omega
        rw [e] at he hs
        refine ⟨m + 1, Nat.succ_le_succ hm, he, ?_⟩
        rcases hs with rfl | hs
        · exact Or.inl rfl
        · exact Or.inr hs

/-- **Early-stopping iteration.** With `bound.length` steps of fuel, `loop` applies `f` at most
`bound.length` times and returns a member of the chain from `[]` that `f` no longer enlarges. -/
theorem loop_spec (f : List α → List α) (bound : List α)
    (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) (hsub : ∀ x, f x ⊆ bound) :
    (∃ i, i ≤ bound.length ∧ loop f bound.length [] = chain f [] i) ∧
      f (loop f bound.length []) ⊆ loop f bound.length [] := by
  obtain ⟨m, hm, he, hs⟩ := loop_chain f [] bound.length 0
  rw [Nat.zero_add] at he hs
  refine ⟨⟨m, hm, he⟩, ?_⟩
  show f (loop f bound.length (chain f [] 0)) ⊆ loop f bound.length (chain f [] 0)
  rw [he]
  rcases hs with rfl | hs
  · exact chain_bound f bound hmono hsub
  · exact hs

end ULFormal
