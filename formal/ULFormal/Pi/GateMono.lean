import ULFormal.Pi.Query
import ULFormal.Pi.MT6
import ULFormal.Pi.Gate

/-!
# The three programs of the gate lie within one another

For every state `Σ`, request and query, closed or not:

* `pi_sub_contests`: today's program `Π(Σ, Q)` lies within the program that contests;
* `settles_sub_speaks`: what settles lies within what speaks;
* `speaks_sub_contests`: what speaks lies within what contests.

The registry without the targets, the covers that stand and the values of reflections are data
(`Gate`), and no hypothesis says that they are right: each program takes of them only what `Σ` has as
well.
-/

namespace ULFormal.Pi

open ULFormal

/-! ## The iteration from more, for longer -/

section Loop

variable {α : Type} [DecidableEq α]

/-- A monotone `f` that keeps its argument gives more from more, and in more rounds. -/
theorem loop_mono {f : List α → List α} (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) (hinfl : ∀ x, x ⊆ f x) :
    ∀ (k k' : Nat) (x x' : List α), k ≤ k' → x ⊆ x' → loop f k x ⊆ loop f k' x'
  | 0, k', _, x', _, hx => fun _ h => sub_loop hinfl k' x' (hx h)
  | k + 1, 0, _, _, hk, _ => absurd hk (Nat.not_succ_le_zero k)
  | k + 1, k' + 1, x, x', hk, hx => by
    cases h : subB (f x) x with
    | true =>
      have e : loop f (k + 1) x = x := by simp only [loop, h, Bool.cond_true]
      rw [e]
      exact fun _ ha => sub_loop hinfl (k' + 1) x' (hx ha)
    | false =>
      have e : loop f (k + 1) x = loop f k (f x) := by simp only [loop, h, Bool.cond_false]
      rw [e]
      cases h' : subB (f x') x' with
      | true =>
        have e' : loop f (k' + 1) x' = x' := by simp only [loop, h', Bool.cond_true]
        rw [e']
        have hst := subB_iff.mp h'
        exact loop_within (S := fun a => a ∈ x')
          (fun y hy a ha => hst (hmono y x' (fun b hb => hy b hb) ha)) k (f x)
          (fun a ha => hst (hmono x x' hx ha))
      | false =>
        have e' : loop f (k' + 1) x' = loop f k' (f x') := by simp only [loop, h', Bool.cond_false]
        rw [e']
        exact loop_mono hmono hinfl k k' (f x) (f x') (Nat.le_of_succ_le_succ hk) (hmono x x' hx)

/-- A sum over a list without repetitions is at most the sum over a list that holds its members. -/
theorem foldl_add_le (g : α → Nat) : ∀ {l l' : List α} {k k' : Nat}, l.Nodup → l ⊆ l' → k ≤ k' →
    l.foldl (fun n x => n + g x) k ≤ l'.foldl (fun n x => n + g x) k'
  | [], l', k, k', _, _, hk => by
    have grow : ∀ (l : List α) (m : Nat), m ≤ l.foldl (fun n x => n + g x) m := by
      intro l
      induction l with
      | nil => exact fun m => Nat.le_refl m
      | cons a l ih => exact fun m => Nat.le_trans (Nat.le_add_right m (g a)) (ih (m + g a))
    exact Nat.le_trans hk (grow l' k')
  | a :: l, l', k, k', hnd, hsub, hk => by
    have hnd' := List.nodup_cons.mp hnd
    rw [foldl_add_erase g k' (hsub (List.mem_cons_self ..)), List.foldl_cons]
    refine foldl_add_le g hnd'.2 (fun x hx => ?_) (Nat.add_le_add_right hk (g a))
    refine mem_erase_of_ne' (fun e => ?_) (hsub (List.mem_cons_of_mem _ hx))
    subst e
    exact hnd'.1 hx

end Loop

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## The items of a check -/

section Items

theorem growU_mono (A : BoundaryAlgebra N) (H : List N) (x y : List (Item N)) (h : x ⊆ y) :
    growU A H x ⊆ growU A H y := fun _ ha => by
  rcases mem_growU.mp ha with ha | ⟨b, hb, hab⟩
  · exact mem_growU.mpr (Or.inl (h ha))
  · exact mem_growU.mpr (Or.inr ⟨b, h hb, hab⟩)

/-- **A state over the same registry whose roots hold those of another has the larger universe**, whether
or not the iteration of either closed. -/
theorem univ_mono_roots {σ σ' : State N} {Q Q' : List (Item N)} (halg : σ'.alg = σ.alg)
    (h : roots σ Q ⊆ roots σ' Q') : univ σ Q ⊆ univ σ' Q' := by
  unfold univ
  rw [halg]
  refine loop_mono (growU_mono σ.alg σ.alg.allHandles)
    (fun _ _ ha => mem_growU.mpr (Or.inl ha)) _ _ _ _ ?_ h
  exact foldl_add_le Item.size (nodup_dedupB _) h (Nat.le_refl 1)

omit [Ord N] in
theorem State.tracked_withOwn {σ : State N} {a : Item N} (h : a ∈ σ.tracked) :
    a ∈ σ.withOwn.tracked := by
  unfold State.tracked at h ⊢
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp h
    refine List.mem_flatMap.mpr ⟨t.withOwn σ.alg, List.mem_map_of_mem ht, ?_⟩
    unfold RecordedTheorem.items at ha ⊢
    rcases List.mem_cons.mp ha with ha | ha
    · exact List.mem_cons.mpr (Or.inl ha)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ hg))

/-- `U(Σ, Q)` lies in the universe of a check. -/
theorem univ_sub_withOwn (σ : State N) (Q : List (Item N)) : univ σ Q ⊆ univ σ.withOwn Q :=
  univ_mono_roots rfl fun a ha => by
    obtain ⟨x, hx, rfl⟩ := mem_roots.mp ha
    refine mem_roots.mpr ⟨x, ?_, rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (State.tracked_withOwn hx)
    · exact List.mem_append_right _ hx

variable {σ : State N} {r : Refinement N} {Q : List (Item N)}

theorem gateItems_evidence {a : Item N} (h : a ∈ (gateItems σ r Q).evidence) : a ∈ univ σ [] :=
  (List.mem_filter.mp h).1

theorem gateItems_evidence_tracked {a : Item N} (h : a ∈ (gateItems σ r Q).evidence) :
    a ∈ (gateItems σ r Q).tracked :=
  univ_sub_withOwn σ [] (gateItems_evidence h)

theorem gateItems_readable {a : Item N} (h : a ∈ (gateItems σ r Q).readable) :
    a ∈ (gateItems σ r Q).all :=
  (List.mem_filter.mp h).1

end Items

/-! ## Instances of one state within those of another -/

/-- `σ'` over the items `U'` holds no more than `σ` over `U`: each fact, order, overlap, handle, cover
and value of it is one of `σ`, and a domain that it may enumerate has the same handles in both. -/
structure State.Within (σ' σ : State N) (U' U : List (Item N)) : Prop where
  items : ∀ a ∈ U', a ∈ U
  observations : ∀ o ∈ σ'.observations, o ∈ σ.observations
  incompatibilities : ∀ c ∈ σ'.incompatibilities, c ∈ σ.incompatibilities
  collapses : ∀ c ∈ σ'.collapses, c ∈ σ.collapses
  bounds : ∀ b ∈ σ'.alg.bounds, b ∈ σ.alg.bounds
  refines : ∀ b' b, σ'.alg.refines b' b = true → σ.alg.refines b' b = true
  overlap : ∀ b c m, σ'.alg.meet b c = .overlap m → σ.alg.meet b c = .overlap m
  handles : ∀ d, ∀ h ∈ σ'.alg.handles d, h ∈ σ.alg.handles d
  native : ∀ d rel, σ'.alg.native d rel = true → σ.alg.native d rel = true
  covers : ∀ b, ∀ cells ∈ σ'.alg.minimalCovers b, cells ∈ σ.alg.minimalCovers b
  gates : ∀ k d a, quantGate σ' k d a = true →
    quantGate σ k d a = true ∧ σ'.alg.handles d = σ.alg.handles d
  theorems : ∀ i ∈ thmInsts σ', i ∈ thmInsts σ
  reflections : ∀ v ∈ σ'.reflections, v ∈ σ.reflections

namespace State.Within

variable {σ' σ : State N} {U' U : List (Item N)}

theorem subs (h : σ'.Within σ U' U) {b b' : N} (hb : b' ∈ σ'.alg.subs b) :
    b' ∈ σ.alg.subs b :=
  have hb := List.mem_filter.mp hb
  List.mem_filter.mpr ⟨h.bounds _ hb.1, h.refines _ _ hb.2⟩

theorem heredity (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ heredityInsts σ'.alg U') :
    i ∈ heredityInsts σ.alg U := by
  unfold heredityInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, h.bounds b hb, List.mem_flatMap.mpr ⟨b', h.subs hb', ?_⟩⟩
  revert hi
  cases decide (b' = b) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨a, h.items a ha, hi⟩
  · exact hi

theorem gluing (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ gluingInsts σ'.alg U') :
    i ∈ gluingInsts σ.alg U := by
  unfold gluingInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, h.bounds b hb, List.mem_flatMap.mpr ⟨cells, h.covers b _ hc, ?_⟩⟩
  revert hi
  cases decide (cells = [b]) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨a, h.items a ha, hi⟩
  · exact hi

theorem cut (h : σ'.Within σ U' U) {x c : Item N} {i : Inst N} (hi : i ∈ cutInsts σ'.alg x c) :
    i ∈ cutInsts σ.alg x c := by
  unfold cutInsts at hi ⊢
  obtain ⟨b1, h1, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b2, h2, hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b1, h.bounds _ h1, List.mem_flatMap.mpr ⟨b2, h.bounds _ h2, ?_⟩⟩
  cases hm : σ'.alg.meet b1 b2 with
  | overlap m =>
    rw [hm] at hi
    rw [h.overlap _ _ _ hm]
    exact hi
  | _ =>
    rw [hm] at hi
    exact absurd hi List.not_mem_nil

omit [DecidableEq N] [Ord N] in
/-- The rules of a quantifier over fewer handles, or over the same ones where they enumerate. -/
theorem quant {b : N} {a : Item N} {k : QKind} {g' g : Bool}
    {H' H : List N} {ws : N → Item N × Option (Item N)} (hH : ∀ h ∈ H', h ∈ H)
    (hg : g' = true → g = true ∧ H' = H) {i : Inst N}
    (hi : i ∈ quantInsts b a k g' (H'.map ws)) : i ∈ quantInsts b a k g (H.map ws) := by
  have hw : ∀ w ∈ H'.map ws, w ∈ H.map ws := fun w hw => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (hH h hh)
  unfold quantInsts at hi ⊢
  cases k with
  | all =>
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, hm, hi⟩ := List.mem_flatMap.mp hi
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw w hm, hi⟩)
    · cases hc : g' with
      | false => rw [hc] at hi; exact absurd hi List.not_mem_nil
      | true =>
        obtain ⟨hgt, he⟩ := hg hc
        rw [hc] at hi
        rw [hgt, ← he]
        exact List.mem_append_right _ hi
  | ex =>
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, hm, hi⟩ := List.mem_map.mp hi
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw w hm, hi⟩)
    · cases hc : g' with
      | false => rw [hc] at hi; exact absurd hi List.not_mem_nil
      | true =>
        obtain ⟨hgt, he⟩ := hg hc
        rw [hc] at hi
        rw [hgt, ← he]
        exact List.mem_append_right _ hi

theorem shape (h : σ'.Within σ U' U) {a : Item N} {i : Inst N} (hi : i ∈ shapeInsts σ' U' a) :
    i ∈ shapeInsts σ U a := by
  cases a with
  | flip x =>
    simp only [shapeInsts] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨b, h.bounds b hb, hi⟩
  | and x y =>
    simp only [shapeInsts] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨b, h.bounds b hb, hi⟩
  | or x y =>
    simp only [shapeInsts] at hi ⊢
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, h.bounds b hb, ?_⟩)
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨cells, hc, rfl⟩ := List.mem_map.mp hi
        exact List.mem_append_left _ (List.mem_map.mpr ⟨cells, h.covers b _ hc, rfl⟩)
      · exact List.mem_append_right _ hi
    · obtain ⟨e, h1, h2, b, hb, rfl⟩ := mem_orElimInsts.mp hi
      exact List.mem_append_right _
        (mem_orElimInsts.mpr ⟨e, h.items _ h1, h.items _ h2, b, h.bounds b hb, rfl⟩)
  | imp x c =>
    simp only [shapeInsts] at hi ⊢
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (h.cut hi)
    · obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, h.bounds b hb, hi⟩)
  | quant k d body =>
    simp only [shapeInsts] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨b, h.bounds b hb, quant (h.handles d) (h.gates k d _) hi⟩
  | quantC k d body δ =>
    simp only [shapeInsts] at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨b, h.bounds b hb, quant (h.handles d) (h.gates k d _) hi⟩
  | _ => exact absurd hi List.not_mem_nil

theorem incompatibility (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ incompInsts σ') :
    i ∈ incompInsts σ := by
  unfold incompInsts at hi ⊢
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  exact List.mem_flatMap.mpr ⟨c, h.incompatibilities c hc, List.mem_flatMap.mpr ⟨b, h.subs hb, hi⟩⟩

theorem equality (h : σ'.Within σ U' U) {a : Item N} {i : Inst N}
    (hi : i ∈ equivInsts σ'.alg U' a) : i ∈ equivInsts σ.alg U a := by
  cases a with
  | equiv d l r =>
    dsimp only [equivInsts] at hi ⊢
    simp only [List.mem_append] at hi ⊢
    rcases hi with ((hi | hi) | hi) | hi
    · refine Or.inl (Or.inl (Or.inl ?_))
      cases l with
      | fvar x =>
        dsimp only at hi ⊢
        cases hc : decide (Term.fvar x = r) && memB d σ'.alg.bounds && memB x (σ'.alg.handles d) with
        | false => rw [hc] at hi; exact absurd hi List.not_mem_nil
        | true =>
          simp only [Bool.and_eq_true] at hc
          rw [hc.1.1, memB_iff.mpr (h.bounds _ (memB_iff.mp hc.1.2)),
            memB_iff.mpr (h.handles _ _ (memB_iff.mp hc.2))]
          rw [hc.1.1, hc.1.2, hc.2] at hi
          exact hi
      | bvar _ => exact absurd hi List.not_mem_nil
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨b, h.bounds b hb, rfl⟩)))
    · obtain ⟨v, hv, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨it, hit, hsome⟩ := List.mem_filterMap.mp hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      exact Or.inl (Or.inr (List.mem_flatMap.mpr
        ⟨v, List.mem_filterMap.mpr ⟨it, h.items _ hit, hsome⟩,
          List.mem_map.mpr ⟨b, h.bounds b hb, rfl⟩⟩))
    · refine Or.inr ?_
      revert hi
      cases decide (l = r) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
      · unfold congruenceInsts at hi ⊢
        obtain ⟨it, hit, hi⟩ := List.mem_flatMap.mp hi
        refine List.mem_flatMap.mpr ⟨it, h.items _ hit, ?_⟩
        cases it with
        | atom rel roles =>
          dsimp only at hi ⊢
          cases hn : σ'.alg.native d rel with
          | false => rw [hn] at hi; exact absurd hi List.not_mem_nil
          | true =>
            rw [hn] at hi
            rw [h.native _ _ hn]
            obtain ⟨rs, hrs, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
            exact List.mem_flatMap.mpr ⟨rs, hrs, List.mem_flatMap.mpr ⟨b, h.subs hb, hi⟩⟩
        | _ => exact absurd hi List.not_mem_nil
      · exact absurd hi List.not_mem_nil
  | _ => exact absurd hi List.not_mem_nil

theorem structural (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ structuralInsts σ') :
    i ∈ structuralInsts σ := by
  unfold structuralInsts at hi ⊢
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    exact List.mem_append_left _ (List.mem_map.mpr ⟨b, h.bounds b hb, rfl⟩)
  · obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, h.collapses c hc, hi⟩)

theorem values (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ reflInsts σ') : i ∈ reflInsts σ := by
  unfold reflInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  exact List.mem_flatMap.mpr ⟨b, h.bounds b hb, List.mem_map.mpr ⟨v, h.reflections v hv, rfl⟩⟩

/-- **Every instance of the smaller state is one of the larger.** -/
theorem instances (h : σ'.Within σ U' U) {i : Inst N} (hi : i ∈ Pi.instances σ' U') :
    i ∈ Pi.instances σ U := by
  unfold Pi.instances at hi ⊢
  simp only [List.mem_append] at hi ⊢
  rcases hi with (((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (List.mem_map.mpr ⟨o, h.observations o ho, rfl⟩))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h.structural hi))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h.heredity hi)))))))
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.mpr ⟨a, h.items a ha, h.shape hi⟩))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h.incompatibility hi)))))
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.mpr ⟨a, h.items a ha, h.equality hi⟩))))
  · exact Or.inl (Or.inl (Or.inr (h.gluing hi)))
  · exact Or.inl (Or.inr (h.theorems _ hi))
  · exact Or.inr (h.values hi)

end State.Within

/-! ## The rules of the three programs -/

section Rules

variable {σ : State N} {r : Refinement N}

omit [Ord N] in
/-- **A cover that the evidence reads is one that `Π(Σ)` reads.** The identity cover is one of both,
unless the boundary is empty: then the empty cover removes it from both. -/
theorem evidenceAlg_covers {b : N} {cells : List N}
    (h : cells ∈ (σ.evidenceAlg r).minimalCovers b) : cells ∈ σ.alg.minimalCovers b := by
  rcases BoundaryAlgebra.mem_allCovers.mp (BoundaryAlgebra.allCovers_of_minimal h) with rfl | hc
  · rcases BoundaryAlgebra.minimal_or_shorter
        (BoundaryAlgebra.identity_mem_allCovers σ.alg b) with hm | ⟨other, hother, hlt, _⟩
    · exact hm
    · have he : other = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hlt)
      subst he
      have hmin : [] ∈ σ.alg.minimalCovers b := by
        rcases BoundaryAlgebra.minimal_or_shorter hother with hm | ⟨_, _, hlt', _⟩
        · exact hm
        · exact absurd hlt' (Nat.not_lt_zero _)
      have hev : [] ∈ (σ.evidenceAlg r).allCovers b :=
        BoundaryAlgebra.mem_allCovers.mpr (Or.inr (List.mem_filter.mpr ⟨hmin, by
          rw [decide_eq_true rfl, Bool.true_or, Bool.true_or]⟩))
      rw [BoundaryAlgebra.minimalCovers_eq] at h
      have hno := (List.mem_filter.mp h).2
      rw [List.any_eq_true.mpr ⟨[], hev, rfl⟩] at hno
      cases hno
  · exact (List.mem_filter.mp hc).1

/-- What the evidence makes lies within what may speak, over fewer items. -/
theorem evidencePart_within {U' U : List (Item N)} (hU : ∀ a ∈ U', a ∈ U) :
    (σ.evidencePart r).Within (σ.speaks r) U' U where
  items := hU
  observations := fun _ h => h
  incompatibilities := fun _ h => (List.mem_filter.mp h).1
  collapses := fun _ h => (List.mem_filter.mp h).1
  bounds := fun _ h => (List.mem_filter.mp h).1
  refines := fun b' b h => by
    have h : (memB b' (σ.evidenceAlg r).bounds && memB b (σ.evidenceAlg r).bounds &&
      σ.alg.refines b' b && (σ.gate r).without.refines b' b) = true := h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  overlap := fun b c m h => by
    have h : (match σ.alg.meet b c with
      | .overlap m => bif decide ((σ.gate r).without.meet b c = .overlap m) then .overlap m
          else .unknown
      | _ => .unknown) = MeetStatus.overlap m := h
    show σ.alg.meet b c = .overlap m
    cases hm : σ.alg.meet b c with
    | overlap m' =>
      rw [hm] at h
      dsimp only at h
      cases hd : decide ((σ.gate r).without.meet b c = .overlap m') <;>
        simp only [hd, Bool.cond_true, Bool.cond_false] at h
      · cases h
      · exact h
    | _ =>
      rw [hm] at h
      cases h
  handles := fun d h hh => by
    have hh : h ∈ (bif σ.leftOut r d then []
      else (σ.alg.handles d).filter fun h => memB h ((σ.gate r).without.handles d)) := hh
    cases hl : σ.leftOut r d <;> simp only [hl, Bool.cond_true, Bool.cond_false] at hh
    · exact (List.mem_filter.mp hh).1
    · exact absurd hh List.not_mem_nil
  native := fun d rel h => by
    have h : (σ.alg.native d rel && (σ.gate r).without.native d rel) = true := h
    exact (Bool.and_eq_true _ _ ▸ h).1
  covers := fun _ _ h => evidenceAlg_covers h
  gates := fun k d a h => by
    have hslot : (σ.evidencePart r).slotD d a = false := rfl
    have key : memB d (σ.evidencePart r).closed = true → d ∈ σ.closed ∧
        (σ.evidencePart r).alg.handles d = σ.alg.handles d := by
      intro hc
      have hc := List.mem_filter.mp (memB_iff.mp hc)
      rw [Bool.and_eq_true] at hc
      refine ⟨hc.1, ?_⟩
      have hl : σ.leftOut r d = false := by
        unfold State.leftOut
        rw [Bool.not_eq_true' _ |>.mp hc.2.1, Bool.false_and]
      show (bif σ.leftOut r d then []
        else (σ.alg.handles d).filter fun h => memB h ((σ.gate r).without.handles d)) = _
      rw [hl, Bool.cond_false]
      exact List.filter_eq_self.mpr fun h hh => memB_iff.mpr (subB_iff.mp hc.2.2 hh)
    cases k with
    | all =>
      have h : ((memB d (σ.evidencePart r).closed || (σ.evidencePart r).slotD d a) &&
        !decide (d = σ.alg.bot)) = true := h
      rw [hslot, Bool.or_false, Bool.and_eq_true] at h
      obtain ⟨hc, he⟩ := key h.1
      refine ⟨?_, he⟩
      show ((memB d σ.closed || σ.slotD d a) && !decide (d = σ.alg.bot)) = true
      rw [memB_iff.mpr hc, Bool.true_or, Bool.true_and]
      exact h.2
    | ex =>
      have h : (memB d (σ.evidencePart r).closed && !decide (d = σ.alg.bot)) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨hc, he⟩ := key h.1
      refine ⟨?_, he⟩
      show (memB d σ.closed && !decide (d = σ.alg.bot)) = true
      rw [memB_iff.mpr hc, Bool.true_and]
      exact h.2
  theorems := fun _ h => absurd h List.not_mem_nil
  reflections := fun v h => by
    have h := List.mem_filter.mp h
    rw [Bool.and_eq_true] at h
    exact List.mem_filter.mpr ⟨h.1, h.2.1⟩

/-- An instance that may speak is one of `Σ`, or one of a theorem with what its proof introduces. -/
theorem instances_speaks {U : List (Item N)} {i : Inst N} (hi : i ∈ instances (σ.speaks r) U) :
    i ∈ instances σ U ∨ i ∈ thmInsts σ.withOwn := by
  unfold instances at hi ⊢
  rw [List.mem_append, List.mem_append] at hi ⊢
  rcases hi with (hi | hi) | hi
  · exact Or.inl (Or.inl (Or.inl hi))
  · exact Or.inr hi
  · refine Or.inl (Or.inr ?_)
    unfold reflInsts at hi ⊢
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨v, (List.mem_filter.mp hv).1, rfl⟩⟩

omit [Ord N] in
/-- The rules of an instance in a stratified program are among those by which it contests, when the
items of the evidence lie in the lower stratum and both strata lie in those of the check. -/
theorem instRulesContesting_mem {Bs : List N} {E₀ V₀ V U₀ U : List (Item N)} {i : Inst N}
    {rl : Rule (PiAtom N)} (hE : ∀ a ∈ E₀, a ∈ V₀) (h₀ : ∀ a ∈ V₀, a ∈ U₀) (hU : ∀ a ∈ V, a ∈ U)
    (h : rl ∈ instRules₂ Bs V₀ V i) : rl ∈ instRulesContesting Bs E₀ U₀ U i := by
  unfold instRulesContesting
  cases ha : memB i.a E₀ <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact instRules_mono hU (instRules₂_sub h)
  · unfold instRules₂ at h
    rw [memB_iff.mpr (hE _ (memB_iff.mp ha)), Bool.cond_true] at h
    refine instRules_mono (fun a ha => ?_) h
    obtain ⟨hV, hV₀⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨hU a hV, memB_iff.mpr (h₀ a (memB_iff.mp hV₀))⟩

omit [DecidableEq N] [Ord N] in
theorem obsRules_mono {A' A : BoundaryAlgebra N} {U' U : List (Item N)}
    (hb : ∀ b ∈ A'.bounds, b ∈ A.bounds)
    (hr : ∀ b' b, A'.refines b' b = true → A.refines b' b = true) (hU : ∀ a ∈ U', a ∈ U)
    {rl : Rule (PiAtom N)} (h : rl ∈ obsRules A' U') : rl ∈ obsRules A U := by
  obtain ⟨b, hb₁, a, ha, b', hb', hle, rfl⟩ := mem_obsRules.mp h
  exact mem_obsRules.mpr ⟨b, hb b hb₁, a, hU a ha, b', hb b' hb', hr b' b hle, rfl⟩

omit [DecidableEq N] [Ord N] in
theorem collRules_mono {Bs' Bs : List N} {U' U : List (Item N)} (hb : ∀ b ∈ Bs', b ∈ Bs)
    (hU : ∀ a ∈ U', a ∈ U) {rl : Rule (PiAtom N)} (h : rl ∈ collRules Bs' U') :
    rl ∈ collRules Bs U := by
  obtain ⟨b, hb₁, a, ha, rfl⟩ := mem_collRules.mp h
  exact mem_collRules.mpr ⟨b, hb b hb₁, a, hU a ha, rfl⟩

/-- **What settles lies within what speaks**, for every state. -/
theorem settles_sub_speaks (σ : State N) (r : Refinement N) (Q : List (Item N)) :
    settlesOn σ r (gateItems σ r Q) ⊆ speaksOn σ r (gateItems σ r Q) := by
  intro rl h
  have hW : (σ.evidencePart r).Within (σ.speaks r) (gateItems σ r Q).readable
    (gateItems σ r Q).all := evidencePart_within fun _ => gateItems_readable
  unfold settlesOn at h
  rw [List.mem_append, List.mem_append] at h
  refine mem_piOn₂.mpr ?_
  rcases h with (h | h) | h
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp h
    exact Or.inl ⟨i, hW.instances (List.mem_filter.mp hi).1, hr⟩
  · exact Or.inr (Or.inl (collRules_mono hW.bounds hW.items h))
  · exact Or.inr (Or.inr (obsRules_mono hW.bounds hW.refines hW.items h))

/-- **What speaks lies within what contests**, for every state. -/
theorem speaks_sub_contests (σ : State N) (r : Refinement N) (Q : List (Item N)) :
    speaksOn σ r (gateItems σ r Q) ⊆ contestsOn σ r (gateItems σ r Q) := by
  intro rl h
  unfold contestsOn
  rw [List.mem_append, List.mem_append]
  rcases mem_piOn₂.mp h with ⟨i, hi, hr⟩ | h | h
  · refine Or.inl (Or.inl (List.mem_flatMap.mpr ⟨i, ?_, instRulesContesting_mem
      (fun _ => gateItems_evidence_tracked) (fun _ h => h) (fun _ h => h) hr⟩))
    unfold contestingInsts
    simp only [List.mem_append]
    rcases instances_speaks hi with hi | hi
    · exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **`Π(Σ, Q)` lies within what contests**, for every state. -/
theorem pi_sub_contests (σ : State N) (r : Refinement N) (Q : List (Item N)) :
    pi σ Q ⊆ contestsOn σ r (gateItems σ r Q) := by
  intro rl h
  have hU : ∀ a ∈ univ σ Q, a ∈ (gateItems σ r Q).all := fun _ ha => univ_sub_withOwn σ Q ha
  unfold contestsOn
  rw [List.mem_append, List.mem_append]
  rcases mem_piOn₂.mp h with ⟨i, hi, hr⟩ | h | h
  · refine Or.inl (Or.inl (List.mem_flatMap.mpr ⟨i, ?_, instRulesContesting_mem
      (fun _ => gateItems_evidence) (fun _ ha => univ_sub_withOwn σ [] ha) hU hr⟩))
    unfold contestingInsts
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (instances_mono hU hi))))
  · exact Or.inl (Or.inr (collRules_mono (fun _ h => h) hU h))
  · exact Or.inr (obsRules_mono (fun _ h => h) (fun _ _ h => h) hU h)

omit [Ord N] in
/-- The three inclusions hold without the claim of the request too. -/
theorem silenced_mono (u : Item N) {P P' : Program (PiAtom N)} (h : P ⊆ P') :
    silenced u P ⊆ silenced u P' := fun _ hr =>
  List.mem_filter.mpr ⟨h (List.mem_filter.mp hr).1, (List.mem_filter.mp hr).2⟩

end Rules

end ULFormal.Pi
