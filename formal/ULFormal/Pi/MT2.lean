import ULFormal.Pi.DefSem

/-!
# MT-2 for the model of a definition system

For a system that the formation check admits (`checkDefs_ok_iff` in `ULFormal.Pi.Defs`: the
conditions `Admissible` of MT-2 with CORE-3's level cover), this module proves, in every frame of
the semantics of `ULFormal.Pi.DefSem`:

* `mt2_interpretation`: the model satisfies every equation `X := A` of the system at every point;
* `mt2_least`: on each component (the names that reach one another) the model is the least
  solution of the component's equations over the names outside it;
* `mt2_hierarchy`: the definitions of level at most `n` give their names the values the whole
  system gives them, so the model is built level by level and a reflection `Refl_k` reads the
  fixed model of level `k`;
* `mt2_curry_blocked`: a calculus sound for the semantics derives from the system no item that
  reads none of its names and is unverified at a point, a Curry sentence's consequent included.

Why the construction is well founded: levels do not rise along the edges of the dependency graph
(level cover) and a reflection target lies strictly below its definition (stratification), so no
cycle passes through a reflection target; no cycle passes through an antecedent, a polarity flip or
a domain constraint (strict positivity, `not_reach_of_flagged`). Names of equal rank that depend on
each other lie on a cycle (`depReach_of_rank`), so inside a layer every occurrence of a layer name
is at the top of its position (`atRoot_layer`) and the layer's equations are monotone (`ev_mono`).
-/

namespace ULFormal.Pi.Defs

open ULFormal ULFormal.Pi

variable {N : Type} [DecidableEq N]

/-! ## Levels and ranks -/

omit [DecidableEq N] in
/-- A name occurring in an item is at most the item's level. -/
theorem le_itemLevel {lv : N → Nat} {y : N} {g : Flags} :
    ∀ {a : Item N} {f : Flags}, (y, g) ∈ refOccs f a → lv y ≤ itemLevel lv a
  | .atom _ _, _, h => nomatch h
  | .bot, _, h => nomatch h
  | .equiv _ _ _, _, h => nomatch h
  | .ref _, _, h => by
      simp only [refOccs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact Nat.le_refl _
  | .flip a, _, h => le_itemLevel (a := a) h
  | .and a c, _, h | .or a c, _, h | .imp a c, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact Nat.le_trans (le_itemLevel h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (le_itemLevel h) (Nat.le_max_right _ _)
  | .quant _ _ b, _, h => le_itemLevel (a := b) h
  | .quantC _ _ b δ, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact Nat.le_trans (le_itemLevel h) (Nat.le_max_right _ _)
      · exact Nat.le_trans (le_itemLevel h) (Nat.le_max_left _ _)
  | .refl _ _ _ _ t, _, h =>
      Nat.le_trans (le_itemLevel (a := t) h) (Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _))

omit [DecidableEq N] in
/-- An occurrence inside a reflection target lies inside the target of one of the item's
reflections. -/
theorem refl_of_refOccs {lv : N → Nat} {y : N} {g : Flags} :
    ∀ {a : Item N} {f : Flags}, (y, g) ∈ refOccs f a → g.rfl = true → f.rfl = false →
      ∃ r ∈ refls a, lv y ≤ itemLevel lv r.2
  | .atom _ _, _, h, _, _ => nomatch h
  | .bot, _, h, _, _ => nomatch h
  | .equiv _ _ _, _, h, _, _ => nomatch h
  | .ref _, _, h, hg, hf => by
      simp only [refOccs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rw [hf] at hg
      cases hg
  | .flip a, _, h, hg, hf => refl_of_refOccs (a := a) h hg hf
  | .and a c, _, h, hg, hf | .or a c, _, h, hg, hf | .imp a c, _, h, hg, hf
  | .quantC _ _ c a, _, h, hg, hf => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, hr, hl⟩ := refl_of_refOccs h hg hf
        exact ⟨r, List.mem_append_left _ hr, hl⟩
      · obtain ⟨r, hr, hl⟩ := refl_of_refOccs h hg hf
        exact ⟨r, List.mem_append_right _ hr, hl⟩
  | .quant _ _ b, _, h, hg, hf => refl_of_refOccs (a := b) h hg hf
  | .refl k _ _ _ t, _, h, _, _ => ⟨(k, t), List.mem_cons_self .., le_itemLevel h⟩

omit [DecidableEq N] in
theorem mem_names {S : List (Def N)} {n : N} : n ∈ names S ↔ ∃ d ∈ S, d.name = n := List.mem_map

omit [DecidableEq N] in
/-- Under `Nodup`, a name has one definition. -/
theorem def_unique {S : List (Def N)} (hn : (names S).Nodup) {d d' : Def N} (hd : d ∈ S)
    (hd' : d' ∈ S) (he : d.name = d'.name) : d = d' := by
  induction S with
  | nil => nomatch hd
  | cons e S ih =>
    simp only [names, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hd with h1 | h1 <;> rcases List.mem_cons.mp hd' with h2 | h2
    · exact h1.trans h2.symm
    · exact False.elim <| hn.1 (by rw [← h1, he]; exact List.mem_map_of_mem h2)
    · exact False.elim <| hn.1 (by rw [← h2, ← he]; exact List.mem_map_of_mem h1)
    · exact ih hn.2 h1 h2

theorem find_name {S : List (Def N)} (hn : (names S).Nodup) {d : Def N} (hd : d ∈ S) :
    S.find? (fun d' => decide (d'.name = d.name)) = some d := by
  induction S with
  | nil => nomatch hd
  | cons e S ih =>
    simp only [names, List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · have hne : e.name ≠ d.name := fun h => hn.1 (h ▸ List.mem_map_of_mem hd)
      simp only [hne, decide_false]
      exact ih hn.2 hd

theorem levelOf_def {ext : List (N × Nat)} {S : List (Def N)} (hn : (names S).Nodup) {d : Def N}
    (hd : d ∈ S) : levelOf ext S d.name = d.level := by
  unfold levelOf; rw [find_name hn hd]

theorem bodyOf_def {S : List (Def N)} (hn : (names S).Nodup) {d : Def N} (hd : d ∈ S) :
    bodyOf S d.name = d.body := by
  unfold bodyOf; rw [find_name hn hd]

theorem reach_sub_of_edge {S : List (Def N)} {x y : N} (hx : x ∈ names S) (e : DepEdge S x y) :
    reach S y ⊆ reach S x :=
  fun _ hz => (mem_reach hx).mpr (.step e ((mem_reach e.mem_names).mp hz))

theorem rank_le_of_edge {S : List (Def N)} {x y : N} (hx : x ∈ names S) (e : DepEdge S x y) :
    rank S y ≤ rank S x :=
  countIn_mono (reach_sub_of_edge hx e) _

/-- An edge between names of the same rank lies on a cycle. -/
theorem depReach_of_rank {S : List (Def N)} {x y : N} (hx : x ∈ names S) (e : DepEdge S x y)
    (h : rank S x ≤ rank S y) : DepReach S y x := by
  cases hm : memB x (reach S y) with
  | true => exact (mem_reach e.mem_names).mp (memB_iff.mp hm)
  | false =>
    exact absurd h (Nat.not_le_of_lt (countIn_lt (reach_sub_of_edge hx e)
      ((mem_reach hx).mpr (.refl _)) (memB_false.mp hm) _ hx))

theorem rank_pos {S : List (Def N)} {x : N} (hx : x ∈ names S) : 0 < rank S x :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (countIn_lt (List.nil_subset _) ((mem_reach hx).mpr (.refl _)) (fun h => nomatch h) _ hx)

theorem countIn_congr {l R R' : List N} (h : ∀ a, a ∈ R ↔ a ∈ R') :
    countIn l R = countIn l R' :=
  Nat.le_antisymm (countIn_mono (fun a ha => (h a).mp ha) l)
    (countIn_mono (fun a ha => (h a).mpr ha) l)

theorem level_le_of_edge {ext : List (N × Nat)} {S : List (Def N)} (hn : (names S).Nodup)
    (hc : LevelCover ext S) {x y : N} (e : DepEdge S x y) :
    levelOf ext S y ≤ levelOf ext S x := by
  obtain ⟨d, hd, rfl, _, f, hf⟩ := e
  rw [levelOf_def hn hd]
  exact Nat.le_trans (le_itemLevel hf) (hc d hd)

theorem level_le_of_reach {ext : List (N × Nat)} {S : List (Def N)} (hn : (names S).Nodup)
    (hc : LevelCover ext S) {x y : N} (h : DepReach S x y) :
    levelOf ext S y ≤ levelOf ext S x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step e _ ih => exact Nat.le_trans ih (level_le_of_edge hn hc e)

/-- **No cycle through a flagged occurrence.** In an admissible system, a defined name occurring in
the body of `d` inside an antecedent, a polarity flip, a domain constraint or a reflection target
does not reach `d`'s name: by strict positivity for the first three, and for a reflection target
because levels do not rise along edges (level cover) and the target lies below `d`'s level
(stratification). -/
theorem not_reach_of_flagged {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S)
    {d : Def N} (hd : d ∈ S) {y : N} {g : Flags} (hy : y ∈ names S)
    (hg : (y, g) ∈ refOccs Flags.root d.body) (hne : g ≠ Flags.root) :
    ¬ DepReach S y d.name := by
  intro hr
  cases hv : g.violation with
  | some v => exact hA.positive _ _ ⟨d, hd, rfl, hy, g, hg, by simp [hv]⟩ hr
  | none =>
    have hrfl : g.rfl = true := by
      revert hv hne
      cases g with
      | mk a b c r =>
        cases a <;> cases b <;> cases c <;> cases r <;> simp [Flags.violation, Flags.root]
    obtain ⟨r, hr', hl⟩ := refl_of_refOccs (lv := levelOf ext S) hg hrfl rfl
    have h1 := hA.stratified d hd r hr'
    have h2 := level_le_of_reach hA.nodup hA.cover hr
    rw [levelOf_def hA.nodup hd] at h2
    omega

theorem mem_layer {S : List (Def N)} {r : Nat} {y : N} :
    y ∈ layer S r ↔ y ∈ names S ∧ rank S y = r := by
  simp only [layer, List.mem_filter, decide_eq_true_eq]

/-- In an admissible system, the names of a layer occur in the bodies of the layer only at the top
of their positions. -/
theorem atRoot_layer {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S) {r : Nat}
    {x : N} (hx : x ∈ layer S r) : AtRoot (layer S r) (defined S) Flags.root (bodyOf S x) := by
  intro y g hg hy _
  obtain ⟨hxn, rfl⟩ := mem_layer.mp hx
  obtain ⟨d, hd, rfl⟩ := mem_names.mp hxn
  rw [bodyOf_def hA.nodup hd] at hg
  obtain ⟨hyn, hry⟩ := mem_layer.mp hy
  have hr := depReach_of_rank hxn ⟨d, hd, rfl, hyn, g, hg⟩ (Nat.le_of_eq hry.symm)
  by_cases hroot : g = Flags.root
  · exact hroot
  · exact absurd hr (not_reach_of_flagged hA hd hyn hg hroot)

/-! ## The model -/

omit [DecidableEq N] in
theorem mem_cells {F : Frame N} {C : List N} {t : N × N × Pol} :
    t ∈ cells F C ↔ t.1 ∈ C ∧ t.2.1 ∈ F.pts := by
  obtain ⟨x, w, p⟩ := t
  cases p <;> simp [cells, List.mem_flatMap]

section
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem chain_sub_of_closed {f : List α → List α} (hmono : ∀ x y, x ⊆ y → f x ⊆ f y)
    {U : List α} (hU : f U ⊆ U) : ∀ k, chain f [] k ⊆ U
  | 0 => List.nil_subset _
  | k + 1 => fun _ h => hU (hmono _ _ (chain_sub_of_closed hmono hU k) h)

theorem loop_least (f : List α → List α) (bound : List α) (hmono : ∀ x y, x ⊆ y → f x ⊆ f y)
    (hsub : ∀ x, f x ⊆ bound) {U : List α} (hU : f U ⊆ U) : loop f bound.length [] ⊆ U := by
  obtain ⟨⟨i, _, hi⟩, _⟩ := loop_spec f bound hmono hsub
  rw [hi]
  exact chain_sub_of_closed hmono hU i

theorem mem_loop (f : List α → List α) (bound : List α) (hmono : ∀ x y, x ⊆ y → f x ⊆ f y)
    (hsub : ∀ x, f x ⊆ bound) {t : α} :
    t ∈ loop f bound.length [] ↔ t ∈ f (loop f bound.length []) := by
  obtain ⟨⟨i, _, hi⟩, hc⟩ := loop_spec f bound hmono hsub
  refine ⟨fun h => ?_, fun h => hc h⟩
  rw [hi] at h ⊢
  exact chain_mono hmono i h

theorem loop_sub (f : List α → List α) {bound : List α} (hsub : ∀ x, f x ⊆ bound) :
    ∀ k x, x ⊆ bound → loop f k x ⊆ bound
  | 0, _, h => h
  | k + 1, x, h => by
      show (bif subB (f x) x then x else loop f k (f x)) ⊆ bound
      cases subB (f x) x
      · exact loop_sub f hsub k _ (hsub x)
      · exact h

end

theorem stepL_sub (F : Frame N) (S : List (Def N)) (T : List (N × N × Pol)) (C : List N) :
    ∀ U, stepL F S T C U ⊆ cells F C :=
  fun _ _ h => (List.mem_filter.mp h).1

theorem lfpL_sub (F : Frame N) (S : List (Def N)) (T : List (N × N × Pol)) (C : List N) :
    lfpL F S T C ⊆ cells F C :=
  loop_sub _ (stepL_sub F S T C) _ _ (List.nil_subset _)

theorem stepL_mono_of {S : List (Def N)} (F : Frame N) (T : List (N × N × Pol)) {C : List N}
    (hroot : ∀ x ∈ C, AtRoot C (defined S) Flags.root (bodyOf S x)) :
    ∀ U U', U ⊆ U' → stepL F S T C U ⊆ stepL F S T C U' := by
  intro U U' hU t ht
  simp only [stepL, List.mem_filter] at ht ⊢
  refine ⟨ht.1, ?_⟩
  have hx := mem_cells.mp ht.1
  refine ev_mono F (hroot _ hx.1) ?_ ?_ [] _ _ hx.2 ht.2
  · intro y _ _ hy v _ q h
    simp only [overlay, memB_iff.mpr hy, ite_true] at h ⊢
    exact memB_iff.mpr (hU (memB_iff.mp h))
  · intro y _ _ hy
    funext v q
    simp [overlay, memB_false.mpr hy]

theorem stepL_mono {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S)
    (F : Frame N) (T : List (N × N × Pol)) (r : Nat) :
    ∀ U U', U ⊆ U' → stepL F S T (layer S r) U ⊆ stepL F S T (layer S r) U' :=
  stepL_mono_of F T fun _ hx => atRoot_layer hA hx

theorem mem_lfpL {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S) (F : Frame N)
    (T : List (N × N × Pol)) {r : Nat} {t : N × N × Pol} (ht : t ∈ cells F (layer S r)) :
    t ∈ lfpL F S T (layer S r) ↔ ev F (defined S)
      (overlay T (layer S r) (lfpL F S T (layer S r))) [] (bodyOf S t.1) t.2.1 t.2.2 = true := by
  unfold lfpL
  rw [mem_loop _ _ (stepL_mono hA F T r) (stepL_sub F S T _)]
  simp only [stepL, List.mem_filter, ht, true_and]

theorem mem_build (F : Frame N) (S : List (Def N)) : ∀ (m : Nat) (t : N × N × Pol),
    t ∈ build F S m ↔
      ∃ r, r < m ∧ rank S t.1 = r + 1 ∧ t ∈ lfpL F S (build F S r) (layer S (r + 1))
  | 0, t => by simp [build]
  | m + 1, t => by
      simp only [build, List.mem_append, mem_build F S m t]
      constructor
      · rintro (⟨r, hr, h1, h2⟩ | h)
        · exact ⟨r, by omega, h1, h2⟩
        · exact ⟨m, by omega, (mem_layer.mp (mem_cells.mp (lfpL_sub _ _ _ _ h)).1).2, h⟩
      · rintro ⟨r, hr, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
        · exact Or.inl ⟨r, hr, h1, h2⟩
        · exact Or.inr h2

theorem model_iff {F : Frame N} {S : List (Def N)} {x w : N} {p : Pol} :
    model F S x w p = true ↔
      ∃ r, rank S x = r + 1 ∧ (x, w, p) ∈ lfpL F S (build F S r) (layer S (r + 1)) := by
  simp only [model, memB_iff, mem_build]
  constructor
  · rintro ⟨r, _, h1, h2⟩; exact ⟨r, h1, h2⟩
  · rintro ⟨r, h1, h2⟩
    refine ⟨r, ?_, h1, h2⟩
    have h := countIn_le (names S) (reach S x)
    unfold rank at h1
    omega

/-- The overlay that solves layer `r + 1` reads every name of rank at most `r + 1` as the model
does. -/
theorem overlay_eq_model {F : Frame N} {S : List (Def N)} {r : Nat} {y : N}
    (hy : rank S y ≤ r + 1) :
    overlay (build F S r) (layer S (r + 1)) (lfpL F S (build F S r) (layer S (r + 1))) y =
      model F S y := by
  funext w p
  apply Bool.eq_iff_iff.mpr
  rw [model_iff]
  simp only [overlay]
  cases hm : memB y (layer S (r + 1)) with
  | true =>
    have hry := (mem_layer.mp (memB_iff.mp hm)).2
    simp only [ite_true, memB_iff]
    constructor
    · intro h; exact ⟨r, hry, h⟩
    · rintro ⟨r', h1, h2⟩
      obtain rfl : r' = r := by omega
      exact h2
  | false =>
    simp only [Bool.false_eq_true, ite_false, memB_iff, mem_build]
    constructor
    · rintro ⟨r', _, h1, h2⟩; exact ⟨r', h1, h2⟩
    · rintro ⟨r', h1, h2⟩
      have hl := (mem_cells.mp (lfpL_sub _ _ _ _ h2)).1
      refine ⟨r', ?_, h1, h2⟩
      have : r' ≠ r := by rintro rfl; exact absurd (memB_iff.mpr hl) (by simp [hm])
      omega

theorem rank_le_of_ref {S : List (Def N)}
    {d : Def N} (hd : d ∈ S) {n : N} (hn : n ∈ refNames d.body) (hdn : defined S n = true) :
    rank S n ≤ rank S d.name := by
  obtain ⟨g, hg⟩ := (mem_refNames (f := Flags.root)).mp hn
  exact rank_le_of_edge (mem_names.mpr ⟨d, hd, rfl⟩) ⟨d, hd, rfl, defined_iff.mp hdn, g, hg⟩

/-- **MT-2, the model.** In every frame, the model of an admissible system satisfies the system's
equations at every point. -/
theorem mt2_interpretation {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S)
    (F : Frame N) : Model F S (model F S) := by
  intro d hd w hw p
  have hx : d.name ∈ names S := mem_names.mpr ⟨d, hd, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, rank S d.name = r + 1 := ⟨rank S d.name - 1, by
    have := rank_pos hx; omega⟩
  have hl : d.name ∈ layer S (r + 1) := mem_layer.mpr ⟨hx, hr⟩
  have hev := mem_lfpL hA F (build F S r) (mem_cells.mpr ⟨hl, hw⟩ : (d.name, w, p) ∈ _)
  simp only [bodyOf_def hA.nodup hd] at hev
  rw [ev_congr F (fun _ _ => rfl) (fun n hn hdn => overlay_eq_model
    (Nat.le_trans (rank_le_of_ref hd hn hdn) (Nat.le_of_eq hr))) [] w p] at hev
  rw [← congrFun (congrFun (overlay_eq_model (F := F) (Nat.le_of_eq hr)) w) p]
  apply Bool.eq_iff_iff.mpr
  simp only [overlay, memB_iff.mpr hl, ite_true, memB_iff]
  exact hev

theorem mem_comp {S : List (Def N)} {x y : N} (hx : x ∈ names S) :
    y ∈ comp S x ↔ y ∈ names S ∧ DepReach S x y ∧ DepReach S y x := by
  simp only [comp, List.mem_filter, Bool.and_eq_true, memB_iff]
  constructor
  · rintro ⟨hy, h1, h2⟩; exact ⟨hy, (mem_reach hx).mp h1, (mem_reach hy).mp h2⟩
  · rintro ⟨hy, h1, h2⟩; exact ⟨hy, (mem_reach hx).mpr h1, (mem_reach hy).mpr h2⟩

theorem rank_eq_of_comp {S : List (Def N)} {x y : N} (hx : x ∈ names S) (hy : y ∈ comp S x) :
    rank S y = rank S x := by
  obtain ⟨hyn, h1, h2⟩ := (mem_comp hx).mp hy
  apply countIn_congr
  intro z
  rw [mem_reach hyn, mem_reach hx]
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

/-- **MT-2, leastness.** On each component, the model is the least solution of the component's
equations over the names outside it: an interpretation that agrees with the model outside the
component of `x` and satisfies the equations of the component's names at every point of the frame
has a witness wherever the model has one on the component. -/
theorem mt2_least {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S)
    (F : Frame N) {x : N} (hx : x ∈ names S) (I : Val N)
    (hout : ∀ y, y ∉ comp S x → I y = model F S y)
    (heq : ∀ d ∈ S, d.name ∈ comp S x → ∀ w ∈ F.pts, ∀ p,
      I d.name w p = ev F (defined S) I [] d.body w p) :
    ∀ y ∈ comp S x, ∀ w p, model F S y w p = true → I y w p = true := by
  obtain ⟨r, hr⟩ : ∃ r, rank S x = r + 1 := ⟨rank S x - 1, by have := rank_pos hx; omega⟩
  have hcompC : ∀ y ∈ comp S x, y ∈ layer S (r + 1) := fun y hy =>
    mem_layer.mpr ⟨((mem_comp hx).mp hy).1, (rank_eq_of_comp hx hy).trans hr⟩
  have hmodelC : ∀ y ∈ layer S (r + 1), ∀ w p,
      model F S y w p = memB (y, w, p) (lfpL F S (build F S r) (layer S (r + 1))) := by
    intro y hy w p
    rw [← congrFun (congrFun (overlay_eq_model (F := F) (Nat.le_of_eq (mem_layer.mp hy).2)) w) p]
    simp only [overlay, memB_iff.mpr hy, ite_true]
  -- `I` on the component and the model on the rest of the layer, as a table
  let U := (cells F (layer S (r + 1))).filter fun t =>
    if memB t.1 (comp S x) then I t.1 t.2.1 t.2.2
    else memB t (lfpL F S (build F S r) (layer S (r + 1)))
  have hU : ∀ y ∈ layer S (r + 1), ∀ v ∈ F.pts, ∀ q, memB (y, v, q) U =
      if memB y (comp S x) then I y v q
      else memB (y, v, q) (lfpL F S (build F S r) (layer S (r + 1))) := by
    intro y hy v hv q
    apply Bool.eq_iff_iff.mpr
    have hmem : (y, v, q) ∈ cells F (layer S (r + 1)) := mem_cells.mpr ⟨hy, hv⟩
    simp only [U, memB_iff, List.mem_filter, hmem, true_and]
  have hlow : ∀ (V : List (N × N × Pol)) (n : N), rank S n ≤ r + 1 →
      n ∉ layer S (r + 1) → overlay (build F S r) (layer S (r + 1)) V n = model F S n := by
    intro V n hrn hnC
    rw [← overlay_eq_model (F := F) hrn]
    funext v q
    simp [overlay, memB_false.mpr hnC]
  have hclosed : stepL F S (build F S r) (layer S (r + 1)) U ⊆ U := by
    rintro ⟨y, w, p⟩ ht
    simp only [stepL, List.mem_filter] at ht
    obtain ⟨hu, hev⟩ := ht
    obtain ⟨hyC, hw⟩ := mem_cells.mp hu
    obtain ⟨hyn, hry⟩ := mem_layer.mp hyC
    obtain ⟨d, hd, rfl⟩ := mem_names.mp hyn
    have hroot := atRoot_layer hA hyC
    rw [bodyOf_def hA.nodup hd] at hev hroot
    have hrank : ∀ n ∈ refNames d.body, defined S n = true → rank S n ≤ r + 1 := fun n hn hdn =>
      Nat.le_trans (rank_le_of_ref hd hn hdn) (Nat.le_of_eq hry)
    refine List.mem_filter.mpr ⟨hu, ?_⟩
    cases hc : memB d.name (comp S x) with
    | true =>
      simp only [ite_true]
      rw [heq d hd (memB_iff.mp hc) w hw p,
        ← ev_eq_of_agree F (I := overlay (build F S r) (layer S (r + 1)) U) (J := I) hroot ?_ ?_
          hw p]
      · exact hev
      · intro n _ _ hnC v hv q
        simp only [overlay, memB_iff.mpr hnC, ite_true, hU n hnC v hv q]
        cases hn : memB n (comp S x) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [← hmodelC n hnC v q, hout n (memB_false.mp hn)]
      · intro n hn hdn hnC
        rw [hlow U n (hrank n hn hdn) hnC]
        exact (hout n fun h => hnC (hcompC n h)).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [memB_iff, mem_lfpL hA F _ hu]
      simp only [bodyOf_def hA.nodup hd]
      rw [← ev_eq_of_agree F (I := overlay (build F S r) (layer S (r + 1)) U) hroot ?_ ?_ hw p]
      · exact hev
      · intro n hn hdn hnC v hv q
        simp only [overlay, memB_iff.mpr hnC, ite_true, hU n hnC v hv q]
        have hnc : memB n (comp S x) = false := by
          apply memB_false.mpr
          intro hnx
          obtain ⟨g, hg⟩ := (mem_refNames (f := Flags.root)).mp hn
          have e : DepEdge S d.name n := ⟨d, hd, rfl, defined_iff.mp hdn, g, hg⟩
          have hback := depReach_of_rank hyn e (by have := (mem_layer.mp hnC).2; omega)
          obtain ⟨_, h1, h2⟩ := (mem_comp hx).mp hnx
          exact Bool.false_ne_true (hc.symm.trans (memB_iff.mpr ((mem_comp hx).mpr
            ⟨hyn, h1.trans hback, (DepReach.step e (.refl _)).trans h2⟩)))
        simp only [hnc, Bool.false_eq_true, ite_false]
      · intro n _ _ hnC
        funext v q
        simp [overlay, memB_false.mpr hnC]
  have hL := loop_least _ _ (stepL_mono hA F (build F S r) (r + 1))
    (stepL_sub F S (build F S r) _) hclosed
  intro y hy w p hm
  rw [hmodelC y (hcompC y hy)] at hm
  have := List.mem_filter.mp (hL (memB_iff.mp hm))
  simp only [memB_iff.mpr hy, ite_true] at this
  exact this.2

/-! ## The hierarchy -/

section
variable {α : Type} [DecidableEq α]

theorem mem_loop_chain (f : List α → List α) (bound : List α)
    (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) (hsub : ∀ x, f x ⊆ bound) {t : α} :
    t ∈ loop f bound.length [] ↔ ∃ k, t ∈ chain f [] k := by
  obtain ⟨⟨i, _, hi⟩, hc⟩ := loop_spec f bound hmono hsub
  exact ⟨fun h => ⟨i, hi ▸ h⟩, fun ⟨k, h⟩ => chain_sub_of_closed hmono hc k h⟩

theorem countIn_cons (a : α) (l R : List α) :
    countIn (a :: l) R = if memB a R then countIn l R + 1 else countIn l R := by
  unfold countIn
  cases h : memB a R <;> simp [h]

end

section Hierarchy

variable {ext : List (N × Nat)} {S : List (Def N)} {n : Nat}

omit [DecidableEq N] in
theorem mem_upTo {d : Def N} : d ∈ upTo S n ↔ d ∈ S ∧ d.level ≤ n := by
  simp [upTo]

omit [DecidableEq N] in
theorem mem_names_upTo {y : N} :
    y ∈ names (upTo S n) ↔ ∃ d ∈ S, d.level ≤ n ∧ d.name = y := by
  rw [mem_names]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, (mem_upTo.mp hd).1, (mem_upTo.mp hd).2, rfl⟩
  · rintro ⟨d, hd, hl, rfl⟩; exact ⟨d, mem_upTo.mpr ⟨hd, hl⟩, rfl⟩

omit [DecidableEq N] in
theorem names_upTo_sub {y : N} (h : y ∈ names (upTo S n)) : y ∈ names S := by
  obtain ⟨d, hd, _, rfl⟩ := mem_names_upTo.mp h
  exact mem_names.mpr ⟨d, hd, rfl⟩

omit [DecidableEq N] in
theorem DepEdge.of_upTo {x y : N} (e : DepEdge (upTo S n) x y) : DepEdge S x y := by
  obtain ⟨d, hd, rfl, hy, f, hf⟩ := e
  exact ⟨d, (mem_upTo.mp hd).1, rfl, names_upTo_sub hy, f, hf⟩

/-- The definitions of level at most `n` are closed under edges. -/
theorem upTo_closed (hA : Admissible ext S) {x y : N} (hx : x ∈ names (upTo S n))
    (e : DepEdge S x y) : y ∈ names (upTo S n) := by
  obtain ⟨d, hd, hl, rfl⟩ := mem_names_upTo.mp hx
  obtain ⟨dy, hdy, rfl⟩ := mem_names.mp e.mem_names
  have h := level_le_of_edge hA.nodup hA.cover e
  rw [levelOf_def hA.nodup hd, levelOf_def hA.nodup hdy] at h
  exact mem_names_upTo.mpr ⟨dy, hdy, Nat.le_trans h hl, rfl⟩

theorem depEdge_upTo (hA : Admissible ext S) {x y : N} (hx : x ∈ names (upTo S n))
    (e : DepEdge S x y) : DepEdge (upTo S n) x y := by
  obtain ⟨d, hd, hl, rfl⟩ := mem_names_upTo.mp hx
  obtain ⟨d0, hd0, he, hy, f, hf⟩ := e
  have h0 := def_unique hA.nodup hd0 hd he
  exact ⟨d0, mem_upTo.mpr ⟨hd0, by rw [h0]; exact hl⟩, he,
    upTo_closed hA hx ⟨d0, hd0, he, hy, f, hf⟩, f, hf⟩

theorem depReach_upTo (hA : Admissible ext S) {x y : N} (hx : x ∈ names (upTo S n)) :
    DepReach (upTo S n) x y ↔ DepReach S x y := by
  constructor
  · intro h
    clear hx
    induction h with
    | refl => exact .refl _
    | step e _ ih => exact .step e.of_upTo ih
  · intro h
    revert hx
    induction h with
    | refl => exact fun _ => .refl _
    | step e _ ih => exact fun hx => .step (depEdge_upTo hA hx e) (ih (upTo_closed hA hx e))

theorem countIn_names_upTo (hA : Admissible ext S) {R : List N} (hR : R ⊆ names (upTo S n)) :
    countIn (names (upTo S n)) R = countIn (names S) R := by
  have key : ∀ l : List (Def N), (∀ d ∈ l, d ∈ S) →
      countIn ((l.filter fun d => decide (d.level ≤ n)).map Def.name) R =
        countIn (l.map Def.name) R := by
    intro l hl
    induction l with
    | nil => rfl
    | cons d l ih =>
      have ih := ih (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))
      by_cases hle : d.level ≤ n
      · simp [hle, countIn_cons, ih]
      · have hm : memB d.name R = false := by
          apply memB_false.mpr
          intro hd
          obtain ⟨d', hd', hl', he⟩ := mem_names_upTo.mp (hR hd)
          have h0 := def_unique hA.nodup hd' (hl d (List.mem_cons_self ..)) he
          exact hle (by rw [← h0]; exact hl')
        simp [hle, countIn_cons, hm, ih]
  exact key S fun _ h => h

theorem rank_upTo (hA : Admissible ext S) {y : N} (hy : y ∈ names (upTo S n)) :
    rank (upTo S n) y = rank S y := by
  have hyS := names_upTo_sub hy
  unfold rank
  rw [countIn_congr (l := names (upTo S n)) (R := reach (upTo S n) y) (R' := reach S y)
    (fun z => by rw [mem_reach hy, mem_reach hyS, depReach_upTo hA hy])]
  exact countIn_names_upTo hA fun z hz =>
    reach_sub _ _ ((mem_reach hy).mpr ((depReach_upTo hA hy).mpr ((mem_reach hyS).mp hz)))

theorem mem_layer_upTo (hA : Admissible ext S) {r : Nat} {y : N} :
    y ∈ layer (upTo S n) r ↔ y ∈ names (upTo S n) ∧ y ∈ layer S r := by
  rw [mem_layer, mem_layer]
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, names_upTo_sub hy, by rw [← rank_upTo hA hy]; exact h⟩
  · rintro ⟨hy, _, h⟩; exact ⟨hy, by rw [rank_upTo hA hy]; exact h⟩

theorem nodup_upTo (hA : Admissible ext S) : (names (upTo S n)).Nodup :=
  List.Nodup.sublist ((List.filter_sublist (l := S)).map Def.name) hA.nodup

theorem bodyOf_upTo (hA : Admissible ext S) {y : N} (hy : y ∈ names (upTo S n)) :
    bodyOf (upTo S n) y = bodyOf S y := by
  obtain ⟨d, hd, hl, rfl⟩ := mem_names_upTo.mp hy
  rw [bodyOf_def (nodup_upTo hA) (mem_upTo.mpr ⟨hd, hl⟩), bodyOf_def hA.nodup hd]

theorem defined_upTo (hA : Admissible ext S) {y : N} (hy : y ∈ names (upTo S n)) {m : N}
    (hm : m ∈ refNames (bodyOf S y)) : defined (upTo S n) m = defined S m := by
  apply Bool.eq_iff_iff.mpr
  rw [defined_iff, defined_iff]
  refine ⟨names_upTo_sub, fun h => upTo_closed hA hy ?_⟩
  obtain ⟨d, hd, _, rfl⟩ := mem_names_upTo.mp hy
  rw [bodyOf_def hA.nodup hd] at hm
  obtain ⟨g, hg⟩ := (mem_refNames (f := Flags.root)).mp hm
  exact ⟨d, hd, rfl, h, g, hg⟩

theorem stepL_upTo (hA : Admissible ext S) (F : Frame N) {r : Nat}
    {T' T U' U : List (N × N × Pol)}
    (hT : ∀ t : N × N × Pol, t.1 ∈ names (upTo S n) → (t ∈ T' ↔ t ∈ T))
    (hU : ∀ t : N × N × Pol, t.1 ∈ names (upTo S n) → (t ∈ U' ↔ t ∈ U))
    {y w : N} {p : Pol} (hy : y ∈ names (upTo S n)) :
    (y, w, p) ∈ stepL F (upTo S n) T' (layer (upTo S n) r) U' ↔
      (y, w, p) ∈ stepL F S T (layer S r) U := by
  simp only [stepL, List.mem_filter, mem_cells, mem_layer_upTo hA, hy, true_and]
  refine and_congr_right fun _ => ?_
  rw [bodyOf_upTo hA hy, ev_congr F (dfn' := defined S) (J := overlay T (layer S r) U)
    (fun m hm => defined_upTo hA hy hm) ?_ [] w p]
  intro m _ hdm
  have hmn : m ∈ names (upTo S n) := defined_iff.mp hdm
  funext v q
  have hC : memB m (layer (upTo S n) r) = memB m (layer S r) :=
    Bool.eq_iff_iff.mpr (by
      rw [memB_iff, memB_iff, mem_layer_upTo hA]
      exact ⟨fun h => h.2, fun h => ⟨hmn, h⟩⟩)
  simp only [overlay, hC]
  split
  · exact Bool.eq_iff_iff.mpr (by rw [memB_iff, memB_iff]; exact hU (m, v, q) hmn)
  · exact Bool.eq_iff_iff.mpr (by rw [memB_iff, memB_iff]; exact hT (m, v, q) hmn)

theorem lfpL_upTo (hA : Admissible ext S) (F : Frame N) {r : Nat} {T' T : List (N × N × Pol)}
    (hT : ∀ t : N × N × Pol, t.1 ∈ names (upTo S n) → (t ∈ T' ↔ t ∈ T))
    {t : N × N × Pol} (ht : t.1 ∈ names (upTo S n)) :
    t ∈ lfpL F (upTo S n) T' (layer (upTo S n) r) ↔ t ∈ lfpL F S T (layer S r) := by
  have hroot : ∀ x ∈ layer (upTo S n) r, AtRoot (layer (upTo S n) r) (defined (upTo S n))
      Flags.root (bodyOf (upTo S n) x) := by
    intro x hx z g hg hz hdz
    obtain ⟨hxn, hxS⟩ := (mem_layer_upTo hA).mp hx
    rw [bodyOf_upTo hA hxn] at hg
    exact atRoot_layer hA hxS z g hg ((mem_layer_upTo hA).mp hz).2
      (defined_iff.mpr (names_upTo_sub (defined_iff.mp hdz)))
  have hchain : ∀ k (t : N × N × Pol), t.1 ∈ names (upTo S n) →
      (t ∈ chain (stepL F (upTo S n) T' (layer (upTo S n) r)) [] k ↔
        t ∈ chain (stepL F S T (layer S r)) [] k) := by
    intro k
    induction k with
    | zero => exact fun _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | succ k ih => exact fun ⟨_, _, _⟩ hy => stepL_upTo hA F hT ih hy
  unfold lfpL
  rw [mem_loop_chain _ _ (stepL_mono_of F T' hroot) (stepL_sub F _ T' _),
    mem_loop_chain _ _ (stepL_mono hA F T r) (stepL_sub F S T _)]
  exact ⟨fun ⟨k, h⟩ => ⟨k, (hchain k t ht).mp h⟩, fun ⟨k, h⟩ => ⟨k, (hchain k t ht).mpr h⟩⟩

theorem build_upTo (hA : Admissible ext S) (F : Frame N) :
    ∀ r (t : N × N × Pol), t.1 ∈ names (upTo S n) →
      (t ∈ build F (upTo S n) r ↔ t ∈ build F S r)
  | 0, _, _ => Iff.rfl
  | r + 1, t, ht => by
      simp only [build, List.mem_append]
      rw [build_upTo hA F r t ht, lfpL_upTo hA F (build_upTo hA F r) ht]

/-- **MT-2, the hierarchy.** The definitions of level at most `n` give their names the values the
whole system gives them: `M_n := model F (upTo S n)` agrees with `M_ω := model F S` on every name
of level at most `n`, so a reflection `Refl_k` in a definition reads the fixed model `M_k`. -/
theorem mt2_hierarchy (hA : Admissible ext S) (F : Frame N) {d : Def N} (hd : d ∈ S)
    (hn : d.level ≤ n) : model F (upTo S n) d.name = model F S d.name := by
  have hy : d.name ∈ names (upTo S n) := mem_names_upTo.mpr ⟨d, hd, hn, rfl⟩
  funext w p
  apply Bool.eq_iff_iff.mpr
  rw [model_iff, model_iff, rank_upTo hA hy]
  exact exists_congr fun r => and_congr_right fun _ => lfpL_upTo hA F (build_upTo hA F r) hy

/-! ### Each level's definitions are admissible -/

omit [DecidableEq N] in
/-- An item's level depends only on the levels of the names it reads. -/
theorem itemLevel_congr {lv lv' : N → Nat} :
    ∀ {a : Item N}, (∀ y ∈ refNames a, lv y = lv' y) → itemLevel lv a = itemLevel lv' a
  | .atom _ _, _ => rfl
  | .bot, _ => rfl
  | .equiv _ _ _, _ => rfl
  | .ref m, h => h m (List.mem_singleton.mpr rfl)
  | .flip a, h => itemLevel_congr (a := a) h
  | .and a c, h | .or a c, h | .imp a c, h => by
      simp only [itemLevel]
      rw [itemLevel_congr (a := a) fun y hy => h y (List.mem_append_left _ hy),
        itemLevel_congr (a := c) fun y hy => h y (List.mem_append_right _ hy)]
  | .quant _ _ b, h => itemLevel_congr (a := b) h
  | .quantC _ _ b δ, h => by
      simp only [itemLevel]
      rw [itemLevel_congr (a := b) fun y hy => h y (List.mem_append_right _ hy),
        itemLevel_congr (a := δ) fun y hy => h y (List.mem_append_left _ hy)]
  | .refl _ _ _ _ t, h => by
      simp only [itemLevel]
      rw [itemLevel_congr (a := t) h]

omit [DecidableEq N] in
/-- The names the target of one of an item's reflections reads are names the item reads. -/
theorem refNames_of_refls {r : Nat × Item N} :
    ∀ {a : Item N}, r ∈ refls a → ∀ y ∈ refNames r.2, y ∈ refNames a
  | .atom _ _, h, _, _ => nomatch h
  | .bot, h, _, _ => nomatch h
  | .equiv _ _ _, h, _, _ => nomatch h
  | .ref _, h, _, _ => nomatch h
  | .flip a, h, y, hy => refNames_of_refls (a := a) h y hy
  | .and a c, h, y, hy | .or a c, h, y, hy | .imp a c, h, y, hy => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (refNames_of_refls h y hy)
      · exact List.mem_append_right _ (refNames_of_refls h y hy)
  | .quant _ _ b, h, y, hy => refNames_of_refls (a := b) h y hy
  | .quantC _ _ b δ, h, y, hy => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (refNames_of_refls h y hy)
      · exact List.mem_append_right _ (refNames_of_refls h y hy)
  | .refl _ _ _ _ t, h, y, hy => by
      rcases List.mem_cons.mp h with he | h
      · rw [he] at hy; exact hy
      · exact refNames_of_refls (a := t) h y hy

/-- A name the system does not define has its external level. -/
theorem levelOf_of_not_mem {S : List (Def N)} {y : N} (h : y ∉ names S) :
    levelOf ext S y = extLevel ext y := by
  unfold levelOf
  rw [List.find?_eq_none.mpr fun d hd hp => h (mem_names.mpr ⟨d, hd, of_decide_eq_true hp⟩)]

/-- A definition of level at most `n` reads every name at the level the whole system gives it. -/
theorem levelOf_upTo (hA : Admissible ext S) {d : Def N} (hd : d ∈ upTo S n) {y : N}
    (hy : y ∈ refNames d.body) : levelOf ext (upTo S n) y = levelOf ext S y := by
  rcases Decidable.em (y ∈ names S) with hS | hS
  · obtain ⟨g, hg⟩ := (mem_refNames (f := Flags.root)).mp hy
    have hu := upTo_closed hA (mem_names.mpr ⟨d, hd, rfl⟩) ⟨d, (mem_upTo.mp hd).1, rfl, hS, g, hg⟩
    obtain ⟨dy, hdy, hl, rfl⟩ := mem_names_upTo.mp hu
    rw [levelOf_def (nodup_upTo hA) (mem_upTo.mpr ⟨hdy, hl⟩), levelOf_def hA.nodup hdy]
  · rw [levelOf_of_not_mem hS, levelOf_of_not_mem fun h => hS (names_upTo_sub h)]

/-- The definitions of level at most `n` of an admissible system form an admissible system. -/
theorem admissible_upTo (hA : Admissible ext S) : Admissible ext (upTo S n) where
  nodup := nodup_upTo hA
  stratified := fun d hd r hr => by
    have e : itemLevel (levelOf ext (upTo S n)) r.2 = itemLevel (levelOf ext S) r.2 :=
      itemLevel_congr fun y hy => levelOf_upTo hA hd (refNames_of_refls hr y hy)
    rw [e]
    exact hA.stratified d (mem_upTo.mp hd).1 r hr
  cover := fun d hd => by
    have e : itemLevel (levelOf ext (upTo S n)) d.body = itemLevel (levelOf ext S) d.body :=
      itemLevel_congr fun y hy => levelOf_upTo hA hd hy
    rw [e]
    exact hA.cover d (mem_upTo.mp hd).1
  positive := fun x y ⟨d, hd, hx, hy, g, hg, hv⟩ hr =>
    hA.positive x y ⟨d, (mem_upTo.mp hd).1, hx, names_upTo_sub hy, g, hg, hv⟩
      ((depReach_upTo hA hy).mp hr)

/-- **MT-2, each level's model.** `M_n := model F (upTo S n)` is a model of the definitions of
level at most `n`: it satisfies their equations at every point of the frame. -/
theorem mt2_level_model (hA : Admissible ext S) (F : Frame N) :
    Model F (upTo S n) (model F (upTo S n)) :=
  mt2_interpretation (admissible_upTo hA) F

end Hierarchy

/-- **MT-2, Curry blocked.** A calculus sound for the semantics (whatever it derives holds in every
model of the system in the frame) derives, from an admissible system, no item that reads none of
the system's names and is unverified at a point. -/
theorem mt2_curry_blocked {ext : List (N × Nat)} {S : List (Def N)} (hA : Admissible ext S)
    (F : Frame N) (Der : Item N → N → Pol → Prop)
    (sound : ∀ M, Model F S M → ∀ φ w p, Der φ w p → ev F (defined S) M [] φ w p = true)
    {Z : Item N} (hZ : ∀ n ∈ refNames Z, defined S n = false) {w : N}
    (hunv : ev F (defined S) (fun _ _ _ => false) [] Z w .pos = false) : ¬ Der Z w .pos := by
  intro h
  have hv := sound (model F S) (mt2_interpretation hA F) Z w .pos h
  rw [ev_congr F (J := fun _ _ _ => false) (fun _ _ => rfl)
    (fun n hn hd => absurd hd (by simp [hZ n hn])) [] w .pos, hunv] at hv
  cases hv

end ULFormal.Pi.Defs
