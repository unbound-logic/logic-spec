import ULFormal.ND.Derives

/-!
# Soundness of the proof checker for bilateral Kripke models

A semantics in which every derivation the checker accepts is sound, so that a model in which an
item fails shows that no accepted derivation concludes it (`ND/MT8a.lean`).

* **Erasure** (`erase`). Handles, bound variables and boundaries are forgotten. A relational atom
  becomes its relation; a reflection stays an atom, its target erased; a reference stays an atom;
  every `≈` item becomes one atom `eq`. `∀(x : D) A` and `∃(x : D) A` become `A`;
  `∀(x : D ⊓ [δ]) A` becomes `δ → A` and `∃(x : D ⊓ [δ]) A` becomes `δ ∧ A`.
* **Models** (`Model`). A preorder of worlds; at each world a set of positively forced atoms and a
  set of negatively forced erased items, both persistent along the preorder. A model is
  intuitionistic (`Model.Int`) when no world forces `+⊥`.
* **Forcing** (`Forces`). `+eq` everywhere; `+(A ∧ C)`, `+(A ∨ C)` componentwise; `+(A → C)` at
  `w` when every `w' ≥ w` that forces `+A` forces `+C`; `+~A` iff `-A` and `-~A` iff `+A`; `+X` for
  an atom `X` and `-X` for every other `X` by the model. Judgments are read with their boundary
  ignored.

`derives_sound`: whatever `Derives` derives is forced at every world that forces the active
assumptions, in every model that forces the grounds the derivation requires and the value of every
reflection, and that is intuitionistic in `UL-Intuitionistic`. `verify_sound` is its form for
`verify`. Boundaries, meets, covers, freshness and the other side conditions play no part: the
semantics erases what they constrain.
-/

namespace ULFormal.ND

open ULFormal.Pi

variable {N : Type}

/-- An item with its handles, bound variables and boundaries erased. -/
inductive Form (N : Type) where
  | rel (r : N)
  | bot
  | eq
  | refl (level : Nat) (stage : Option Nat) (b : N) (j : Judgment N) (t : Form N)
  | ref (name : N)
  | flip (a : Form N)
  | and (a c : Form N)
  | or (a c : Form N)
  | imp (a c : Form N)
  deriving DecidableEq, Repr

/-- The erasure of an item. -/
def erase : Item N → Form N
  | .atom r _ => .rel r
  | .bot => .bot
  | .equiv _ _ _ => .eq
  | .flip a => .flip (erase a)
  | .and a c => .and (erase a) (erase c)
  | .or a c => .or (erase a) (erase c)
  | .imp a c => .imp (erase a) (erase c)
  | .quant _ _ body => erase body
  | .quantC .all _ body δ => .imp (erase δ) (erase body)
  | .quantC .ex _ body δ => .and (erase δ) (erase body)
  | .refl lv st b j t => .refl lv st b j (erase t)
  | .ref n => .ref n

/-- A bilateral Kripke model: worlds under a preorder, with persistent positive atoms and
persistent negative erased items. -/
structure Model (N : Type) where
  W : Type
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ u v w, le u v → le v w → le u w
  /-- The atoms forced positively at a world (read at atoms only). -/
  pos : W → Form N → Prop
  /-- The erased items forced negatively at a world (read at all but `~`). -/
  neg : W → Form N → Prop
  pos_mono : ∀ u v f, le u v → pos u f → pos v f
  neg_mono : ∀ u v f, le u v → neg u f → neg v f

/-- No world forces `+⊥`. -/
def Model.Int (M : Model N) : Prop := ∀ w, ¬ M.pos w .bot

/-- Forcing of an erased item with a polarity at a world. -/
def Forces (M : Model N) : M.W → Pol → Form N → Prop
  | w, .pos, .rel r => M.pos w (.rel r)
  | w, .pos, .bot => M.pos w .bot
  | _, .pos, .eq => True
  | w, .pos, .refl lv st b j t => M.pos w (.refl lv st b j t)
  | w, .pos, .ref n => M.pos w (.ref n)
  | w, .pos, .flip a => Forces M w .neg a
  | w, .pos, .and a c => Forces M w .pos a ∧ Forces M w .pos c
  | w, .pos, .or a c => Forces M w .pos a ∨ Forces M w .pos c
  | w, .pos, .imp a c => ∀ v, M.le w v → Forces M v .pos a → Forces M v .pos c
  | w, .neg, .flip a => Forces M w .pos a
  | w, .neg, .rel r => M.neg w (.rel r)
  | w, .neg, .bot => M.neg w .bot
  | w, .neg, .eq => M.neg w .eq
  | w, .neg, .refl lv st b j t => M.neg w (.refl lv st b j t)
  | w, .neg, .ref n => M.neg w (.ref n)
  | w, .neg, .and a c => M.neg w (.and a c)
  | w, .neg, .or a c => M.neg w (.or a c)
  | w, .neg, .imp a c => M.neg w (.imp a c)

/-- **Persistence**: what a world forces, every later world forces. -/
theorem forces_mono (M : Model N) (f : Form N) :
    ∀ (p : Pol) (u v : M.W), M.le u v → Forces M u p f → Forces M v p f := by
  induction f with
  | rel r => intro p u v h; cases p <;> first | exact M.pos_mono u v _ h | exact M.neg_mono u v _ h
  | bot => intro p u v h; cases p <;> first | exact M.pos_mono u v _ h | exact M.neg_mono u v _ h
  | eq => intro p u v h; cases p <;> first | exact fun _ => trivial | exact M.neg_mono u v _ h
  | refl lv st b j t _ =>
    intro p u v h; cases p <;> first | exact M.pos_mono u v _ h | exact M.neg_mono u v _ h
  | ref n => intro p u v h; cases p <;> first | exact M.pos_mono u v _ h | exact M.neg_mono u v _ h
  | flip a ih =>
    intro p u v h; cases p
    · exact ih .neg u v h
    · exact ih .pos u v h
  | and a c iha ihc =>
    intro p u v h; cases p
    · exact fun hf => ⟨iha .pos u v h hf.1, ihc .pos u v h hf.2⟩
    · exact M.neg_mono u v _ h
  | or a c iha ihc =>
    intro p u v h; cases p
    · exact fun hf => hf.elim (fun x => .inl (iha .pos u v h x)) (fun x => .inr (ihc .pos u v h x))
    · exact M.neg_mono u v _ h
  | imp a c _ _ =>
    intro p u v h; cases p
    · exact fun hf x hvx => hf x (M.le_trans u v x h hvx)
    · exact M.neg_mono u v _ h

/-! ## Erasure forgets handles and the order of roles -/

theorem erase_openAt (a : Item N) : ∀ (k : Nat) (h : N), erase (a.openAt k h) = erase a := by
  induction a with
  | atom => intros; rfl
  | bot => intros; rfl
  | equiv => intros; rfl
  | flip a ih => intro k h; simp only [Item.openAt, erase, ih]
  | and a c iha ihc => intro k h; simp only [Item.openAt, erase, iha, ihc]
  | or a c iha ihc => intro k h; simp only [Item.openAt, erase, iha, ihc]
  | imp a c iha ihc => intro k h; simp only [Item.openAt, erase, iha, ihc]
  | quant q d body ih => intro k h; simp only [Item.openAt, erase, ih]
  | quantC q d body δ ihb ihδ => intro k h; cases q <;> simp only [Item.openAt, erase, ihb, ihδ]
  | refl lv st b j t ih => intro k h; simp only [Item.openAt, erase, ih]
  | ref => intros; rfl

theorem erase_open (a : Item N) (h : N) : erase (a.open h) = erase a := erase_openAt a 0 h

theorem erase_canon [Ord N] (a : Item N) : erase a.canon = erase a := by
  induction a with
  | atom => rfl
  | bot => rfl
  | equiv => rfl
  | flip a ih => simp only [Item.canon, erase, ih]
  | and a c iha ihc => simp only [Item.canon, erase, iha, ihc]
  | or a c iha ihc => simp only [Item.canon, erase, iha, ihc]
  | imp a c iha ihc => simp only [Item.canon, erase, iha, ihc]
  | quant q d body ih => simp only [Item.canon, erase, ih]
  | quantC q d body δ ihb ihδ => cases q <;> simp only [Item.canon, erase, ihb, ihδ]
  | refl lv st b j t ih => simp only [Item.canon, erase, ih]
  | ref => rfl

/-- Items the checker takes for the same erase alike. -/
theorem erase_eq_of_canon [Ord N] {a c : Item N} (h : a.canon = c.canon) : erase a = erase c := by
  rw [← erase_canon a, h, erase_canon]

/-! ## Soundness -/

theorem lookup_mem [DecidableEq N] {Γ : Ctx N} {id : N} {v : N × Item N}
    (h : Γ.lookup id = some v) : (id, v) ∈ Γ := by
  induction Γ with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨k, w⟩ := x
    by_cases hk : id = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have : (id == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_flatMap_of_mem {α β : Type} {f : α → List β} {l : List α} {x : α} {y : β}
    (hx : x ∈ l) (hy : y ∈ f x) : y ∈ l.flatMap f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.flatMap_cons, List.mem_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl hy
    · exact .inr (ih hx)

variable [DecidableEq N] [Ord N]

/-- The model forces the value of every stage-indexed reflection, at every world. -/
def ReflForced (env : Env N) (M : Model N) : Prop :=
  ∀ r h, r.isStagedRefl → env.refl r = .value h → ∀ w, Forces M w (if h then .pos else .neg) (erase r)

/-- **Soundness of the rules.** -/
theorem derives_sound {env : Env N} {m : Mode} (M : Model N) (hint : m = .int → M.Int)
    (hrefl : ReflForced env M) {Γ : Ctx N} {E : Scope N} {b : N} {p : Pol} {a : Item N}
    {G : List (Ground N)} (d : Derives env m Γ E b p a G) :
    ∀ w, (∀ x ∈ Γ, Forces M w .pos (erase x.2.2)) →
      (∀ g ∈ G, ∀ w, Forces M w g.p (erase g.item)) → Forces M w p (erase a) := by
  induction d with
  | liveGround => intro w _ hG; exact hG _ List.mem_cons_self w
  | assume _ hl => intro w hΓ _; exact hΓ _ (lookup_mem hl)
  | weaken _ _ _ ih => exact ih
  | impI _ _ _ ih =>
    intro w hΓ hG v hwv hv
    refine ih v (fun x hx => ?_) hG
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact forces_mono M _ _ _ _ hwv (hΓ x hx)
  | impE _ _ hs _ ih₁ ih₂ =>
    intro w hΓ hG
    have h₁ := ih₁ w hΓ (fun g hg => hG g (List.mem_append_left _ hg))
    have h₂ := ih₂ w hΓ (fun g hg => hG g (List.mem_append_right _ hg))
    rw [erase_eq_of_canon hs] at h₁
    exact h₂ w (M.le_refl w) h₁
  | andI _ _ _ ih₁ ih₂ =>
    intro w hΓ hG
    exact ⟨ih₁ w hΓ (fun g hg => hG g (List.mem_append_left _ hg)),
      ih₂ w hΓ (fun g hg => hG g (List.mem_append_right _ hg))⟩
  | andE side _ ih =>
    intro w hΓ hG
    have := ih w hΓ hG
    cases side
    · exact this.1
    · exact this.2
  | orI side other _ ih =>
    intro w hΓ hG
    have := ih w hΓ hG
    cases side
    · exact .inl this
    · exact .inr this
  | orCover cells _ _ hne _ _ hs ih =>
    intro w hΓ hG
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cells hne
    have := ih x hx w hΓ (fun g hg => hG g (mem_flatMap_of_mem hx hg))
    rcases hs x hx with h | h
    · exact .inl (erase_eq_of_canon h ▸ this)
    · exact .inr (erase_eq_of_canon h ▸ this)
  | orE _ _ _ _ _ hs ih ihl ihr =>
    intro w hΓ hG
    have hG₁ : ∀ g ∈ _, _ := fun g hg => hG g (List.mem_append_left _ (List.mem_append_left _ hg))
    have hGl : ∀ g ∈ _, _ := fun g hg => hG g (List.mem_append_left _ (List.mem_append_right _ hg))
    have hGr : ∀ g ∈ _, _ := fun g hg => hG g (List.mem_append_right _ hg)
    rcases ih w hΓ hG₁ with h | h
    · refine ihl w (fun x hx => ?_) hGl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hΓ x hx
    · rw [erase_eq_of_canon hs]
      refine ihr w (fun x hx => ?_) hGr
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hΓ x hx
  | glue cells _ _ hne _ _ hs ih =>
    intro w hΓ hG
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cells hne
    have := ih x hx w hΓ (fun g hg => hG g (mem_flatMap_of_mem hx hg))
    exact erase_eq_of_canon (hs x hx) ▸ this
  | @allI Γ E b dom eig body δ cid a G _ _ hpair _ _ _ hs ih =>
    intro w hΓ hG
    rw [erase_eq_of_canon hs, erase_open] at ih
    cases δ with
    | none =>
      cases cid with
      | none => exact ih w hΓ hG
      | some => simp at hpair
    | some δ =>
      cases cid with
      | none => simp at hpair
      | some i =>
        intro v hwv hv
        refine ih v (fun x hx => ?_) hG
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa only [erase_open] using hv
        · exact forces_mono M _ _ _ _ hwv (hΓ x hx)
  | allE _ _ ih =>
    intro w hΓ hG
    rw [erase_open]
    exact ih w hΓ hG
  | allEC _ _ _ hs ih ihc =>
    intro w hΓ hG
    have h₁ := ih w hΓ (fun g hg => hG g (List.mem_append_left _ hg))
    have h₂ := ihc w hΓ (fun g hg => hG g (List.mem_append_right _ hg))
    rw [erase_eq_of_canon hs, erase_open] at h₂
    rw [erase_open]
    exact h₁ w (M.le_refl w) h₂
  | exI _ _ _ hs ih =>
    intro w hΓ hG
    have := ih w hΓ hG
    rw [erase_eq_of_canon hs, erase_open] at this
    exact this
  | exIC _ _ _ hs _ hc ih ihc =>
    intro w hΓ hG
    have h₁ := ih w hΓ (fun g hg => hG g (List.mem_append_left _ hg))
    have h₂ := ihc w hΓ (fun g hg => hG g (List.mem_append_right _ hg))
    rw [erase_eq_of_canon hs, erase_open] at h₁
    rw [erase_eq_of_canon hc, erase_open] at h₂
    exact ⟨h₂, h₁⟩
  | @exE Γ E b dom body δ γ id cid e G Gb _ _ _ _ _ _ _ _ ih ihb =>
    intro w hΓ hG
    have h₁ := ih w hΓ (fun g hg => hG g (List.mem_append_left _ hg))
    have hGb : ∀ g ∈ Gb, _ := fun g hg => hG g (List.mem_append_right _ hg)
    refine ihb w (fun x hx => ?_) hGb
    cases δ with
    | none =>
      simp only [mkQ, erase] at h₁
      simp only [ctxExE, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa only [erase_open] using h₁
      · exact hΓ x hx
    | some δ =>
      simp only [mkQ, erase, Forces] at h₁
      cases cid with
      | none =>
        simp only [ctxExE, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa only [erase_open] using h₁.2
        · exact hΓ x hx
      | some i =>
        simp only [ctxExE, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simpa only [erase_open] using h₁.1
        · simpa only [erase_open] using h₁.2
        · exact hΓ x hx
  | @flipI Γ E b p a G _ ih =>
    intro w hΓ hG
    have := ih w hΓ hG
    cases p <;> exact this
  | @flipE Γ E b p a G _ ih =>
    intro w hΓ hG
    have := ih w hΓ hG
    cases p <;> exact this
  | eqRefl => intros; trivial
  | eqSubst _ _ _ _ _ _ _ _ iht =>
    intro w hΓ hG
    exact iht w hΓ (fun g hg => hG g (List.mem_append_right _ hg))
  | reflI _ hst hv _ => intro w _ _; exact hrefl _ _ hst hv w
  | efq hm _ ih =>
    intro w hΓ hG
    exact absurd (ih w hΓ hG) (hint hm w)

/-- **Soundness of the checker** under assumptions: what `check` accepts is forced at every world
that forces the assumptions `Γ`. -/
theorem check_sound {env : Env N} {m : Mode} {Γ : Ctx N} {E : Scope N} {n : Proof N}
    {c : Concl N} (h : check env m Γ E n = .ok c) (M : Model N) (hint : m = .int → M.Int)
    (hrefl : ReflForced env M) (hG : ∀ g ∈ c.grounds, ∀ w, Forces M w g.p (erase g.item))
    (w : M.W) (hΓ : ∀ x ∈ Γ, Forces M w .pos (erase x.2.2)) : Forces M w c.p (erase c.item) :=
  derives_sound M hint hrefl (check_derives h) w hΓ hG

/-- **Soundness of the checker**: the judgment of an accepted derivation is forced at every world
of every model that forces the grounds it requires and the value of every reflection, and that is
intuitionistic in `UL-Intuitionistic`. -/
theorem verify_sound {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (M : Model N) (hint : m = .int → M.Int)
    (hrefl : ReflForced env M) (hG : ∀ g ∈ c.grounds, ∀ w, Forces M w g.p (erase g.item))
    (w : M.W) : Forces M w c.p (erase c.item) :=
  derives_sound M hint hrefl (verify_derives h) w (by simp) hG

end ULFormal.ND
