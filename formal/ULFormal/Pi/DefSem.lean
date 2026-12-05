import ULFormal.Pi.Defs

/-!
# A semantics of the formal layer, and the model of an admissible definition system

UL-Core gives a recursive reference `ref(name)` and a stage-less reflection `Refl_k(J)` no value
(`spec/core.md` §1 item 3, "Formal-Layer Syntax"). This module defines a semantics in which they
have one, for MT-2: a semantics of the formal layer that UL-Core's evaluation does not use.

* **Frames.** A `Frame` gives the evaluation points (boundaries), the order `w' ⊑ w` among them
  that the clause of `→` reads, the domain of each boundary, the value `base` of every item that a
  system does not define (atoms, `≈`, stage-indexed reflections, whose values come from archived
  stages and which Lean takes as data, and references to names outside the system), and the name
  of the status of a judgment with given witnesses.
* **Values.** An interpretation `Val` says, for a name, a point and a polarity, whether the name
  has a witness of that polarity there. `ev` evaluates an item, bilaterally: `+` (verified) and
  `-` (refuted) are computed apart, as the records of `Π(Σ)` are. Its clauses:
  `⊥` is refuted and never verified; atoms and `≈` read `base`; `~A` swaps the polarities of `A`;
  `∧` and `∨` are as in item 14; `A → C` is verified at `w` when every point `w' ⊑ w` that verifies
  `A` verifies `C`, and refuted when `w` verifies `A` and refutes `C` (the witness and exclusion
  clauses of `layer4-implication-and-curry-barrier`); `∀(x : D) A` is verified when every handle of
  `Dom(D)` verifies `A`, refuted when one refutes it, and `∃` dually; a domain constraint `[δ]`
  admits the handles whose instance of `δ` is verified, and acts as an antecedent: `∀(x : D ⊓ [δ])
  A` is verified at `w` when every point `w' ⊑ w` and every handle whose `δ` it verifies verify
  `A`, refuted when `w` verifies `δ` and refutes `A` at some handle, and `∃(x : D ⊓ [δ]) A` dually;
  a stage-less reflection `Refl_k(B ⊩^q J)` is verified, at every point, when `J` has a `q`
  witness at `B`, and refuted when it has none, and a status reflection `Refl_k(B : J == s)` when
  `s` is or is not the status of `J`'s witnesses at `B`; a stage-indexed reflection reads `base`;
  `ref X` reads the interpretation of `X` when the system defines `X`, and `base` otherwise.
* **Monotonicity.** `ev` is monotone in the values of the names of a list `C` that occur in an item
  only at the top of their position (`Flags.root`): outside every antecedent, polarity flip,
  domain constraint and reflection target (`ev_mono`), and depends only on the names that occur in
  an item (`ev_congr`).
-/

namespace ULFormal.Pi.Defs

open ULFormal ULFormal.Pi

variable {N : Type}

/-! ## Frames and the clauses -/

/-- A frame: the evaluation points, the order `w' ⊑ w` (`le w' w`), the domains, the value of every
item a system does not define, and the name of the status of a judgment with given `+` and `-`
witnesses. -/
structure Frame (N : Type) where
  pts : List N
  le : N → N → Bool
  dom : N → List N
  base : Item N → N → Pol → Bool
  statusName : Bool → Bool → N

/-- An interpretation of names: whether a name has a witness of a polarity at a point. -/
abbrev Val (N : Type) := N → N → Pol → Bool

/-- Puts the handles of `env` where the variables bound outside the `k` binders around a position
stand (`env[0]` for the innermost). -/
def instTerm (k : Nat) (env : List N) : Term N → Term N
  | .bvar i => if i < k then .bvar i else
      match env[i - k]? with
      | some h => .fvar h
      | none => .bvar i
  | .fvar h => .fvar h

/-- `instTerm` throughout an item. -/
def instItem (k : Nat) (env : List N) : Item N → Item N
  | .atom r roles => .atom r (roles.map fun x => (x.1, instTerm k env x.2))
  | .bot => .bot
  | .equiv d l r => .equiv d (instTerm k env l) (instTerm k env r)
  | .flip a => .flip (instItem k env a)
  | .and a c => .and (instItem k env a) (instItem k env c)
  | .or a c => .or (instItem k env a) (instItem k env c)
  | .imp a c => .imp (instItem k env a) (instItem k env c)
  | .quant q d b => .quant q d (instItem (k + 1) env b)
  | .quantC q d b δ => .quantC q d (instItem (k + 1) env b) (instItem (k + 1) env δ)
  | .refl lv st b j t => .refl lv st b j (instItem k env t)
  | .ref n => .ref n

variable [DecidableEq N]

/-- The value of an item at a point and a polarity, under the interpretation `I` of the names that
`dfn` says the system defines; `env` holds the handles of the enclosing quantifiers. -/
def ev (F : Frame N) (dfn : N → Bool) (I : Val N) : List N → Item N → N → Pol → Bool
  | env, .atom r roles, w, p => F.base (instItem 0 env (.atom r roles)) w p
  | _, .bot, _, p => match p with
    | .pos => false
    | .neg => true
  | env, .equiv d l r, w, p => F.base (instItem 0 env (.equiv d l r)) w p
  | env, .flip a, w, p => ev F dfn I env a w p.opp
  | env, .and a c, w, p => match p with
    | .pos => ev F dfn I env a w .pos && ev F dfn I env c w .pos
    | .neg => ev F dfn I env a w .neg || ev F dfn I env c w .neg
  | env, .or a c, w, p => match p with
    | .pos => ev F dfn I env a w .pos || ev F dfn I env c w .pos
    | .neg => ev F dfn I env a w .neg && ev F dfn I env c w .neg
  | env, .imp a c, w, p => match p with
    | .pos => F.pts.all fun v => !F.le v w || !ev F dfn I env a v .pos || ev F dfn I env c v .pos
    | .neg => ev F dfn I env a w .pos && ev F dfn I env c w .neg
  | env, .quant q d b, w, p => match q, p with
    | .all, .pos => (F.dom d).all fun h => ev F dfn I (h :: env) b w .pos
    | .all, .neg => (F.dom d).any fun h => ev F dfn I (h :: env) b w .neg
    | .ex, .pos => (F.dom d).any fun h => ev F dfn I (h :: env) b w .pos
    | .ex, .neg => (F.dom d).all fun h => ev F dfn I (h :: env) b w .neg
  | env, .quantC q d b δ, w, p => match q, p with
    | .all, .pos => F.pts.all fun v => !F.le v w || (F.dom d).all fun h =>
        !ev F dfn I (h :: env) δ v .pos || ev F dfn I (h :: env) b v .pos
    | .all, .neg => (F.dom d).any fun h =>
        ev F dfn I (h :: env) δ w .pos && ev F dfn I (h :: env) b w .neg
    | .ex, .pos => (F.dom d).any fun h =>
        ev F dfn I (h :: env) δ w .pos && ev F dfn I (h :: env) b w .pos
    | .ex, .neg => F.pts.all fun v => !F.le v w || (F.dom d).all fun h =>
        !ev F dfn I (h :: env) δ v .pos || ev F dfn I (h :: env) b v .neg
  | env, .refl k st b j t, w, p => match st, j, p with
    | none, .pol q, .pos => ev F dfn I env t b q
    | none, .pol q, .neg => !ev F dfn I env t b q
    | none, .status s, .pos =>
        decide (s = F.statusName (ev F dfn I env t b .pos) (ev F dfn I env t b .neg))
    | none, .status s, .neg =>
        !decide (s = F.statusName (ev F dfn I env t b .pos) (ev F dfn I env t b .neg))
    | some _, _, _ => F.base (instItem 0 env (.refl k st b j t)) w p
  | _, .ref n, w, p => if dfn n then I n w p else F.base (.ref n) w p

/-- The names that occur in an item as references. -/
def refNames : Item N → List N
  | .atom _ _ => []
  | .bot => []
  | .equiv _ _ _ => []
  | .ref n => [n]
  | .flip a => refNames a
  | .and a c => refNames a ++ refNames c
  | .or a c => refNames a ++ refNames c
  | .imp a c => refNames a ++ refNames c
  | .quant _ _ b => refNames b
  | .quantC _ _ b δ => refNames δ ++ refNames b
  | .refl _ _ _ _ t => refNames t

omit [DecidableEq N] in
theorem exists_mem_append {n : N} {l₁ l₂ : List (N × Flags)} :
    (∃ g, (n, g) ∈ l₁ ++ l₂) ↔ (∃ g, (n, g) ∈ l₁) ∨ ∃ g, (n, g) ∈ l₂ := by
  constructor
  · rintro ⟨g, h⟩
    rcases List.mem_append.mp h with h | h
    · exact Or.inl ⟨g, h⟩
    · exact Or.inr ⟨g, h⟩
  · rintro (⟨g, h⟩ | ⟨g, h⟩)
    · exact ⟨g, List.mem_append.mpr (Or.inl h)⟩
    · exact ⟨g, List.mem_append.mpr (Or.inr h)⟩

omit [DecidableEq N] in
/-- The names of `refNames` are those of the occurrences of `refOccs`, whatever the flags. -/
theorem mem_refNames {n : N} : ∀ {a : Item N} {f : Flags},
    n ∈ refNames a ↔ ∃ g, (n, g) ∈ refOccs f a
  | .atom _ _, _ => by simp [refNames, refOccs]
  | .bot, _ => by simp [refNames, refOccs]
  | .equiv _ _ _, _ => by simp [refNames, refOccs]
  | .ref m, f => by
      simp only [refNames, refOccs, List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | .flip a, _ => mem_refNames (a := a)
  | .and a c, f => by
      rw [show refNames (.and a c) = refNames a ++ refNames c from rfl, List.mem_append,
        mem_refNames (a := a) (f := f), mem_refNames (a := c) (f := f)]
      exact exists_mem_append.symm
  | .or a c, f => by
      rw [show refNames (.or a c) = refNames a ++ refNames c from rfl, List.mem_append,
        mem_refNames (a := a) (f := f), mem_refNames (a := c) (f := f)]
      exact exists_mem_append.symm
  | .imp a c, f => by
      rw [show refNames (.imp a c) = refNames a ++ refNames c from rfl, List.mem_append,
        mem_refNames (a := a) (f := { f with ante := true }), mem_refNames (a := c) (f := f)]
      exact exists_mem_append.symm
  | .quant _ _ b, _ => mem_refNames (a := b)
  | .quantC _ _ b δ, f => by
      rw [show refNames (.quantC _ _ b δ) = refNames δ ++ refNames b from rfl, List.mem_append,
        mem_refNames (a := δ) (f := { f with dom := true }), mem_refNames (a := b) (f := f)]
      exact exists_mem_append.symm
  | .refl _ _ _ _ t, _ => mem_refNames (a := t)

/-! ## Congruence and monotonicity -/

/-- `ev` depends only on the names that occur in the item: whether the system defines them and, for
those it defines, their interpretation. -/
theorem ev_congr (F : Frame N) {dfn dfn' : N → Bool} {I J : Val N} :
    ∀ {a : Item N}, (∀ n ∈ refNames a, dfn n = dfn' n) →
      (∀ n ∈ refNames a, dfn n = true → I n = J n) →
      ∀ env w p, ev F dfn I env a w p = ev F dfn' J env a w p
  | .atom _ _, _, _, _, _, _ => rfl
  | .bot, _, _, _, _, _ => rfl
  | .equiv _ _ _, _, _, _, _, _ => rfl
  | .ref n, hd, hI, _, w, p => by
      have h1 := hd n (List.mem_singleton_self n)
      have h2 := hI n (List.mem_singleton_self n)
      simp only [ev, ← h1]
      cases h : dfn n with
      | true => simp [h2 h]
      | false => rfl
  | .flip a, hd, hI, env, w, p => ev_congr F (a := a) hd hI env w p.opp
  | .and a c, hd, hI, env, w, p => by
      have ha := ev_congr F (a := a) (fun n h => hd n (List.mem_append_left _ h))
        (fun n h => hI n (List.mem_append_left _ h))
      have hc := ev_congr F (a := c) (fun n h => hd n (List.mem_append_right _ h))
        (fun n h => hI n (List.mem_append_right _ h))
      cases p <;> simp only [ev, ha, hc]
  | .or a c, hd, hI, env, w, p => by
      have ha := ev_congr F (a := a) (fun n h => hd n (List.mem_append_left _ h))
        (fun n h => hI n (List.mem_append_left _ h))
      have hc := ev_congr F (a := c) (fun n h => hd n (List.mem_append_right _ h))
        (fun n h => hI n (List.mem_append_right _ h))
      cases p <;> simp only [ev, ha, hc]
  | .imp a c, hd, hI, env, w, p => by
      have ha := ev_congr F (a := a) (fun n h => hd n (List.mem_append_left _ h))
        (fun n h => hI n (List.mem_append_left _ h))
      have hc := ev_congr F (a := c) (fun n h => hd n (List.mem_append_right _ h))
        (fun n h => hI n (List.mem_append_right _ h))
      cases p <;> simp only [ev, ha, hc]
  | .quant q d b, hd, hI, env, w, p => by
      have hb := ev_congr F (a := b) hd hI
      cases q <;> cases p <;> simp only [ev, hb]
  | .quantC q d b δ, hd, hI, env, w, p => by
      have hδ := ev_congr F (a := δ) (fun n h => hd n (List.mem_append_left _ h))
        (fun n h => hI n (List.mem_append_left _ h))
      have hb := ev_congr F (a := b) (fun n h => hd n (List.mem_append_right _ h))
        (fun n h => hI n (List.mem_append_right _ h))
      cases q <;> cases p <;> simp only [ev, hb, hδ]
  | .refl k st b j t, hd, hI, env, w, p => by
      have ht := ev_congr F (a := t) hd hI
      cases st <;> cases j <;> cases p <;> simp only [ev, ht]

omit [DecidableEq N] in
/-- The flags of an occurrence include those of the position where the walk started. -/
theorem refOccs_flags {y : N} {g : Flags} : ∀ {a : Item N} {f : Flags}, (y, g) ∈ refOccs f a →
    (f.ante = true → g.ante = true) ∧ (f.flip = true → g.flip = true) ∧
      (f.dom = true → g.dom = true) ∧ (f.rfl = true → g.rfl = true)
  | .atom _ _, _, h => nomatch h
  | .bot, _, h => nomatch h
  | .equiv _ _ _, _, h => nomatch h
  | .ref _, _, h => by
      simp only [refOccs, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨id, id, id, id⟩
  | .flip a, f, h => by
      have := refOccs_flags (a := a) h
      exact ⟨this.1, fun _ => this.2.1 rfl, this.2.2.1, this.2.2.2⟩
  | .and a c, f, h | .or a c, f, h => by
      rcases List.mem_append.mp h with h | h
      · exact refOccs_flags (a := a) h
      · exact refOccs_flags (a := c) h
  | .imp a c, f, h => by
      rcases List.mem_append.mp h with h | h
      · have := refOccs_flags (a := a) h
        exact ⟨fun _ => this.1 rfl, this.2.1, this.2.2.1, this.2.2.2⟩
      · exact refOccs_flags (a := c) h
  | .quant _ _ b, f, h => refOccs_flags (a := b) h
  | .quantC _ _ b δ, f, h => by
      rcases List.mem_append.mp h with h | h
      · have := refOccs_flags (a := δ) h
        exact ⟨this.1, this.2.1, fun _ => this.2.2.1 rfl, this.2.2.2⟩
      · exact refOccs_flags (a := b) h
  | .refl _ _ _ _ t, f, h => by
      have := refOccs_flags (a := t) h
      exact ⟨this.1, this.2.1, this.2.2.1, fun _ => this.2.2.2 rfl⟩

/-- The occurrences of the names of `C` lie at the top of their positions. -/
def AtRoot (C : List N) (dfn : N → Bool) (f : Flags) (a : Item N) : Prop :=
  ∀ y g, (y, g) ∈ refOccs f a → y ∈ C → dfn y = true → g = Flags.root

omit [DecidableEq N] in
/-- Below a flagged position, no name of `C` that the system defines occurs, so `ev` reads the
values of `C` nowhere there. -/
theorem congr_of_flagged {C : List N} {dfn : N → Bool} {I J : Val N} {f : Flags} {a : Item N}
    (hout : ∀ y ∈ refNames a, dfn y = true → y ∉ C → I y = J y) (h : AtRoot C dfn f a)
    (hf : f.ante = true ∨ f.flip = true ∨ f.dom = true ∨ f.rfl = true) :
    ∀ n ∈ refNames a, dfn n = true → I n = J n := by
  intro n hn hd
  apply hout n hn hd
  intro hC
  obtain ⟨g, hg⟩ := (mem_refNames (f := f)).mp hn
  have hroot := h n g hg hC hd
  have hfl := refOccs_flags hg
  subst hroot
  simp only [Flags.root] at hfl
  rcases hf with hf | hf | hf | hf
  · exact absurd (hfl.1 hf) (by decide)
  · exact absurd (hfl.2.1 hf) (by decide)
  · exact absurd (hfl.2.2.1 hf) (by decide)
  · exact absurd (hfl.2.2.2 hf) (by decide)

/-- **Monotonicity.** `ev` is monotone in the values of the names of `C` at the points of the frame
when those names occur only at the top of their positions (`AtRoot`) and the values of every other
name the item reads agree. -/
theorem ev_mono (F : Frame N) {dfn : N → Bool} {I J : Val N} {C : List N} :
    ∀ {a : Item N} {f : Flags}, AtRoot C dfn f a →
      (∀ y ∈ refNames a, dfn y = true → y ∈ C →
        ∀ v ∈ F.pts, ∀ q, I y v q = true → J y v q = true) →
      (∀ y ∈ refNames a, dfn y = true → y ∉ C → I y = J y) →
      ∀ env w p, w ∈ F.pts → ev F dfn I env a w p = true → ev F dfn J env a w p = true
  | .atom _ _, _, _, _, _, _, _, _, _, h => h
  | .bot, _, _, _, _, _, _, _, _, h => h
  | .equiv _ _ _, _, _, _, _, _, _, _, _, h => h
  | .ref y, _, _, hC, hout, _, w, p, hw, h => by
      simp only [ev] at h ⊢
      cases hd : dfn y with
      | false => simpa [hd] using h
      | true =>
        simp only [hd, ite_true] at h ⊢
        have hy : y ∈ refNames (.ref y) := List.mem_singleton.mpr rfl
        cases hm : memB y C with
        | true => exact hC y hy hd (memB_iff.mp hm) w hw p h
        | false => rw [← hout y hy hd (memB_false.mp hm)]; exact h
  | .flip a, _, hr, _, hout, env, w, p, _, h => by
      simp only [ev] at h ⊢
      rwa [← ev_congr F (a := a) (fun _ _ => rfl)
        (congr_of_flagged hout hr (Or.inr (Or.inl rfl)))]
  | .refl k st b j t, f, hr, _, hout, env, w, p, _, h => by
      rwa [← ev_congr F (a := .refl k st b j t) (fun _ _ => rfl)
        (congr_of_flagged (f := { f with rfl := true }) (a := t) hout hr
          (Or.inr (Or.inr (Or.inr rfl))))]
  | .and a c, _, hr, hC, hout, env, w, p, hw, h => by
      have ha := ev_mono F (a := a) (fun y g hg => hr y g (List.mem_append_left _ hg))
        (fun y hy => hC y (List.mem_append_left _ hy))
        (fun y hy => hout y (List.mem_append_left _ hy))
      have hc := ev_mono F (a := c) (fun y g hg => hr y g (List.mem_append_right _ hg))
        (fun y hy => hC y (List.mem_append_right _ hy))
        (fun y hy => hout y (List.mem_append_right _ hy))
      cases p <;> simp only [ev, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      · exact ⟨ha env w _ hw h.1, hc env w _ hw h.2⟩
      · rcases h with h | h
        · exact Or.inl (ha env w _ hw h)
        · exact Or.inr (hc env w _ hw h)
  | .or a c, _, hr, hC, hout, env, w, p, hw, h => by
      have ha := ev_mono F (a := a) (fun y g hg => hr y g (List.mem_append_left _ hg))
        (fun y hy => hC y (List.mem_append_left _ hy))
        (fun y hy => hout y (List.mem_append_left _ hy))
      have hc := ev_mono F (a := c) (fun y g hg => hr y g (List.mem_append_right _ hg))
        (fun y hy => hC y (List.mem_append_right _ hy))
        (fun y hy => hout y (List.mem_append_right _ hy))
      cases p <;> simp only [ev, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      · rcases h with h | h
        · exact Or.inl (ha env w _ hw h)
        · exact Or.inr (hc env w _ hw h)
      · exact ⟨ha env w _ hw h.1, hc env w _ hw h.2⟩
  | .imp a c, _, hr, hC, hout, env, w, p, hw, h => by
      have haeq := ev_congr F (a := a) (fun _ _ => rfl)
        (congr_of_flagged (fun y hy => hout y (List.mem_append_left _ hy))
          (fun y g hg => hr y g (List.mem_append_left _ hg)) (Or.inl rfl))
      have hc := ev_mono F (a := c) (fun y g hg => hr y g (List.mem_append_right _ hg))
        (fun y hy => hC y (List.mem_append_right _ hy))
        (fun y hy => hout y (List.mem_append_right _ hy))
      cases p <;> simp only [ev, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
        Bool.not_eq_true', ← haeq] at h ⊢
      · intro v hv
        rcases h v hv with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hc env v _ hv h')
      · exact ⟨h.1, hc env w _ hw h.2⟩
  | .quant q d b, _, hr, hC, hout, env, w, p, hw, h => by
      have hb := ev_mono F (a := b) hr hC hout
      cases q <;> cases p <;> simp only [ev, List.all_eq_true, List.any_eq_true] at h ⊢
      · exact fun x hx => hb _ w _ hw (h x hx)
      · obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, hb _ w _ hw h⟩
      · obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, hb _ w _ hw h⟩
      · exact fun x hx => hb _ w _ hw (h x hx)
  | .quantC q d b δ, _, hr, hC, hout, env, w, p, hw, h => by
      have hδeq := ev_congr F (a := δ) (fun _ _ => rfl)
        (congr_of_flagged (fun y hy => hout y (List.mem_append_left _ hy))
          (fun y g hg => hr y g (List.mem_append_left _ hg)) (Or.inr (Or.inr (Or.inl rfl))))
      have hb := ev_mono F (a := b) (fun y g hg => hr y g (List.mem_append_right _ hg))
        (fun y hy => hC y (List.mem_append_right _ hy))
        (fun y hy => hout y (List.mem_append_right _ hy))
      cases q <;> cases p <;> simp only [ev, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
        List.any_eq_true, Bool.not_eq_true', ← hδeq] at h ⊢
      · intro v hv
        rcases h v hv with h' | h'
        · exact Or.inl h'
        · refine Or.inr fun x hx => ?_
          rcases h' x hx with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (hb _ v _ hv h'')
      · obtain ⟨x, hx, h1, h2⟩ := h; exact ⟨x, hx, h1, hb _ w _ hw h2⟩
      · obtain ⟨x, hx, h1, h2⟩ := h; exact ⟨x, hx, h1, hb _ w _ hw h2⟩
      · intro v hv
        rcases h v hv with h' | h'
        · exact Or.inl h'
        · refine Or.inr fun x hx => ?_
          rcases h' x hx with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (hb _ v _ hv h'')

/-- Two interpretations that agree at the points of the frame on the names of `C`, which occur only
at the top of their positions, and agree outright on every other name the item reads, give an item
the same value at every point of the frame. -/
theorem ev_eq_of_agree (F : Frame N) {dfn : N → Bool} {I J : Val N} {C : List N} {a : Item N}
    (hr : AtRoot C dfn Flags.root a)
    (hC : ∀ y ∈ refNames a, dfn y = true → y ∈ C → ∀ v ∈ F.pts, ∀ q, I y v q = J y v q)
    (hout : ∀ y ∈ refNames a, dfn y = true → y ∉ C → I y = J y) {w : N} (hw : w ∈ F.pts)
    (p : Pol) : ev F dfn I [] a w p = ev F dfn J [] a w p :=
  Bool.eq_iff_iff.mpr
    ⟨ev_mono F hr (fun y hy hd hc v hv q h => (hC y hy hd hc v hv q) ▸ h) hout [] w p hw,
      ev_mono F hr (fun y hy hd hc v hv q h => (hC y hy hd hc v hv q).symm ▸ h)
        (fun y hy hd hc => (hout y hy hd hc).symm) [] w p hw⟩

/-! ## The model of a system

A system's names are solved in the order of their ranks (how many defined names each reaches),
one layer of equal rank at a time. Each layer is the Kleene least solution of its equations over
the finite set of its cells `(name, point, polarity)`, every name of lower rank read from the
table of the layers before it. -/

/-- The rank of a name: how many defined names it reaches. -/
def rank (S : List (Def N)) (x : N) : Nat := countIn (names S) (reach S x)

/-- The defined names of rank `r`. -/
def layer (S : List (Def N)) (r : Nat) : List N :=
  (names S).filter fun y => decide (rank S y = r)

/-- The triples `(name, point, polarity)` of the names of `C` at the points of the frame. -/
def cells (F : Frame N) (C : List N) : List (N × N × Pol) :=
  C.flatMap fun x => F.pts.flatMap fun w => [(x, w, .pos), (x, w, .neg)]

/-- The interpretation that reads the names of `C` from `U` and every other name from `T`. -/
def overlay (T : List (N × N × Pol)) (C : List N) (U : List (N × N × Pol)) : Val N :=
  fun x w p => if memB x C then memB (x, w, p) U else memB (x, w, p) T

/-- One round of the equations of the names of `C`, every other name read from `T`. -/
def stepL (F : Frame N) (S : List (Def N)) (T : List (N × N × Pol)) (C : List N)
    (U : List (N × N × Pol)) : List (N × N × Pol) :=
  (cells F C).filter fun t => ev F (defined S) (overlay T C U) [] (bodyOf S t.1) t.2.1 t.2.2

/-- The least solution of the equations of the names of `C`, by Kleene iteration from `[]`. -/
def lfpL (F : Frame N) (S : List (Def N)) (T : List (N × N × Pol)) (C : List N) :
    List (N × N × Pol) :=
  loop (stepL F S T C) (cells F C).length []

/-- The table of the names of rank at most `r`, solved layer by layer. -/
def build (F : Frame N) (S : List (Def N)) : Nat → List (N × N × Pol)
  | 0 => []
  | r + 1 => build F S r ++ lfpL F S (build F S r) (layer S (r + 1))

/-- **The model** of a definition system in a frame: its names solved in the order of their ranks,
each layer by the least solution of its equations. -/
def model (F : Frame N) (S : List (Def N)) : Val N :=
  fun x w p => memB (x, w, p) (build F S (names S).length)

/-- `M` satisfies the equations of the system at every point of the frame. -/
def Model (F : Frame N) (S : List (Def N)) (M : Val N) : Prop :=
  ∀ d ∈ S, ∀ w ∈ F.pts, ∀ p, M d.name w p = ev F (defined S) M [] d.body w p

/-- The component of `x`: the defined names that `x` reaches and that reach `x`. -/
def comp (S : List (Def N)) (x : N) : List N :=
  (names S).filter fun y => memB y (reach S x) && memB x (reach S y)

/-- The definitions of level at most `n`. -/
def upTo (S : List (Def N)) (n : Nat) : List (Def N) := S.filter fun d => decide (d.level ≤ n)

end ULFormal.Pi.Defs
