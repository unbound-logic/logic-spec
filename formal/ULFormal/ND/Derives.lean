import ULFormal.ND.Check

/-!
# The proof checker, declaratively

`Derives env m Γ E b p a G` says that the checker's rules derive the judgment `(b, p, a)` under the
assumptions `Γ` with the variables `E` in scope, requiring the grounds `G`. It has one constructor
per rule, and it keeps every side condition the checker tests: the boundary conditions (declared
boundaries, refinement, meets, witnessed covers), freshness and non-escape, admissible terms,
native relations, and the mode gate of `ex-falso-bottom`. It does not record base identifiers,
which no condition reads.

`check_derives` says that `check` accepts only what `Derives` derives, the precedent of an
executable check tied to declarative conditions (`Pi/Defs.lean`). Results about accepted
derivations are proved of `Derives` (`ND/Kripke.lean`).
-/

namespace ULFormal.ND

open ULFormal.Pi

variable {N : Type}

/-! ## Unfolding the checker -/

section Unfold

variable {α β : Type}

theorem bind_ok {x : Except Violation α} {f : α → Except Violation β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem req_ex {c : Prop} [Decidable c] {v : Violation} {P : Unit → Prop} :
    (∃ a, req c v = .ok a ∧ P a) ↔ c ∧ P () := by
  unfold req; split <;> simp_all <;> exact ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

theorem meetOf_ok {env : Env N} {b₁ b₂ mb : N} :
    meetOf env b₁ b₂ = .ok mb ↔ env.meet b₁ b₂ = .overlap mb := by
  unfold meetOf; split <;> simp_all

theorem req_bind {c : Prop} [Decidable c] {v : Violation} {f : Unit → Except Violation β} {y : β} :
    (req c v >>= f) = .ok y ↔ c ∧ f () = .ok y := by
  unfold req; split <;> simp_all [bind, Except.bind]

theorem meetOf_bind {env : Env N} {b₁ b₂ : N} {f : N → Except Violation β} {y : β} :
    (meetOf env b₁ b₂ >>= f) = .ok y ↔ ∃ mb, env.meet b₁ b₂ = .overlap mb ∧ f mb = .ok y := by
  unfold meetOf; split <;> simp_all [bind, Except.bind]

theorem asImp_some {a x y : Item N} : a.asImp = some (x, y) ↔ a = .imp x y := by
  cases a <;> simp [Item.asImp]

theorem asAnd_some {a x y : Item N} : a.asAnd = some (x, y) ↔ a = .and x y := by
  cases a <;> simp [Item.asAnd]

theorem asOr_some {a x y : Item N} : a.asOr = some (x, y) ↔ a = .or x y := by
  cases a <;> simp [Item.asOr]

theorem asFlip_some {a x : Item N} : a.asFlip = some x ↔ a = .flip x := by
  cases a <;> simp [Item.asFlip]

theorem asEquiv_some {a : Item N} {d : N} {l r : Term N} :
    a.asEquiv = some (d, l, r) ↔ a = .equiv d l r := by
  cases a <;> simp [Item.asEquiv]

theorem asAtom_some {a : Item N} {rel : N} {roles : List (N × Term N)} :
    a.asAtom = some (rel, roles) ↔ a = .atom rel roles := by
  cases a <;> simp [Item.asAtom]

theorem asQ_some {a : Item N} {k : QKind} {d : N} {body : Item N} {δ : Option (Item N)} :
    a.asQ k = some (d, body, δ) ↔ a = mkQ k d body δ := by
  cases δ <;> cases a <;> simp [Item.asQ, mkQ] <;> split <;> simp_all

end Unfold

variable [DecidableEq N] [Ord N]

/-- A cell of a cover rule, as `Derives` reads it: the cell, the item its derivation concludes, and
the grounds it requires. -/
abbrev Cell (N : Type) := N × Item N × List (Ground N)

/-- The judgments the checker's rules derive. -/
inductive Derives (env : Env N) (m : Mode) :
    Ctx N → Scope N → N → Pol → Item N → List (Ground N) → Prop
  | liveGround {Γ E b p a} {ids : List N} (hb : env.declared b) (hs : scopedRefl E a = false)
      (hl : env.live b p a = some ids) : Derives env m Γ E b p a [⟨b, p, a⟩]
  | assume {Γ E b id b' a} (hb : env.declared b) (hl : Γ.lookup id = some (b', a))
      (hr : env.refines b b') : Derives env m Γ E b .pos a []
  | weaken {Γ E b p a G to} (hto : env.declared to) (d : Derives env m Γ E b p a G)
      (hr : env.refines to b) : Derives env m Γ E to p a G
  | impI {Γ E b id ante c G} (hb : env.declared b) (hid : Γ.lookup id = none)
      (d : Derives env m ((id, (b, ante)) :: Γ) E b .pos c G) :
      Derives env m Γ E b .pos (.imp ante c) G
  | impE {Γ E b₁ b₂ mb a a' c G₁ G₂} (d₁ : Derives env m Γ E b₁ .pos a G₁)
      (d₂ : Derives env m Γ E b₂ .pos (.imp a' c) G₂) (hs : a.canon = a'.canon)
      (hm : env.meet b₁ b₂ = .overlap mb) : Derives env m Γ E mb .pos c (G₁ ++ G₂)
  | andI {Γ E b₁ b₂ mb a c G₁ G₂} (d₁ : Derives env m Γ E b₁ .pos a G₁)
      (d₂ : Derives env m Γ E b₂ .pos c G₂) (hm : env.meet b₁ b₂ = .overlap mb) :
      Derives env m Γ E mb .pos (.and a c) (G₁ ++ G₂)
  | andE {Γ E b a c G} (side : Side) (d : Derives env m Γ E b .pos (.and a c) G) :
      Derives env m Γ E b .pos (side.pick a c) G
  | orI {Γ E b a G} (side : Side) (other : Item N) (d : Derives env m Γ E b .pos a G) :
      Derives env m Γ E b .pos (side.put a other) G
  | orCover {Γ E b l r} (cells : List (Cell N)) (hb : env.declared b)
      (hdecl : ∀ x ∈ cells, env.declared x.1) (hne : cells ≠ [])
      (hw : env.witnessed b (cells.map (·.1)))
      (hd : ∀ x ∈ cells, Derives env m Γ E x.1 .pos x.2.1 x.2.2)
      (hs : ∀ x ∈ cells, x.2.1.canon = l.canon ∨ x.2.1.canon = r.canon) :
      Derives env m Γ E b .pos (.or l r) (cells.flatMap (·.2.2))
  | orE {Γ E b a c e e' lid rid G Gl Gr} (d : Derives env m Γ E b .pos (.or a c) G)
      (hl : Γ.lookup lid = none) (hr : Γ.lookup rid = none)
      (dl : Derives env m ((lid, (b, a)) :: Γ) E b .pos e Gl)
      (dr : Derives env m ((rid, (b, c)) :: Γ) E b .pos e' Gr) (hs : e.canon = e'.canon) :
      Derives env m Γ E b .pos e (G ++ Gl ++ Gr)
  | glue {Γ E b p a} (cells : List (Cell N)) (hb : env.declared b)
      (hdecl : ∀ x ∈ cells, env.declared x.1) (hne : cells ≠ [])
      (hw : env.witnessed b (cells.map (·.1)))
      (hd : ∀ x ∈ cells, Derives env m Γ E x.1 p x.2.1 x.2.2)
      (hs : ∀ x ∈ cells, x.2.1.canon = a.canon) :
      Derives env m Γ E b p a (cells.flatMap (·.2.2))
  | allI {Γ E b dom eig body δ cid a G} (hb : env.declared b) (hdom : env.declared dom)
      (hpair : δ.isSome = cid.isSome) (hcid : ∀ i ∈ cid, Γ.lookup i = none)
      (hf : fresh env Γ E eig (mkQ .all dom body δ))
      (d : Derives env m (ctxAllI Γ b eig δ cid) ((eig, dom) :: E) b .pos a G)
      (hs : a.canon = (body.open eig).canon) : Derives env m Γ E b .pos (mkQ .all dom body δ) G
  | allE {Γ E b dom body t G} (d : Derives env m Γ E b .pos (.quant .all dom body) G)
      (ht : admissibleTerm env E t dom) : Derives env m Γ E b .pos (body.open t) G
  | allEC {Γ E b dom body δ t c G Gc} (d : Derives env m Γ E b .pos (.quantC .all dom body δ) G)
      (ht : admissibleTerm env E t dom) (dc : Derives env m Γ E b .pos c Gc)
      (hs : c.canon = (δ.open t).canon) : Derives env m Γ E b .pos (body.open t) (G ++ Gc)
  | exI {Γ E b dom body t a G} (hdom : env.declared dom) (ht : admissibleTerm env E t dom)
      (d : Derives env m Γ E b .pos a G) (hs : a.canon = (body.open t).canon) :
      Derives env m Γ E b .pos (.quant .ex dom body) G
  | exIC {Γ E b dom body δ t a c G Gc} (hdom : env.declared dom)
      (ht : admissibleTerm env E t dom) (d : Derives env m Γ E b .pos a G)
      (hs : a.canon = (body.open t).canon) (dc : Derives env m Γ E b .pos c Gc)
      (hc : c.canon = (δ.open t).canon) :
      Derives env m Γ E b .pos (.quantC .ex dom body δ) (G ++ Gc)
  | exE {Γ E b dom body δ γ id cid e G Gb} (d : Derives env m Γ E b .pos (mkQ .ex dom body δ) G)
      (hf : fresh env Γ E γ (mkQ .ex dom body δ)) (hid : Γ.lookup id = none)
      (hcδ : ∀ i ∈ cid, δ.isSome) (hcid : ∀ i ∈ cid, Γ.lookup i = none ∧ i ≠ id)
      (db : Derives env m (ctxExE Γ b γ id body δ cid) ((γ, dom) :: E) b .pos e Gb)
      (he : γ ∉ e.fvars) (hg : ∀ g ∈ Gb, γ ∉ g.item.fvars) : Derives env m Γ E b .pos e (G ++ Gb)
  | flipI {Γ E b p a G} (d : Derives env m Γ E b p a G) : Derives env m Γ E b p.opp (.flip a) G
  | flipE {Γ E b p a G} (d : Derives env m Γ E b p (.flip a) G) : Derives env m Γ E b p.opp a G
  | eqRefl {Γ E b t} (hb : env.declared b) (ht : admissibleTerm env E t b) :
      Derives env m Γ E b .pos (.equiv b (.fvar t) (.fvar t)) []
  | eqSubst {Γ E b₁ b₂ mb d l r p rel roles i G₁ G₂} (dir : Dir)
      (de : Derives env m Γ E b₁ .pos (.equiv d l r) G₁)
      (dt : Derives env m Γ E b₂ p (.atom rel roles) G₂) (hm : env.meet b₁ b₂ = .overlap mb)
      (hn : env.refines b₁ d ∧ env.native d rel) (htgt : rewriteTarget env E (dir.pick r l))
      (hi : i ∈ occ (dir.pick l r) roles 0) :
      Derives env m Γ E mb p (.atom rel (setRole (dir.pick r l) roles i)) (G₁ ++ G₂)
  | reflI {Γ E b r h} (hb : env.declared b) (hst : r.isStagedRefl) (hv : env.refl r = .value h)
      (hs : scopedRefl E r = false) : Derives env m Γ E b (if h then .pos else .neg) r []
  | efq {Γ E b target G} (hm : m = .int) (d : Derives env m Γ E b .pos .bot G) :
      Derives env m Γ E b .pos target G


/-! ## `check` accepts only what `Derives` derives -/

/-- What `checkCells` establishes for `or-cover-intro`. -/
def OrCells (env : Env N) (m : Mode) (Γ : Ctx N) (E : Scope N) (l r : Item N) (cs : List N)
    (gs : List (Ground N)) : Prop :=
  ∃ cells : List (Cell N), cells.map (·.1) = cs ∧ gs = cells.flatMap (·.2.2) ∧
    ∀ x ∈ cells, Derives env m Γ E x.1 .pos x.2.1 x.2.2 ∧
      (x.2.1.canon = l.canon ∨ x.2.1.canon = r.canon)

/-- What `checkCells` establishes for `cover-glue`, `ag'` being the polarity it returns. -/
def GlueCells (env : Env N) (m : Mode) (Γ : Ctx N) (E : Scope N) (a : Item N) (cs : List N)
    (gs : List (Ground N)) (ag' : Option Pol) : Prop :=
  ∃ cells : List (Cell N), cells.map (·.1) = cs ∧ gs = cells.flatMap (·.2.2) ∧
    ∀ x ∈ cells, (∃ q, ag' = some q ∧ Derives env m Γ E x.1 q x.2.1 x.2.2) ∧
      x.2.1.canon = a.canon

theorem check_derives_cells (env : Env N) (m : Mode) (n : Proof N) :
    (∀ Γ E c, check env m Γ E n = .ok c → Derives env m Γ E c.b c.p c.item c.grounds) ∧
    (∀ Γ E l r ag ids gs ag', checkCells env m Γ E (.or l r) ag n = .ok (ids, gs, ag') →
      OrCells env m Γ E l r n.cells gs) ∧
    (∀ Γ E a ag ids gs ag', checkCells env m Γ E (.glue a) ag n = .ok (ids, gs, ag') →
      (∀ q, ag = some q → ag' = some q) ∧ GlueCells env m Γ E a n.cells gs ag') := by
  induction n with
  | liveGround b p a bid =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, hs, h⟩ := h
    split at h
    · simp at h
    · rename_i ids hl
      split at h
      · cases h; exact .liveGround hb hs hl
      · simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .liveGround hb hs hl
  | assume id b =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, h⟩ := h
    split at h
    · simp at h
    · rename_i hl
      simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      exact .assume hb hl hr
  | weaken d to ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hto, r, hr, hre, rfl⟩ := h
    exact .weaken hto (ih.1 Γ E r hr) hre
  | impI b id ante body ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, hid, r, hr, ⟨hp, hrb⟩, rfl⟩ := h
    have := ih.1 _ _ _ hr
    rw [hp, hrb] at this
    exact .impI hb hid this
  | impE dp dc ihp ihc =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨rp, hrp, rc, hrc, ⟨hpp, hpc⟩, h⟩ := h
    split at h
    · simp at h
    · rename_i a c' hi
      simp only [bind_ok, req_ex, meetOf_ok, Except.ok.injEq] at h
      obtain ⟨hs, mb, hm, rfl⟩ := h
      have d₁ := ihp.1 _ _ _ hrp
      have d₂ := ihc.1 _ _ _ hrc
      rw [hpp] at d₁
      rw [hpc, asImp_some.1 hi] at d₂
      exact .impE d₁ d₂ hs hm
  | andI dl dr ihl ihr =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, meetOf_ok, Except.ok.injEq] at h
    obtain ⟨rl, hrl, rr, hrr, ⟨hpl, hpr⟩, mb, hm, rfl⟩ := h
    have d₁ := ihl.1 _ _ _ hrl
    have d₂ := ihr.1 _ _ _ hrr
    rw [hpl] at d₁
    rw [hpr] at d₂
    exact .andI d₁ d₂ hm
  | andE d side ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨r, hr, hp, h⟩ := h
    split at h
    · simp at h
    · rename_i a c' hi
      simp only [Except.ok.injEq] at h
      subst h
      have := ih.1 _ _ _ hr
      rw [hp, asAnd_some.1 hi] at this
      exact .andE side this
  | orI d side other ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨r, hr, hp, rfl⟩ := h
    have := ih.1 _ _ _ hr
    rw [hp] at this
    exact .orI side other this
  | orCover b l r cells ihd =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, hdecl, ⟨hne, hw⟩, ⟨ids, gs, ag⟩, hcc, h⟩ := h
    simp only at h
    subst h
    obtain ⟨cs, hcs, rfl, hd⟩ := ihd.2.1 _ _ _ _ _ _ _ _ hcc
    refine .orCover cs hb ?_ ?_ ?_ (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2)
    · intro x hx
      have : x.1 ∈ cells.cells := hcs ▸ List.mem_map_of_mem hx
      simpa using (List.all_eq_true.1 hdecl) _ this
    · rintro rfl; simp at hcs; exact hne hcs
    · rw [hcs]; exact hw
  | orE dd lid lb rid rb ihd ihl ihr =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨rd, hrd, hp, h⟩ := h
    split at h
    · simp at h
    · rename_i a c' hi
      simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨⟨hl, hr⟩, rl, hrl, rr, hrr, ⟨hpl, hpr, hbl, hbr, hs⟩, rfl⟩ := h
      have d := ihd.1 _ _ _ hrd
      rw [hp, asOr_some.1 hi] at d
      have dl := ihl.1 _ _ _ hrl
      have dr := ihr.1 _ _ _ hrr
      rw [hpl, hbl] at dl
      rw [hpr, hbr] at dr
      exact .orE d hl hr dl dr hs
  | glue b a cells ihd =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, hdecl, ⟨hne, hw⟩, ⟨ids, gs, ag⟩, hcc, h⟩ := h
    simp only at h
    split at h
    · simp at h
    · rename_i p
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨-, cs, hcs, rfl, hd⟩ := ihd.2.2 _ _ _ _ _ _ _ hcc
      refine .glue cs hb ?_ ?_ ?_ (fun x hx => ?_) (fun x hx => (hd x hx).2)
      · intro x hx
        have : x.1 ∈ cells.cells := hcs ▸ List.mem_map_of_mem hx
        simpa using (List.all_eq_true.1 hdecl) _ this
      · rintro rfl; simp at hcs; exact hne hcs
      · rw [hcs]; exact hw
      · obtain ⟨q, hq, hdq⟩ := (hd x hx).1
        cases hq
        exact hdq
  | allI b dom eig body δ cid d ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨⟨hb, hdom⟩, hpair, hcid, hf, r, hr, ⟨hp, hrb, hs⟩, rfl⟩ := h
    have := ih.1 _ _ _ hr
    rw [hp, hrb] at this
    exact .allI hb hdom hpair hcid hf this hs
  | allE du t ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨ru, hru, hp, h⟩ := h
    split at h
    · simp at h
    · rename_i dom body δ hi
      simp only [bind_ok, req_ex] at h
      obtain ⟨ht, h⟩ := h
      split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        have := ih.1 _ _ _ hru
        rw [hp, asQ_some.1 hi] at this
        exact .allE this ht
  | allEC du t dc ihu ihc =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨ru, hru, hp, h⟩ := h
    split at h
    · simp at h
    · rename_i dom body δ hi
      simp only [bind_ok, req_ex] at h
      obtain ⟨ht, h⟩ := h
      split at h
      · simp at h
      · rename_i δ'
        simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨rc, hrc, ⟨hpc, hbc, hs⟩, rfl⟩ := h
        have du := ihu.1 _ _ _ hru
        rw [hp, asQ_some.1 hi] at du
        have dc := ihc.1 _ _ _ hrc
        rw [hpc, hbc] at dc
        exact .allEC du ht dc hs
  | exI t dom body δ dw ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hdom, -, ht, rw, hrw, ⟨hp, hs⟩, rfl⟩ := h
    have := ih.1 _ _ _ hrw
    rw [hp] at this
    exact .exI hdom ht this hs
  | exIC t dom body δ dw dc ihw ihc =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hdom, h⟩ := h
    split at h
    · simp at h
    · rename_i δ'
      simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨ht, rw, hrw, ⟨hp, hs⟩, rc, hrc, ⟨hpc, hbc, hc⟩, rfl⟩ := h
      have dw := ihw.1 _ _ _ hrw
      rw [hp] at dw
      have dc := ihc.1 _ _ _ hrc
      rw [hpc, hbc] at dc
      exact .exIC hdom ht dw hs dc hc
  | exE de γ id cid db ihe ihb =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨re, hre, hp, h⟩ := h
    split at h
    · simp at h
    · rename_i dom body δ hi
      simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨hf, hid, hcδ, hcid, rb, hrb, ⟨hpb, hbb⟩, he, hg, rfl⟩ := h
      have d := ihe.1 _ _ _ hre
      rw [hp, asQ_some.1 hi] at d
      rw [asQ_some.1 hi] at hf
      have db := ihb.1 _ _ _ hrb
      rw [hpb, hbb] at db
      exact .exE d hf hid hcδ hcid db he hg
  | flipI d ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, Except.ok.injEq] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact .flipI (ih.1 Γ E r hr)
  | flipE d ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok] at h
    obtain ⟨r, hr, h⟩ := h
    split at h
    · simp at h
    · rename_i a hi
      simp only [Except.ok.injEq] at h
      subst h
      have := ih.1 _ _ _ hr
      rw [asFlip_some.1 hi] at this
      exact .flipE this
  | eqRefl b t =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, ht, rfl⟩ := h
    exact .eqRefl hb ht
  | eqSubst de dt dir pos ihe iht =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨re, hre, rt, hrt, hp, h⟩ := h
    split at h
    · rename_i d l r rel roles he ha
      simp only [bind_ok, req_ex, meetOf_ok] at h
      obtain ⟨mb, hm, hn, htgt, h⟩ := h
      split at h
      · simp at h
      · rename_i i _
        simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨⟨j, hj, rfl⟩, rfl⟩ := h
        have d₁ := ihe.1 _ _ _ hre
        rw [hp, asEquiv_some.1 he] at d₁
        have d₂ := iht.1 _ _ _ hrt
        rw [asAtom_some.1 ha] at d₂
        exact .eqSubst dir d₁ d₂ hm hn htgt hj
    · simp at h
  | reflI b r =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, hst, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex] at h; simp at h
    · rename_i v hv
      simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨hs, rfl⟩ := h
      exact .reflI hb hst hv hs
  | efq d target ih =>
    refine ⟨fun Γ E c h => ?_, by intros; simp_all [checkCells], by intros; simp_all [checkCells]⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hm, r, hr, ⟨hp, hi⟩, rfl⟩ := h
    have := ih.1 _ _ _ hr
    rw [hp, hi] at this
    exact .efq hm this
  | cnil =>
    refine ⟨fun Γ E c h => by simp [check] at h, fun Γ E l r ag ids gs ag' h => ?_,
      fun Γ E a ag ids gs ag' h => ?_⟩
    · simp only [checkCells, Except.ok.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨[], rfl, rfl, by simp⟩
    · simp only [checkCells, Except.ok.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨fun _ h => h, [], rfl, rfl, by simp⟩
  | ccons c d rest ihd ihr =>
    refine ⟨fun Γ E c h => by simp [check] at h, fun Γ E l r ag ids gs ag' h => ?_,
      fun Γ E a ag ids gs ag' h => ?_⟩
    · simp only [checkCells, bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨x, hx, hgood, ⟨ids', gs', ag''⟩, hcc, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp only [CellSpec.good, decide_eq_true_eq] at hgood
      obtain ⟨hp, hb, hs⟩ := hgood
      obtain ⟨cs, hcs, rfl, hd⟩ := ihr.2.1 _ _ _ _ _ _ _ _ hcc
      refine ⟨(c, x.item, x.grounds) :: cs, by simp [Proof.cells, hcs], by simp, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · have := ihd.1 _ _ _ hx
        rw [hp, hb] at this
        exact ⟨this, hs⟩
      · exact hd y hy
    · simp only [checkCells, bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨x, hx, hgood, ⟨ids', gs', ag''⟩, hcc, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp only [CellSpec.good, decide_eq_true_eq] at hgood
      obtain ⟨hb, hs, hag⟩ := hgood
      obtain ⟨hkeep, cs, hcs, rfl, hd⟩ := ihr.2.2 _ _ _ _ _ _ _ hcc
      have hx' : ag'' = some x.p := hkeep _ rfl
      refine ⟨fun q hq => ?_, (c, x.item, x.grounds) :: cs, by simp [Proof.cells, hcs], by simp, ?_⟩
      · rcases hag with h | h
        · simp_all
        · rw [hx']; rw [hq] at h; exact h.symm
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · have := ihd.1 _ _ _ hx
          rw [hb] at this
          exact ⟨⟨x.p, hx', this⟩, hs⟩
        · exact hd y hy

/-- **`check` accepts only what the rules derive.** -/
theorem check_derives {env : Env N} {m : Mode} {Γ : Ctx N} {E : Scope N} {n : Proof N}
    {c : Concl N} (h : check env m Γ E n = .ok c) : Derives env m Γ E c.b c.p c.item c.grounds :=
  (check_derives_cells env m n).1 Γ E c h

/-- **`verify` accepts only what the rules derive from no assumption.** -/
theorem verify_derives {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) : Derives env m [] [] c.b c.p c.item c.grounds := by
  simp only [verify, bind_ok, req_ex] at h
  exact check_derives h.2.2

end ULFormal.ND
