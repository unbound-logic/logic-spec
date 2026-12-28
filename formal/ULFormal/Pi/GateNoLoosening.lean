import ULFormal.TwoReadings
import ULFormal.Pi.MT5
import ULFormal.Pi.GateMono

/-!
# No loosening: what the gate reads over the items of `Π(Σ, Q)`

`NoLoosening σ r Q` (`Pi/Gate.lean`) says of the check of the request `r` with the query `Q` that, over
the items of `Π(Σ, Q)`, what is certain in the gate's reading is true in the well-founded model of
`Π(Σ, Q)`, and that what is not false in that model is possible. `noLoosening` proves it for states whose

* universes `U(Σ, ∅)` and `U(Σ, Q)` are closed (`universeClosed`, which `evalPi` checks),
* introduced identities name handles of `𝔅(Σ)` (`State.ownOnHandles`), and
* values are those of reflections (`State.valuesOnRefl`).

The program that speaks is `Π` of a state whose theorems also require what their proofs introduce, so it has
items that `Π(Σ, Q)` has not: reflections, and equalities between handles (`univ_withOwn_sub`). Over a
boundary `D` a closed universe holds every equality `t ≈_D u` between handles or none (`Grown.equiv_mem`).
So an instance that concludes an item of `Π(Σ, Q)` takes its premises there, but for an equality between two
different handles, by congruence (`Grown.inside`), and an instance that concludes an equality outside it
is reflexivity, or reads the equality from another boundary, from the cells of a cover, or from
equalities outside it (`Grown.outside`).

An equality between two different handles outside `Π(Σ, Q)` therefore follows, where it does, from the
covers alone (`Grown.spread`): over a boundary with the empty cover, or with a cover of such cells. There
the covers give every record over `Π(Σ, Q)` too (`LiveAll.live`, `RecAll.record`), so a rule with
such a premise concludes nothing that `Π(Σ, Q)` does not derive (`Grown.head_derived`).

The last section holds a state that meets every premise and has such an equality.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## What the theorem asks of the data of a state -/

/-- Every identity that the proof of a recorded theorem introduces is one of a handle of `𝔅(Σ)`. -/
def State.ownOnHandles (σ : State N) : Bool :=
  σ.theorems.all fun t => (t.introduced σ.alg).all fun g =>
    match g.item with
    | .equiv _ (.fvar h) _ => memB h σ.alg.allHandles
    | .equiv _ (.bvar _) _ => false
    | _ => true

omit [DecidableEq N] [Ord N] in
/-- Every value that `Σ` holds is the value of a reflection. -/
def State.valuesOnRefl (σ : State N) : Bool :=
  σ.reflections.all fun v =>
    match v.2 with
    | .refl _ _ _ _ _ => true
    | _ => false

/-! ## The items that what a proof introduces adds -/

/-- A reflection, or an equality between two handles of `H`. -/
def Item.Added (H : List N) : Item N → Prop
  | .refl _ _ _ _ _ => True
  | .equiv _ l r => ∃ x ∈ H, ∃ y ∈ H, l = .fvar x ∧ r = .fvar y
  | _ => False

omit [Ord N] in
theorem added_of_introduced {σ : State N} (hown : σ.ownOnHandles = true) {t : RecordedTheorem N}
    (ht : t ∈ σ.theorems) {g : Ground N} (hg : g ∈ t.introduced σ.alg) :
    g.item.Added σ.alg.allHandles := by
  have hc : g.item.countsAsOwn = true := (List.mem_filter.mp hg).2
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hown t ht) g hg
  revert hc hh
  cases g.item with
  | refl _ _ _ _ _ => exact fun _ _ => trivial
  | equiv d l r =>
    cases l with
    | fvar x =>
      intro hc hh
      exact ⟨x, memB_iff.mp hh, x, memB_iff.mp hh, rfl, (of_decide_eq_true hc).symm⟩
    | bvar _ => exact fun _ hh => Bool.noConfusion hh
  | _ => exact fun hc _ => Bool.noConfusion hc

omit [DecidableEq N] in
theorem Item.Added.canon {H : List N} {a : Item N} (h : a.Added H) : a.canon.Added H := by
  cases a <;> exact h

omit [DecidableEq N] in
theorem Item.Added.succs {A : BoundaryAlgebra N} {H : List N} {a b : Item N} (h : a.Added H)
    (hb : b ∈ succs A H a) : b.Added H := by
  cases a with
  | refl _ _ _ _ _ => exact absurd hb List.not_mem_nil
  | equiv d l r =>
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨u, hu, y, hy, rfl, rfl⟩
    · rw [List.mem_singleton.mp hb]
      exact ⟨x, hx, u, hu, rfl, rfl⟩
  | _ => exact h.elim

omit [Ord N] in
theorem tracked_withOwn_cases {σ : State N} {a : Item N} (h : a ∈ σ.withOwn.tracked) :
    a ∈ σ.tracked ∨ ∃ t ∈ σ.theorems, ∃ g ∈ t.introduced σ.alg, a = g.item := by
  unfold State.tracked at h ⊢
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (List.mem_append_left _ h)
  · obtain ⟨t', ht', ha⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    unfold RecordedTheorem.items RecordedTheorem.withOwn at ha
    rcases List.mem_cons.mp ha with ha | ha
    · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t, ht, List.mem_cons.mpr (Or.inl ha)⟩))
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hg with hg | hg
      · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨t, ht, List.mem_cons_of_mem _ (List.mem_map_of_mem hg)⟩))
      · exact Or.inr ⟨t, ht, g, hg, rfl⟩

/-- **What a check adds to a closed universe**, when the introduced identities name handles of `𝔅(Σ)`:
reflections, and equalities between handles. -/
theorem univ_withOwn_sub {σ : State N} {Q : List (Item N)} (hc : universeClosed σ Q = true)
    (hown : σ.ownOnHandles = true) :
    ∀ a ∈ univ σ.withOwn Q, a ∈ univ σ Q ∨ a.Added σ.alg.allHandles :=
  univ_sub_of_closed (S := fun a => a ∈ univ σ Q ∨ a.Added σ.alg.allHandles)
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := mem_roots.mp ha
      rcases List.mem_append.mp hx with hx | hx
      · rcases tracked_withOwn_cases hx with hx | ⟨t, ht, g, hg, rfl⟩
        · exact Or.inl (roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_left _ hx, rfl⟩))
        · exact Or.inr (added_of_introduced hown ht hg).canon
      · exact Or.inl (roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_right _ hx, rfl⟩)))
    (fun a ha b hb => ha.elim (fun ha => Or.inl (univ_closed hc a ha b hb))
      (fun ha => Or.inr (ha.succs hb)))

/-- `V` is a universe of `Σ`, closed, and `W` adds to it only reflections and equalities between
handles. -/
structure Grown (σ : State N) (V W : List (Item N)) : Prop where
  tracked : ∀ x ∈ σ.tracked, x.canon ∈ V
  closed : ∀ a ∈ V, ∀ b ∈ succs σ.alg σ.alg.allHandles a, b ∈ V
  added : ∀ a ∈ W, a ∈ V ∨ a.Added σ.alg.allHandles

theorem grown_univ {σ : State N} {Q : List (Item N)} (hc : universeClosed σ Q = true)
    (hown : σ.ownOnHandles = true) : Grown σ (univ σ Q) (univ σ.withOwn Q) where
  tracked x hx := roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)
  closed := univ_closed hc
  added := univ_withOwn_sub hc hown

/-! ## The instances, sorted by where their items lie -/

/-- The conclusion and every premise of every alternative lie in `V`. -/
def Inst.Over (V : List (Item N)) (i : Inst N) : Prop :=
  i.a ∈ V ∧ ∀ alts ∈ i.reqs, ∀ alt ∈ alts, ∀ pr ∈ alt, pr.a ∈ V

omit [DecidableEq N] [Ord N] in
theorem of_mem_each {ps : List (Prem N)} {alts : List (List (Prem N))} {alt : List (Prem N)} {pr : Prem N}
    (h : alts ∈ each ps) (ha : alt ∈ alts) (hp : pr ∈ alt) : pr ∈ ps := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  rw [List.mem_singleton.mp ha] at hp
  rw [List.mem_singleton.mp hp]
  exact hq

omit [DecidableEq N] [Ord N] in
theorem over_each {V : List (Item N)} {b : N} {p : Pol} {a : Item N} {ps : List (Prem N)} (ha : a ∈ V)
    (hp : ∀ pr ∈ ps, pr.a ∈ V) : Inst.Over V ⟨b, p, a, each ps⟩ :=
  ⟨ha, fun _ h _ h' pr h'' => hp pr (of_mem_each h h' h'')⟩

omit [DecidableEq N] [Ord N] in
theorem over_quant {V : List (Item N)} {b : N} {a : Item N} {k : QKind} {g : Bool}
    {ws : List (Item N × Option (Item N))} (ha : a ∈ V)
    (hw : ∀ w ∈ ws, w.1 ∈ V ∧ ∀ dw, w.2 = some dw → dw ∈ V) {i : Inst N}
    (hi : i ∈ quantInsts b a k g ws) : i.Over V := by
  have plus : ∀ w ∈ ws, ∀ pr : Prem N, ∀ q : Prem N, q.a ∈ V →
      pr ∈ q :: (match w.2 with | some dw => [L b .pos dw] | none => []) → pr.a ∈ V := by
    intro w hwm pr q hq hpr
    rcases List.mem_cons.mp hpr with rfl | hpr
    · exact hq
    · cases hd : w.2 with
      | none => rw [hd] at hpr; exact absurd hpr List.not_mem_nil
      | some dw =>
        rw [hd] at hpr
        rw [List.mem_singleton.mp hpr]
        exact (hw w hwm).2 dw hd
  cases k with
  | all =>
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, hwm, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact over_each (hw w hwm).1 fun pr hpr => plus w hwm pr (L b .pos a) ha hpr
      · rw [List.mem_singleton.mp hi]
        exact over_each ha fun pr hpr => plus w hwm pr (R b .neg w.1) (hw w hwm).1 hpr
    · rcases mem_cond_of hi with hi | hi
      · rw [List.mem_singleton.mp hi]
        refine ⟨ha, fun alts halts alt halt pr hpr => ?_⟩
        obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp halts
        cases hd : w.2 with
        | none =>
          rw [hd] at halt
          rw [List.mem_singleton.mp halt] at hpr
          rw [List.mem_singleton.mp hpr]
          exact (hw w hwm).1
        | some dw =>
          rw [hd] at halt
          rcases List.mem_cons.mp halt with rfl | halt
          · rw [List.mem_singleton.mp hpr]
            exact (hw w hwm).2 dw hd
          · rw [List.mem_singleton.mp halt] at hpr
            rcases List.mem_cons.mp hpr with rfl | hpr
            · exact (hw w hwm).1
            · rw [List.mem_singleton.mp hpr]
              exact (hw w hwm).2 dw hd
      · exact absurd hi List.not_mem_nil
  | ex =>
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp hi
      exact over_each ha fun pr hpr => plus w hwm pr (L b .pos w.1) (hw w hwm).1 hpr
    · rcases mem_cond_of hi with hi | hi
      · rw [List.mem_singleton.mp hi]
        refine ⟨ha, fun alts halts alt halt pr hpr => ?_⟩
        obtain ⟨w, hwm, rfl⟩ := List.mem_map.mp halts
        cases hd : w.2 with
        | none =>
          rw [hd] at halt
          rw [List.mem_singleton.mp halt] at hpr
          rw [List.mem_singleton.mp hpr]
          exact (hw w hwm).1
        | some dw =>
          rw [hd] at halt
          rcases List.mem_cons.mp halt with rfl | halt
          · rw [List.mem_singleton.mp hpr]
            exact (hw w hwm).1
          · rw [List.mem_singleton.mp halt] at hpr
            rw [List.mem_singleton.mp hpr]
            exact (hw w hwm).2 dw hd
      · exact absurd hi List.not_mem_nil

/-- The instances of the `≈` rules over `U`, one by one. -/
theorem mem_equivInsts {A : BoundaryAlgebra N} {U : List (Item N)} {a : Item N} {i : Inst N}
    (h : i ∈ equivInsts A U a) : ∃ d l r, a = .equiv d l r ∧
      ((l = r ∧ i = ⟨d, .pos, a, []⟩) ∨
        (∃ b, i = ⟨b, .pos, .equiv d r l, each [L b .pos a]⟩) ∨
        (∃ v b, i = ⟨b, .pos, .equiv d l v, each [L b .pos a, L b .pos (.equiv d r v)]⟩) ∨
        (l ≠ r ∧ ∃ rel roles rs b p, Item.atom rel roles ∈ U ∧
          i = ⟨b, p, (Item.atom rel rs).canon, each [L b .pos a, L b p (.atom rel roles)]⟩)) := by
  cases a with
  | equiv d l r =>
    refine ⟨d, l, r, rfl, ?_⟩
    dsimp only [equivInsts] at h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · refine Or.inl ?_
      cases l with
      | fvar x =>
        dsimp only at h
        cases hd : decide (Term.fvar x = r) with
        | true =>
          rcases mem_cond_of h with h | h
          · exact ⟨of_decide_eq_true hd, List.mem_singleton.mp h⟩
          · exact absurd h List.not_mem_nil
        | false =>
          simp only [hd, Bool.false_and, Bool.cond_false] at h
          exact absurd h List.not_mem_nil
      | bvar _ => exact absurd h List.not_mem_nil
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inl ⟨b, rfl⟩)
    · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr (Or.inl ⟨v, b, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr ?_))
      cases hd : decide (l = r) with
      | true =>
        rw [hd] at h
        exact absurd h List.not_mem_nil
      | false =>
        rw [hd] at h
        refine ⟨of_decide_eq_false hd, ?_⟩
        simp only [Bool.cond_false] at h
        unfold congruenceInsts at h
        obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
        cases it with
        | atom rel roles =>
          rcases mem_cond_of h with h | h
          · obtain ⟨rs, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
            exact ⟨rel, roles, rs, b, p, hit, rfl⟩
          · exact absurd h List.not_mem_nil
        | _ => exact absurd h List.not_mem_nil
  | _ => exact absurd h List.not_mem_nil

omit [DecidableEq N] [Ord N] in
theorem mem_pols (p : Pol) : p ∈ pols := by
  cases p
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [Ord N] in
theorem mem_heredityInsts {A : BoundaryAlgebra N} {U : List (Item N)} {b : N} {p : Pol} {a : Item N}
    {reqs : List (List (List (Prem N)))} : (⟨b, p, a, reqs⟩ : Inst N) ∈ heredityInsts A U ↔
      b ∈ A.bounds ∧ a ∈ U ∧ ∃ b₁ ∈ A.bounds, A.refines b b₁ = true ∧ b ≠ b₁ ∧ reqs = each [R b₁ p a] := by
  unfold heredityInsts BoundaryAlgebra.subs
  constructor
  · intro h
    obtain ⟨b₁, hb₁, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b', hb', h⟩ := List.mem_flatMap.mp h
    obtain ⟨hb', hr⟩ := List.mem_filter.mp hb'
    cases hd : decide (b' = b₁) with
    | true => rw [hd] at h; exact absurd h List.not_mem_nil
    | false =>
      rw [hd] at h
      obtain ⟨a', ha, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p', _, h⟩ := List.mem_map.mp h
      cases h
      exact ⟨hb', ha, b₁, hb₁, hr, of_decide_eq_false hd, rfl⟩
  · rintro ⟨hb, ha, b₁, hb₁, hr, hne, rfl⟩
    refine List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, hr⟩, ?_⟩⟩
    rw [decide_eq_false hne]
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨p, mem_pols p, rfl⟩⟩

namespace Grown

variable {σ : State N} {V W : List (Item N)} (h : Grown σ V W)
include h

/-- Over one boundary, a closed universe that holds an equality holds every equality between handles. -/
theorem equiv_mem {d : N} {l r l' r' : Term N} (hV : Item.equiv d l r ∈ V)
    (hW : Item.equiv d l' r' ∈ W) : Item.equiv d l' r' ∈ V := by
  rcases h.added _ hW with ha | ⟨x, hx, y, hy, rfl, rfl⟩
  · exact ha
  · have h₁ : Item.equiv d (.fvar x) r ∈ V :=
      h.closed _ hV _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self ..⟩)
    exact h.closed _ h₁ _ (List.mem_flatMap.mpr
      ⟨y, hy, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)

/-- The shape rules of the items of `W` stay within `V`. -/
theorem shape {a : Item N} (ha : a ∈ W) {i : Inst N} (hi : i ∈ shapeInsts σ W a) : i.Over V := by
  rcases h.added a ha with hV | hadd
  rotate_left
  · cases a with
    | refl _ _ _ _ _ => exact absurd hi List.not_mem_nil
    | equiv _ _ _ => exact absurd hi List.not_mem_nil
    | _ => exact hadd.elim
  have hs := h.closed a hV
  cases a with
  | flip x =>
    have hx : x ∈ V := hs x (List.mem_singleton_self _)
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hi
    obtain ⟨b, _, p, _, rfl | rfl⟩ := hi
    · exact over_each hV fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hx
    · exact over_each hx fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hV
  | and x y =>
    have hx : x ∈ V := hs x (List.mem_cons_self ..)
    have hy : y ∈ V := hs y (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hi
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := hi
    · refine over_each hV fun pr hpr => ?_
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hx
      · rw [List.mem_singleton.mp hpr]; exact hy
    · exact over_each hx fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hV
    · exact over_each hy fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hV
    · exact over_each hV fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hx
    · exact over_each hV fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hy
  | or x y =>
    have hx : x ∈ V := hs x (List.mem_cons_self ..)
    have hy : y ∈ V := hs y (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have himp : ∀ z e, Item.imp z e ∈ W → Item.imp z e ∈ V := fun z e hz =>
      (h.added _ hz).elim id fun hz => hz.elim
    simp only [shapeInsts, List.mem_append, List.mem_flatMap] at hi
    rcases hi with ⟨b, _, hi | hi⟩ | hi
    · obtain ⟨cells, _, rfl⟩ := List.mem_map.mp hi
      refine ⟨hV, fun alts halts alt halt pr hpr => ?_⟩
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp halts
      rcases List.mem_cons.mp halt with rfl | halt
      · rw [List.mem_singleton.mp hpr]; exact hx
      · rw [List.mem_singleton.mp halt] at hpr
        rw [List.mem_singleton.mp hpr]; exact hy
    · rw [List.mem_singleton.mp hi]
      refine over_each hV fun pr hpr => ?_
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hx
      · rw [List.mem_singleton.mp hpr]; exact hy
    · obtain ⟨e, hxe, hye, b, _, rfl⟩ := mem_orElimInsts.mp hi
      have he : e ∈ V := h.closed _ (himp x e hxe) e (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      refine over_each he fun pr hpr => ?_
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hV
      · rcases List.mem_cons.mp hpr with rfl | hpr
        · exact himp x e hxe
        · rw [List.mem_singleton.mp hpr]; exact himp y e hye
  | imp x c =>
    have hx : x ∈ V := hs x (List.mem_cons_self ..)
    have hc : c ∈ V := hs c (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp only [shapeInsts, List.mem_append, List.mem_flatMap, List.mem_cons] at hi
    rcases hi with hi | ⟨b, _, rfl | hi⟩
    · unfold cutInsts at hi
      obtain ⟨b1, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b2, _, hi⟩ := List.mem_flatMap.mp hi
      cases hm : σ.alg.meet b1 b2 with
      | overlap m =>
        rw [hm] at hi
        rw [List.mem_singleton.mp hi]
        refine over_each hc fun pr hpr => ?_
        rcases List.mem_cons.mp hpr with rfl | hpr
        · exact hx
        · rw [List.mem_singleton.mp hpr]; exact hV
      | _ => rw [hm] at hi; exact absurd hi List.not_mem_nil
    · refine over_each hV fun pr hpr => ?_
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hc
      · rw [List.mem_singleton.mp hpr]; exact hx
    · cases c with
      | bot =>
        rw [List.mem_singleton.mp hi]
        exact over_each hx fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact hV
      | _ => exact absurd hi List.not_mem_nil
  | quant k d body =>
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    refine over_quant hV (fun w hw => ?_) hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact ⟨hs _ (List.mem_map_of_mem hu), fun _ hd => nomatch hd⟩
  | quantC k d body δ =>
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    refine over_quant hV (fun w hw => ?_) hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    refine ⟨hs _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self ..⟩), fun dw hd => ?_⟩
    cases hd
    exact hs _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
  | _ => exact absurd hi List.not_mem_nil

omit h [DecidableEq N] [Ord N] in
theorem tracked_observation {o : Observation N} (ho : o ∈ σ.observations) : o.item ∈ σ.tracked := by
  unfold State.tracked
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ho)))))

omit h [DecidableEq N] [Ord N] in
theorem tracked_theorem {t : RecordedTheorem N} (ht : t ∈ σ.theorems) {a : Item N} (ha : a ∈ t.items) :
    a ∈ σ.tracked := by
  unfold State.tracked
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ha⟩)

/-- The premises of a recorded theorem in force lie in `V`. -/
theorem theorem_prems {t : RecordedTheorem N} (ht : t ∈ σ.theorems) (hf : t.inForce σ = true) :
    ∀ pr ∈ t.prems, pr.a ∈ V := by
  intro pr hpr
  unfold RecordedTheorem.prems at hpr
  rcases List.mem_append.mp hpr with hpr | hpr
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hpr
    have hb := List.all_eq_true.mp ((Bool.and_eq_true _ _ ▸ hf).1) o ho
    exact h.tracked _ (tracked_observation (memB_iff.mp hb))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpr
    exact h.tracked _ (tracked_theorem ht (List.mem_cons_of_mem _ (List.mem_map_of_mem hg)))

/-- **An instance of `Σ` with its conclusion in `V`** takes those of its premises that lie in `W` from `V`,
but for an equality between two different handles, by congruence. -/
theorem inside {i : Inst N} (hi : i ∈ instances σ W) (ha : i.a ∈ V) :
    ∀ alts ∈ i.reqs, ∀ alt ∈ alts, ∀ pr ∈ alt, pr.a ∈ W →
      pr.a ∈ V ∨ ∃ d l r, l ≠ r ∧ pr = L i.b .pos (.equiv d l r) := by
  intro alts halts alt halt pr hpr hW
  unfold instances at hi
  simp only [List.mem_append] at hi
  rcases hi with (((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
    exact absurd halts List.not_mem_nil
  · unfold structuralInsts at hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      exact absurd halts List.not_mem_nil
    · obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact absurd halts List.not_mem_nil
      · rw [List.mem_singleton.mp hi] at halts
        exact absurd halts List.not_mem_nil
  · obtain ⟨_, _, _, _, _, _, hr⟩ := mem_heredityInsts.mp hi
    rw [hr] at halts
    rw [List.mem_singleton.mp (of_mem_each halts halt hpr)]
    exact Or.inl ha
  · obtain ⟨a, haW, hi⟩ := List.mem_flatMap.mp hi
    exact Or.inl ((h.shape haW hi).2 alts halts alt halt pr hpr)
  · unfold incompInsts at hi
    obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    have ht : ∀ x ∈ [c.left, c.right], x ∈ σ.tracked := fun x hx => by
      unfold State.tracked
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, hc, hx⟩)))))
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [List.mem_singleton.mp (of_mem_each halts halt hpr)]
      exact Or.inl (h.tracked _ (ht _ (List.mem_cons_self ..)))
    · rw [List.mem_singleton.mp hi] at halts
      rw [List.mem_singleton.mp (of_mem_each halts halt hpr)]
      exact Or.inl (h.tracked _ (ht _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  · obtain ⟨a, haW, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨d, l, r, rfl, hi⟩ := mem_equivInsts hi
    rcases hi with ⟨_, rfl⟩ | ⟨b, rfl⟩ | ⟨v, b, rfl⟩ | ⟨hne, rel, roles, rs, b, p, hit, rfl⟩
    · exact absurd halts List.not_mem_nil
    · rw [List.mem_singleton.mp (of_mem_each halts halt hpr)]
      exact Or.inl (h.equiv_mem ha haW)
    · have hpr' := of_mem_each halts halt hpr
      rcases List.mem_cons.mp hpr' with rfl | hpr'
      · exact Or.inl (h.equiv_mem ha hW)
      · rw [List.mem_singleton.mp hpr'] at hW ⊢
        exact Or.inl (h.equiv_mem ha hW)
    · have hpr' := of_mem_each halts halt hpr
      rcases List.mem_cons.mp hpr' with rfl | hpr'
      · exact Or.inr ⟨d, l, r, hne, rfl⟩
      · rw [List.mem_singleton.mp hpr']
        exact Or.inl ((h.added _ hit).elim id fun hz => hz.elim)
  · obtain ⟨_, _, cells, _, _, _, _, _, _, rfl⟩ := mem_gluingInsts.mp hi
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp halts
    rw [List.mem_singleton.mp halt] at hpr
    rw [List.mem_singleton.mp hpr]
    exact Or.inl ha
  · obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hi
    exact Or.inl (h.theorem_prems ht hf pr (of_mem_each halts halt hpr))
  · unfold reflInsts at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    exact absurd halts List.not_mem_nil

/-- **An instance of `Σ` that concludes `+(l ≈_d r)` outside `V`**, when every value that `Σ` holds is
that of a reflection: `l = r`, or it takes the equality from
another boundary or from the cells of a cover, which it does for `-` as well, or it is symmetry or
transitivity. -/
theorem outside (hval : σ.valuesOnRefl = true) {i : Inst N} (hi : i ∈ instances σ W) {d : N}
    {l r : Term N} (ha : i.a = .equiv d l r) (hp : i.p = .pos) (hV : i.a ∉ V) :
    l = r ∨
      (∃ b₁ ∈ σ.alg.bounds, σ.alg.refines i.b b₁ = true ∧ i.b ≠ b₁ ∧ i.reqs = each [R b₁ .pos i.a]) ∨
      (∃ cells ∈ σ.alg.minimalCovers i.b, cells ≠ [i.b] ∧
        i.reqs = cells.map fun c => [[L c .pos i.a]]) ∨
      i.reqs = each [L i.b .pos (.equiv d r l)] ∨
      ∃ m, i.reqs = each [L i.b .pos (.equiv d l m), L i.b .pos (.equiv d m r)] := by
  unfold instances at hi
  simp only [List.mem_append] at hi
  rcases hi with (((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact absurd (h.tracked _ (tracked_observation ho)) hV
  · unfold structuralInsts at hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      cases ha
    · obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · cases ha
      · rw [List.mem_singleton.mp hi] at hp
        exact Pol.noConfusion hp
  · obtain ⟨_, _, b₁, hb₁, hle, hne, hr⟩ := mem_heredityInsts.mp hi
    rw [hp] at hr
    exact Or.inr (Or.inl ⟨b₁, hb₁, hle, hne, hr⟩)
  · obtain ⟨a, haW, hi⟩ := List.mem_flatMap.mp hi
    exact absurd (h.shape haW hi).1 hV
  · unfold incompInsts at hi
    obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Pol.noConfusion hp
    · rw [List.mem_singleton.mp hi] at hp
      exact Pol.noConfusion hp
  · obtain ⟨a, haW, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨d', l', r', rfl, hi⟩ := mem_equivInsts hi
    rcases hi with ⟨he, rfl⟩ | ⟨b, rfl⟩ | ⟨v, b, rfl⟩ | ⟨_, rel, roles, rs, b, p, _, rfl⟩
    · cases ha
      exact Or.inl he
    · cases ha
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · cases ha
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r', rfl⟩)))
    · cases ha
  · obtain ⟨_, _, cells, hc, hne, _, _, _, _, rfl⟩ := mem_gluingInsts.mp hi
    cases hp
    exact Or.inr (Or.inr (Or.inl ⟨cells, hc, hne, rfl⟩))
  · obtain ⟨t, ht, _, rfl⟩ := mem_thmInsts.mp hi
    exact absurd (h.tracked _ (tracked_theorem ht (List.mem_cons_self ..))) hV
  · unfold reflInsts at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    have hr := List.all_eq_true.mp hval v hv
    revert hr ha
    dsimp only
    cases v.2 with
    | refl _ _ _ _ _ => exact fun ha _ => nomatch ha
    | _ => exact fun _ hr => Bool.noConfusion hr

end Grown

/-! ## Boundaries where the covers alone give every record

Cover-Gluing asks nothing of a boundary with the empty cover, and the record of every item follows there,
and by heredity below it. No equality is `Live` there by this unless no boundary lies below, not even the
boundary itself, for the two records of the item collide. An interface that states no law allows such
a boundary; where `⊑` is reflexive none has `LiveAll`. -/

/-- The boundaries on which every record is `Live` by Cover-Gluing alone: nothing lies below, and a cover
other than `{B}` has only such cells. The empty cover has. -/
inductive LiveAll (A : BoundaryAlgebra N) : N → Prop where
  | cover {b : N} {cells : List N} (hb : b ∈ A.bounds) (hc : cells ∈ A.minimalCovers b)
      (hne : cells ≠ [b]) (hbare : ∀ b' ∈ A.bounds, A.refines b' b = false)
      (hcells : ∀ c ∈ cells, LiveAll A c) : LiveAll A b

/-- The boundaries on which every record follows by Cover-Gluing and heredity alone. -/
inductive RecAll (A : BoundaryAlgebra N) : N → Prop where
  | cover {b : N} {cells : List N} (hb : b ∈ A.bounds) (hc : cells ∈ A.minimalCovers b)
      (hne : cells ≠ [b]) (hcells : ∀ c ∈ cells, LiveAll A c) : RecAll A b
  | down {b b₁ : N} (hb : b ∈ A.bounds) (hb₁ : b₁ ∈ A.bounds) (hr : A.refines b b₁ = true) (hne : b ≠ b₁)
      (h : RecAll A b₁) : RecAll A b

omit [Ord N] in
theorem LiveAll.mem {A : BoundaryAlgebra N} {b : N} (h : LiveAll A b) : b ∈ A.bounds := by
  cases h with
  | cover hb _ _ _ _ => exact hb

omit [Ord N] in
theorem LiveAll.bare {A : BoundaryAlgebra N} {b : N} (h : LiveAll A b) :
    ∀ b' ∈ A.bounds, A.refines b' b = false := by
  cases h with
  | cover _ _ _ hbare _ => exact hbare

omit [Ord N] in
theorem LiveAll.recAll {A : BoundaryAlgebra N} {b : N} (h : LiveAll A b) : RecAll A b := by
  cases h with
  | cover hb hc hne _ hcells => exact .cover hb hc hne hcells

section Spread

variable {σ : State N} {U₀ U : List (Item N)}

/-- An instance whose premises are about its own item gives its two rules in every stratified program. -/
theorem own_item_rules {b : N} {p : Pol} {a : Item N} {ps : List (Prem N)}
    (hi : (⟨b, p, a, each ps⟩ : Inst N) ∈ instances σ U) (hb : b ∈ σ.alg.bounds) (ha : a ∈ U)
    (hps : ∀ pr ∈ ps, pr.b ∈ σ.alg.bounds ∧ pr.a = a) :
    (⟨.record b p a, ps.map Prem.recAtom, []⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U ∧
      (⟨.live b p a, ps.map Prem.liveAtom, [.obs b a]⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U := by
  have hc : ps ∈ choices ((⟨b, p, a, each ps⟩ : Inst N).usable σ.alg.bounds U) :=
    mem_choices_each fun pr hpr => Prem.inRange_of (hps pr hpr).1 (by rw [(hps pr hpr).2]; exact ha)
  obtain ⟨h₁, h₂⟩ := instRules_mem hi hb ha hc
  constructor
  · refine piOn₂_mem h₁ fun h y hy => ?_
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    rw [Prem.recAtom_item, (hps pr hpr).2]
    exact h
  · refine piOn₂_mem h₂ fun h y hy => ?_
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    show pr.a ∈ U₀
    rw [(hps pr hpr).2]
    exact h

/-- The two rules of Cover-Gluing over a cover. -/
theorem gluing_rules {b : N} {cells : List N} (hb : b ∈ σ.alg.bounds)
    (hc : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b]) (hcells : ∀ c ∈ cells, c ∈ σ.alg.bounds)
    (p : Pol) {a : Item N} (ha : a ∈ U) :
    (⟨.record b p a, cells.map fun c => .live c p a, []⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U ∧
      (⟨.live b p a, cells.map fun c => .live c p a, [.obs b a]⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U := by
  have hi : (⟨b, p, a, each (cells.map fun c => L c p a)⟩ : Inst N) ∈ instances σ U :=
    mem_instances_of_gluing (mem_gluingInsts.mpr ⟨b, hb, cells, hc, hne, a, ha, p, mem_pols p, by
      unfold each
      rw [List.map_map]
      rfl⟩)
  have h := own_item_rules (U₀ := U₀) hi hb ha fun pr hpr => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hpr
    exact ⟨hcells c hc, rfl⟩
  rw [List.map_map, List.map_map] at h
  exact h

/-- **Every record over the items of the program is `Live` there**, whatever is assumed of the boundaries
that have one below. -/
theorem LiveAll.live {b : N} (h : LiveAll σ.alg b) {K : List (PiAtom N)}
    (hK : ∀ c a, PiAtom.obs c a ∈ K → ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true) (p : Pol)
    {a : Item N} (ha : a ∈ U) : Derivable (piOn₂ σ U₀ U) K (.live b p a) := by
  induction h with
  | cover hb hc hne hbare hcells ih =>
    refine .rule _ (gluing_rules hb hc hne (fun c hc => (hcells c hc).mem) p ha).2
      (fun y hy hyK => ?_) fun y hy => ?_
    · rw [List.mem_singleton.mp hy] at hyK
      obtain ⟨b', hb', hr⟩ := hK _ _ hyK
      rw [hbare b' hb'] at hr
      exact Bool.noConfusion hr
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hy
      exact ih c hc'

/-- **Every record over the items of the program follows there**, under the same assumption. -/
theorem RecAll.record {b : N} (h : RecAll σ.alg b) {K : List (PiAtom N)}
    (hK : ∀ c a, PiAtom.obs c a ∈ K → ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true) (p : Pol)
    {a : Item N} (ha : a ∈ U) : Derivable (piOn₂ σ U₀ U) K (.record b p a) := by
  induction h with
  | cover hb hc hne hcells =>
    refine .rule _ (gluing_rules hb hc hne (fun c hc => (hcells c hc).mem) p ha).1
      (fun y hy => absurd hy List.not_mem_nil) fun y hy => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hy
    exact (hcells c hc').live hK p ha
  | down hb hb₁ hr hne _ ih =>
    refine .rule _ (own_item_rules (heredity_mem (p := p) hb₁ hb hr hne ha) hb ha fun pr hpr => ?_).1
      (fun y hy => absurd hy List.not_mem_nil) fun y hy => ?_
    · rw [List.mem_singleton.mp hpr]
      exact ⟨hb₁, rfl⟩
    · rw [List.mem_singleton.mp hy]
      exact ih

end Spread

/-! ## What derives an equality outside the universe -/

section Outside

variable {σ : State N} {V W : List (Item N)} {r : Refinement N}

/-- The instances of the theorems with what their proofs introduce are those of theorems in force. -/
theorem mem_thmInsts_withOwn {i : Inst N} (h : i ∈ thmInsts σ.withOwn) :
    ∃ t ∈ σ.theorems, t.inForce σ = true ∧ i = (t.withOwn σ.alg).inst := by
  obtain ⟨t', ht', hf, rfl⟩ := mem_thmInsts.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  exact ⟨t, ht, hf, rfl⟩

/-- **An instance that may speak and concludes `+(l ≈_d m)` outside `V`, for `l ≠ m`**, when every value
that `Σ` holds is that of a reflection, takes the equality from another boundary, from the cells of a
cover, or has a `Live` premise of its kind on its own boundary. -/
theorem Grown.source (h : Grown σ V W) (hval : σ.valuesOnRefl = true) {i : Inst N}
    (hi : i ∈ instances (σ.speaks r) W) {d : N} {l m : Term N} (ha : i.a = .equiv d l m)
    (hp : i.p = .pos) (hW : i.a ∈ W) (hV : i.a ∉ V) (hne : l ≠ m) :
    (∃ b₁ ∈ σ.alg.bounds, σ.alg.refines i.b b₁ = true ∧ i.b ≠ b₁ ∧ [[R b₁ .pos i.a]] ∈ i.reqs) ∨
      (∃ cells ∈ σ.alg.minimalCovers i.b, cells ≠ [i.b] ∧ ∀ c ∈ cells, [[L c .pos i.a]] ∈ i.reqs) ∨
      ∃ l' m', l' ≠ m' ∧ Item.equiv d l' m' ∉ V ∧ [[L i.b .pos (.equiv d l' m')]] ∈ i.reqs := by
  have hout : ∀ l' m', Item.equiv d l' m' ∉ V := fun l' m' h' => hV (by
    rw [ha] at hW ⊢
    exact h.equiv_mem h' hW)
  rcases instances_speaks hi with hi | hi
  · rcases h.outside hval hi ha hp hV with he | ⟨b₁, hb₁, hr, hb, hq⟩ | ⟨cells, hc, hb, hq⟩ | hq | ⟨x, hq⟩
    · exact absurd he hne
    · exact Or.inl ⟨b₁, hb₁, hr, hb, by rw [hq]; exact List.mem_singleton_self _⟩
    · exact Or.inr (Or.inl ⟨cells, hc, hb, fun c hc => by rw [hq]; exact List.mem_map_of_mem hc⟩)
    · exact Or.inr (Or.inr ⟨m, l, fun he => hne he.symm, hout _ _,
        by rw [hq]; exact mem_each (List.mem_singleton_self _)⟩)
    · by_cases he : l = x
      · exact Or.inr (Or.inr ⟨x, m, fun he' => hne (he.trans he'), hout _ _,
          by rw [hq]; exact mem_each (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩)
      · exact Or.inr (Or.inr ⟨l, x, he, hout _ _, by rw [hq]; exact mem_each (List.mem_cons_self ..)⟩)
  · obtain ⟨t, ht, _, rfl⟩ := mem_thmInsts_withOwn hi
    exact absurd (h.tracked _ (Grown.tracked_theorem ht (List.mem_cons_self ..))) hV

/-- **An equality `l ≈_d m` outside `V`, for `l ≠ m`, comes from the covers alone**, when every value that
`Σ` holds is that of a reflection. Where the program that speaks derives its record against
`X`, every record follows, and where it derives it `Live`, every record is `Live`: when `X` holds what
the program derives whatever is assumed. -/
theorem Grown.spread (h : Grown σ V W) (hval : σ.valuesOnRefl = true) {W₀ W₁ : List (Item N)}
    (hcl : ∀ rl ∈ piOn₂ (σ.speaks r) W₀ W₁, rl.head.item ∈ W → ∀ y ∈ rl.pos, y.item ∈ W)
    {H X : List (PiAtom N)}
    (hH : ∀ c a, PiAtom.obs c a ∈ H → ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true)
    (hX : ∀ x, (∀ K : List (PiAtom N), K ⊆ H → Derivable (piOn₂ (σ.speaks r) W₀ W₁) K x) → x ∈ X)
    {x : PiAtom N} (hx : Derivable (piOn₂ (σ.speaks r) W₀ W₁) X x) :
    ∀ {d : N} {l m : Term N}, x.item = .equiv d l m → l ≠ m → x.item ∈ W → x.item ∉ V →
      (∀ b a, x = .record b .pos a → RecAll σ.alg b) ∧
        ∀ b a, x = .live b .pos a → LiveAll σ.alg b := by
  induction hx with
  | rule rl hr hA _ ih =>
    intro d l m hit hne hW hV
    have hposW := hcl rl hr hW
    have hW₁ := (piOn_atoms (piOn₂_sub hr) _ (List.mem_cons_self ..)).2
    rcases mem_piOn.mp (piOn_lower (piOn₂_sub hr) hW hposW) with ⟨i, hi, hri⟩ | hlow | hlow
    rotate_left
    · obtain ⟨_, _, _, _, rfl⟩ := mem_collRules.mp hlow
      exact ⟨fun _ _ he => (nomatch he), fun _ _ he => nomatch he⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := mem_obsRules.mp hlow
      exact ⟨fun _ _ he => (nomatch he), fun _ _ he => nomatch he⟩
    obtain ⟨hb, _, ps, hps, hrl⟩ := mem_instRules.mp hri
    have hia : rl.head.item = i.a := by rcases hrl with rfl | rfl <;> rfl
    rw [hia] at hit hW hV hW₁
    have hlive : ∀ c l' m', l' ≠ m' → Item.equiv d l' m' ∉ V → [[L c .pos (.equiv d l' m')]] ∈ i.reqs →
        LiveAll σ.alg c := fun c l' m' hne' hV' hq => by
      have hmem : PiAtom.live c .pos (.equiv d l' m') ∈ rl.pos := by
        rcases hrl with rfl | rfl <;> exact List.mem_map.mpr ⟨_, mem_of_single hps hq, rfl⟩
      exact (ih _ hmem rfl hne' (hposW _ hmem) hV').2 c _ rfl
    have hcov : ∀ c, [[L c .pos i.a]] ∈ i.reqs → LiveAll σ.alg c := fun c hq =>
      hlive c l m hne (hit ▸ hV) (hit ▸ hq)
    rcases hrl with rfl | rfl
    · refine ⟨fun b a he => ?_, fun _ _ he => nomatch he⟩
      injection he with h₁ h₂ _
      subst h₁
      rcases h.source hval hi hit h₂ hW hV hne with ⟨b₁, hb₁, hle, hnb, hq⟩ | ⟨cells, hc, hnc, hq⟩ |
        ⟨l', m', hne', hV', hq⟩
      · have hmem : PiAtom.record b₁ .pos i.a ∈ (i.recRule ps).pos :=
          List.mem_map.mpr ⟨_, mem_of_single hps hq, rfl⟩
        exact .down hb hb₁ hle hnb ((ih _ hmem hit hne hW hV).1 b₁ _ rfl)
      · exact .cover hb hc hnc fun c hc => hcov c (hq c hc)
      · exact (hlive _ l' m' hne' hV' hq).recAll
    · refine ⟨fun _ _ he => (nomatch he), fun b a he => ?_⟩
      injection he with h₁ h₂ _
      subst h₁
      rcases h.source hval hi hit h₂ hW hV hne with ⟨b₁, hb₁, hle, hnb, hq⟩ | ⟨cells, hc, hnc, hq⟩ |
        ⟨l', m', hne', hV', hq⟩
      · have hmem : PiAtom.live b₁ .pos i.a ∈ (i.liveRule ps).pos :=
          List.mem_map.mpr ⟨_, mem_of_single hps hq, rfl⟩
        have hbare := ((ih _ hmem hit hne hW hV).2 b₁ _ rfl).bare i.b hb
        rw [hle] at hbare
        exact Bool.noConfusion hbare
      · have hcells : ∀ c ∈ cells, LiveAll σ.alg c := fun c hc => hcov c (hq c hc)
        refine .cover hb hc hnc (fun b' hb' => ?_) hcells
        cases hle : σ.alg.refines b' i.b with
        | false => rfl
        | true =>
          have hrec : RecAll σ.alg b' := by
            by_cases he : b' = i.b
            · rw [he]
              exact .cover hb hc hnc hcells
            · exact .down hb' hb hle he (.cover hb hc hnc hcells)
          refine absurd (hX (.obs i.b i.a) fun K hK => ?_) (hA _ (List.mem_singleton_self _))
          have hKH := fun c a hca => hH c a (hK hca)
          refine .rule _ (piOn₂_obs_mem (σ := σ.speaks r) hb hb' hle hW₁)
            (fun _ hy => absurd hy List.not_mem_nil) fun y hy => ?_
          rw [List.mem_singleton.mp hy]
          refine .rule _ (piOn₂_coll_mem (σ := σ.speaks r) hb' hW₁)
            (fun _ hy => absurd hy List.not_mem_nil) fun y hy => ?_
          rcases List.mem_cons.mp hy with rfl | hy
          · exact RecAll.record (σ := σ.speaks r) hrec hKH .pos hW₁
          · rw [List.mem_singleton.mp hy]
            exact RecAll.record (σ := σ.speaks r) hrec hKH .neg hW₁
      · exact hlive _ l' m' hne' hV' hq

/-! ## What speaks derives over `Π(Σ, Q)` what `Π(Σ, Q)` derives -/

/-- The rule of a theorem that also requires what its proof introduces: `Π` has the rule of the theorem
itself, with premises among its own. -/
theorem Grown.theorem_rule (h : Grown σ V W) {U₀ U : List (Item N)} (hVU : ∀ a ∈ V, a ∈ U)
    {t : RecordedTheorem N} (ht : t ∈ σ.theorems) (hf : t.inForce σ = true)
    (hlow : t.item.canon ∈ U₀ → ∀ a ∈ V, a ∈ U₀) {rl : Rule (PiAtom N)}
    (hr : rl ∈ instRules σ.alg.bounds W (t.withOwn σ.alg).inst) :
    ∃ rl' ∈ piOn₂ σ U₀ U, rl'.head = rl.head ∧ rl'.neg = rl.neg ∧ ∀ y ∈ rl'.pos, y ∈ rl.pos ∧ y.item ∈ V := by
  obtain ⟨hb, _, ps, hps, hrl⟩ := mem_instRules.mp hr
  have hV := h.theorem_prems ht hf
  have hsub : ∀ pr ∈ t.prems, pr ∈ ps := fun pr hpr => mem_of_single hps (mem_each (by
    unfold RecordedTheorem.prems at hpr ⊢
    rcases List.mem_append.mp hpr with hpr | hpr
    · exact List.mem_append_left _ hpr
    · refine List.mem_append_right _ ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpr
      exact List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩))
  have hc : t.prems ∈ choices (t.inst.usable σ.alg.bounds U) := mem_choices_each fun pr hpr =>
    Prem.inRange_of (inRange_of_mem_choices hps pr (hsub pr hpr)).1 (hVU _ (hV pr hpr))
  have hi : t.inst ∈ instances σ U := by
    unfold instances
    exact List.mem_append_left _ (List.mem_append_right _ (mem_thmInsts.mpr ⟨t, ht, hf, rfl⟩))
  have ha : t.inst.a ∈ U := hVU _ (h.tracked _ (Grown.tracked_theorem ht (List.mem_cons_self ..)))
  obtain ⟨h₁, h₂⟩ := instRules_mem hi hb ha hc
  rcases hrl with rfl | rfl
  · refine ⟨_, piOn₂_mem h₁ fun h₀ y hy => ?_, rfl, rfl, fun y hy => ?_⟩ <;>
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    · rw [Prem.recAtom_item]
      exact hlow h₀ _ (hV pr hpr)
    · rw [Prem.recAtom_item]
      exact ⟨List.mem_map_of_mem (hsub pr hpr), hV pr hpr⟩
  · refine ⟨_, piOn₂_mem h₂ fun h₀ y hy => ?_, rfl, rfl, fun y hy => ?_⟩ <;>
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    · exact hlow h₀ _ (hV pr hpr)
    · exact ⟨List.mem_map_of_mem (hsub pr hpr), hV pr hpr⟩

omit [Ord N] in
/-- Whether all premises lie in `V`, or one does not. -/
theorem prems_split (V : List (Item N)) :
    ∀ ps : List (Prem N), (∀ pr ∈ ps, pr.a ∈ V) ∨ ∃ pr ∈ ps, pr.a ∉ V
  | [] => Or.inl fun _ h => absurd h List.not_mem_nil
  | p :: ps => by
    cases h : memB p.a V with
    | false => exact Or.inr ⟨p, List.mem_cons_self .., memB_false.mp h⟩
    | true =>
      rcases prems_split V ps with hin | ⟨pr, hpr, hn⟩
      · refine Or.inl fun pr hpr => ?_
        rcases List.mem_cons.mp hpr with rfl | hpr
        · exact memB_iff.mp h
        · exact hin pr hpr
      · exact Or.inr ⟨pr, List.mem_cons_of_mem _ hpr, hn⟩

/-- One rule that speaks and concludes an item of `V`, when every value that `Σ` holds is that of a
reflection, against a set `X` as in `Grown.spread`: what it concludes `Π` derives, when `Π` derives
those of its premises that lie over `U`. -/
theorem Grown.head_derived (h : Grown σ V W) (hval : σ.valuesOnRefl = true)
    (hVW : ∀ a ∈ V, a ∈ W) {U₀ U W₀ W₁ : List (Item N)} (hVU : ∀ a ∈ V, a ∈ U)
    (hcl : ∀ rl ∈ piOn₂ (σ.speaks r) W₀ W₁, rl.head.item ∈ W → ∀ y ∈ rl.pos, y.item ∈ W)
    {H X : List (PiAtom N)}
    (hH : ∀ c a, PiAtom.obs c a ∈ H → ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true) (hXH : X ⊆ H)
    (hX : ∀ x, (∀ K : List (PiAtom N), K ⊆ H → Derivable (piOn₂ (σ.speaks r) W₀ W₁) K x) → x ∈ X)
    {rl : Rule (PiAtom N)} (hr : rl ∈ piOn₂ (σ.speaks r) W₀ W₁) (hA : rl.Allowed X)
    (hpos : ∀ y ∈ rl.pos, Derivable (piOn₂ (σ.speaks r) W₀ W₁) X y)
    (ih : ∀ y ∈ rl.pos, y.item ∈ U → Derivable (piOn₂ σ U₀ U) X y) (hV : rl.head.item ∈ V)
    (hlow : rl.head.item ∈ U₀ → ∀ a ∈ V, a ∈ U₀) : Derivable (piOn₂ σ U₀ U) X rl.head := by
  have hposW := hcl rl hr (hVW _ hV)
  rcases mem_piOn.mp (piOn_lower (piOn₂_sub hr) (hVW _ hV) hposW) with ⟨i, hi, hri⟩ | hlw | hlw
  rotate_left
  · obtain ⟨b, hb, a, _, rfl⟩ := mem_collRules.mp hlw
    refine .rule _ (piOn₂_coll_mem hb (hVU _ hV)) hA fun y hy => ih y hy ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hVU _ hV
    · rw [List.mem_singleton.mp hy]
      exact hVU _ hV
  · obtain ⟨b, hb, a, _, b', hb', hle, rfl⟩ := mem_obsRules.mp hlw
    refine .rule _ (piOn₂_obs_mem hb hb' hle (hVU _ hV)) hA fun y hy => ih y hy ?_
    rw [List.mem_singleton.mp hy]
    exact hVU _ hV
  have hri' := hri
  obtain ⟨hb, haW, ps, hps, hrl⟩ := mem_instRules.mp hri
  have hia : rl.head.item = i.a := by rcases hrl with rfl | rfl <;> rfl
  rcases instances_speaks hi with hi | hi
  · rcases prems_split V ps with hin | ⟨pr, hpr, hnot⟩
    · have hposV : ∀ y ∈ rl.pos, y.item ∈ V := fun y hy => by
        rcases hrl with rfl | rfl <;> obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        · rw [Prem.recAtom_item]
          exact hin pr hpr
        · exact hin pr hpr
      have hrP : rl ∈ piOn σ W := mem_piOn.mpr (Or.inl ⟨i, hi, hri'⟩)
      exact .rule rl (piOn₂_mem (piOn_mono hVU (piOn_lower hrP hV hposV)) fun h₀ y hy =>
        hlow h₀ _ (hposV y hy)) hA fun y hy => ih y hy (hVU _ (hposV y hy))
    · obtain ⟨alts, halts, alt, halt, hx⟩ := mem_choices hps pr hpr
      obtain ⟨alts₀, halts₀, rfl⟩ := List.mem_map.mp halts
      have hprW := (inRange_of_mem_choices hps pr hpr).2
      rcases h.inside hi (hia ▸ hV) alts₀ halts₀ alt (List.mem_filter.mp halt).1 pr hx hprW with
        hin | ⟨d, l, m, hne, rfl⟩
      · exact absurd hin hnot
      · have hmem : PiAtom.live i.b .pos (.equiv d l m) ∈ rl.pos := by
          rcases hrl with rfl | rfl <;> exact List.mem_map.mpr ⟨_, hpr, rfl⟩
        have hall := (h.spread hval hcl hH hX (hpos _ hmem) rfl hne hprW hnot).2 i.b _ rfl
        have hXH' := fun c a hca => hH c a (hXH hca)
        rcases hrl with rfl | rfl
        · exact hall.recAll.record hXH' i.p (hVU _ hV)
        · exact hall.live hXH' i.p (hVU _ hV)
  · obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts_withOwn hi
    obtain ⟨rl', hrl', hh, hn, hp⟩ := h.theorem_rule hVU ht hf (hia ▸ hlow) hri'
    rw [← hh]
    exact .rule rl' hrl' (fun y hy => hA y (hn ▸ hy)) fun y hy => ih y (hp y hy).1 (hVU _ (hp y hy).2)

end Outside

/-! ## No loosening -/

section Main

variable {σ : State N} {r : Refinement N} {Q : List (Item N)}

/-- What contests derives `obs` only on a boundary that one lies below. -/
theorem obs_heads {G : GateItems N} {c : N} {a : Item N} (h : PiAtom.obs c a ∈ heads (contestsOn σ r G)) :
    ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true := by
  obtain ⟨rl, hr, hh⟩ := List.mem_map.mp h
  unfold contestsOn at hr
  rw [List.mem_append, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · obtain ⟨i, _, hr⟩ := List.mem_flatMap.mp hr
    unfold instRulesContesting at hr
    have : ∃ U, rl ∈ instRules σ.alg.bounds U i := by
      revert hr
      cases memB i.a G.evidence
      · exact fun hr => ⟨_, hr⟩
      · exact fun hr => ⟨_, hr⟩
    obtain ⟨U, hr⟩ := this
    obtain ⟨_, _, ps, _, rfl | rfl⟩ := mem_instRules.mp hr
    · nomatch hh
    · nomatch hh
  · obtain ⟨_, _, _, _, rfl⟩ := mem_collRules.mp hr
    nomatch hh
  · obtain ⟨b, _, _, _, b', hb', hle, rfl⟩ := mem_obsRules.mp hr
    cases hh
    exact ⟨b', hb', hle⟩

/-- **What speaks derives over the items of `Π(Σ, Q)` only what `Π(Σ, Q)` derives**, under the premises of
`noLoosening`, against every set of atoms of the program that contests which holds what speaks derives
whatever is assumed. -/
theorem speaks_derivesWithin (hc₀ : universeClosed σ [] = true) (hc : universeClosed σ Q = true)
    (hown : σ.ownOnHandles = true) (hval : σ.valuesOnRefl = true) :
    DerivesWithin (heads (contestsOn σ r (gateItems σ r Q))) (fun x => x.item ∈ univ σ Q) (pi σ Q)
      (speaksOn σ r (gateItems σ r Q)) := by
  intro X hXH hX x hx hd
  revert hx
  induction hd with
  | rule rl hr hA hpos ih =>
    intro hx
    cases h₀ : memB rl.head.item (univ σ []) with
    | true =>
      exact (grown_univ hc₀ hown).head_derived hval (univ_sub_withOwn σ []) (univ_nil_sub hc)
        (fun rl hr hh y hy => piOn₂_lower hr hh y (List.mem_append_left _ hy)) (fun _ _ => obs_heads) hXH hX
        hr hA hpos ih (memB_iff.mp h₀) fun _ _ ha => ha
    | false =>
      exact (grown_univ hc hown).head_derived hval (univ_sub_withOwn σ Q) (fun _ ha => ha)
        (fun rl hr _ y hy => (piOn_atoms (piOn₂_sub hr) y (List.mem_cons_of_mem _
          (List.mem_append_left _ hy))).2) (fun _ _ => obs_heads) hXH hX
        hr hA hpos ih hx fun h => absurd h (memB_false.mp h₀)

/-- **No loosening.** Over the items of `Π(Σ, Q)`, what is certain in the gate's reading is true in the
well-founded model of `Π(Σ, Q)`, and what is not false there is possible: for a state whose universes
are closed, whose introduced identities name handles of `𝔅(Σ)`, and whose values are those of
reflections. -/
theorem noLoosening (hc₀ : universeClosed σ [] = true) (hc : universeClosed σ Q = true)
    (hown : σ.ownOnHandles = true) (hval : σ.valuesOnRefl = true) : NoLoosening σ r Q :=
  have hE := settles_sub_speaks σ r Q
  have hP := speaks_sub_contests σ r Q
  have hA := pi_sub_contests σ r Q
  have hneg : ∀ rl ∈ pi σ Q, ∀ y ∈ rl.neg, y.item ∈ univ σ Q := fun _ hr y hy =>
    (piOn_atoms (pi_sub hr) y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))).2
  have hdom := speaks_derivesWithin hc₀ hc hown hval
  { certain_true := certain_true_on (fun _ h => hE h) (fun _ h => hP h) (fun _ h => hA h) hneg hdom
    notFalse_possible := notFalse_possible_on (fun _ h => hE h) (fun _ h => hP h) (fun _ h => hA h) hneg hdom }

/-- Under the premises of `noLoosening`, what is settled over the items of `Π(Σ, Q)` is true in its
well-founded model. -/
theorem settled_true_pi (hc₀ : universeClosed σ [] = true) (hc : universeClosed σ Q = true)
    (hown : σ.ownOnHandles = true) (hval : σ.valuesOnRefl = true) {x : PiAtom N}
    (hx : x ∈ settled (settlesOn σ r (gateItems σ r Q)) (contestsOn σ r (gateItems σ r Q)))
    (hU : x.item ∈ univ σ Q) : x ∈ (wfs (pi σ Q)).1 :=
  (settled_true_on (V := fun x => x.item ∈ univ σ Q) (fun _ h => settles_sub_speaks σ r Q h)
    (fun _ h => speaks_sub_contests σ r Q h) (fun _ h => pi_sub_contests σ r Q h)
    (fun _ hr y hy => (piOn_atoms (pi_sub hr) y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))).2)
    (speaks_derivesWithin hc₀ hc hown hval) x hx).2 hU

end Main

/-! ## A concrete state

`1` lies below `0`, nothing lies below `1`, and `1` has the empty cover. `R(10)` is observed, a theorem
records what its proof took from `10 ≈₀ 10`, and the query asks for `R(11)`: the program that speaks has the
equalities between `10` and `11`, and `Π(Σ, Q)` has none. -/

/-- Two boundaries, `1` below `0`, and the empty cover of `1`. -/
def ownAlg : BoundaryAlgebra Nat where
  bounds := [0, 1]
  bot := 9
  declared := fun b => decide (b < 2)
  refines := fun a b => a == 1 && b == 0
  meet := fun a b => if a = b then .overlap a else .overlap 1
  handles := fun d => if d = 0 then [10, 11] else []
  native := fun d rel => d == 0 && rel == 20
  covers := fun b => if b = 1 then [[]] else []
  witnessed := fun b cells => b == 1 && cells == []

/-- `R(h)`. -/
def ownR (h : Nat) : Item Nat := .atom 20 [(30, .fvar h)]

/-- `x ≈₀ y`. -/
def ownEq (x y : Nat) : Item Nat := .equiv 0 (.fvar x) (.fvar y)

/-- `R(10)` observed on `0`, and a theorem whose proof introduced `10 ≈₀ 10`. -/
def ownState : State Nat where
  alg := ownAlg
  observations := [⟨0, .pos, ownR 10, 0⟩]
  incompatibilities := []
  collapses := []
  closed := []
  history := []
  theorems := [{ b := 0, p := .pos, item := .atom 23 [], bases := [], grounds := [], covers := [],
                 own := [.ground ⟨0, .pos, ownEq 10 10⟩] }]

/-- The refinement of `0` to `2` by a property `S`. -/
def ownRequest : Refinement Nat := ⟨0, 2, ownR 11, 20, .atom 21 [(30, .bvar 0)]⟩

/-- The items of `Π(Σ, Q)` for the query `R(11)`. -/
def ownUniv : List (Item Nat) := univ ownState [ownR 11]

/-- The items of the program that speaks. -/
def ownUnivSpeaks : List (Item Nat) := univ ownState.withOwn [ownR 11]

theorem ownState_closed₀ : universeClosed ownState [] = true := by decide
theorem ownState_closed : universeClosed ownState [ownR 11] = true := by decide
theorem ownState_own : ownState.ownOnHandles = true := by decide
theorem ownState_values : ownState.valuesOnRefl = true := by decide

/-- **Non-vacuity of `univ_withOwn_sub`, `grown_univ` and `Grown.equiv_mem`.** -/
theorem nonvacuous_grown_univ :
    Grown ownState ownUniv ownUnivSpeaks ∧ ownEq 10 11 ∈ ownUnivSpeaks ∧ ownEq 10 11 ∉ ownUniv :=
  ⟨grown_univ ownState_closed ownState_own, memB_iff.mp (by decide), memB_false.mp (by decide)⟩

/-- Every record is `Live` on `1`, by the empty cover. -/
theorem ownAlg_liveAll : LiveAll ownAlg 1 :=
  .cover (cells := []) (memB_iff.mp (by decide)) (memB_iff.mp (by decide)) (by decide)
    (fun b' _ => show (b' == 1 && false) = false by cases b' == 1 <;> rfl) fun _ h => nomatch h

/-- Four boundaries: `1` has the empty cover, `2` the cover by `1`, and `3` lies below `2`. -/
def stepAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3]
  bot := 9
  declared := fun b => decide (b < 4)
  refines := fun a b => a == 3 && b == 2
  meet := fun a b => if a = b then .overlap a else .unknown
  handles := fun _ => []
  native := fun _ _ => false
  covers := fun b => if b = 1 then [[]] else if b = 2 then [[1]] else []
  witnessed := fun b cells => (b == 1 && cells == []) || (b == 2 && cells == [1])

/-- **Non-vacuity of `LiveAll` and `RecAll`.** The covers give every record on `1`, `2` and `3`, `Live` on
`1` alone, and none on `0`. -/
theorem nonvacuous_recAll :
    LiveAll stepAlg 1 ∧ RecAll stepAlg 2 ∧ ¬ LiveAll stepAlg 2 ∧ RecAll stepAlg 3 ∧ ¬ RecAll stepAlg 0 := by
  have h₁ : LiveAll stepAlg 1 :=
    .cover (cells := []) (memB_iff.mp (by decide)) (memB_iff.mp (by decide)) (by decide)
      (fun b' _ => show (b' == 3 && false) = false by cases b' == 3 <;> rfl) fun _ h => nomatch h
  have h₂ : RecAll stepAlg 2 :=
    .cover (cells := [1]) (memB_iff.mp (by decide)) (memB_iff.mp (by decide)) (by decide)
      fun c hc => by rw [List.mem_singleton.mp hc]; exact h₁
  refine ⟨h₁, h₂, fun h => ?_, .down (b₁ := 2) (memB_iff.mp (by decide)) (memB_iff.mp (by decide)) rfl (by decide) h₂,
    fun h => ?_⟩
  · exact Bool.noConfusion (h.bare 3 (memB_iff.mp (by decide)))
  · cases h with
    | cover _ hc hne _ =>
      have he : stepAlg.minimalCovers 0 = [[0]] := by decide
      rw [he] at hc
      exact hne (List.mem_singleton.mp hc)
    | down _ _ hr _ _ => exact Bool.noConfusion hr

section Read

variable {σ : State N} {r : Refinement N} {Q : List (Item N)}

/-- Where the covers give every record `Live`, what speaks derives it so, whatever is assumed. -/
theorem speaks_of_liveAll {b : N} (h : LiveAll σ.alg b) {K : List (PiAtom N)}
    (hK : K ⊆ heads (contestsOn σ r (gateItems σ r Q))) (p : Pol) {a : Item N}
    (ha : a ∈ univ σ.withOwn Q) : Derivable (speaksOn σ r (gateItems σ r Q)) K (.live b p a) := by
  have h' : LiveAll (σ.speaks r).alg b := h
  have hK' : ∀ c a, PiAtom.obs c a ∈ K → ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' c = true :=
    fun _ _ h => obs_heads (hK h)
  have hd := LiveAll.live (σ := σ.speaks r) (U₀ := univ σ.withOwn []) (U := univ σ.withOwn Q) h' hK' p ha
  exact hd

/-- Where `U(Σ, Q)` is closed, the introduced identities name handles of `𝔅(Σ)` and every value that `Σ`
holds is that of a reflection: an equality between two different handles that `Π(Σ, Q)` has not is `Live`
in what speaks, against all atoms of the program that contests, only where the covers give every record
`Live`. -/
theorem liveAll_of_speaks (hc : universeClosed σ Q = true) (hown : σ.ownOnHandles = true)
    (hval : σ.valuesOnRefl = true) {b d : N} {l m : Term N} (hne : l ≠ m)
    (hW : Item.equiv d l m ∈ univ σ.withOwn Q) (hV : Item.equiv d l m ∉ univ σ Q)
    (h : Derivable (speaksOn σ r (gateItems σ r Q)) (heads (contestsOn σ r (gateItems σ r Q)))
      (.live b .pos (.equiv d l m))) : LiveAll σ.alg b :=
  have hX : ∀ x, (∀ K : List (PiAtom N), K ⊆ heads (contestsOn σ r (gateItems σ r Q)) →
      Derivable (speaksOn σ r (gateItems σ r Q)) K x) → x ∈ heads (contestsOn σ r (gateItems σ r Q)) :=
    fun _ hx => ((hx [] fun _ h => nomatch h).mono_prog fun _ h => speaks_sub_contests σ r Q h).mem_heads
  ((grown_univ hc hown).spread (r := r) (W₀ := univ σ.withOwn []) (W₁ := univ σ.withOwn Q) hval
    (fun _ hr _ y hy => (piOn_atoms (piOn₂_sub hr) y (List.mem_cons_of_mem _
      (List.mem_append_left _ hy))).2) (fun _ _ h => obs_heads h) hX h rfl hne hW hV).2 b _ rfl

/-- What speaks derives against every set of atoms of the program that contests is certain. -/
theorem certain_of_speaks {x : PiAtom N} (h : ∀ K ⊆ heads (contestsOn σ r (gateItems σ r Q)),
    Derivable (speaksOn σ r (gateItems σ r Q)) K x) :
    x ∈ certain (settlesOn σ r (gateItems σ r Q)) (contestsOn σ r (gateItems σ r Q))
      (speaksOn σ r (gateItems σ r Q)) :=
  mem_gamma.mpr (h _ (gamma_sub_heads _ _))

end Read

/-- The three programs of the gate for `ownRequest` and the query `R(11)`. -/
def ownSettles : Program (PiAtom Nat) := settlesOn ownState ownRequest (gateItems ownState ownRequest [ownR 11])
def ownSpeaks : Program (PiAtom Nat) := speaksOn ownState ownRequest (gateItems ownState ownRequest [ownR 11])
def ownContests : Program (PiAtom Nat) :=
  contestsOn ownState ownRequest (gateItems ownState ownRequest [ownR 11])

/-- **Non-vacuity of `Grown.spread` and `Grown.source`.** What speaks derives `10 ≈₀ 11` on `1`, `Live`, against
all atoms of the program that contests; `Π(Σ, Q)` has no such item, and `1` has every record `Live`. -/
theorem nonvacuous_grown_spread :
    Derivable ownSpeaks (heads ownContests) (.live 1 .pos (ownEq 10 11)) ∧ ownEq 10 11 ∉ ownUniv ∧
      LiveAll ownState.alg 1 :=
  have h := nonvacuous_grown_univ.2
  have hd := speaks_of_liveAll (σ := ownState) (r := ownRequest) (Q := [ownR 11]) ownAlg_liveAll
    (fun _ h => h) .pos h.1
  ⟨hd, h.2, liveAll_of_speaks ownState_closed ownState_own ownState_values (by decide) h.1 h.2 hd⟩

/-- **Non-vacuity of `Grown.inside` and `Grown.head_derived`.** What speaks has a rule that concludes `R(11)`, an
item of `Π(Σ, Q)`, from `R(10)` and the `Live` record of `10 ≈₀ 11`, which `Π(Σ, Q)` has not. -/
theorem nonvacuous_grown_inside :
    ∃ rl ∈ ownSpeaks, rl.head = .record 1 .pos (ownR 11) ∧ ownR 11 ∈ ownUniv ∧
      .live 1 .pos (ownEq 10 11) ∈ rl.pos ∧ ownEq 10 11 ∉ ownUniv := by
  obtain ⟨rl, hr, hh⟩ := List.any_eq_true.mp
    (show ownSpeaks.any (fun rl => decide (rl.head = .record 1 .pos (ownR 11)) &&
      memB (.live 1 .pos (ownEq 10 11)) rl.pos) = true by decide)
  rw [Bool.and_eq_true] at hh
  exact ⟨rl, hr, of_decide_eq_true hh.1, memB_iff.mp (by decide), memB_iff.mp hh.2,
    nonvacuous_grown_univ.2.2⟩

/-- A program that holds a rule for `x` with no premise holds the fact `x`. -/
theorem fact_mem {P : Program (PiAtom Nat)} {x : PiAtom Nat}
    (h : P.any (fun rl => decide (rl.head = x) && (rl.pos.isEmpty && rl.neg.isEmpty)) = true) :
    (⟨x, [], []⟩ : Rule (PiAtom Nat)) ∈ P := by
  obtain ⟨⟨y, p, n⟩, hr, hh⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at hh
  obtain ⟨h₁, h₂, h₃⟩ := hh
  cases of_decide_eq_true h₁
  cases h₂
  cases h₃
  exact hr

/-- A fact is derived whatever is assumed. -/
theorem fact_derivable {P : Program (PiAtom Nat)} {x : PiAtom Nat}
    (h : (⟨x, [], []⟩ : Rule (PiAtom Nat)) ∈ P) (K : List (PiAtom Nat)) : Derivable P K x :=
  .rule _ h (fun _ h => nomatch h) fun _ h => nomatch h

/-- `R(10)` on `0`, a fact of all four programs. -/
def ownFact : PiAtom Nat := .record 0 .pos (ownR 10)

/-- **Non-vacuity of `settled_true_on` and `settled_true_pi`.** What is observed is settled, and so true in
`Π(Σ, Q)`. -/
theorem nonvacuous_settled_true :
    ownFact ∈ settled ownSettles ownContests ∧ ownFact.item ∈ ownUniv ∧
      ownFact ∈ (wfs (pi ownState [ownR 11])).1 :=
  have h : ownFact ∈ settled ownSettles ownContests := (settled_spec ownSettles ownContests).2
    (mem_gamma.mpr (fact_derivable (fact_mem (by decide)) _))
  have hU : ownFact.item ∈ ownUniv := memB_iff.mp (by decide)
  ⟨h, hU, settled_true_pi (r := ownRequest) ownState_closed₀ ownState_closed ownState_own ownState_values h hU⟩

/-- **Non-vacuity of `noLoosening`, `speaks_derivesWithin`, `certain_true_on` and `notFalse_possible_on`.** The
gate's reading of `ownState` is certain of `R(10)` on `0`, which is therefore true in `Π(Σ, Q)`, and of
`10 ≈₀ 11` on `1`, which `Π(Σ, Q)` has not; `R(10)` is not false there, and therefore possible. -/
theorem nonvacuous_noLoosening :
    NoLoosening ownState ownRequest [ownR 11] ∧
      ownFact ∈ certain ownSettles ownContests ownSpeaks ∧
      ownFact ∈ (wfs (pi ownState [ownR 11])).1 ∧
      ownFact ∈ (wfs (pi ownState [ownR 11])).2 ∧ ownFact ∈ possible ownSettles ownContests ∧
      .live 1 .pos (ownEq 10 11) ∈ certain ownSettles ownContests ownSpeaks ∧ ownEq 10 11 ∉ ownUniv :=
  have h := noLoosening (r := ownRequest) ownState_closed₀ ownState_closed ownState_own ownState_values
  have h₁ : ownFact ∈ certain ownSettles ownContests ownSpeaks :=
    certain_of_speaks fun K _ => fact_derivable (fact_mem (by decide)) K
  have h₂ : ownFact ∈ (wfs (pi ownState [ownR 11])).2 :=
    mem_gamma.mpr (fact_derivable (fact_mem (by decide)) _)
  have h₃ := certain_of_speaks (σ := ownState) (r := ownRequest) (Q := [ownR 11])
    (x := .live 1 .pos (ownEq 10 11)) fun _ hK =>
      speaks_of_liveAll ownAlg_liveAll hK .pos nonvacuous_grown_univ.2.1
  ⟨h, h₁, h.certain_true _ h₁ nonvacuous_settled_true.2.1, h₂, h.notFalse_possible h₂, h₃,
    nonvacuous_grown_univ.2.2⟩

end ULFormal.Pi
