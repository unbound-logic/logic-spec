import ULFormal.ND.Derives

/-!
# `NJ_min` and `NJ` in the proof checker

`spec/metatheory.md` MT-8a says that under `No-Gluts` the rule set of `UL-Minimal` is that of
`NJ_min`, and that `⊥E` turns it into that of `NJ`. This module proves the inclusion of the
natural-deduction systems in the checker.

`NJ env efq R S Γ A` is natural deduction over the items of `Pi/Item.lean`, in the language of the
boundary system `env`: minimal (`efq = false`) or intuitionistic (`efq = true`, with `⊥E`). It is
sorted by boundaries, a term of sort `D'` being one of sort `D` when `D' ⊑ D` (`admissibleTerm`);
the items it introduces name declared boundaries only (`Item.wf`); the eigenvariables of `∀I` and
`∃E` are fresh for the assumptions `Γ`, the quantified item, the conclusion of `∃E`, the variables
in scope `S` and the reserved names `R`. Assumptions are positive items; there are no grounds,
negations or boundaries other than the one the derivation lives on.

`nj_simulation`: every `NJ` derivation is one the checker accepts on any declared boundary `B` that
refines itself with `meet B B = overlap B`, in a mode with `⊥E` when `efq` holds, when `R` holds
the state's handles. The assumption identifiers are `name 0`, `name 1`, … for an injective `name`.
`nj_verify` is its form for `verify`, under the mode precondition.

The converse (an accepted derivation from no ground is an `NJ_min` derivation) would need Kripke
completeness of `NJ_min`, which is not proved; MT-8a claims soundness for the models of
`ND/Kripke.lean` instead.
-/

namespace ULFormal.ND

open ULFormal.Pi

variable {N : Type} [DecidableEq N]

/-- The item names declared boundaries only. -/
def _root_.ULFormal.Pi.Item.wf (env : Env N) (a : Item N) : Prop :=
  ∀ d ∈ a.boundaries, env.declared d = true

/-- Natural deduction, minimal or (with `efq`) intuitionistic, sorted by the boundaries of `env`. -/
inductive NJ (env : Env N) (efq : Bool) (R : List N) : Scope N → List (Item N) → Item N → Prop
  | hyp {S Γ A} (h : A ∈ Γ) : NJ env efq R S Γ A
  | impI {S Γ A C} (hA : A.wf env) (d : NJ env efq R S (A :: Γ) C) : NJ env efq R S Γ (.imp A C)
  | impE {S Γ A C} (d₁ : NJ env efq R S Γ A) (d₂ : NJ env efq R S Γ (.imp A C)) :
      NJ env efq R S Γ C
  | andI {S Γ A C} (d₁ : NJ env efq R S Γ A) (d₂ : NJ env efq R S Γ C) :
      NJ env efq R S Γ (.and A C)
  | andE {S Γ A C} (side : Side) (d : NJ env efq R S Γ (.and A C)) :
      NJ env efq R S Γ (side.pick A C)
  | orI {S Γ A} (side : Side) (other : Item N) (ho : other.wf env) (d : NJ env efq R S Γ A) :
      NJ env efq R S Γ (side.put A other)
  | orE {S Γ A C E} (d : NJ env efq R S Γ (.or A C)) (dl : NJ env efq R S (A :: Γ) E)
      (dr : NJ env efq R S (C :: Γ) E) : NJ env efq R S Γ E
  | allI {S Γ dom eig body δ} (hq : (mkQ .all dom body δ).wf env) (hR : eig ∉ R)
      (hS : S.lookup eig = none) (hΓ : ∀ a ∈ Γ, eig ∉ a.fvars)
      (hf : eig ∉ (mkQ .all dom body δ).fvars)
      (d : NJ env efq R ((eig, dom) :: S) ((δ.map (·.open eig)).toList ++ Γ) (body.open eig)) :
      NJ env efq R S Γ (mkQ .all dom body δ)
  | allE {S Γ dom body t} (d : NJ env efq R S Γ (.quant .all dom body))
      (ht : admissibleTerm env S t dom) : NJ env efq R S Γ (body.open t)
  | allEC {S Γ dom body δ t} (d : NJ env efq R S Γ (.quantC .all dom body δ))
      (ht : admissibleTerm env S t dom) (dc : NJ env efq R S Γ (δ.open t)) :
      NJ env efq R S Γ (body.open t)
  | exI {S Γ dom body t} (hdom : env.declared dom) (ht : admissibleTerm env S t dom)
      (d : NJ env efq R S Γ (body.open t)) : NJ env efq R S Γ (.quant .ex dom body)
  | exIC {S Γ dom body δ t} (hdom : env.declared dom) (ht : admissibleTerm env S t dom)
      (d : NJ env efq R S Γ (body.open t)) (dc : NJ env efq R S Γ (δ.open t)) :
      NJ env efq R S Γ (.quantC .ex dom body δ)
  | exE {S Γ dom body δ γ E} (d : NJ env efq R S Γ (mkQ .ex dom body δ)) (hR : γ ∉ R)
      (hS : S.lookup γ = none) (hΓ : ∀ a ∈ Γ, γ ∉ a.fvars)
      (hf : γ ∉ (mkQ .ex dom body δ).fvars) (hE : γ ∉ E.fvars)
      (db : NJ env efq R ((γ, dom) :: S) ((δ.map (·.open γ)).toList ++ body.open γ :: Γ) E) :
      NJ env efq R S Γ E
  | efq {S Γ A} (he : efq = true) (hA : A.wf env) (d : NJ env efq R S Γ .bot) :
      NJ env efq R S Γ A

/-- The checker's assumptions for the `NJ` assumptions `Γ`, the newest first: the assumption at
depth `k` from the oldest has identifier `name k`. -/
def toCtx (name : Nat → N) (B : N) : List (Item N) → Ctx N
  | [] => []
  | A :: Γ => (name Γ.length, (B, A)) :: toCtx name B Γ

section Ctx

variable {name : Nat → N} (hname : ∀ i j, name i = name j → i = j) {B : N}
include hname

theorem lookup_toCtx_ge {Γ : List (Item N)} {k : Nat} (hk : Γ.length ≤ k) :
    (toCtx name B Γ).lookup (name k) = none := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    have hne : (name k == name Γ.length) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := hname _ _ h
      simp at hk
      omega
    simp only [toCtx, List.lookup, hne]
    exact ih (by simp at hk; omega)

theorem lookup_toCtx_mem {Γ : List (Item N)} {A : Item N} (h : A ∈ Γ) :
    ∃ k, (toCtx name B Γ).lookup (name k) = some (B, A) := by
  induction Γ with
  | nil => simp at h
  | cons C Γ ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨Γ.length, by simp [toCtx]⟩
    · obtain ⟨k, hk⟩ := ih h
      have hlt : k < Γ.length := by
        by_cases hge : Γ.length ≤ k
        · rw [lookup_toCtx_ge hname hge] at hk; cases hk
        · omega
      have hne : (name k == name Γ.length) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        have := hname _ _ he
        omega
      exact ⟨k, by simp only [toCtx, List.lookup, hne]; exact hk⟩

omit [DecidableEq N] hname in
theorem toCtx_items {Γ : List (Item N)} {x : N × (N × Item N)} (hx : x ∈ toCtx name B Γ) :
    x.2.2 ∈ Γ := by
  induction Γ with
  | nil => simp [toCtx] at hx
  | cons A Γ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hx)

end Ctx

section Introduced

variable (b id t dom eig γ : N) (a o : Item N) (d e f : Proof N) (side : Side)

omit [DecidableEq N] in
theorem intro_assume : (Proof.assume (N := N) id b).introduced = [] := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_impI : (Proof.impI b id a d).introduced = a :: d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_impE : (Proof.impE d e).introduced = d.introduced ++ e.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_andI : (Proof.andI d e).introduced = d.introduced ++ e.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_andE : (Proof.andE d side).introduced = d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_orI : (Proof.orI d side o).introduced = o :: d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_orE :
    (Proof.orE d id e γ f).introduced = d.introduced ++ e.introduced ++ f.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_allI (δ : Option (Item N)) (cid : Option N) :
    (Proof.allI b dom eig a δ cid d).introduced = δ.toList ++ d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_allE : (Proof.allE d t).introduced = d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_allEC : (Proof.allEC d t e).introduced = d.introduced ++ e.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_exI (δ : Option (Item N)) : (Proof.exI t dom a δ d).introduced = d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]
omit [DecidableEq N] in
theorem intro_exIC (δ : Option (Item N)) :
    (Proof.exIC t dom a δ d e).introduced = d.introduced ++ e.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_exE (cid : Option N) :
    (Proof.exE d γ id cid e).introduced = d.introduced ++ e.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere, List.flatMap_append]
omit [DecidableEq N] in
theorem intro_efq : (Proof.efq d a).introduced = a :: d.introduced := by
  simp [Proof.introduced, Proof.nodes, Proof.introducedHere]

end Introduced

variable [Ord N]

/-- **`NJ_min` and `NJ` in the checker.** -/
theorem nj_simulation {env : Env N} {efq : Bool} {R : List N} {S : Scope N} {Γ : List (Item N)}
    {A : Item N} (d : NJ env efq R S Γ A) {name : Nat → N}
    (hname : ∀ i j, name i = name j → i = j) {B : N} (hB : env.declared B)
    (hBB : env.refines B B) (hmeet : env.meet B B = .overlap B)
    (hR : ∀ h, env.stateHandle h → h ∈ R) {m : Mode} (hm : efq = true → m = .int) :
    ∃ n, check env m (toCtx name B Γ) S n = .ok ⟨B, .pos, A, [], []⟩ ∧
      ∀ a ∈ n.introduced, a.wf env := by
  have hfresh : ∀ {Γ : List (Item N)} {S : Scope N} {x : N} {q : Item N}, x ∉ R →
      S.lookup x = none → (∀ a ∈ Γ, x ∉ a.fvars) → x ∉ q.fvars →
      fresh env (toCtx name B Γ) S x q = true := by
    intro Γ S x q hxR hxS hxΓ hxq
    have hst : env.stateHandle x = false := by
      cases h : env.stateHandle x
      · rfl
      · exact absurd (hR x h) hxR
    simp only [fresh, hxS, Option.isNone_none, hst, Bool.not_false, Bool.true_and, Bool.and_true,
      decide_eq_false hxq, Bool.not_eq_true', List.any_eq_false]
    intro g hg
    simpa using hxΓ _ (toCtx_items hg)
  induction d with
  | @hyp S Γ A h =>
    obtain ⟨k, hk⟩ := lookup_toCtx_mem hname (B := B) h
    exact ⟨.assume (name k) B, by simp [check, req, hB, hk, hBB, bind, Except.bind],
      by simp [Proof.introduced, Proof.nodes, Proof.introducedHere]⟩
  | @impI S Γ A C hA _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.impI B (name Γ.length) A n, ?_, ?_⟩
    · simp only [toCtx] at hn
      simp [check, req, hB, lookup_toCtx_ge hname (Nat.le_refl _), hn, bind, Except.bind]
    · rw [intro_impI]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hA
      · exact hi a ha
  | impE _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁, hi₁⟩ := ih₁
    obtain ⟨n₂, hn₂, hi₂⟩ := ih₂
    refine ⟨.impE n₁ n₂, ?_, ?_⟩
    · simp [check, req, hn₁, hn₂, Item.asImp, meetOf, hmeet, bind, Except.bind]
    · rw [intro_impE]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hi₁ a ha
      · exact hi₂ a ha
  | andI _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁, hi₁⟩ := ih₁
    obtain ⟨n₂, hn₂, hi₂⟩ := ih₂
    refine ⟨.andI n₁ n₂, ?_, ?_⟩
    · simp [check, req, hn₁, hn₂, meetOf, hmeet, bind, Except.bind]
    · rw [intro_andI]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hi₁ a ha
      · exact hi₂ a ha
  | andE side _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.andE n side, ?_, by rw [intro_andE]; exact hi⟩
    simp [check, req, hn, Item.asAnd, bind, Except.bind]
  | orI side other ho _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.orI n side other, ?_, ?_⟩
    · simp [check, req, hn, bind, Except.bind]
    · rw [intro_orI]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ho
      · exact hi a ha
  | @orE S Γ A C E _ _ _ ih ihl ihr =>
    obtain ⟨n, hn, hi⟩ := ih
    obtain ⟨nl, hnl, hil⟩ := ihl
    obtain ⟨nr, hnr, hir⟩ := ihr
    simp only [toCtx] at hnl hnr
    refine ⟨.orE n (name Γ.length) nl (name Γ.length) nr, ?_, ?_⟩
    · simp [check, req, hn, Item.asOr, lookup_toCtx_ge hname (Nat.le_refl _), hnl, hnr, bind,
        Except.bind]
    · rw [intro_orE]
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact hi a ha
      · exact hil a ha
      · exact hir a ha
  | @allI S Γ dom eig body δ hq hR' hS hΓ hf _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    have hdom : env.declared dom = true := hq dom (by cases δ <;> simp [mkQ, Item.boundaries])
    have hfr := hfresh hR' hS hΓ hf
    refine ⟨.allI B dom eig body δ (δ.map fun _ => name Γ.length) n, ?_, ?_⟩
    · cases δ with
      | none =>
        simp only [Option.map_none, Option.toList_none, List.nil_append] at hn
        simp [check, req, hB, hdom, hfr, ctxAllI, hn, bind, Except.bind]
      | some δ =>
        simp only [Option.map_some, Option.toList_some, List.singleton_append, toCtx] at hn
        have hc : ∀ i ∈ some (name Γ.length), (toCtx name B Γ).lookup i = none := by
          intro i hi; cases hi; exact lookup_toCtx_ge hname (Nat.le_refl _)
        simp [check, req, hB, hdom, hfr, ctxAllI, hn, bind, Except.bind]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [intro_allI]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · cases δ with
        | none => simp at ha
        | some δ =>
          simp only [Option.toList_some, List.mem_singleton] at ha
          subst ha
          intro x hx
          exact hq x (by simp [mkQ, Item.boundaries, hx])
      · exact hi a ha
  | @allE S Γ dom body t _ ht ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.allE n t, ?_, by rw [intro_allE]; exact hi⟩
    simp [check, req, hn, Item.asQ, ht, bind, Except.bind]
  | @allEC S Γ dom body δ t _ ht _ ih ihc =>
    obtain ⟨n, hn, hi⟩ := ih
    obtain ⟨nc, hnc, hic⟩ := ihc
    refine ⟨.allEC n t nc, ?_, ?_⟩
    · simp [check, req, hn, Item.asQ, ht, hnc, bind, Except.bind]
    · rw [intro_allEC]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hi a ha
      · exact hic a ha
  | @exI S Γ dom body t hdom ht _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.exI t dom body none n, ?_, by rw [intro_exI]; exact hi⟩
    simp [check, req, hdom, ht, hn, bind, Except.bind]
  | @exIC S Γ dom body δ t hdom ht _ _ ih ihc =>
    obtain ⟨n, hn, hi⟩ := ih
    obtain ⟨nc, hnc, hic⟩ := ihc
    refine ⟨.exIC t dom body (some δ) n nc, ?_, ?_⟩
    · simp [check, req, hdom, ht, hn, hnc, bind, Except.bind]
    · rw [intro_exIC]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hi a ha
      · exact hic a ha
  | @exE S Γ dom body δ γ E _ hR' hS hΓ hf hE _ ih ihb =>
    obtain ⟨n, hn, hi⟩ := ih
    obtain ⟨nb, hnb, hib⟩ := ihb
    have hfr := hfresh hR' hS hΓ hf
    refine ⟨.exE n γ (name Γ.length) (δ.map fun _ => name (Γ.length + 1)) nb, ?_, ?_⟩
    · have hne : name (Γ.length + 1) ≠ name Γ.length := fun h => by
        have := hname _ _ h
        omega
      cases δ with
      | none =>
        simp only [Option.map_none, Option.toList_none, List.nil_append, toCtx] at hnb
        simp only [mkQ] at hn hfr
        simp [check, req, hn, Item.asQ, hfr, lookup_toCtx_ge hname (Nat.le_refl _), ctxExE, hnb,
          hE, bind, Except.bind]
      | some δ =>
        simp only [Option.map_some, Option.toList_some, List.singleton_append, toCtx,
          List.length_cons] at hnb
        simp only [mkQ] at hn hfr
        have hc : ∀ i ∈ some (name (Γ.length + 1)),
            (toCtx name B Γ).lookup i = none ∧ ¬i = name Γ.length := by
          intro i hi; cases hi; exact ⟨lookup_toCtx_ge hname (Nat.le_succ _), hne⟩
        simp [check, req, hn, Item.asQ, hfr, lookup_toCtx_ge hname (Nat.le_refl _), ctxExE, hnb,
          hE, bind, Except.bind]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [intro_exE]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hi a ha
      · exact hib a ha
  | @efq S Γ A he hA _ ih =>
    obtain ⟨n, hn, hi⟩ := ih
    refine ⟨.efq n A, ?_, ?_⟩
    · rw [hm he] at hn ⊢
      simp [check, req, hn, bind, Except.bind]
    · rw [intro_efq]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hA
      · exact hi a ha

/-- **`NJ_min` and `NJ` in the checker**, from no assumption: under the mode precondition,
`verify` accepts the simulated derivation. -/
theorem nj_verify {env : Env N} {efq : Bool} {R : List N} {A : Item N} (d : NJ env efq R [] [] A)
    {name : Nat → N} (hname : ∀ i j, name i = name j → i = j) {B : N} (hB : env.declared B)
    (hBB : env.refines B B) (hmeet : env.meet B B = .overlap B)
    (hR : ∀ h, env.stateHandle h → h ∈ R) {m : Mode} (hm : efq = true → m = .int)
    (hpre : m = .core ∨ (env.monotone ∧ env.collisionFree)) :
    ∃ n, verify env m n = .ok ⟨B, .pos, A, [], []⟩ := by
  obtain ⟨n, hn, hi⟩ := nj_simulation d hname hB hBB hmeet hR hm
  refine ⟨n, ?_⟩
  have h₁ : ∀ a ∈ n.introduced, ∀ d ∈ a.boundaries, env.declared d = true := hi
  simp only [verify, req, ite_eq_left_of_eq_true _ _ (eq_true h₁),
    ite_eq_left_of_eq_true _ _ (eq_true hpre)]
  exact hn

end ULFormal.ND
