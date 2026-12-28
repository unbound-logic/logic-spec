import ULFormal.ND.Derives
import ULFormal.Pi.Cover

/-!
# Every derivation the proof checker accepts is chained

The Lean proof of MT-4 takes `State.ThmChained` as a condition of a valid `Σ`, which `checkState`
checks (`checkState_chained`): each premise of a recorded theorem lies on a boundary that the
theorem's boundary reaches by the boundary moves of the proof checker, read from the conclusion,
through the covers the theorem names (`Climb`). This module proves, over the model of the proof
checker in `ND/Check.lean`, that every derivation the checker accepts meets it.

* `Env.Reads env A`: the `Env` the checker reads from `Σ` reads the boundary algebra `A` of
  `ULFormal.Pi`: its declared boundaries lie in `𝔅(Σ)`, and its refinements and known meets are
  among those of `A`. The moves through a meet also need two laws of item 4 that `BoundaryAlgebra` does not
  state, taken as hypotheses as MT-4 and MT-5 take them: `MeetIn` (the meet of a known overlap lies in
  `𝔅(Σ)`, which `evalPi` checks) and `MeetBelow` (it refines both boundaries).
* `check_chained`: a derivation `check` accepts concludes on a boundary of `𝔅(Σ)`; each ground it
  requires lies on a boundary that its conclusion's boundary reaches by `Climb` through the covers
  the derivation uses (`Proof.covers`); and each base identifier it names is listed by the `Live`
  grounds of one of those grounds. Read from conclusion to premises, Weaken-Boundary and the meets of
  Implies-Elim, And-Intro and Equiv-Subst move up to a boundary the current one refines, Cover-Glue
  and Or-Cover-Intro move into a cell of the cover they use, and every other rule keeps its boundary.
  `verify_chained` and `admitDerivation_chained` are its forms for `verify` and `admitDerivation`.
* `recorded_chained`: a theorem recorded from a derivation `admitDerivation` admits is chained,
  when the base observations it names are those the derivation's base identifiers name, each a
  `Live` entry only on its own slot (`BasesNamed`). It reads the record's lists by membership
  only (`Climb.covs_sub`), so it holds of the kernel's record, which de-duplicates and sorts them,
  as of `recordOf`, which copies the model's lists (`recordOf_chained`).
* `Climb.mono`: a climb stays one in an algebra that keeps the boundaries of the first and the
  refinements among them (`BoundaryAlgebra.Keeps`), so a theorem admitted at an earlier stage stays
  chained; `State.thmChained_of_admitted`: a state whose recorded theorems were all so admitted
  (`RecordedTheorem.Admitted`) meets `State.ThmChained`.

That `check` and `admitDerivation` decide as the kernel does is tested by the derivations suite of
`test/formal/lean-pi.ts`, not proved. `Env.Reads` and `BasesNamed` are readings of the kernel,
not proved: the comparison reads the `Env` and the algebra from one boundary system, and the kernel
emits a base entry only at its observation's boundary (`src/engine.ts`) and gives a base identifier
to one observation for the life of the inquiry. `test/theorem-chained.test.ts` checks the chaining
they yield on the theorems the kernel records. That the algebra of a later stage keeps the earlier
ones is a reading of `src/boundary.ts`, where no edit removes a boundary, a refinement or a
registered meet, and of `src/engine.ts`, which refuses a boundary system that `restore` put back to
a state that is neither the one it read nor made from it (MT-4).
-/

namespace ULFormal.Pi

variable {N : Type}

/-- Climbs compose. -/
theorem Climb.trans {A : BoundaryAlgebra N} {covs : List (N × List N)} {c d e : N}
    (h₁ : Climb A covs c d) (h₂ : Climb A covs d e) : Climb A covs c e := by
  induction h₂ with
  | refl => exact h₁
  | up _ he hr ih => exact .up ih he hr
  | cell _ hcv hc he ih => exact .cell ih hcv hc he

/-- `A` keeps the boundaries of `A₀` and the refinements among them. -/
def BoundaryAlgebra.Keeps (A A₀ : BoundaryAlgebra N) : Prop :=
  (∀ b ∈ A₀.bounds, b ∈ A.bounds) ∧
    ∀ b ∈ A₀.bounds, ∀ b' ∈ A₀.bounds, A₀.refines b b' = true → A.refines b b' = true

/-- **A climb survives a larger algebra.** A climb from a boundary of `𝔅(Σ₀)` in `A₀` is one in
every algebra that keeps the boundaries of `A₀` and the refinements among them. -/
theorem Climb.mono {A A₀ : BoundaryAlgebra N} {covs : List (N × List N)} {c e : N}
    (hk : A.Keeps A₀) (hc : c ∈ A₀.bounds) (h : Climb A₀ covs c e) : Climb A covs c e := by
  induction h with
  | refl => exact .refl
  | up hd he hr ih => exact .up ih (hk.1 _ he) (hk.2 _ (hd.mem hc) _ he hr)
  | cell _ hcv hcell he ih => exact .cell ih hcv hcell (hk.1 _ he)

/-- **A climb reads its covers by membership.** A climb through `covs` is one through every list
`covs'` that holds, for each cover `(d, cells)` of `covs`, a cover of `d` whose cells include
`cells`: the order and repetition of covers and of their cells do not count. -/
theorem Climb.covs_sub {A : BoundaryAlgebra N} {covs covs' : List (N × List N)} {c e : N}
    (hs : ∀ cv ∈ covs, ∃ cs, (cv.1, cs) ∈ covs' ∧ ∀ x ∈ cv.2, x ∈ cs)
    (h : Climb A covs c e) : Climb A covs' c e := by
  induction h with
  | refl => exact .refl
  | up _ he hr ih => exact .up ih he hr
  | cell _ hcv hcell he ih =>
    obtain ⟨cs, hcs, hsub⟩ := hs _ hcv
    exact .cell ih hcs (hsub _ hcell) he

end ULFormal.Pi

namespace ULFormal.ND

open ULFormal.Pi

variable {N : Type}

/-! ## The covers of a derivation, node by node -/

section Covers

variable (b id t dom eig γ : N) (a l r : Item N) (d e f : Proof N) (side : Side) (dir : Dir)
  (pos : Option Nat)

theorem covers_weaken : (Proof.weaken d t).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_impI : (Proof.impI b id a d).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_impE : (Proof.impE d e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_andI : (Proof.andI d e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_andE : (Proof.andE d side).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_orI : (Proof.orI d side a).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_orCover : (Proof.orCover b l r d).covers = (b, d.cells) :: d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_orE : (Proof.orE d id e γ f).covers = d.covers ++ e.covers ++ f.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_glue : (Proof.glue b a d).covers = (b, d.cells) :: d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_allI (δ : Option (Item N)) (cid : Option N) :
    (Proof.allI b dom eig a δ cid d).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_allE : (Proof.allE d t).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_allEC : (Proof.allEC d t e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_exI (δ : Option (Item N)) : (Proof.exI t dom a δ d).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_exIC (δ : Option (Item N)) :
    (Proof.exIC t dom a δ d e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_exE (cid : Option N) : (Proof.exE d γ id cid e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_flipI : (Proof.flipI d).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_flipE : (Proof.flipE d).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_eqSubst : (Proof.eqSubst d e dir pos).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]
theorem covers_efq : (Proof.efq d a).covers = d.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere]
theorem covers_ccons : (Proof.ccons b d e).covers = d.covers ++ e.covers := by
  simp [Proof.covers, Proof.nodes, Proof.coverHere, List.flatMap_append]

end Covers

theorem covs_left {α : Type} {l₁ l₂ covs : List α} (h : ∀ x ∈ l₁ ++ l₂, x ∈ covs) :
    ∀ x ∈ l₁, x ∈ covs := fun x hx => h x (List.mem_append_left _ hx)

theorem covs_right {α : Type} {l₁ l₂ covs : List α} (h : ∀ x ∈ l₁ ++ l₂, x ∈ covs) :
    ∀ x ∈ l₂, x ∈ covs := fun x hx => h x (List.mem_append_right _ hx)

/-! ## The conditions -/

/-- **The checker's `Env` reads the boundary algebra `A`.** Its declared boundaries
(`isDefinedNonEmptyBoundary`) lie in `𝔅(Σ)`, its refinement is that of `A`, and a meet it reports
known (`meetStatus`) is that of `A`. The kernel reads both from one boundary system. -/
structure Env.Reads (env : Env N) (A : BoundaryAlgebra N) : Prop where
  declared : ∀ b, env.declared b = true → b ∈ A.bounds
  refines : ∀ b b', env.refines b b' = true → A.refines b b' = true
  meet : ∀ b₁ b₂ mb, env.meet b₁ b₂ = .overlap mb → A.meet b₁ b₂ = .overlap mb

/-- Each base identifier in `ids` is listed by the `Live` grounds of one of the grounds `gs`. -/
def IdsLive (env : Env N) (ids : List N) (gs : List (Ground N)) : Prop :=
  ∀ i ∈ ids, ∃ g ∈ gs, ∃ bs, env.live g.b g.p g.item = some bs ∧ i ∈ bs

/-- What `check_chained` proves of the conclusion `c` of an accepted derivation, its climbs going
through the covers `covs`. -/
def ChainedConcl (env : Env N) (A : BoundaryAlgebra N) (covs : List (N × List N)) (c : Concl N) :
    Prop :=
  c.b ∈ A.bounds ∧ (∀ g ∈ c.grounds, Climb A covs c.b g.b) ∧ IdsLive env c.ids c.grounds

section Helpers

variable {env : Env N} {A : BoundaryAlgebra N} {covs : List (N × List N)}

theorem IdsLive.append {ids₁ ids₂ : List N} {gs₁ gs₂ : List (Ground N)}
    (h₁ : IdsLive env ids₁ gs₁) (h₂ : IdsLive env ids₂ gs₂) :
    IdsLive env (ids₁ ++ ids₂) (gs₁ ++ gs₂) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨g, hg, rest⟩ := h₁ i hi
    exact ⟨g, List.mem_append_left _ hg, rest⟩
  · obtain ⟨g, hg, rest⟩ := h₂ i hi
    exact ⟨g, List.mem_append_right _ hg, rest⟩

/-- A conclusion with no ground and no base identifier, on a boundary of `𝔅(Σ)`. -/
theorem chained_nil {b : N} {p : Pol} {a : Item N} (hb : b ∈ A.bounds) :
    ChainedConcl env A covs ⟨b, p, a, [], []⟩ :=
  ⟨hb, fun _ hg => by simp at hg, fun _ hi => by simp at hi⟩

/-- A rule that keeps the boundary, the grounds and the base identifiers of its premise. -/
theorem chained_same {r c : Concl N} (h : ChainedConcl env A covs r) (hb : c.b = r.b)
    (hg : c.grounds = r.grounds) (hi : c.ids = r.ids) : ChainedConcl env A covs c := by
  unfold ChainedConcl
  rw [hb, hg, hi]
  exact h

/-- A rule with two premises on its own boundary. -/
theorem chained_append {r₁ r₂ c : Concl N} (h₁ : ChainedConcl env A covs r₁)
    (h₂ : ChainedConcl env A covs r₂) (hb : r₂.b = r₁.b) (hc : c.b = r₁.b)
    (hg : c.grounds = r₁.grounds ++ r₂.grounds) (hi : c.ids = r₁.ids ++ r₂.ids) :
    ChainedConcl env A covs c := by
  unfold ChainedConcl
  rw [hc, hg, hi]
  refine ⟨h₁.1, fun g hg' => ?_, h₁.2.2.append h₂.2.2⟩
  rcases List.mem_append.mp hg' with hg' | hg'
  · exact h₁.2.1 g hg'
  · rw [← hb]
    exact h₂.2.1 g hg'

/-- A rule that concludes on the meet of the boundaries of its two premises: the meet lies in
`𝔅(Σ)` (`MeetIn`) and refines both (`MeetBelow`), so one move up reaches each premise. -/
theorem chained_meet (hr : env.Reads A) (hin : A.MeetIn) (hbelow : A.MeetBelow)
    {r₁ r₂ c : Concl N} {mb : N} (h₁ : ChainedConcl env A covs r₁)
    (h₂ : ChainedConcl env A covs r₂) (hm : env.meet r₁.b r₂.b = .overlap mb) (hc : c.b = mb)
    (hg : c.grounds = r₁.grounds ++ r₂.grounds) (hi : c.ids = r₁.ids ++ r₂.ids) :
    ChainedConcl env A covs c := by
  have hm' := hr.meet _ _ _ hm
  have ⟨hl, hr'⟩ := hbelow _ h₁.1 _ h₂.1 _ hm'
  unfold ChainedConcl
  rw [hc, hg, hi]
  refine ⟨hin _ h₁.1 _ h₂.1 _ hm', fun g hg' => ?_, h₁.2.2.append h₂.2.2⟩
  rcases List.mem_append.mp hg' with hg' | hg'
  · exact (Climb.up .refl h₁.1 hl).trans (h₁.2.1 g hg')
  · exact (Climb.up .refl h₂.1 hr').trans (h₂.2.1 g hg')

/-- A cover rule: one move into a cell of the cover reaches the boundary of each cell. -/
theorem chained_cover {b : N} {cs ids : List N} {gs : List (Ground N)} {c : Concl N}
    (hb : b ∈ A.bounds) (hcv : (b, cs) ∈ covs) (hcs : ∀ x ∈ cs, x ∈ A.bounds)
    (hg : ∀ g ∈ gs, ∃ x ∈ cs, Climb A covs x g.b) (hids : IdsLive env ids gs) (hc : c.b = b)
    (hcg : c.grounds = gs) (hci : c.ids = ids) : ChainedConcl env A covs c := by
  unfold ChainedConcl
  rw [hc, hcg, hci]
  refine ⟨hb, fun g hg' => ?_, hids⟩
  obtain ⟨x, hx, hcl⟩ := hg g hg'
  exact (Climb.cell .refl hcv hx (hcs x hx)).trans hcl

end Helpers

variable [DecidableEq N] [Ord N]

/-- Both cell specifications ask each cell's derivation to conclude on the cell. -/
theorem CellSpec.good_b {spec : CellSpec N} {c : N} {x : Concl N} {ag : Option Pol}
    (h : spec.good c x ag = true) : x.b = c := by
  cases spec with
  | or l r =>
    simp only [CellSpec.good, decide_eq_true_eq] at h
    exact h.2.1
  | glue a =>
    simp only [CellSpec.good, decide_eq_true_eq] at h
    exact h.1

/-! ## Every accepted derivation is chained -/

/-- `check_chained`, and for the cells of a cover rule: each ground the cells require is reached by
a climb from one of the cells. The climbs go through any list of covers that holds those the
derivation uses. -/
theorem check_chained_cells {env : Env N} {m : Mode} {A : BoundaryAlgebra N} (hr : env.Reads A)
    (hin : A.MeetIn) (hbelow : A.MeetBelow) (n : Proof N) :
    (∀ Γ E c covs, (∀ x ∈ n.covers, x ∈ covs) → check env m Γ E n = .ok c →
      ChainedConcl env A covs c) ∧
    (∀ Γ E spec ag ids gs ag' covs, (∀ x ∈ n.covers, x ∈ covs) →
      checkCells env m Γ E spec ag n = .ok (ids, gs, ag') →
      (∀ g ∈ gs, ∃ x ∈ n.cells, Climb A covs x g.b) ∧ IdsLive env ids gs) := by
  induction n with
  | liveGround b p a bid =>
    refine ⟨fun Γ E c covs _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, -, h⟩ := h
    split at h
    · simp at h
    · rename_i ids hl
      split at h
      · cases h
        exact ⟨hr.declared _ hb, fun g hg => by rw [List.mem_singleton.mp hg]; exact .refl,
          fun _ hi => by simp at hi⟩
      · simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨hi, rfl⟩ := h
        refine ⟨hr.declared _ hb, fun g hg => by rw [List.mem_singleton.mp hg]; exact .refl, ?_⟩
        intro j hj
        rw [List.mem_singleton.mp hj]
        exact ⟨⟨b, p, a⟩, List.mem_singleton.mpr rfl, ids, hl, hi⟩
  | assume id b =>
    refine ⟨fun Γ E c covs _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact chained_nil (hr.declared _ hb)
  | weaken d to ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_weaken] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hto, r, hrd, hre, rfl⟩ := h
    have hR := ih.1 _ _ _ _ hsub hrd
    exact ⟨hr.declared _ hto,
      fun g hg => (Climb.up .refl hR.1 (hr.refines _ _ hre)).trans (hR.2.1 g hg), hR.2.2⟩
  | impI b id ante body ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_impI] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, -, r, hrd, ⟨-, hrb⟩, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrd) hrb.symm rfl rfl
  | impE dp dc ihp ihc =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_impE] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨rp, hrp, rc, hrc, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex, meetOf_ok, Except.ok.injEq] at h
      obtain ⟨-, mb, hm, rfl⟩ := h
      exact chained_meet hr hin hbelow (ihp.1 _ _ _ _ (covs_left hsub) hrp)
        (ihc.1 _ _ _ _ (covs_right hsub) hrc) hm rfl rfl rfl
  | andI dl dr ihl ihr =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_andI] at hsub
    simp only [check, bind_ok, req_ex, meetOf_ok, Except.ok.injEq] at h
    obtain ⟨rl, hrl, rr, hrr, -, mb, hm, rfl⟩ := h
    exact chained_meet hr hin hbelow (ihl.1 _ _ _ _ (covs_left hsub) hrl)
      (ihr.1 _ _ _ _ (covs_right hsub) hrr) hm rfl rfl rfl
  | andE d side ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_andE] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨r, hrd, -, h⟩ := h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact chained_same (ih.1 _ _ _ _ hsub hrd) rfl rfl rfl
  | orI d side other ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_orI] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨r, hrd, -, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrd) rfl rfl rfl
  | orCover b l r cells ihd =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_orCover] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, hdecl, -, ⟨ids, gs, ag⟩, hcc, h⟩ := h
    simp only at h
    subst h
    obtain ⟨hg, hids⟩ :=
      ihd.2 _ _ _ _ _ _ _ _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hcc
    exact chained_cover (hr.declared _ hb) (hsub _ List.mem_cons_self)
      (fun x hx => hr.declared _ (List.all_eq_true.1 hdecl x hx)) hg hids rfl rfl rfl
  | orE dd lid lb rid rb ihd ihl ihr =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_orE] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨rd, hrd, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨-, rl, hrl, rr, hrr, ⟨-, -, hbl, hbr, -⟩, rfl⟩ := h
      have hD := ihd.1 _ _ _ _ (covs_left (covs_left hsub)) hrd
      have hL := ihl.1 _ _ _ _ (covs_right (covs_left hsub)) hrl
      have hR := ihr.1 _ _ _ _ (covs_right hsub) hrr
      exact chained_append
        (r₁ := ⟨rd.b, .pos, rl.item, rd.ids ++ rl.ids, rd.grounds ++ rl.grounds⟩)
        (chained_append hD hL hbl rfl rfl rfl) hR hbr rfl rfl rfl
  | glue b a cells ihd =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_glue] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, hdecl, -, ⟨ids, gs, ag⟩, hcc, h⟩ := h
    simp only at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨hg, hids⟩ :=
        ihd.2 _ _ _ _ _ _ _ _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hcc
      exact chained_cover (hr.declared _ hb) (hsub _ List.mem_cons_self)
        (fun x hx => hr.declared _ (List.all_eq_true.1 hdecl x hx)) hg hids rfl rfl rfl
  | allI b dom eig body δ cid d ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_allI] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨-, -, -, -, r, hrd, ⟨-, hrb, -⟩, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrd) hrb.symm rfl rfl
  | allE du t ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_allE] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨ru, hru, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex] at h
      obtain ⟨-, h⟩ := h
      split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact chained_same (ih.1 _ _ _ _ hsub hru) rfl rfl rfl
  | allEC du t dc ihu ihc =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_allEC] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨ru, hru, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex] at h
      obtain ⟨-, h⟩ := h
      split at h
      · simp at h
      · simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨rc, hrc, ⟨-, hbc, -⟩, rfl⟩ := h
        exact chained_append (ihu.1 _ _ _ _ (covs_left hsub) hru)
          (ihc.1 _ _ _ _ (covs_right hsub) hrc) hbc rfl rfl rfl
  | exI t dom body δ dw ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_exI] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨-, -, -, rw₁, hrw, -, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrw) rfl rfl rfl
  | exIC t dom body δ dw dc ihw ihc =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_exIC] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨-, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨-, rw₁, hrw, -, rc, hrc, ⟨-, hbc, -⟩, rfl⟩ := h
      exact chained_append (ihw.1 _ _ _ _ (covs_left hsub) hrw)
        (ihc.1 _ _ _ _ (covs_right hsub) hrc) hbc rfl rfl rfl
  | exE de γ id cid db ihe ihb =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_exE] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨re, hre, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨-, -, -, -, rb, hrb, ⟨-, hbb⟩, -, -, rfl⟩ := h
      exact chained_append (ihe.1 _ _ _ _ (covs_left hsub) hre)
        (ihb.1 _ _ _ _ (covs_right hsub) hrb) hbb rfl rfl rfl
  | flipI d ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_flipI] at hsub
    simp only [check, bind_ok, Except.ok.injEq] at h
    obtain ⟨r, hrd, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrd) rfl rfl rfl
  | flipE d ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_flipE] at hsub
    simp only [check, bind_ok] at h
    obtain ⟨r, hrd, h⟩ := h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact chained_same (ih.1 _ _ _ _ hsub hrd) rfl rfl rfl
  | eqRefl b t =>
    refine ⟨fun Γ E c covs _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨hb, -, rfl⟩ := h
    exact chained_nil (hr.declared _ hb)
  | eqSubst de dt dir pos ihe iht =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_eqSubst] at hsub
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨re, hre, rt, hrt, -, h⟩ := h
    split at h
    · simp only [bind_ok, req_ex, meetOf_ok] at h
      obtain ⟨mb, hm, -, -, h⟩ := h
      split at h
      · simp at h
      · simp only [bind_ok, req_ex, Except.ok.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact chained_meet hr hin hbelow (ihe.1 _ _ _ _ (covs_left hsub) hre)
          (iht.1 _ _ _ _ (covs_right hsub) hrt) hm rfl rfl rfl
    · simp at h
  | reflI b r =>
    refine ⟨fun Γ E c covs _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    simp only [check, bind_ok, req_ex] at h
    obtain ⟨hb, -, h⟩ := h
    split at h
    · simp at h
    · simp only [bind_ok, req_ex] at h; simp at h
    · simp only [bind_ok, req_ex, Except.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact chained_nil (hr.declared _ hb)
  | efq d target ih =>
    refine ⟨fun Γ E c covs hsub h => ?_, fun _ _ _ _ _ _ _ _ _ h => by simp [checkCells] at h⟩
    rw [covers_efq] at hsub
    simp only [check, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨-, r, hrd, -, rfl⟩ := h
    exact chained_same (ih.1 _ _ _ _ hsub hrd) rfl rfl rfl
  | cnil =>
    refine ⟨fun _ _ _ _ _ h => by simp [check] at h, fun _ _ _ _ _ _ _ _ _ h => ?_⟩
    simp only [checkCells, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨fun _ hg => by simp at hg, fun _ hi => by simp at hi⟩
  | ccons cell d rest ihd ihr =>
    refine ⟨fun _ _ _ _ _ h => by simp [check] at h,
      fun Γ E spec ag ids gs ag' covs hsub h => ?_⟩
    rw [covers_ccons] at hsub
    simp only [checkCells, bind_ok, req_ex, Except.ok.injEq] at h
    obtain ⟨x, hx, hgood, ⟨ids', gs', ag''⟩, hcc, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    have hX := ihd.1 _ _ _ _ (covs_left hsub) hx
    obtain ⟨hg, hids⟩ := ihr.2 _ _ _ _ _ _ _ _ (covs_right hsub) hcc
    refine ⟨fun g hg' => ?_, hX.2.2.append hids⟩
    rcases List.mem_append.mp hg' with hg' | hg'
    · refine ⟨cell, List.mem_cons_self, ?_⟩
      rw [← CellSpec.good_b hgood]
      exact hX.2.1 g hg'
    · obtain ⟨y, hy, hcl⟩ := hg g hg'
      exact ⟨y, List.mem_cons_of_mem _ hy, hcl⟩

/-- **Every derivation the proof checker accepts is chained.** When the checker's `Env` reads the
boundary algebra `A`, whose known meets lie in `𝔅(Σ)` and refine both boundaries, a derivation that
`check` accepts concludes on a boundary of `𝔅(Σ)`; each ground it requires lies on a boundary its
conclusion's boundary reaches by `Climb` through the covers the derivation uses; and each base
identifier it names is listed by the `Live` grounds of one of those grounds. -/
theorem check_chained {env : Env N} {A : BoundaryAlgebra N} (hr : env.Reads A) (hin : A.MeetIn)
    (hbelow : A.MeetBelow) {m : Mode} {Γ : Ctx N} {E : Scope N} {n : Proof N} {c : Concl N}
    (h : check env m Γ E n = .ok c) :
    c.b ∈ A.bounds ∧ (∀ g ∈ c.grounds, Climb A n.covers c.b g.b) ∧
      ∀ i ∈ c.ids, ∃ g ∈ c.grounds, ∃ ids, env.live g.b g.p g.item = some ids ∧ i ∈ ids :=
  (check_chained_cells hr hin hbelow n).1 Γ E c n.covers (fun _ hx => hx) h

/-- `check_chained` for `verify`. -/
theorem verify_chained {env : Env N} {A : BoundaryAlgebra N} (hr : env.Reads A) (hin : A.MeetIn)
    (hbelow : A.MeetBelow) {m : Mode} {n : Proof N} {c : Concl N} (h : verify env m n = .ok c) :
    c.b ∈ A.bounds ∧ (∀ g ∈ c.grounds, Climb A n.covers c.b g.b) ∧
      ∀ i ∈ c.ids, ∃ g ∈ c.grounds, ∃ ids, env.live g.b g.p g.item = some ids ∧ i ∈ ids := by
  simp only [verify, bind_ok, req_ex] at h
  exact check_chained hr hin hbelow h.2.2

/-- `check_chained` for `admitDerivation`, which admits only what `verify` accepts. -/
theorem admitDerivation_chained {env : Env N} {A : BoundaryAlgebra N} (hr : env.Reads A)
    (hin : A.MeetIn) (hbelow : A.MeetBelow) {m : Mode} {n : Proof N} {c : Concl N}
    (h : admitDerivation env m n = .ok c) :
    c.b ∈ A.bounds ∧ (∀ g ∈ c.grounds, Climb A n.covers c.b g.b) ∧
      ∀ i ∈ c.ids, ∃ g ∈ c.grounds, ∃ ids, env.live g.b g.p g.item = some ids ∧ i ∈ ids := by
  simp only [admitDerivation, bind_ok, req_ex, Except.ok.injEq] at h
  obtain ⟨c', hv, -, -, -, rfl⟩ := h
  exact verify_chained hr hin hbelow hv

/-! ## The recorded theorem -/

/-- The reflections and the identities that a derivation introduces (`introducedGrounds`), under the
assumptions `Γ` and the variables `E` in scope: a reflection with the polarity of the value it has, and
the identity of a term. The identity of a variable in scope names the domain of that variable, and stands
for one identity for each handle there. The kernel collects them while it checks, so under `∨E` and `∃E` the
assumptions, and the domain of the variable of `∃E`, are those of the item that the first premise concludes. -/
def Proof.introducedGrounds (env : Env N) (m : Mode) (Γ : Ctx N) (E : Scope N) :
    Proof N → List (Introduced N)
  | .liveGround .. | .assume .. | .cnil => []
  | .weaken d _ | .andE d _ | .orI d _ _ | .orCover _ _ _ d | .glue _ _ d | .allE d _ | .exI _ _ _ _ d
  | .flipI d | .flipE d | .efq d _ => d.introducedGrounds env m Γ E
  | .impE d e | .andI d e | .allEC d _ e | .exIC _ _ _ _ d e | .eqSubst d e _ _ | .ccons _ d e =>
    d.introducedGrounds env m Γ E ++ e.introducedGrounds env m Γ E
  | .impI b id ante d => d.introducedGrounds env m ((id, (b, ante)) :: Γ) E
  | .allI b dom eig _ δ cid d => d.introducedGrounds env m (ctxAllI Γ b eig δ cid) ((eig, dom) :: E)
  | .orE d lid l rid r =>
    d.introducedGrounds env m Γ E ++
      match (check env m Γ E d).toOption.bind fun c => c.item.asOr.map fun o => (c.b, o) with
      | none => []
      | some (b, a, c) => l.introducedGrounds env m ((lid, (b, a)) :: Γ) E ++
          r.introducedGrounds env m ((rid, (b, c)) :: Γ) E
  | .exE d γ id cid e =>
    d.introducedGrounds env m Γ E ++
      match (check env m Γ E d).toOption.bind fun c => (c.item.asQ .ex).map fun q => (c.b, q) with
      | none => []
      | some (b, dom, body, δ) => e.introducedGrounds env m (ctxExE Γ b γ id body δ cid) ((γ, dom) :: E)
  | .eqRefl b t =>
    match E.lookup t with
    | some dom => [.over b dom]
    | none => [.ground ⟨b, .pos, .equiv b (.fvar t) (.fvar t)⟩]
  | .reflI b r =>
    match env.refl r with
    | .value h => [.ground ⟨b, if h then .pos else .neg, r⟩]
    | _ => []

/-- The theorem the kernel's `recordTheorem` records from a derivation `n` admitted against `env` in mode
`m` with conclusion `c` (`admitVerifiedDerivation`), up to the order and repetition of its lists: its
judgment, the base observations `bases` it names, the grounds it requires, the covers the derivation
uses, and the reflections and the identities it introduces, each list as the model gives it. The kernel
de-duplicates the grounds, the base identifiers and what is introduced, and sorts and de-duplicates the
covers and the cells of each; `recorded_chained` and `RecordedTheorem.Admitted` read the lists by
membership, so they cover both forms, and neither reads what is introduced (`RecordedTheorem.own`). -/
def recordOf (env : Env N) (m : Mode) (c : Concl N) (n : Proof N) (bases : List (Observation N)) :
    RecordedTheorem N :=
  ⟨c.b, c.p, c.item, bases, c.grounds.map fun g => ⟨g.b, g.p, g.item⟩, n.covers,
    n.introducedGrounds env m [] []⟩

/-- The base observations `bases` a theorem names are those that the base identifiers of the
derivation name, `ident` giving the identifier by which the checker names an observation, and each
lies on the boundary of every slot whose `Live` grounds list its identifier: a base observation is a
`Live` entry only on its own slot. -/
def BasesNamed (env : Env N) (ident : Nat → N) (c : Concl N) (bases : List (Observation N)) :
    Prop :=
  ∀ o ∈ bases, ident o.id ∈ c.ids ∧
    ∀ b p a ids, env.live b p a = some ids → ident o.id ∈ ids → o.b = b

/-- **A theorem recorded from an admitted derivation is chained, whatever the order and repetition
of its lists.** A recorded theorem `t` on the boundary of the conclusion of an admitted derivation,
naming the base observations of `BasesNamed`, each of whose grounds lies on the boundary of a
ground the derivation requires, and naming, for each cover the derivation uses, a cover of the same
boundary with at least its cells, is chained: each premise of its rule, the record of a base
observation it names or a ground it requires, lies on a boundary that its boundary reaches by
`Climb` through the covers it names. -/
theorem recorded_chained {env : Env N} {A : BoundaryAlgebra N} (hr : env.Reads A)
    (hin : A.MeetIn) (hbelow : A.MeetBelow) {m : Mode} {n : Proof N} {c : Concl N}
    {ident : Nat → N} {t : RecordedTheorem N} (h : admitDerivation env m n = .ok c)
    (hb : BasesNamed env ident c t.bases) (htb : t.b = c.b)
    (hgr : ∀ g ∈ t.grounds, ∃ g' ∈ c.grounds, g.b = g'.b)
    (hcv : ∀ cv ∈ n.covers, ∃ cs, (cv.1, cs) ∈ t.covers ∧ ∀ x ∈ cv.2, x ∈ cs) :
    ∀ pr ∈ t.prems, Climb A t.covers t.b pr.b := by
  obtain ⟨-, hg, hids⟩ := admitDerivation_chained hr hin hbelow h
  intro pr hpr
  rw [htb]
  refine Climb.covs_sub hcv ?_
  rcases List.mem_append.mp hpr with hpr | hpr
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hpr
    obtain ⟨hoi, hol⟩ := hb o ho
    obtain ⟨g, hgm, ids, hl, hi⟩ := hids _ hoi
    show Climb A n.covers c.b o.b
    rw [hol _ _ _ _ hl hi]
    exact hg g hgm
  · obtain ⟨g, hgt, rfl⟩ := List.mem_map.mp hpr
    obtain ⟨g', hg', hgb⟩ := hgr g hgt
    show Climb A n.covers c.b g.b
    rw [hgb]
    exact hg g' hg'

/-- Each ground of `recordOf` lies on the boundary of a ground of the conclusion. -/
theorem recordOf_grounds {env : Env N} {m : Mode} {c : Concl N} {n : Proof N}
    {bases : List (Observation N)} :
    ∀ g ∈ (recordOf env m c n bases).grounds, ∃ g' ∈ c.grounds, g.b = g'.b := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact ⟨g', hg', rfl⟩

/-- `recordOf` names each cover the derivation uses. -/
theorem recordOf_covers {env : Env N} {m : Mode} {c : Concl N} {n : Proof N}
    {bases : List (Observation N)} :
    ∀ cv ∈ n.covers, ∃ cs, (cv.1, cs) ∈ (recordOf env m c n bases).covers ∧ ∀ x ∈ cv.2, x ∈ cs :=
  fun cv hcv => ⟨cv.2, hcv, fun _ hx => hx⟩

/-- **The theorem `recordOf` gives from an admitted derivation is chained.** -/
theorem recordOf_chained {env : Env N} {A : BoundaryAlgebra N} (hr : env.Reads A)
    (hin : A.MeetIn) (hbelow : A.MeetBelow) {m : Mode} {n : Proof N} {c : Concl N}
    {ident : Nat → N} {bases : List (Observation N)} (h : admitDerivation env m n = .ok c)
    (hb : BasesNamed env ident c bases) :
    ∀ pr ∈ (recordOf env m c n bases).prems,
      Climb A (recordOf env m c n bases).covers (recordOf env m c n bases).b pr.b :=
  recorded_chained hr hin hbelow h hb rfl recordOf_grounds recordOf_covers

end ULFormal.ND

namespace ULFormal.Pi

open ULFormal.ND

variable {N : Type} [DecidableEq N] [Ord N]

/-- The recorded theorem `t` was recorded from a derivation that the model of the proof checker
admits against an `Env` that reads the boundary algebra `A₀` of its stage: it lies on the
boundary of the derivation's conclusion, names the base observations of `BasesNamed`, each of its
grounds lies on the boundary of a ground the derivation requires, and it names, for each cover the
derivation uses, a cover of the same boundary with at least its cells. It reads only what
`State.ThmChained` reads, by membership, so it holds of the kernel's record, whose lists are
de-duplicated and sorted, as of `recordOf`'s (`recordOf_admitted`). -/
def RecordedTheorem.Admitted (A₀ : BoundaryAlgebra N) (t : RecordedTheorem N) : Prop :=
  ∃ (env : Env N) (m : Mode) (n : Proof N) (c : Concl N) (ident : Nat → N),
    env.Reads A₀ ∧ admitDerivation env m n = .ok c ∧ BasesNamed env ident c t.bases ∧
      t.b = c.b ∧ (∀ g ∈ t.grounds, ∃ g' ∈ c.grounds, g.b = g'.b) ∧
      ∀ cv ∈ n.covers, ∃ cs, (cv.1, cs) ∈ t.covers ∧ ∀ x ∈ cv.2, x ∈ cs

/-- The theorem `recordOf` gives from an admitted derivation is admitted. -/
theorem recordOf_admitted {A₀ : BoundaryAlgebra N} {env : Env N} {m : Mode} {n : Proof N}
    {c : Concl N} {ident : Nat → N} {bases : List (Observation N)} (hr : env.Reads A₀)
    (h : admitDerivation env m n = .ok c) (hb : BasesNamed env ident c bases) :
    (recordOf env m c n bases).Admitted A₀ :=
  ⟨env, m, n, c, ident, hr, h, hb, rfl, recordOf_grounds, recordOf_covers⟩

/-- **`State.ThmChained` holds of admitted theorems.** A state each of whose recorded theorems was
admitted against an algebra whose known meets lie in it and refine both boundaries, and whose
boundaries and refinements the state's algebra keeps, meets `State.ThmChained`, the condition of a
valid `Σ` that MT-4 takes as a hypothesis and `checkState` checks (`checkState_chained`). -/
theorem State.thmChained_of_admitted {σ : State N}
    (h : ∀ t ∈ σ.theorems, ∃ A₀ : BoundaryAlgebra N,
      A₀.MeetIn ∧ A₀.MeetBelow ∧ t.Admitted A₀ ∧ σ.alg.Keeps A₀) :
    σ.ThmChained := by
  intro t ht pr hpr
  obtain ⟨A₀, hin, hbelow, ⟨env, m, n, c, ident, hr, hadm, hb, htb, hgr, hcv⟩, hk⟩ := h t ht
  have hc : t.b ∈ A₀.bounds := by rw [htb]; exact (admitDerivation_chained hr hin hbelow hadm).1
  exact Climb.mono hk hc (recorded_chained hr hin hbelow hadm hb htb hgr hcv pr hpr)

end ULFormal.Pi
