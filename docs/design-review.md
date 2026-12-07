---
title: Logic Specification Design Review Ledger
status: active
date: 2026-11-25
---

# Design Review Ledger

This register tracks foundational design questions, inherited-assumption audits, and architectural decisions for `unbound-logic/logic-spec`. It is governed by [AGENTS.md](../AGENTS.md) and cross-referenced with [docs/glossary.md](glossary.md).

## Status & Entry Rules

Statuses:
- `open` — problem identified; no resolution ratified yet (`[Exploratory]`).
- `proposed` — candidate resolution drafted and under Socratic / Anti-Triviality stress-testing (`[Exploratory]`).
- `decided` — `[Decided]` by the maintainer, awaiting formal specification in `spec/`.
- `done` — incorporated into ratified `spec/` documents (must name the specification citation and commit).
- `superseded` — replaced by a later entry (must name its successor).

Rules for `decided` entries:
1. **Explicit Date & Ratification**: Record the ratification as `**Decided (Norman, YYYY-MM-DD).**`.
2. **Anti-Triviality & Rejected Alternatives**: State what the choice permits, what it excludes, and which alternatives were rejected and why.
3. **Falsifiable Reopening Condition (`Reopen if:`)**: Every `decided` entry ends with `**Reopen if:**` naming a concrete logical, structural, or epistemic failure condition (e.g., a counterexample, a Curry-style triviality derivation, collapse into an inherited default, or inability to recover a declared boundary case)—never a vague preference.

## 1. Epistemic Foundation & Scope (Layer 8)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `zetetic-friction-source` | Under a zetetic (Greek *zētētikos*, inquiry-driven) stance that defaults neither to Platonism (a static, mind-independent realm of abstract objects) nor to pure formalism (arbitrary symbol manipulation), what supplies the resistance ("friction") that distinguishes valid moves from arbitrary noise? | **Decided (Norman, 2026-11-25).** Adopt coupled two-axis friction: (1) **Structural Constraint Friction**—invariants of distinction, compatibility, and exclusion that rule out jointly unrealizable configurations without positing Platonic objects; coupled with (2) **Situated Inquiry Friction**—evidential/operational challenge and revision across time for finite, partial inquirers. Permits both strict structural laws and defeasible evidential updates; excludes both arbitrary conventionalism indifferent to clash and timeless deduction severed from partiality and revision. Rejected single-axis alternatives: empirical-only friction (presupposes proto-logical incompatibility to detect clash and under-accounts for formal/counterfactual reasoning), dialogical-only friction (risks social relativism / coherent group delusion), and structural-only friction (risks crypto-Platonism without an anchor for what is constrained). **Reopen if:** Formalizing both axes requires bolting a closed classical deduction engine onto an external belief-revision wrapper with no shared Layer 1 primitives, or the structural axis cannot be stated without presupposing a fixed mind-independent domain of abstract objects. | done: [`core.md`](../spec/core.md) §2 item 7, §3 items 8–10 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `scope-anchor-unified-core` | Should `logic-spec` target exclusively informal/scientific defeasible inquiry, exclusively closed-world formal deduction, or a unified core from which classical and constructive deduction emerge as explicit boundary specializations? | **Decided (Norman, 2026-11-25).** Target a **unified core** whose general regime handles explicit boundaries, partial information, and non-monotonic revision, and whose classical and constructive deductive regimes emerge as explicit boundary-condition specializations (frozen inquiry state `Σ`, single closed boundary `B`, plus No-Gaps and No-Gluts for classical bivalence; No-Gluts and monotone `Σ` for constructive behavior). Excludes ad-hoc dual-engine designs where classical logic is pasted beside an inquiry layer without a derivable specialization path. Rejected narrowing solely to epistemology (weak formal calculability) or solely to closed-world deduction (re-imports Fregean severance from inquiry). **Reopen if:** Deriving classical bivalent consequence under the declared closure conditions (frozen `Σ`, closed `B`, No-Gaps, No-Gluts) requires adding an ad-hoc rule that contradicts or breaks the general core's inference rules. | done: [`core.md`](../spec/core.md) §4 item 13 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `org-charter` | As `unbound-logic` grows beyond `logic-spec`, its design principles are scattered across `AGENTS.md`, this ledger and conversations, so each new repository and collaborator would settle recurring choices anew. A charter proposed from memory showed the risk: it restated the rejected option of [audit-universal-existential-import](design-review.md#audit-universal-existential-import) (empty restricted universals stay `Open`) and cited concepts that no ratified document defines. Should the organization record shared design principles, and in what form? | **Decided (Norman, 2026-11-26).** Adopt the one-page charter v0.1 in `unbound-logic/.github` (`CHARTER.md` at `d5fd80b` there): seven principles (explicit boundaries; situated inquiry with no global view; completeness witnessed, never assumed; evidence reported at its true strength; friction without explosion and revision without escape; idealization with a stated price; specification first with honest projection), each stating what it forbids, a tie-break, its ratified precedents from this ledger and a reopen condition. The principles constrain and audit decisions but do not derive them; a principle without a ratified precedent is not added; changes follow this ledger's process. Each repository's `AGENTS.md` cites the charter and keeps its own guardrails and workflow. *Permits*: consistent tie-breaking across repositories and collaborators, human or AI. *Excludes*: a worldview manifesto, principles written from memory without precedent, and treating the charter as a decision procedure. *Rejected*: a metaphysical mission statement (contradicts the zetetic stance); the proposed draft as written (its uncertainty principle restated the rejected existential-import option, it cited undefined concepts such as atomless regions and an observation operator, and "ontology-first" suggested a Platonist priority); keeping the principles only in each repository's `AGENTS.md` (they would drift apart as repositories multiply). **Reopen if:** a ratified decision cannot be reconciled with any principle, or two repositories ratify conflicting tie-breaks under the same principle. | done: [`AGENTS.md`](../AGENTS.md) §1 (commit "meta: cite the organization charter in AGENTS.md") |

## 2. Primitive Unit & Scope Architecture (Layer 1)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `layer1-dual-polarity` | Classical propositions (`P`) collapse "not yet refuted" and "positively established" into a single binary truth tag (`T`/`F`), implicitly locking in Excluded Middle and Double Negation Elimination. What should the ground-floor polarity of an evaluable item `A` be? | **Decided (Norman, 2026-11-25).** Adopt two irreducible ground-floor polarities for an evaluable item `A`: **Witness / Grounding (`+`)** (an explicit positive basis, construction, or evidence supporting `A`) and **Exclusion / Refutation (`-`)** (an explicit obstruction, incompatibility, or counterexample ruling out `A`). The four statuses—`Open` (neither), `Grounded` (`+` only), `Excluded` (`-` only), and `Collision` (both `+` and `-`)—are derived from the presence or absence of these two polarities rather than posited as primitive truth values. Acknowledges historical kinship with bilateralism, Belnap-Dunn FDE, and Nelson's N4; differentiation comes from combining dual polarity with [`layer1-scope-factorization`](design-review.md#layer1-scope-factorization) and [`layer1-collision-quarantine`](design-review.md#layer1-collision-quarantine). Rejected single-polarity assertion (erases the zetetic gap between open and grounded), exclusion-only primitives (risk smuggling existence via double negation), and pure update-only primitives without content polarity (risk collapsing into a state machine lacking cross-state invariants). **Reopen if:** Either polarity proves strictly definable from the other without reintroducing double-negation collapse (`¬¬A → A`), or dual polarity cannot support an implication connective without either Curry-style triviality or loss of valid chaining over uncontested claims. | done: [`core.md`](../spec/core.md) §3 item 8 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `layer1-scope-factorization` | Treating scope as an unstructured context tag `C` risks either fragmentation (every claim carries a private `C`, so nothing ever collides) or silently disguising classical premise sets `Γ`. How should scope be structured? | **Decided (Norman, 2026-11-25).** Factor scope into two orthogonal dimensions: **Domain Boundary (`B`)** (the explicit regime and conditions under which a claim applies, allowing disjoint regimes to coexist without conflict) and **Inquiry State (`Σ`)** (the situated evidential/commitment state that evolves non-monotonically over time via dynamic updates). Genuine conflict occurs only when `+` and `-` arise for the same item `A` over overlapping/compatible boundaries `B` within an inquiry state `Σ`. Rejected a single unfactored scope `C` because it conflates disjoint applicability regimes (no revision required) with new counter-evidence inside an overlapping regime (revision required). **Reopen if:** Boundary composition (`B₁ ⊕ B₂`) cannot be formalized without either collapsing `B` back into an unstructured classical premise set `Γ` or allowing arbitrary ad-hoc boundary splitting that lets any claim evade refutation. | done: [`core.md`](../spec/core.md) §2 items 4, 7 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `layer1-collision-quarantine` | When both `+` and `-` hold for `(B, A)` under overlapping `B` at state `Σ` (`Collision`), classical Explosion (`Ex Falso Quodlibet`) trivializes the whole state, whereas passive paraconsistency leaves `-` toothless. How must the system handle `Collision`? | **Decided (Norman, 2026-11-25).** Reject both global Explosion and passive paraconsistency. Adopt **Inference Quarantine + Revision Obligation**: (1) a collided `(B, A)` loses transmission authority and cannot license downstream inferences while collided; and (2) `Σ` records an explicit unresolved tension that must be discharged by narrowing/splitting `B` or defeating/retracting a conflicting ground. Explicitly accepts that Transitivity (`Cut`) and Monotonicity are scoped/defeasible across collided or revisable grounds, requiring provenance/dependency tracking. Rejected Explosion (fragile under localized empirical/inquiry clashes), passive paraconsistency (fails the Anti-Triviality Test because exclusion imposes no operational cost), and strict immediate non-collision (cannot represent legitimate intermediate states of inquiry holding real conflicting evidence prior to resolution). **Amended when formalized (Norman, 2026-11-25):** Stratified Quarantine (`spec/core.md` §3 item 10, `spec/metatheory.md` `MT-1`) uses a Van Gelder alternating fixpoint over obstruction sets paired with Tarjan source-SCC locking of mutual symmetric conflicts so neither defeated derivations nor symmetric conflict cycles emit downstream ghost collisions. **Reopen if:** Quarantine blocks compositional proof over strictly uncontested chains, or provenance and quarantine propagation cannot be specified without reintroducing global Explosion or uncheckable circularity. | done: [`core.md`](../spec/core.md) §3 item 10 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |

## 3. Boundary Algebra & Structural Consequence (Layer 3)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `layer3-boundary-composition` | What is the formal structure of Domain Boundary `B` (overlap, refinement `B' ⊑ B`, incompatibility), and what anti-immunization constraint prevents arbitrary ad-hoc boundary splitting to dodge refutation? | **Decided (Norman, 2026-11-25).** Treat `B` as a **functional constraint-frame role** (not a separate ontological kind from evaluable items `A`, so a boundary condition in one inquiry can be tested as an item in another) with a meet-semilattice structure: (1) **Refinement (`B' ⊑ B`)** (`B'` is at least as restrictive as `B`); (2) **Overlap / Meet (`B₁ ⊓ B₂`)**, where `+A` on `B₁` and `-A` on `B₂` **must** trigger `Collision` on `B₁ ⊓ B₂` whenever `B₁ ⊓ B₂ ≠ ⊥_B` (disjoint regimes with `B₁ ⊓ B₂ = ⊥_B` coexist without conflict); and (3) **Empty / Impossible Boundary (`⊥_B`)**, which has no realizable domain and **cannot supply a genuine positive Witness (`+`)** (blocking vacuous explosion via impossible boundaries). To counter Popperian ad-hoc boundary splitting, enforce **Non-Erasure Scope-Shrinkage Accounting (M2)**: narrowing `B` to `B'` to re-ground `A` never erases the refutation on `B`; `(B, A)` remains recorded as `Excluded (-)` while `(B', A)` carries explicit narrowing provenance. Explicitly distinguish M2 boundary-narrowing (where the counterexample on `B` remains live) from vertical **Retraction** in `Σ` of a discredited counterexample (e.g., faulty observation), which restores `B` directly without shrinking scope. Content-level non-pointwise splitting admissibility (**M1**, forbidding extensional excision of the counterexample instance alone) is deferred to [`layer5-content-and-coreference`](design-review.md#layer5-content-and-coreference). Rejected unstructured context tags (allow fragmentation to evade collision) and treating `B` as a separate static ontology (prevents putting boundary conditions under scrutiny). **Reopen if:** Meet composition cannot support downward inheritance without collapsing `B` into a classical monotone premise set `Γ`, or M2 plus Layer 5's M1 still permits a systematic stratagem that immunizes arbitrary false generalizations against refutation. | done: [`core.md`](../spec/core.md) §2 items 4, 7, §3 item 9 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `layer3-structural-rules-and-cut` | Under `B × Σ` and [`layer1-collision-quarantine`](design-review.md#layer1-collision-quarantine), which Gentzen structural rules (Reflexivity, scoped `Cut`/Transitivity, Monotonicity/Weakening, Contraction, Exchange) hold strictly, which hold defeasibly, and how does dependency/provenance propagation work when an intermediate node enters `Collision`? | **Decided (Norman, 2026-11-25).** Separate **horizontal** consequence (within a fixed inquiry state `Σ`, across boundaries `B`) from **vertical** evolution (across updates `Σ₀ → Σ₁`): (1) **Reflexivity**: distinguish local ground record (`+`/`-`) from transmission authority; collided items retain records but lose transmission authority. (2) **Monotonicity / Weakening**: strict uncontested grounds inherit downward along compatible non-empty refinements (`B' ⊑ B`, `B' ≠ ⊥_B`), while premise addition that introduces `-` and vertical `Σ` updates are explicitly non-monotonic. (3) **Scoped `Cut` + Well-Founded DAG Provenance**: `Cut` holds strictly along uncontested chains on compatible meets (`B₁ ⊓ B₂ ≠ ⊥_B`), preserving deductive composition; every derived ground carries an **acyclic, well-founded provenance DAG** anchored in base witnesses/exclusions in `Σ` (mutual-support cycles grant zero grounding), so when an intermediate node enters `Collision`, only downstream conclusions lacking an independent uncollided DAG path are automatically quarantined. (4) **Contraction**: retained horizontally for reusable established grounds (placing the Curry Paradox barrier in [`layer4-implication-and-curry-barrier`](design-review.md#layer4-implication-and-curry-barrier)). (5) **Exchange**: holds horizontally within fixed `Σ`; vertical update sequences `Σ₀ → Σ₁ → Σ₂` are non-commutative. (6) **Explosion**: rejected globally in the general core (and holds only vacuously under `No-Gluts` closure in [`scope-anchor-unified-core`](design-review.md#scope-anchor-unified-core)). Rejected bare boolean polarities without provenance (leave ghost conclusions or force Explosion), unconstrained cyclic provenance (allows circular self-grounding to survive Quarantine), and a core-wide contraction-free linear substrate (imposes heavy resource-accounting syntax on reusable inquiry facts). **Reopen if:** Maintaining well-founded DAG provenance makes basic formal derivations intractable or ambiguous under derived connectives, or horizontal Contraction proves incompatible with the Curry barrier chosen in [`layer4-implication-and-curry-barrier`](design-review.md#layer4-implication-and-curry-barrier). | done: [`core.md`](../spec/core.md) §3 items 8, 10–11 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |

## 4. Negation, Implication, Connectives & Self-Reference Barrier (Layer 4)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `layer4-negation-vs-exclusion` | How does ground-floor Exclusion (`-`) relate to object-level Negation (`¬`), implicative vs. pure cancellation negation (Sanskrit *paryudāsa* vs. *prasajya-pratiṣedha*), and material incompatibility (e.g., incompatible properties without an explicit `¬`)? | **Decided (Norman, 2026-11-25).** Disentangle classical univocal `¬` into three distinct operations plus one boundary-constraint mechanism, all feeding cleanly into ground-floor dual polarity without reintroducing Excluded Middle or Explosion: (1) **Strong Polarity Flip (`~A`, akin to Sanskrit *paryudāsa* / strong bilateral negation)**: `+(~A) ⟺ -A` and `-(~A) ⟺ +A` (involutive on polarities without forcing `A ∨ ~A` on `Open` items or Explosion on `Collision`). (2) **Pure Cancellation / Retraction (`Retract` in `Σ`, akin to Sanskrit *prasajya-pratiṣedha*)**: defeating or withdrawing an unsupported ground or defective refutation is an inquiry-state update returning `(B, A)` toward `Open`—never modeled as `-(~A)`—blocking the fallacy that discrediting a refutation establishes `+A`. (3) **Structural Impossibility (`A → ⊥`, equivalently `B ⊓ [A] = ⊥_B` where `⊥` is the unsatisfiable item having no witness on any non-empty boundary)**: deriving boundary collapse from assuming `A` induces `-A`, while refuting impossibility (`(A → ⊥) → ⊥`) does **not** produce a positive witness `+A` (no Double Negation Elimination). (4) **Material Incompatibility (`A ⊥_B C`)**: declared mutual-exclusion constraints inside boundary `B`, whereby `+A` automatically derives `-C` (with provenance pointing to `+A` and `A ⊥_B C`) and symmetrically `+C` derives `-A`, unifying material and formal opposition under Exclusion (`-`). Rejected a single overloaded negation operator (conflates active refutation with mere withdrawal and sneaks in Double Negation Elimination). **Amended (Norman, 2026-11-25):** Explicit counterexample exclusion of conditionals (`B ⊩⁻ (A → C)`) in `UL-Core` is one-way (`+A ∧ -C ⇒ -(A → C)`), and `imposs-excl` (`+(A → ⊥) ⇒ -A`) is explicitly barred from inverting `-(A → ⊥)` into `+A`; extensional collapse of `-(A → ⊥)` to `+A` holds strictly under atomic-generated `UL-Classical` closure (`No-Gaps` + `No-Gluts`). Additionally, material incompatibility `A ⊥_B C` inherits downward across every non-empty sub-boundary `B' ⊑ B`. **Reopen if:** Interaction between `~A` and `A → ⊥` allows deriving `+A` solely from the failure or non-existence of a refutation, or material incompatibility `A ⊥_B C` requires rules incompatible with [`layer3-boundary-composition`](design-review.md#layer3-boundary-composition). | done: [`core.md`](../spec/core.md) §2 item 7, §3 item 12 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `layer4-implication-and-curry-barrier` | How is conditional/entailment (`→` / `⊢`) defined over dual polarities and `B × Σ`, and where does the load-bearing barrier against Curry's Paradox sit under self-reference? | **Decided (Norman, 2026-11-25).** Define **Scoped Conditional (`A → C` on boundary `B`)** with dual polarity: (1) **Witness `+(A → C)` on `B`**: a verified transmission/construction mapping any unquarantined `+A` on any non-empty sub-boundary `B' ⊑ B` to `+C` on `B'` (recording provenance dependency on `+A` and `+(A → C)`), eliminating vacuous `False → anything` witnesses in the general core while ensuring Quarantine propagates through Modus Ponens; and (2) **Exclusion `-(A → C)` on `B`**: exhibiting a direct counterexample on a non-empty sub-boundary `B' ⊑ B` where `+A` and `-C` hold (which recovers classical material implication `-A ∨ +C` automatically under frozen `Σ`, atomic closed `B`, `No-Gaps`, and `No-Gluts`). Because horizontal Contraction ([`layer3-structural-rules-and-cut`](design-review.md#layer3-structural-rules-and-cut)) plus Modus Ponens plus Conditional Introduction (`→I`) allows a finite, acyclic 7-step derivation of Curry's Paradox (`K ≡ (K → Z) ⊢ Z`) that acyclic provenance DAGs alone **cannot** block, adopt **Stratified / Stage-Indexed Reflection + Strictly Positive / Well-Founded Definitions** as the Curry firewall: every reflection or grounding predicate over level `n` (or inquiry state `Σ_t`) enters strictly at level `n+1` (or `Σ_{t+1}`), and recursive item definitions prohibit unguarded negative/implicational self-reference (forbidding same-stage `K_n ≡ (K_n → Z)`). Rejected relying on acyclic provenance alone (provably bypassed by the finite Curry derivation), dropping `→I` / Deduction Theorem (cripples standard proof-by-assumption), and reopening Contraction into a fully linear core (excessive ceremony for reusable facts). **Amended when formalized (Norman, 2026-11-25):** To preserve symmetric downward heredity and prevent counterexamples on a sub-boundary `B₂` from leaking onto disjoint sibling regimes `B₁`, `B ⊩⁻ (A → C)` is introduced locally by `B ⊩⁺ A` and `B ⊩⁻ C`; any counterexample on a non-empty sub-boundary `B' ⊑ B` yields `B' ⊩⁻ (A → C)`, colliding on `B'` and triggering upstream obstruction/quarantine of `(B, +(A → C))` (`spec/core.md` §3 items 9–10, 12). **Amended when formalized (Norman, 2026-11-25):** Because Glivenko's theorem (`(((P ∨ (P → ⊥)) → ⊥) → ⊥)`) is provable in `UL-Minimal` and combining `imposs-excl` with a biconditional `-(A → C) ⟺ +A ∧ -C` would invert into `+(P ∨ (P → ⊥))` (LEM) and DNE, conditional exclusion in `UL-Core` is strictly one-way (`+A ∧ -C ⇒ -(A → C)`), scoping the `-(A → C) ⟺ +A ∧ -C` biconditional solely to atomic-generated `UL-Classical` states (`No-Gaps` + `No-Gluts`). Additionally, local assumptions inside `→I` sub-proof boxes are lexically scoped and do not collide with ambient `B ⊩⁻ A` (preserving `A → A` and constructive weakening `C ⊢ A → C` without exploding from `-A`), and cross-stage reflection reads frozen `#stageArchive` snapshots isolating both `Σ` entries and `BoundarySystem` metadata from later mutations (`spec/core.md` §1 item 3). **Reopen if:** A Curry-style triviality derivation succeeds across stratified stages or via boundary reflection, or strict positivity + stage stratification blocks a legitimate self-referential reasoning pattern essential to general inquiry that cannot be faithfully expressed across stages `Σ_t → Σ_{t+1}`. | done: [`core.md`](../spec/core.md) §1 item 3, §3 items 10, 12 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |
| `layer4-conjunction-disjunction-and-covers` | How are Conjunction (`A ∧ C`) and Disjunction (`A ∨ C`) witnessed and excluded under `B × Σ`—specifically, does `+(A ∨ C)` on `B` require a uniform witness across all of `B` (strict constructive disjunction property) or permit exhaustive boundary-partition covers (`B = B₁ ⊔ B₂` with `+A` on `B₁` and `+C` on `B₂`), and how does this affect `No-Gaps` on non-atomic boundaries? | **Decided (Norman, 2026-11-25).** Define dual-polarity **Conjunction (`A ∧ C` on `B`)**: `+(A ∧ C)` holds iff both `+A` and `+C` hold unquarantined on `B` (joining their provenance DAGs, so a collided conjunct quarantines dependent conclusions without Explosion); `-(A ∧ C)` holds iff `-A` or `-C` holds on `B`. Define **Explicit Cover-Witnessed Disjunction (`A ∨ C` on `B`, Beth / sheaf style)**: `-(A ∨ C)` holds iff both `-A` and `-C` hold on `B`; `+(A ∨ C)` holds on `B` iff there exists an **explicit, witnessed finite exhaustive cover** `{B₁, ..., B_k}` of `B` (`B = ⨆ B_i`) such that on each non-empty cell `B_i`, either `+A` or `+C` is witnessed. Cover exhaustiveness (`B = ⨆ B_i`) must itself be a witnessed structural relation (blocking incomplete covers that silently drop cases). When `k = 1`, this reduces to direct uniform witness; when `k > 1`, it supports case analysis (e.g., `Even(x) ∨ Odd(x)` on `ℤ = Even ⊔ Odd`) and `∨E` gluing while still refusing `+(A ∨ ~A)` on `Open` items lacking an actual cover. Rejected strict uniform-only disjunction (cannot witness basic boundary partitions like `Even ∨ Odd` and breaks `No-Gaps` recovery on non-atomic boundaries). **Amended when formalized (Norman, 2026-11-25):** Added **Standalone Cover-Gluing** (`Sheaf Gluing`): across any witnessed exhaustive cover `{B_i} ▷ B`, uniform `Live` polarity `B_i ⊩± E` glues to `B ⊩± E` while respecting sub-boundary Quarantine obstruction (`spec/core.md` §3 item 12, `spec/metatheory.md` `MT-5`). **Reopen if:** Witnessed finite covers cannot compose stably under boundary meets (`B₁ ⊓ B₂`) without breaking `∨E` gluing or permitting an ungrounded `Open` item to fabricate `+(A ∨ ~A)`. | done: [`core.md`](../spec/core.md) §2 item 5, §3 item 12 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |

## 5. Content Grammar, Co-Reference & Anti-Immunization (Layer 5)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `layer5-content-and-coreference` | What is the internal grammar of an evaluable item `A` beyond opaque propositional atoms, how is co-reference preserved across boundary refinement (`B → B'`) and inquiry updates (`Σ₀ → Σ₁`) without equivocation, and how is content-level non-pointwise boundary splitting (**M1**) formally constrained? | **Decided (Norman, 2026-11-25).** Adopt **Relation-First Role-Indexed Grammar (G3)** with four components: (1) **Role-Indexed Relational Claims (`R(r₁: t₁, ..., r_n: t_n)`)**: atomic items assert relations, configurations, or transformations over role-labeled handles (unary properties `P(x)` are the 1-ary special case; processes and relations are first-class without Aristotelian substance bias). (2) **Boundary-Scoped Equivalence (`t₁ ≈_B t₂`) & Anti-Equivocation**: sameness is a witnessed congruence relation respecting all relations native to `B`, allowing macroscopic vs. microscopic granularities (`B_macro` vs. `B_micro`) to coexist without contradiction; handles carry explicit boundary-relative individuation criteria `I_B(t)` so cross-update (`Σ₀ → Σ₁`) evidence binds to `(B, A(t))` only when `t' ≈_B t` is witnessed under `I_B`. (3) **Boundary-Scoped Quantifiers (`∀(x : B) A(x)` and `∃(x : B) A(x)`)**: no pre-completed cosmic domain `D`; `+∃` requires a concrete admissible witness handle `w` in `B` with `+A(w)`; `-∀` requires a concrete counterexample `w` in `B` with `-A(w)`; `+∀` requires generic structural grounding over arbitrary admissible `x : B` (or an exhaustive cover of `B`). (4) **Formalized Anti-Immunization (M1)** (paired with Layer 3's M2 Non-Erasure): after `-A(w)` on `B`, an admissible boundary refinement `B' = B ⊓ [δ]` must satisfy **(i) Non-Circularity** (`δ(x)` cannot reference `A(x)` directly or indirectly) and **(ii) Non-Contingent Structural Definability** (`δ(x)` cannot excise `w` merely by its contingent empirical handle tag such as `x ≉ specimen_402`, while permitting structurally defined singularities of `B`'s own operations such as the additive identity `0` in `ℝ \ {0}`). Rejected standard FOL over a fixed cosmic domain `D` with absolute `=` (re-imports substance/Platonist inertia), pure morphism-only syntax (overly indirect for situated empirical/inquiry claims), and naive M1 forbidding all point exclusions (falsely outlaws algebraic singularities like `ℝ \ {0}`). **Amended when formalized (Norman, 2026-11-25):** Formalized **open-domain schematic `∀I` / `∃E`** with capture-avoiding α-substitution and bound-variable freshness (`spec/core.md` §3 item 12), engine-side `≈_B` congruence closure (`refl`/`sym`/`trans`) and `∀E` / `domainConstraint [δ]` evaluation, and **`M1(iii)` Independent Excess-Content Witness** (requiring a `Live +δ(u)` witness on a non-refuted surviving handle and blocking `-δ(v)` survivors when contingent handles are excised), bounded by `MT-7`'s **`Formal Horizon Corollary`** on synthetic and honest co-extensional proxies. **Reopen if:** Boundary-relative congruence `≈_B` fails to preserve substitution stability across downward refinement `B' ⊑ B` without leaking equivocation, or refined M1 still allows an arbitrary contingent exception to be disguised as a structural criterion. | done: [`core.md`](../spec/core.md) §1 item 1, §2 items 6–7, §3 item 12 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |

## 6. Boundary Specializations & Deductive Recovery (Layer 2)

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `layer2-classical-boundary-recovery` | Prove or formally demonstrate that under [`scope-anchor-unified-core`](design-review.md#scope-anchor-unified-core) (frozen `Σ`, closed `B`, No-Gaps, No-Gluts), classical bivalent consequence (including `~`, `→`, `∧`, `∨`, and vacuous Explosion) emerges cleanly from the general core without ad-hoc rules. | **Decided (Norman, 2026-11-25).** Establish a four-tier specialization hierarchy derived solely by explicit closure conditions on `(B, Σ)` with no conflicting rules added to the general core: (1) **`UL-Core`** (general dynamic regime: dual polarity `+`/`-`, `B × Σ`, Quarantine, Well-Founded DAG Provenance, Scoped Cut, Stratified Reflection + Strict Positivity). (2) **`UL-Minimal`**: restrict `Σ` to monotone growth (no `Retract`) + **`No-Gluts`** (zero Collisions, so Quarantine never fires and Scoped Cut becomes unrestricted Cut), recovering minimal constructive logic (with strong negation `~` alongside `A → ⊥`). (3) **`UL-Intuitionistic`**: `UL-Minimal` + boundary axiom **`⊥ → C`** (Ex Falso for `⊥`, safe under `No-Gluts` since `⊥` has no witness on any non-empty `B`), recovering Heyting Intuitionistic FOL with Beth cover semantics via [`layer4-conjunction-disjunction-and-covers`](design-review.md#layer4-conjunction-disjunction-and-covers). (4) **`UL-Classical`**: freeze `Σ`, restrict to a closed atomic boundary `B* ≠ ⊥_B` (or a finite cover of atomic cells) with finest congruence `≈_{B*}`, **`No-Gluts`**, **`No-Gaps`**, and level `n = 0`. Under these conditions: `~A` and `A → ⊥` collapse identically to Boolean `¬A` (with Double Negation Elimination); `No-Gaps` closes non-counterexampled `A → C` to `+` (recovering classical material implication `-A ∨ +C`) while `No-Gluts` ensures Modus Ponens never fires on `-A`; `∧`, `∨` (via D2), `∀`/`∃` (over `Dom(B*)`), and `≈_{B*}` recover classical truth tables, Excluded Middle (`A ∨ ~A`), De Morgan quantifier duality, and Leibnizian equality `=`; and classical Explosion (`A, ~A ⊢ C`) holds vacuously under `No-Gluts`. **Reopen if:** Formalizing the derivation calculus in `spec/core.md` uncovers a classical FOL theorem or intuitionistic theorem that fails under the declared closure conditions without modifying `UL-Core`'s general rules. | done: [`core.md`](../spec/core.md) §4 item 13 (commit "spec: add UL-Core formal specification (spec/core.md v0.1.0)") |

## 7. Open Design Problems

No Phase 1 (Layers 1–8) question remains open. The entries below were found on 2026-11-25 by a Claude Code audit of `spec/` against the reference kernel at commit `785b74e`, using read-only probes. Implementation entries state a reproduction, with an executable snippet for each under [Audit Reproductions](design-review.md#audit-reproductions); claim and governance entries cite the passages concerned. The maintainer ratified a resolution for each on 2026-11-25 (`decided`); each closes as `done` once the specification and kernel changes land. `audit-metatheorem-overclaim` closed as `done` on 2026-11-26. `audit-universal-existential-import` was found later, during the maintainer's review of the MT-9 proof at commit `7fd4c6d`, and was ratified on 2026-11-26 (`decided`). The entries from `audit-unverified-cover-authority` on were raised by an external review of commit `dfa0fb9` on 2026-11-27 and reproduced against the kernel at commit `2713cba` with read-only probes (`audit-terminology-drift` also records drift found while checking it). The maintainer ratified a resolution for each on 2026-11-28 (`decided`). `audit-declare-monotone-revocation` and `audit-top-domain-quantifiers` were found on 2026-11-28 while closing `audit-evidence-label-integrity`, reproduced against the kernel at commit `ea8198d`, and ratified the same day (`decided`). Both closed as `done` on 2026-11-28. `audit-composite-key-collision`, `audit-top-boundary-meet` and `audit-reflection-level-domain` were found on 2026-11-29 during the survivor triage of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), reproduced against the kernel at commit `04020bb`, and ratified the same day (`decided`). All three closed as `done` on 2026-11-29. `audit-item-key-injectivity` was found while closing them and `audit-closure-pass-bound` in the same triage, both at commit `2022a7c`, and both were ratified the same day (`decided`). Both closed as `done` on 2026-11-29. `audit-alpha-equivalent-items` was found on 2026-11-29 during phase 2 of [`formal-lean-sealing`](design-review.md#formal-lean-sealing) and `audit-item-key-role-order` while fixing it, both reproduced at commit `59fd51e`, and both were ratified the same day (`decided`). Both closed as `done` on 2026-11-29. `audit-mt4-selective-survival` was found on 2026-11-30 while proving MT-4 in Lean, against the specification at commit `415f614`, and was ratified the same day (`decided`). `audit-mt9b-statement` was found on 2026-11-30 while stating MT-9b for a proof in Lean, against the specification at commit `415f614`, and was ratified the same day (`decided`). Both closed as `done` on 2026-11-30. `audit-reflection-first-values` was found on 2026-11-30 while writing the argument for the reflection values of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values), reproduced against the kernel at commit `2419af8`, and ratified the same day (`decided`); it closed as `done` the same day. The entries from `audit-eigenvariable-reflection` to `audit-stale-descriptions` were raised by an external review of v0.5.0 (commit `695091d`) on 2026-11-30, reproduced against the kernel at that commit with read-only probes (`audit-cover-id-reuse` was found while checking it), and ratified by the maintainer the same day (`decided`). `audit-constraint-foreign-handles` was found by the maintainer the same day, reproduced against the kernel at commit `ec8dc8f`, and ratified then (`decided`). `audit-refinement-universal-foreign-handles` and `audit-undeclared-boundary-references` were found on 2026-11-30 while closing the external review of v0.5.0, confirmed against the kernel at commit `d834123`, and ratified by the maintainer the same day (`decided`) with the target v0.7.0: they are the first rows to name the release they must close before, under [`governance-release-blockers`](design-review.md#governance-release-blockers). Both closed as `done` on 2026-11-30. `audit-query-conservativity-cycles` was found on 2026-11-30 during the survivor triage of the v0.6.0 mutation run, reproduced against the kernel at commit `cecee24`, and left `open` by the maintainer the same day with the target v0.7.0; the maintainer ratified its resolution later that day (`decided`). It closed as `done` on 2026-11-30. `audit-wfs-collision-over-report` and `audit-mt6-retraction-overclaim` were found on 2026-11-30 while proposing a resolution of `audit-query-conservativity-cycles`, reproduced against the kernel at commit `2376924`, and left `open` by the maintainer the same day with the target v0.7.0; the maintainer ratified their resolutions later that day (`decided`). Both closed as `done` on 2026-11-30. `formal-query-stratification-provisos` was opened on 2026-11-30, when the maintainer ruled that MT-5 (2) take a proviso while resolving `audit-query-conservativity-cycles`; it tracked the full proofs of MT-4 (3) and MT-5 (2) and had no release target. On 2026-12-06 the full proof of MT-4 (3) was found false ([`repro-observing-queried-item`](design-review.md#repro-observing-queried-item), reproduced against the kernel at commit `8244fde`), and the maintainer ratified a changed resolution the same day (`decided`): MT-5 (2) proved in full, and MT-4 (3) keeping its premise, shown necessary. It closed as `done` on 2026-12-06. `audit-reflection-reduction-strata` and `audit-query-undeclared-boundary-divergence` were raised by an outside review of v0.7.0 (commit `2b8d61d`) on 2026-12-05, reproduced at that commit, and ratified by the maintainer the same day (`decided`) with the target v0.7.1.

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `audit-m1-criterion-decoupling` | **The M1 splitting criterion `δ` is not bound to the refined boundary `B'`.** `core.md` §2 item 7 defines `RefineBoundary(B → B' = B ⊓ [δ])`, but `refineBoundary` in [`src/engine.ts`](../src/engine.ts) never checks that `Dom(B')` consists of the handles of `B` that satisfy `δ`: `B'` is fixed beforehand by `defineBoundary` (`handles` / `handleFilter`), and `δ` is only screened by M1(i)–(iii). Reproduction: boundary `Swan` with contingent handles `swan_402`, `swan_101`; `Swan_Rest ⊑ Swan` drops `swan_402` via `handleFilter`; `Observe⁻(Swan, White(swan_402))`, `Observe⁺(Swan, Feathered(swan_101))`, `Observe⁺(Swan, Feathered(swan_402))`; `refineBoundary(Swan → Swan_Rest)` with `δ := Feathered(x)` returns `ok: true` although the excised counterexample itself satisfies `δ` (`Live +Feathered(swan_402)`). Any predicate unrelated to the split that has one surviving positive witness therefore licenses excising a counterexample, which is the immunization M1 exists to block. The ratified Swan example ([`test/boundary-and-inquiry.test.ts`](../test/boundary-and-inquiry.test.ts), Attempt 3) likewise never establishes that `swan_402` fails `~Habitat(x, Australia)`. Separately, M1(i) forbids `δ` referencing `A` "directly or indirectly", but the kernel checks only direct relation names (`collectRelations(criterionItem).has(targetRelation)`), so dependence routed through a registered incompatibility or conditional is not detected. Affects `metatheory.md` MT-7. Executable reproduction: [`repro-m1-accepts-satisfied-criterion`](design-review.md#repro-m1-accepts-satisfied-criterion). | **Decided (Norman, 2026-11-25).** Bind `δ` to `B'` by verification: `RefineBoundary(B → B')` is admitted only if `Dom(B') = {h ∈ Dom(B) : ¬Live −δ(h)}` and every handle excised from `Dom(B)` carries a `Live −δ(h)` witness on `B`, in addition to M1(i)–(iii) and M2. Handles whose `δ` is `Open` stay in `B'`; a later `Live −δ(v)` on a surviving handle `v` records a revision obligation against the refinement. The "indirect" reference of M1(i) is checked as reachability from the relations of `δ` to the target relation in a relation-dependency graph built from `C_B` (incompatibilities and structural collapses) and the `Live` conditionals of `Σ`. *Permits*: refinements whose criterion is shown, by independent evidence, to separate every excised handle, including under partial information about the survivors. *Excludes*: decorative criteria that the excised counterexample satisfies or was never tested against ([`repro-m1-accepts-satisfied-criterion`](design-review.md#repro-m1-accepts-satisfied-criterion)), and aliases of the target relation routed through registered links. *Rejected*: having the engine construct `B'` from `δ` (the same guarantee for M1, but `B'` also carries parents, native relations and meets that the engine would have to invent, and the kernel API would break); requiring `Live +δ` on every survivor (makes refinement nearly impossible under partial information, while the burden of evidence belongs on the excised handles). Impact measured at `785b74e`: 4 of 40 tests lack the separating observation in their fixtures. **Reopen if:** a criterion that an excised handle satisfies, or that was never tested against it, is still admitted ([`repro-m1-accepts-satisfied-criterion`](design-review.md#repro-m1-accepts-satisfied-criterion) passing after the change), or the reachability check rejects the ratified `ℝ \ {0}` refinement of [worked-examples.md](../spec/worked-examples.md) §2. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7, M1(i) and M1(iv); [`metatheory.md`](../spec/metatheory.md) MT-7 (commit "feat: bind M1's splitting criterion to the refined domain", commit "spec: specify M1 domain binding and indirect reference") |
| `audit-cover-non-vacuity-drift` | **Registered covers are not re-validated when the boundary system grows, and `C_B` cannot be revised.** `registerCover` in [`src/boundary.ts`](../src/boundary.ts) checks Refinement and Non-Vacuity only at registration, and `witnessedCoversOf` silently skips a Meet-Stability pullback that comes out empty instead of reporting that the cover is not exhaustive (Axioms 3 and 5 of `core.md` §2 item 5 together forbid a non-empty `B' ⊑ B` disjoint from every cell). Reproduction: `C1, C2 ⊑ B` declared disjoint, `WitnessCover({C1, C2} ▷ B)`, then `B3 ⊑ B` declared disjoint from `C1` and `C2`; `isWitnessedCover(B, [C1, C2])` stays `true`. With `Observe⁺(C1, P)` and `Observe⁺(C2, Q)`, `(B3, P ∨ Q)` is `Grounded` while `(B3, P)` and `(B3, Q)` are both `Open`; adding `Observe⁻(B3, P)` and `Observe⁻(B3, Q)` puts `(B3, P ∨ Q)` into `Collision` and records `Rev(B3, P ∨ Q)` although neither disjunct collides on any boundary. The MT-5 proof sketch in `metatheory.md` relies on exactly this Non-Vacuity step. Because `Retract` removes only base observations from `G⁺ ∪ G⁻` and no transition withdraws a cover or incompatibility from `C_B`, the obligation cannot be discharged at its actual source, only by retracting correct observations. Executable reproduction: [`repro-cover-survives-disjoint-boundary`](design-review.md#repro-cover-survives-disjoint-boundary). | **Decided (Norman, 2026-11-25).** Re-validate every registered cover whenever the boundary system changes (`defineBoundary`, `declareDisjoint`, `defineMeet`). A cover `{B_i} ▷ B` with a non-empty `B' ⊑ B` disjoint from every cell becomes **invalid**: it no longer witnesses `D2` disjunction, `∨E` or Cover-Gluing, grounds derived through it lose that support, and a revision obligation on the cover is recorded. Where the meet of `B'` with a cell is unknown under [audit-unregistered-meet-closed-world](design-review.md#audit-unregistered-meet-closed-world), the cover is **unverified**: it records an obligation without being invalidated. Add a fifth vertical transition `Withdraw(c)` that removes a cover, incompatibility or structural collapse from `C_B` by pure cancellation, so constraints carry identifiers and MT-6 extends to `C_B`. *Permits*: later structure refuting an earlier exhaustiveness claim, and revising a faulty constraint at its source. *Excludes*: covers that stay authoritative after being shown non-exhaustive ([`repro-cover-survives-disjoint-boundary`](design-review.md#repro-cover-survives-disjoint-boundary)), and obligations that can be discharged only by retracting correct observations. *Rejected*: refusing the boundary change that breaks a cover (it would make an earlier structural claim immune to later discovery, the immunization M1 and M2 forbid for empirical claims, and the final state would depend on whether the cover or the boundary came first, breaking the order independence observed for observations). **Refined (Norman, 2026-11-26), after the clean-room oracle's reading `reading-invalid-derived-cover`.** Two covers that are each not invalid can compose by Transitivity into a cover that a sub-boundary refutes, whose base change to it is the empty family that Axiom 5 forbids. Derived covers are judged by the same validity rule as registered ones, and an invalid derived cover is not derived, so the closure never yields `∅ ▷ B'`. No separate obligation is recorded: the registry admits no non-empty common sub-boundary of two disjoint boundaries and keeps every registered meet the greatest lower bound of its pair (refined under [audit-unregistered-meet-closed-world](design-review.md#audit-unregistered-meet-closed-world) on 2026-11-28), so covers derived from valid registered covers are valid, and an invalid derived cover comes only from an unverified registered cover, which already carries one. *Rejected*: an evaluation error for such a state (one declaration could make a whole inquiry state unevaluable); inferring in item 4 that a boundary disjoint from every cell of a witnessed cover of `C` is disjoint from `C` (closest to the intended meaning, but disjointness and cover validity would then depend on each other, through a fixpoint that need not be unique). **Reopen if:** re-validation makes two orderings of the same boundary definitions and cover registrations end in different evaluation results, or invalidation removes a ground that has an independent derivation not passing through the invalid cover. | done: [`core.md`](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) §2 items 5 and 7 (cover validity, `Withdraw`), §5 item 14; [`metatheory.md`](../spec/metatheory.md) MT-5, MT-6 (commit "feat: re-validate covers and withdraw constraints from C_B", commit "spec: specify cover validity, Withdraw and the two status axes", commit "feat: judge derived covers and base-change them in the cover closure", commit "spec: judge derived covers by the validity rule of item 5") |
| `audit-unregistered-meet-closed-world` | **Absence of a registered common sub-boundary is read as disjointness.** `BoundarySystem.meet` in [`src/boundary.ts`](../src/boundary.ts) returns `⊥_B` whenever two boundaries have no explicit meet, no declared disjointness, and no registered common sub-boundary, and it throws `Ambiguous meet` when several maximal candidates exist, so `⊓` is not total. Reproduction: `Lab` and `Field` under `⊤_B`; `Observe⁺(Lab, P)` and `Observe⁻(Field, P)` yield no `Collision`; merely defining `LabField` with parents `Lab` and `Field` then produces one. `core.md` §2 item 4 states a bounded meet-semilattice in which two boundaries overlap iff `B₁ ⊓ B₂ ≠ ⊥_B`, and does not declare this closed-world default, which the Anti-Inertia Audit in [AGENTS.md](../AGENTS.md) §2 requires to be flagged. It also bears on MT-4 in `metatheory.md`, whose disjointness premise can then hold by omission rather than by declaration. Executable reproduction: [`repro-unregistered-meet-as-disjoint`](design-review.md#repro-unregistered-meet-as-disjoint). | **Decided (Norman, 2026-11-25).** Read the boundary registry open-world: the meet of two boundaries is *overlapping*, *disjoint* (declared, or inherited from declared ancestors), or *unknown*. Unknown overlap never produces `Collision` and never satisfies a disjointness premise (MT-4 requires declared disjointness), and `+A` and `−A` on boundaries whose overlap is unknown record an `OverlapUnknown(B₁, B₂, A)` revision obligation. Several maximal common sub-boundaries still require `defineMeet`. core.md §2 item 4 states the three-valued meet explicitly. *Permits*: boundary systems that grow during inquiry without silently hiding conflicts. *Excludes*: treating an unregistered overlap as evidence of disjointness ([`repro-unregistered-meet-as-disjoint`](design-review.md#repro-unregistered-meet-as-disjoint)). *Rejected*: keeping the closed-world default with documentation (honest, and appropriate for a boundary system fixed in advance, but it keeps conflicts invisible until the registry is complete and, combined with cover re-validation, would invalidate a cover every time a sub-boundary is added without registering its meets with the cells). Impact measured at `785b74e`: 5 of 40 tests (one deterministic test and four fuzz generators) rely on implicit disjointness and must declare it. **Refined (Norman, 2026-11-28), after the clean-room oracle's reading `reading-meet-is-greatest-lower-bound`.** The registry accepted a registered meet that some common sub-boundary of its pair did not lie below, so a valid cover could base-change into an invalid one with no obligation. A registered meet is the greatest lower bound of its pair: every boundary that refines both members is inferred to refine the meet, held to domain monotonicity and to declared disjointness, and a meet whose inferred refinements would break either is refused. Registering a meet thus still settles an ambiguity among several maximal common sub-boundaries. *Rejected*: refusing a meet that existing common sub-boundaries do not lie below, and a boundary below both members but not below their meet (approved and replaced the same day: refinement is fixed when a boundary is defined, so an ambiguity could never be settled once its maximal common sub-boundaries exist); a revision obligation for every invalid derived cover (leaves the faulty meet itself unreported). **Reopen if:** the maintainer adopts boundary systems that are complete by construction, or a ratified worked example needs disjointness that follows from the boundaries' definitions but cannot be expressed by declaration. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) items 4, 5 and 14 (three-valued meet, Meet-Stability across an unknown overlap, `OverlapUnknown`); [`metatheory.md`](../spec/metatheory.md) MT-4 (commit "feat: read the boundary registry open-world with a three-valued meet", commit "spec: specify the three-valued meet and OverlapUnknown", commit "feat: refuse meets and cover base changes across an unknown overlap", commit "spec: block Meet-Stability across an unknown overlap", commit "feat: keep registered meets as greatest lower bounds by inferred refinement", commit "spec: make a registered meet the greatest lower bound of its pair") |
| `audit-status-obstruction-mismatch` | **`statusOf` reports `Grounded` for an obstructed ground.** `core.md` §3 item 8 defines `Grounded` as at least one valid `π⁺`, no valid `π⁻`, and unobstructed on sub-boundaries. In the [`audit-cover-non-vacuity-drift`](design-review.md#audit-cover-non-vacuity-drift) reproduction, `EvaluationSnapshot.statusOf(B, P ∨ Q)` in [`src/engine.ts`](../src/engine.ts) returns `Grounded` while `isObstructed(B, P ∨ Q)` is `true` and `isLive(B, "+", P ∨ Q)` is `false`. Either the status definition or the kernel API must change so that a caller reading `statusOf` cannot mistake an obstructed ground for a transmission-authorized one. Executable reproduction: [`repro-cover-survives-disjoint-boundary`](design-review.md#repro-cover-survives-disjoint-boundary) (final three assertions). | **Decided (Norman, 2026-11-25).** Split the reported status into two axes: `localStatus` (`Open`, `Grounded`, `Excluded`, `Collision`, from the ground records on `(B, A)` alone) and `authority` (`Live`, `Quarantined`, or `Undetermined` under the evaluation program of [audit-spec-kernel-coupling](design-review.md#audit-spec-kernel-coupling)). core.md §3 item 8 drops the "unobstructed" clause from the local statuses, and the kernel replaces `statusOf` with an accessor for each axis. *Permits*: reading raw ground records and transmission authority separately. *Excludes*: a status value that a caller can mistake for authorization. *Rejected*: a fifth status value such as `Obstructed` (with a third authority value, one enumeration would need several extra values to keep the polarity of an obstructed ground, and existing comparisons against `Grounded` would silently change meaning). **Reopen if:** a rule or transition in core.md needs a combination of local status and authority that the two axes cannot express. | done: [`core.md`](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) §3 item 8 (local status and authority as two axes); the kernel reports `localStatus` and `authorityOf` (commit "feat: rename statusOf to localStatus", commit "spec: specify cover validity, Withdraw and the two status axes") |
| `audit-evidence-label-integrity` | **`Consensus` is satisfied by the presence of a test-function name, and one label conflates ratification with evidence.** `AGENTS.md` §2 item 5 defines `[Consensus]` as ratification by the maintainer, but `.spec-guard.json` configures `Consensus` with `evidence: test`, which `spec-guard claims` accepts whenever an `@assert-count` directive counts at least one occurrence of the text `function test_…` in a test file. `spec-guard prove` then shows only that each such rule fails when that text is removed in memory: it does not mutate or fault-inject the kernel, and nothing checks what the named test asserts or that it exercises the claim. At commit `785b74e` the 26 claims read `Consensus 26, Exploratory 0`, their 73 directives name 33 distinct test functions, and this section read "None currently open". The Verification section of `README.md` describes this gate as "mutation resistance" and as a "Mutation/fault-injection proof verifying every `@assert-count` rule catches failing implementations", which misstates what it checks. No label separates a maintainer decision (`Decided`), behavior exercised by tests (`Tested`), and a result with a proof (`Proved`), so `metatheory.md` presents MT-1–MT-9 as theorems "anchored to executable tests" on the strength of named tests alone. Affects every labelled claim in `core.md`, `worked-examples.md` and `metatheory.md`, plus the README Verification section. | **Decided (Norman, 2026-11-25).** Replace `Consensus` / `Exploratory` with a single ladder in which each label implies the one before it: `Exploratory` (under debate), `Decided` (ratified by the maintainer), `Tested` (decided and exercised by a bound behavioral test), `Proved` (tested and backed by a written proof, cited with `Proof:`, that the maintainer has reviewed). Definitions top out at `Tested`. `AGENTS.md`, `.spec-guard.json` and `.spec-graph.json` adopt the ladder; every claim is relabelled to the evidence it has; claims receive stable identifiers and test functions are split so that each binding names a test about its claim; README describes `spec-guard prove` accurately; kernel mutation testing runs as a reported metric, not a gate. Continuous integration runs `npm run verify` on every push and pull request, with long fuzzing and mutation runs on GitHub-hosted runners through `workflow_dispatch`. *Permits*: readers to tell a ratified decision from tested behavior and from a proved result. *Excludes*: labels that claim more evidence than exists. *Rejected*: two independent axes (more expressive, but spec-guard holds one label per claim and composite labels would multiply); keeping `Consensus` and adding only `Proved` (leaves the conflation this entry records). Tooling can check only that a proof is cited, not that it is correct. **Scoped (Norman, 2026-11-28).** A binding names a test that exercises its claim: a test that bundles separate parts for different claims is split along them, while a test of one behavior may bind both the rule and the metatheorem or worked example about it. The first mutation run is started by hand from the mutation workflow; its score is reported, not gated. **Reopen if:** a claim needs to be `Proved` without being `Decided`, a ratified definition needs a status the ladder cannot express, or spec-guard cannot enforce a label's requirement as configured. | done: [`AGENTS.md`](../AGENTS.md) §2 item 5; [`README.md`](../README.md) Verification; claim labels and identifiers in [`core.md`](../spec/core.md), [`metatheory.md`](../spec/metatheory.md) and [`worked-examples.md`](../spec/worked-examples.md) (commit "spec: adopt the claim status ladder, relabel claims, and rescope MT-8 and MT-9", commit "chore: add verify and fuzz workflows", commit "docs: align README with the claim ladder, prove semantics, and CI", commit "meta: give every claim a stable identifier and bind tests by claim", commit "spec: give core and worked-example claims stable identifiers", commit "test: split bundled tests so each binding names its claim's test", commit "chore: run kernel mutation testing with Stryker as a reported metric") |
| `audit-metatheorem-overclaim` | **MT-8 and MT-9 claim more than their proof sketches and the kernel's finite semantics support.** MT-8 in `metatheory.md` is titled "Soundness & Syntactic Completeness" and states that `UL-Intuitionistic` "yields Heyting Intuitionistic First-Order Logic (`NJ`) under finitary Beth-cover semantics", but its proof sketch shows only that Quarantine never triggers under `No-Gluts` and that `A ∨ ~A` and `(A → ⊥) → ⊥ ⊢ A` are not derivable on an `Open` item; it gives no completeness argument in any direction (every `NJ` theorem derivable, every derivable item an `NJ` theorem, or semantic completeness). The kernel evaluates over finite boundary systems with finite handle domains, and intuitionistic first-order logic is not complete for Kripke or Beth models on finite frames: the double-negation shift `∀x ¬¬A(x) → ¬¬∀x A(x)` holds in every such model yet is not provable in `NJ`, so a semantic completeness claim must either admit infinite structures or be restricted. MT-9 and `core.md` §4 item 13 present the `UL-Classical` result as classical first-order recovery and a "Tarskian classical first-order valuation", but it is defined only over a closed finite `Dom(B*)` or a finite atomic cover, which yields finite-domain classical semantics; validity over finite structures differs from first-order validity (Trakhtenbrot's theorem). The MT-9 proof also restates the truth tables through the `No-Gaps` closure of non-refuted conditionals, so it shows that closure is consistent rather than recovering classical logic independently. Affects MT-8, MT-9, core.md §4 item 13, and the scope sentence of `README.md`. | **Decided (Norman, 2026-11-25).** Split MT-8 into MT-8a (`Tested`): the proof checker implements the rule schemas of `NJ_min` and `NJ` and separates them by `⊥E`, and Quarantine never triggers under `No-Gluts`; and MT-8b (`Exploratory`): soundness of theorems recorded into the engine with respect to engine evaluation. Withdraw the completeness claim and record why: intuitionistic first-order logic is not complete for Kripke or Beth models on finite frames (double-negation shift). Rescope MT-9 and core.md §4 item 13 to finite-domain classical semantics: state the `UL-Classical` closure conditions explicitly, including the conditional closure and the finite-domain quantifier closure, and attach a written proof that the maintainer reviews before MT-9 becomes `Proved`. README's scope sentence follows. *Permits*: metatheorems whose scope matches the kernel's finite semantics. *Excludes*: completeness or full first-order recovery claimed without proof. *Rejected*: relabelling the v0.2.0 statements `Exploratory` without rescoping them (it would leave statements that fail on finite frames inside the normative text). **Reopen if:** a completeness proof for a stated semantics is supplied, or the kernel gains a semantics over infinite structures that the rescoped statements no longer describe. | done: [`metatheory.md` §5](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation) MT-8a, MT-8b, MT-9, MT-9b; [`core.md` §4](../spec/core.md#4-boundary-specialization-theorems) item 13; [`README.md`](../README.md) (commit "spec: adopt the claim status ladder, relabel claims, and rescope MT-8 and MT-9", commit "spec: revise MT-9 after review and add MT-9b", commit "docs: align README with the claim ladder, prove semantics, and CI") |
| `audit-spec-kernel-coupling` | **The core `Live` / `Collision` semantics is defined by the kernel, not by the specification.** [core.md](../spec/core.md) §3 item 10 gates every transmissive rule on `Live`, while `Live` depends on `Collision`, which depends on the entries those rules produce; the item settles this circularity only by naming a mechanism ("realized via an alternating fixpoint over obstruction sets"), not by defining it. MT-1 in [metatheory.md](../spec/metatheory.md) proves a least-fixpoint result for an operator `F_Σ` that treats `Entries(Σ)` and `obstructed_Σ` as fixed inputs, which is not the semantics core.md §3 item 10 describes, and then states that the actual behavior is a Van Gelder alternating fixpoint with self-cyclic and subset-minimal ancestor filtering and source-SCC symmetric conflict locking, identified by kernel symbols (`defObstructed`, `mayPass`, `computeSourceSCCs`). The same document grounds other results in kernel internals (`#stageArchive`, `BoundarySystem.clone()`, `runClosure`, and `kind === "contingent"` for M1(ii)–(iii)). A second implementation written from core.md alone therefore cannot be checked against the reference kernel. MT-1 further records that cross-conflict mutual bridges between two distinct symmetric sources lie beyond single-source SCC isolation, while its audit table marks `tension-ghost-collision-eager-closure`, `tension-symmetric-ghost-leakage` and `tension-source-scc-filtering` `Resolved` and MT-1 carries `Consensus`. Affects core.md §3 items 8 and 10, MT-1, MT-2, MT-7, and `tension-ghost-collision-eager-closure`, `tension-symmetric-ghost-leakage` and `tension-source-scc-filtering`. | **Decided (Norman, 2026-11-25).** Define `Live` and `Collision` in core.md as the well-founded semantics (Van Gelder, Ross and Schlipf, 1991) of an explicit evaluation program `Π(Σ)`: rule schemas over atoms for ground entries, collisions, obstruction and authority, with negation only through obstruction, and with `B' ⊑ B` ranging over the boundaries declared in `Σ`. Transmission requires an entry that is true in the well-founded model (`Live`); `authority` is `Quarantined` when it is false and `Undetermined` when it is undefined; `Collision` is reported when the collision atom is true or undefined, so symmetric conflicts are recorded on both sides and transmit on neither. MT-1 is restated for `Π(Σ)`. A clean-room oracle written from core.md alone is compared with the kernel by differential fuzzing; the kernel either drops its SCC heuristics or is shown equivalent on that comparison, and every test whose expectation changes is decided by the maintainer. Kernel symbols leave the normative text for the reference-kernel map in README. **Refined (Norman, 2026-11-26, adopting the recommended options after review against the charter).** (G1) Positive conclusions, and exclusions inferred from positive evidence (incompatibility, `imposs-excl`), fire only from `Live` premises; the exclusion of a compound fires from the exclusion records of its components, while its context premises (the antecedent of a counterexample, domain membership `±δ`, cover cells) must be `Live`; every conclusion is `Live` only when all its premises are `Live` and its slot is unobstructed. (G2) `-∃` follows G1: for each handle, `Live -δ` or an exclusion record of the body, on a domain whose closure is witnessed ([audit-universal-existential-import](design-review.md#audit-universal-existential-import)). (G3) `Π(Σ)` is stated over facts `(B, ±, A)`, not provenance entries: a fact is `Live` when some rule instance with `Live` premises yields it and its slot is unobstructed, and provenance DAGs are witnesses of true atoms, not part of the semantics. (G4) A record counts as present when its atom is true or undefined, for local status and `Collision` alike; the authority axis carries the uncertainty, so a symmetric conflict reads `Collision` with `Undetermined` authority on both sides. (G5) The atom universe is finite: the tracked and queried items closed under sub-items, quantifier instances (body and `δ`) over `Dom(D)`, and congruence rewrites, with `~` applied only to tracked items. (G6) The kernel's iteration and cover-size bounds are not semantics: where they would truncate, the kernel reports non-convergence instead of returning a partial result. **Revised (Norman, 2026-11-26) after the differential comparison with the clean-room oracle of item 14.** (G4b, replacing G4) A record is present only when its atom is true; `Collision` is reported when the collision atom is true or undefined, so a possible conflict stays visible while no status rests on a merely possible record. Of the 21 readings of item 14 recorded by the oracle, `reading-polarity-flips-in-universe` (a polarity flip nested in an item or a quantifier instance belongs to the universe), `reading-congruence-rule-rewrite` (congruence rewrites one occurrence at a time, as item 6 states) and `reading-forall-generic-empty-domains` (vacuous grounding requires `D ≠ ⊥_B`) were amended, and the rest were ratified as recorded. Across 1,500 random states, kernel and oracle diverged only where a conflict's resolution is undetermined under the well-founded semantics, which the SCC heuristics resolve skeptically. **Rulings (Norman, 2026-11-26) on the kernel alignment.** Tracked items include every item named by a transition in the history of `Σ`, retracted ones included, so M2's non-erasure stays observable; `⊥` is always tracked; a boundary with several parents defaults to the handles common to all of them; the kernel's new values for `(B, ⊥)` under a self-refuting pair of observations, for the multi-hop Scoped Cut scenario and for the matching MT-1 fuzz cases are accepted, and the fuzz invariant follows G4b. **Process (Norman, 2026-11-26).** A reading of the specification made by an implementation or an oracle becomes part of the specification only when it is written into `spec/`; it is never ratified by reference to a file under `test/` or `src/`. *Permits*: a second implementation that can be checked against the specification, and uniform treatment of every conflict shape, including cross-conflict bridges. *Excludes*: semantics defined by an algorithm's internal heuristics. *Rejected*: transcribing the current heuristics (self-contained on paper, but ad hoc, with the known bridge case left open and a novel construction to prove); stable-model semantics (a state may have no stable model or several, and skeptical reasoning is coNP-hard; the well-founded model is contained in every stable model, so the semantics can be strengthened later). **Reopen if:** the differential comparison finds a ratified worked example whose intended outcome the well-founded semantics cannot produce, or evaluating `Π(Σ)` becomes infeasible on the fuzzing workloads. | done: [README metatheory-to-kernel map](../README.md#metatheory-to-kernel-map); core.md §5 item 14 (commit "spec: define the evaluation program Π(Σ) and restate MT-1", commit "feat: evaluate Π(Σ) by its well-founded model in the reference kernel") |
| `audit-universal-existential-import` | **The kernel ties both quantifiers to a non-empty domain, giving universals existential import, while the `UL-Classical` evaluator uses classical vacuous truth.** `core.md` §3 item 12 grounds `+∀(x : D ⊓ [δ]) A(x)` generically only "with at least one admissible `+δ(x)` witness", and the kernel's `forall-generic` rule in [`src/engine.ts`](../src/engine.ts) also requires a non-empty `Dom(D)`. A universal over an empty domain, or over a constraint no handle satisfies, therefore never becomes `Grounded`, and since `-∀` needs a concrete counterexample it stays `Open`. This is the existential import of Aristotelian logic, an inherited default that neither core.md nor [glossary.md](glossary.md) flags under the Anti-Inertia Audit of [AGENTS.md](../AGENTS.md) §2. Dually, the kernel's `exists-excl` rule also requires a non-empty `Dom(D)`, so an existential over an empty domain stays `Open` although the `-∃` clause of item 12 holds vacuously there; this is a kernel deviation from item 12, and when `Dom(D)` is non-empty but no handle satisfies `δ` the kernel does derive `-∃`. The `UL-Classical` evaluator in [`src/specializations.ts`](../src/specializations.ts) gives classical values instead: vacuous truth (`+`) for the universals and `-` for the existentials. Applying the quantifier closure (C7) of core.md §4 item 13 to an empty `D_δ` would contradict item 12 for universals, so v0.3.0 excludes that case through (C8); for existentials (C7) follows item 12, so MT-9 is unaffected. The maintainer must decide whether existential import for universals is intended, and then record it as a deliberate departure, or whether generic grounding should admit vacuous truth; either way the kernel's existential rule should follow item 12. Executable reproduction: [`repro-empty-domain-classical-values`](design-review.md#repro-empty-domain-classical-values). | **Decided (Norman, 2026-11-26).** Exhaustiveness of a quantifier domain is witnessed, never assumed, as for covers and meets. A new `C_B` constraint `CloseDomain(D)`, registered by an inquiry transition and removable by `Withdraw`, records that the handles of `Dom(D)` at registration exhaust `D`. Enumerative generic grounding fires only on a closed domain: `+∀(x : D) A(x)` once every handle of `Dom(D)` carries `Live -δ` or else `Live +δ` with `Live +A`, and `-∃(x : D) A(x)` once every handle carries `Live -δ` or an exclusion record of `A`; the closure is a provenance leaf of both, so withdrawing it, or retracting any `-δ` exclusion, reopens them. With `D_δ := {w ∈ Dom(D) : Live +δ(w)}`, an empty `D_δ` yields vacuous truth grounded by the `-δ` exclusions and the closure, and an empty `Dom(D)` on a non-empty `D ≠ ⊥_B` yields vacuous truth grounded by the closure alone. On an unclosed domain, enumeration never grounds `+∀` or `-∃`; `+∀` then comes only from observation, schematic `∀I` or covers. `-∀` and `+∃` stay open-world: one witness suffices, with no closure. Three boundary rules apply. (1) A closure anchors the handle set it witnessed and becomes invalid, with a revision obligation, if `Dom(D)` changes, as covers do under [audit-cover-non-vacuity-drift](design-review.md#audit-cover-non-vacuity-drift). (2) Closure is a property of the quantifier domain `D`, not of the evaluation boundary, and does not pass to sub-boundaries `D' ⊑ D`, while a `+∀` ground still inherits downward across evaluation boundaries. (3) `UL-Classical` (C3) requires a witnessed closure and `Dom(D) ≠ ∅`, which `src/specializations.ts` checks together with `Dom(D) ⊆ Dom(B*)`; (C8) is withdrawn, MT-9 uses `min ∅ = 1` and `max ∅ = 0`, and MT-9 returns to `Tested` until the maintainer reviews the revised statement. The boundary system also enforces domain monotonicity, `Dom(D') ⊆ Dom(D)` whenever `D' ⊑ D` (core.md §2 item 6), which the eigenvariable typing of `∀E` (`eigenDom ⊑ D`) already presupposes: without it, a closed empty `D` with a handled sub-boundary would let `∀E` derive `+⊥` through a `∀I` box and violate MT-3. core.md §3 item 12 drops "with at least one admissible `+δ(x)` witness"; the kernel's `forall-generic` drops its admissible-witness requirement, and both enumerative rules require the closure and accept an empty `Dom(D)`. Impact measured at `6c490ea`: 2 of 40 tests rely on enumerative quantifier grounding and need a closure; no fixture violates monotonicity, and one fuzz negative test needs its error-check order adjusted. *Permits*: vacuous and non-vacuous universals and existential exclusions alike, backed by a witnessed and revisable exhaustiveness claim; the strong-negation duality `+∀x A ⟺ -∃x ~A` on every domain; classical recovery without a quantifier closure extension. *Excludes*: enumeration over an unwitnessed handle registry, empty or not; existential import as an unexamined default; sub-boundaries that add individuals their parent lacks. *Rejected*: symmetric existential import in `UL-Core` with a vacuous-truth closure in `UL-Classical` (approved and replaced earlier on 2026-11-26: a demonstrably empty `D_δ` is evidence, so import withholds well-founded grounds and needs a compensating closure); evidence-based vacuous truth over the registry as found (treats every handle registry as complete); vacuous truth for an empty `D_δ` but `Open` for an empty `Dom(D)` (separates the cases by emptiness alone, although a non-empty registry is just as unwitnessed); a definition-time `closedDomain` flag (an exhaustiveness claim must be withdrawable); allowing sub-boundaries to add handles and invalidating closures instead of enforcing monotonicity (would also require changing the eigenvariable typing of `∀E`). **Reopen if:** a ratified model needs a finer regime that introduces individuals its parent lacks, a ratified worked example relies on subalternation in `UL-Core`, or a closure-grounded vacuous result supports an immunization that M1 does not catch. | done: [`core.md`](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) §2 items 6 and 7 (domain monotonicity, `CloseDomain`, `Withdraw`), §3 item 12, §4 item 13 (C3), §5 item 14; [`metatheory.md`](../spec/metatheory.md) MT-9 (commit "spec: specify domain closure and the kernel-alignment rulings", commit "feat: evaluate Π(Σ) by its well-founded model in the reference kernel", commit "feat: enforce domain monotonicity and refuse truncated cover closures", commit "feat: require closed non-empty quantifier domains for UL-Classical (C3)", commit "feat: re-validate covers and withdraw constraints from C_B") |
| `audit-unverified-cover-authority` | **An unverified cover still witnesses, so `No-Gluts` depends on the query set.** `core.md` §2 item 5 lets an unverified cover witness cover-witnessed disjunction and Cover-Gluing. Reproduction: `C1, C2 ⊑ B` declared disjoint, `WitnessCover({C1, C2} ▷ B)`, and `B3 ⊑ B` of unknown overlap with both cells; `Observe⁺(C1, P)`, `Observe⁺(C2, Q)`, `Observe⁻(B3, P)`, `Observe⁻(B3, Q)`. With `Q = ∅` nothing collides (two `OverlapUnknown` obligations and the cover's obligation are recorded); querying `P ∨ Q` grounds it on `B` through the unverified cover, the record inherits to `B3`, and `(B3, P ∨ Q)` collides with no atom colliding anywhere, the pattern of [`repro-cover-survives-disjoint-boundary`](design-review.md#repro-cover-survives-disjoint-boundary). `isCollisionFree`, and with it the `No-Gluts` checks of the specializations and of the proof checker, then varies with `Q`. A valid cover cannot do this: every sub-boundary is known to overlap a cell, so the conflict already collides on atoms. In tension with `CHARTER.md` Principles 3 and 4. Revisits the unverified case of [`audit-cover-non-vacuity-drift`](design-review.md#audit-cover-non-vacuity-drift). Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 2). Executable reproduction: [`repro-unverified-cover-no-gluts`](design-review.md#repro-unverified-cover-no-gluts). | **Decided (Norman, 2026-11-28).** An unverified cover witnesses nothing until its unsettled sub-boundaries are settled: it supplies no cover-witnessed disjunction, `∨E` or Cover-Gluing instance and seeds no derived cover, and it keeps its revision obligation. The witnessed covers of `Σ` are then the valid registered covers closed under Axioms 2–4, all of them valid, and the "valid, not merely unverified" of (C3) reduces to "witnessed". A property test checks query conservativity: adding queries changes neither the statuses of the slots of `U(Σ, ∅)` nor `No-Gluts`. *Permits*: covers that ground only once their exhaustiveness is settled against the registry. *Excludes*: collisions that appear only when a compound is queried ([`repro-unverified-cover-no-gluts`](design-review.md#repro-unverified-cover-no-gluts)). *Rejected*: keeping unverified covers authoritative ([`repro-unverified-cover-no-gluts`](design-review.md#repro-unverified-cover-no-gluts)); letting them yield records without authority (opposite records would still collide, so `No-Gluts` would still vary with the query set). Cost: a sub-boundary defined without settling its overlaps with the cells suspends a cover until those overlaps are declared or registered. **Reopen if:** query conservativity fails with valid covers alone, or suspending covers blocks a ratified worked example. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 5 and §5 item 14 (query conservativity) (commit "feat: unverified covers witness nothing; ambiguous cuts need meets when live", commit "spec: unverified covers witness nothing; state query conservativity") |
| `audit-eager-ambiguous-meet` | **The kernel throws on ambiguous meets that nothing needs.** `core.md` §5 item 14 (Role) reports an error where "a meet the program needs is ambiguous", and the oracle reads that lazily (readings `reading-ambiguous-meet-error` and `reading-ambiguous-meet-stops-covers` in `test/oracle/AMBIGUITIES.md`). `src/engine.ts` calls `meetStatus` for every pair of boundaries while collecting `OverlapUnknown` obligations, so `evaluate()` throws whenever any pair is ambiguous, even with no implication tracked and no opposite records; `#assessCover` in `src/boundary.ts` computes the meet of every cell with a sub-boundary before checking whether one cell is already known to overlap it, so the validity check of a cover whose sub-boundaries all lie below cells throws. The differential suite builds no ambiguous topology, so kernel and oracle are not compared there. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 3). Executable reproduction: [`repro-eager-ambiguous-meet-throws`](design-review.md#repro-eager-ambiguous-meet-throws). | **Decided (Norman, 2026-11-28).** The kernel computes a meet only where item 14 needs it: for Scoped Cut once `U(Σ, Q)` holds an implication, for `OverlapUnknown` only between boundaries holding opposite present records, for a cover's validity only for a sub-boundary known to overlap no cell when no other sub-boundary refutes the cover, and for a base change only when it is computed; elsewhere an ambiguous pair is not an error. Item 14's Role states this (the oracle's readings `reading-ambiguous-meet-error` and `reading-ambiguous-meet-stops-covers`), and the differential suite adds ambiguous topologies. *Permits*: evaluating states that hold an ambiguous pair nothing depends on. *Excludes*: errors from meets no rule consults ([`repro-eager-ambiguous-meet-throws`](design-review.md#repro-eager-ambiguous-meet-throws)). *Rejected*: an error for any ambiguous pair of `𝔅(Σ)` (simpler, but one unrelated ambiguity would make every evaluation fail, against item 14's own wording). **Refined (Norman, 2026-11-28).** Scoped Cut needs an ambiguous meet only for an instance over the pair whose `Live` premises are true in the least model of the program read with every `obs` atom false and with the instances over ambiguous pairs left out; otherwise the instance can never fire, and its conclusion boundary decides nothing. This replaces "once `U(Σ, Q)` holds an implication" (the oracle's first reading `reading-ambiguous-meet-error`), under which an unrelated conditional was enough to fail every evaluation, unlike the rules for `OverlapUnknown` and covers. *Rejected*: keeping the coarser rule (simpler to state, but it refuses states whose result does not depend on the meet). **Reopen if:** a result of `Π(Σ)` depends on an ambiguous meet that this rule does not consult. | done: [`core.md` §5](../spec/core.md#5-evaluation-program) item 14, Role (commit "feat: compute meets where needed, keep identifiers unique, complete checks", commit "spec: state identifiers, refinement requests, freshness and needed meets", commit "feat: unverified covers witness nothing; ambiguous cuts need meets when live", commit "spec: unverified covers witness nothing; state query conservativity") |
| `audit-theorem-dependency-gaps` | **Recorded theorems keep authority their derivations no longer have.** The `Theorem` row of `core.md` §5 item 14 makes a recorded theorem depend on the base observations it names and the grounds it requires. (a) `or-cover-intro` and `cover-glue` in `src/deduction.ts` record no dependency on the cover, so after `Withdraw` of the cover, or its invalidation, the theorem stays `Live`. (b) `live-ground` pins the base leaves of the first `Live` entry it finds, so the same facts observed in two orders react differently to `Retract` of one observation, against the Exchange of co-present `Live` grounds (§3 item 11). (c) A `UL-Intuitionistic` theorem admitted under `No-Gluts`, such as `(A ∧ (A → ⊥)) → C` by `ex-falso-bottom`, names nothing, so once later monotone observations break `No-Gluts` it turns an excluded `C` into `Collision`, the explosion §3 item 10 excludes from `UL-Core`. Affects `metatheory.md` MT-6 and MT-8b. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 4). Executable reproduction: [`repro-theorems-outlive-cover`](design-review.md#repro-theorems-outlive-cover). | **Decided (Norman, 2026-11-28).** (a) A recorded theorem names the constraints its derivation uses, covers included, and the `Theorem` row fires only while each is in `C_B` and, for a cover, witnessed, so withdrawing or invalidating one disables the theorem. (b) `live-ground` makes the cited slot a required `Live` ground and names no base observation unless the proof names one explicitly, so a theorem's authority does not depend on observation order. (c) A derivation that uses a rule outside `UL-Core` (`ex-falso-bottom`) can be verified but is not admitted into `Σ`. *Permits*: recorded theorems that lose authority exactly with their dependencies. *Excludes*: theorems that survive `Withdraw` or invalidation of their cover, authority that depends on observation order, and explosion imported from `UL-Intuitionistic` ([`repro-theorems-outlive-cover`](design-review.md#repro-theorems-outlive-cover)). *Rejected*: gating mode theorems on `No-Gluts` inside `Π(Σ)` (needs negation over collisions beyond `obs`, which item 14 forbids); pinning a chosen observation in (b) (keeps the order dependence). **Reopen if:** a recorded `UL-Core` theorem stays `Live` after a dependency it names is retracted, withdrawn or invalidated, or a needed `UL-Intuitionistic` result cannot be used without admitting it into `Σ`. | done: [`core.md` §5](../spec/core.md#5-evaluation-program) item 14 (the `Theorem` row), §3 items 10 and 11 (commit "feat: recorded theorems depend on their covers and cited slots only", commit "spec: restate MT-8b as dependency soundness; theorems name their covers") |
| `audit-mt8b-statement` | **MT-8b is circular or false as worded.** `metatheory.md` MT-8b states that every accepted derivation, "once recorded into `Σ`", yields only grounds that evaluation of `Σ` licenses where its dependencies are `Live`. Read after recording, the `Theorem` row of `core.md` §5 item 14 licenses the recorded ground by construction, so the statement says nothing; read before recording, `Π(Σ)` has no `→I` and no schematic `∀I`, so `B ⊩⁺ (P → P)`, which the checker accepts on an empty `Σ`, is `Open` there, and the statement is false. MT-8b needs a statement with content, for instance that recording a verified derivation preserves MT-3, MT-4 and MT-6 and loses authority with any of its dependencies (see `audit-theorem-dependency-gaps`). Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 4). | **Decided (Norman, 2026-11-28).** MT-8b is restated as dependency soundness: a recorded `UL-Core` theorem is `Live` only while every base observation, constraint and ground it names is in force and `Live`, and its authority is invariant under the order of observations. It stays `[Exploratory]` until a property test binds it, and then becomes `[Tested]`. *Permits*: a claim that tests can refute. *Excludes*: the circular and the false readings of the present wording. *Rejected*: a broader statement bundling MT-3, MT-4, MT-6 and MT-9 across all extensions (too wide to test or prove now); dropping MT-8b (leaves the bridge between the proof checker and evaluation without any claim). **Reopen if:** a property test refutes the restated claim, or a needed property of recorded theorems falls outside it. | done: [`metatheory.md`](../spec/metatheory.md) MT-8b (commit "spec: restate MT-8b as dependency soundness; theorems name their covers", commit "test: recorded theorems follow their dependencies (R7, MT-8b)") |
| `audit-deduction-freshness-and-congruence` | **The proof checker's freshness and congruence differ from the evaluation program.** `forall-intro` and `exists-elim` check eigenvariable freshness against `mentionedHandles()`, which omits handles named only by retracted observations, withdrawn constraints, refinements and other tracked items, although `core.md` §5 item 14 keeps those items tracked. `equiv-subst` rewrites every occurrence of a handle at once and does not check that the new handle belongs to a domain of `𝔅(Σ)`, while §2 item 6 and item 14 rewrite one position at a time over registered handles (oracle readings `reading-universe-congruence-rewrites` and `reading-congruence-rule-rewrite`). Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 4). Executable reproduction: [`repro-freshness-ignores-retracted`](design-review.md#repro-freshness-ignores-retracted). | **Decided (Norman, 2026-11-28).** Eigenvariable freshness in `forall-intro` and `exists-elim` is checked against every handle that `Σ` tracks: the items of retracted observations and withdrawn constraints, refinements, and registered domains. `equiv-subst` rewrites one occurrence at a time, to a handle of a domain in `𝔅(Σ)`, as §2 item 6 and item 14 do. *Permits*: a proof checker and an evaluation program that agree on handles and congruence. *Excludes*: eigenvariables that clash with tracked handles ([`repro-freshness-ignores-retracted`](design-review.md#repro-freshness-ignores-retracted)), and rewrites the evaluation program cannot follow. *Rejected*: freshness against current observations only (a retracted handle could reappear as a fresh eigenvariable while it stays tracked). **Reopen if:** a ratified derivation needs a multi-position rewrite that one-position steps cannot reach. | done: [`core.md` §3](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) item 12, and §2 item 6 (commit "feat: compute meets where needed, keep identifiers unique, complete checks", commit "spec: state identifiers, refinement requests, freshness and needed meets") |
| `audit-classical-check-completeness` | **The `UL-Classical` check accepts states that violate (C3), (C4) or (C6).** `evaluateClassicalSpecialization` in `src/specializations.ts` evaluates only the queried items, so a tracked compound such as `+((P → Q) → P)` with `-P` and `-Q` is never compared with `v(P → Q) = +`; it ignores registered incompatibilities and structural collapses, so both sides of `(P → Q) ⊥ (Q → P)` can receive `+`; `evalOnAtomicCell` short-circuits `∧`, `∨` and the quantifier loops, so a conflicting ground on a skipped sub-item is never checked; and handles named outside quantifiers are not checked against `Dom(B*)`, which (C3) asks for. Affects the kernel check behind MT-9, not its proof, and MT-9b. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 5). Executable reproduction: [`repro-classical-check-misses`](design-review.md#repro-classical-check-misses). | **Decided (Norman, 2026-11-28).** `evaluateClassicalSpecialization` evaluates every level-0 tracked item and every query on every atomic cell without short-circuiting, checks each registered incompatibility (its sides are never both `+` on a cell below its boundary) and structural collapse (its item is `-` there), and checks every handle the items name against `Dom(B*)`, refusing unbound variables. *Permits*: a `UL-Classical` valuation that agrees with every ground and constraint of `Σ`. *Excludes*: accepting states that violate (C3), (C4) or (C6) ([`repro-classical-check-misses`](design-review.md#repro-classical-check-misses)). *Rejected*: documenting the check as partial (the kernel check behind MT-9 could then not reject the states it is meant to reject). **Reopen if:** the complete check refuses a state that (C1)–(C7) admit. | done: [`core.md` §4](../spec/core.md#4-boundary-specialization-theorems) item 13, (C3), (C4) and (C6) (commit "feat: compute meets where needed, keep identifiers unique, complete checks", commit "spec: state identifiers, refinement requests, freshness and needed meets") |
| `audit-m1-indirect-overblocking` | **M1(i)'s indirect-reference graph refuses independent criteria.** `core.md` §2 item 7 links, as one undirected graph, every pair of relations that occur together in an incompatibility, a structural collapse, or a conditional `Live` on any boundary. Two background conditionals with a shared consequence (`Lake(x) → Alive(x)`, `White(x) → Alive(x)`) then connect `Lake` to `White` and refuse a refinement by `Lake` as `M1-circular`, although `Lake` neither aliases nor depends on `White`; conditionals on unrelated boundaries count as well. `refineBoundary` also admits a `targetRelation` that does not occur in the universal, and a refinement that excises no handle. Revisits the M1(i) part of [`audit-m1-criterion-decoupling`](design-review.md#audit-m1-criterion-decoupling). Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 6). Executable reproduction: [`repro-m1-indirect-overblocking`](design-review.md#repro-m1-indirect-overblocking). | **Decided (Norman, 2026-11-28).** M1(i) indirect reference becomes directed, boundary-scoped inference reachability: `δ` refers to the target relation indirectly when `+A` is reachable from `+δ` along the edges item 14 fires, from the antecedent to the consequent of a conditional `Live` on `B` or a boundary above it, and from one side of an incompatibility registered on `B` or above to the exclusion of the other. Shared consequences and shared exclusions no longer link two relations. `refineBoundary` also refuses a `targetRelation` that does not occur in the universal, and a refinement that excises no handle. *Permits*: criteria that share background consequences with the target. *Excludes*: criteria that entail the target, directly or through registered links, which is the immunization M1 blocks; empty and mistargeted refinements ([`repro-m1-indirect-overblocking`](design-review.md#repro-m1-indirect-overblocking)). *Rejected*: the undirected global graph (refuses independent criteria); dropping the indirect check (lets aliases of the target through). **Reopen if:** a criterion that aliases the target passes, or the ratified refinements of worked-examples.md §1 and §2 are refused. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7, M1(i); [`metatheory.md`](../spec/metatheory.md) MT-7 (commit "feat: compute meets where needed, keep identifiers unique, complete checks", commit "feat: M1(i) follows the direction of inference on the refined boundary", commit "spec: state M1(i) as directed, boundary-scoped inference reachability") |
| `audit-identifier-reuse` | **Reusing an observation or theorem identifier silently replaces the earlier entry.** `#addBaseObservation` and `recordTheorem` in `src/engine.ts` overwrite an entry with the same identifier, and `retract` frees an identifier for reuse, unlike constraint identifiers, which are never reused. Under `monotoneOnly`, where `Retract` is refused, observing again under an earlier identifier erases the earlier observation, bypassing that refusal and the non-erasure of M2. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 7). Executable reproduction: [`repro-identifier-reuse-erases`](design-review.md#repro-identifier-reuse-erases). | **Decided (Norman, 2026-11-28).** Base observation and theorem identifiers are unique for the life of an inquiry, as constraint identifiers are: reuse is refused, also after `Retract`. *Permits*: identifiers that each name one transition. *Excludes*: erasing an observation under `monotoneOnly` by reusing its identifier, and silently replacing a theorem ([`repro-identifier-reuse-erases`](design-review.md#repro-identifier-reuse-erases)). *Rejected*: allowing reuse after `Retract` only (the history would then name two observations by one identifier). **Reopen if:** a ratified workflow needs to replace an observation in place. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7 (commit "feat: compute meets where needed, keep identifiers unique, complete checks", commit "spec: state identifiers, refinement requests, freshness and needed meets") |
| `audit-free-handle-policy` | **Observations may name handles outside the boundary's domain.** `observePositive` and `observeNegative` make `HandleAuth` optional and do not check that the handles of the item belong to `Dom(B)`, so unregistered handles enter `U(Σ, Q)`, the proof checker rewrites them by `equiv-subst`, and the `UL-Classical` check accepts them ([`repro-classical-check-misses`](design-review.md#repro-classical-check-misses), part d). `core.md` §2 item 6 does not say whether `Observe±(B, A)` is many-sorted, with the handles of `A` in `Dom(B)` and authenticated under `I_B`, or follows a free logic. A ruling should measure first how many fixtures name handles outside their boundary's domain. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 7). | **Decided (Norman, 2026-11-28).** `Observe±` is many-sorted: every handle of an observed item belongs to `Dom(B)` (§2 item 6), and `HandleAuth`, when given, authenticates it under `I_B`. Before the kernel enforces this, the number of fixtures that name handles outside their boundary's domain is measured, and the ruling is reviewed if that impact is large. *Permits*: handles tied to the boundaries that admit them, consistent with (C3). *Excludes*: unregistered handles entering `U(Σ, Q)`, and proof-checker rewrites to them. *Rejected*: a free logic (needs existence predicates throughout the rules and the quantifier clauses). **Measured (2026-11-28).** Three fixtures and the differential generator named handles outside their boundary's domain; the impact was small, so the kernel enforces the rule and the fixtures were adjusted. **Reopen if:** a ratified example needs to observe an individual before any boundary admits it. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) items 6 and 7 (commit "feat: observations are many-sorted", commit "spec: make observations many-sorted") |
| `audit-boundary-mutation-staging` | **Boundary edits bypass the inquiry stages.** `defineBoundary`, `declareDisjoint`, `defineMeet` and `registerCover` change the boundary system without a transition of `core.md` §2 item 7, so `evaluate()`, which reads the live boundary system, and `evaluateAtStage` at the current stage, which reads the snapshot taken at the last transition, disagree; and a cover registered directly cannot be withdrawn through `Withdraw`. Item 14's `𝔅(Σ)`, "the non-empty boundaries declared in `Σ`", leaves open whether boundary declarations are transitions. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 8). Executable reproduction: [`repro-direct-boundary-edits`](design-review.md#repro-direct-boundary-edits). | **Decided (Norman, 2026-11-28).** Declaring boundaries, disjointness and meets is an inquiry transition. The kernel stages every change of the boundary system: it detects a new boundary-system version and records a `Declare` stage before it evaluates, and it adopts a cover registered directly as a constraint that `Withdraw` can name. *Permits*: `evaluate` and `evaluateAtStage` at the current stage to agree, and every cover to be withdrawable. *Excludes*: [`repro-direct-boundary-edits`](design-review.md#repro-direct-boundary-edits). *Rejected*: forbidding direct boundary edits once an engine exists (breaks the boundary-system-first API that most fixtures use); documenting the split (two answers for one stage). **Reopen if:** staging records a stage that no change of `Σ` caused, or misses one. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7, transition 7 (commit "feat: stage boundary edits as Declare transitions", commit "spec: add Declare as the seventh inquiry transition") |
| `audit-reflection-authority-flattening` | **A stage-indexed reflection reads an `Undetermined` record as excluded.** The kernel gives a reflection the value `+` when its target record is `Live` at the frozen stage and `-` otherwise, so an `Undetermined` authority becomes `Excluded`: a definite answer where `core.md` §5 item 14 reports an undetermined one, against `CHARTER.md` Principle 4. §1 item 3 does not say which value a reflection on an `Undetermined` record takes. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 8). Executable reproduction: [`repro-undetermined-reflection-excluded`](design-review.md#repro-undetermined-reflection-excluded). | **Decided (Norman, 2026-11-28).** A stage-indexed reflection on a record takes `+` when the record is `Live` at its stage, `-` when it is `Quarantined` or absent, and no value when its authority is `Undetermined`, so the reflection stays `Open`. *Permits*: reflections that report no more than item 14 settles. *Excludes*: definite answers about undetermined authority ([`repro-undetermined-reflection-excluded`](design-review.md#repro-undetermined-reflection-excluded)). *Rejected*: `-` for `Undetermined` (the current behavior); both values (would manufacture a collision). **Reopen if:** a ratified use of reflection needs a definite value for an undetermined record. | done: [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3 (commit "feat: reflections on undetermined records get no value", commit "spec: state reflection values by authority and the formal-layer syntax") |
| `audit-unexecuted-syntax` | **Stage-less reflection and recursive references have syntax but no evaluation.** `core.md` §1 items 2 and 3 admit stage-less `Refl_k(J)` and `ref(name)`. The kernel leaves stage-less reflection permanently `Open`, the proof checker refuses it, and `ref` is checked statically by `checkRecursiveDefinitionSystem` but unfolded nowhere. The specification should say which of them belong only to a formal layer and which execute, or give them evaluation rules. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 8). | **Decided (Norman, 2026-11-28).** Stage-less `Refl_k(J)` and `ref(name)` belong to the formal layer only: they are checked for well-formedness and stratification (the Curry firewall of §1 item 3) and receive no value in `UL-Core`, so they stay `Open`. §1 items 2 and 3 and the README say so. *Permits*: the syntax to keep its role in the Curry firewall without unused semantics. *Excludes*: reading them as evaluated items. *Rejected*: specifying finite unfolding or stage-less evaluation now (no ratified use, and it reopens self-reference risks). **Reopen if:** a ratified example needs a stage-less reflection or a recursive reference to carry a value. | done: [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3, Formal-Layer Syntax (commit "spec: state reflection values by authority and the formal-layer syntax", commit "test: reflection values by authority and formal-layer syntax (R13)") |
| `audit-oracle-readings-promotion` | **Load-bearing oracle readings exist only under `test/`.** The clean-room oracle records its readings of `core.md` §2 items 4, 5 and 7 and §5 item 14 in three sections of `test/oracle/AMBIGUITIES.md` (on item 14 as amended in `9c0fd4d`, items 4 and 14 as amended in `5a385ce`, and items 5, 7 and 14 as amended in `fde28ec` and `a7377cf`), all `[Exploratory]`, and the kernel agrees with them on the differential suite. Under the process ruling of [`audit-spec-kernel-coupling`](design-review.md#audit-spec-kernel-coupling), a reading becomes specification only when written into `spec/`. Each reading needs a ruling, and the load-bearing ones need to be written into §2 and item 14 before v0.3.0. Raised by an external review of `dfa0fb9` (2026-11-27, pre-freeze checklist item 9). | **Decided (Norman, 2026-11-28).** The readings of those three sections are ratified. Those that carry semantics are written into the specification: `reading-overlap-unknown-shape` and `reading-overlap-unknown-records` (the shape and trigger of `OverlapUnknown`) into item 14; `reading-ambiguous-meet-error` and `reading-ambiguous-meet-stops-covers` (where an ambiguous meet is an error) into item 14 together with the kernel fix of `audit-eager-ambiguous-meet`; `reading-unknown-overlap-pullbacks`, `reading-registered-cover-judgement` and `reading-cover-revision-obligation` (a blocked base change owes nothing, the range of `B'`, the content of a cover obligation) into item 5; `reading-invalid-derived-cover` and `reading-meet-is-greatest-lower-bound` are already there. `reading-bottom-always-tracked`, `reading-past-transition-items`, `reading-bottom-closure-ignored`, `reading-domain-from-boundary-system`, `reading-overlap-from-meet-status`, `reading-scoped-cut-reads-overlap`, `reading-top-overlap-always-known`, `reading-minimal-witnessed-covers` and `reading-withdrawn-constraints` describe the oracle's representation or follow from the text, and need no new text; `reading-domain-from-boundary-system`'s remark that domain monotonicity is not enforced is out of date (enforced since `2db33cd`) and is dropped. Under `audit-unverified-cover-authority`, the closure of `reading-minimal-witnessed-covers` starts from valid covers only. **Later readings (Norman, 2026-11-30).** `reading-cut-needs-ambiguous-meet`, `reading-local-status-sentence` and `reading-alpha-equivalent-items` are ratified as written, and none needs new text: `reading-cut-needs-ambiguous-meet` follows from item 14's sentence on needed meets, and which instance the error names is the oracle's own choice; item 14 states `reading-local-status-sentence` itself since `15dc22f`; `reading-alpha-equivalent-items`'s spelling with the least `itemKey` is a choice of representation, since every spelling of a class is the same item (item 2). *Permits*: a specification that holds every reading a result of `Π(Σ)` turns on. *Excludes*: semantics that live only under `test/`. *Rejected*: writing every reading into the specification (would put one implementation's representation choices into it). **Reopen if:** a reading kept out of the specification turns out to decide a result of `Π(Σ)`. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 5 and §5 item 14 (commit "spec: write ratified readings into items 5 and 14 and flag pending audits", commit "spec: state identifiers, refinement requests, freshness and needed meets"); `reading-cut-needs-ambiguous-meet`, `reading-local-status-sentence` and `reading-alpha-equivalent-items` in `test/oracle/AMBIGUITIES.md` (commit "test: record the ratification of oracle readings A40, A41 and A43") |
| `audit-terminology-drift` | **Descriptive text lags the ratified semantics.** In `docs/glossary.md`, `Inference Quarantine` still cites source-SCC conflict locking instead of `Π(Σ)` and the two status axes, `Pure Cancellation (Retract)` omits `Withdraw`, `Boundary-Scoped Quantifiers` omits `CloseDomain`, and `Structural Anti-Immunization (M1)` lists M1(i)–(iii) without M1(iv) (external review, pre-freeze checklist item 10). In `core.md`, the Scoped Cut of §3 item 11 and the Meet Collision Corollary of item 9 still read the meet condition as `B₁ ⊓ B₂ ≠ ⊥_B`, where item 4 and item 14 now ask for a known overlap (found while checking the review). | **Decided (Norman, 2026-11-28).** Update the four glossary entries to the evaluation program `Π(Σ)` with the two status axes, `Withdraw`, `CloseDomain` and M1(iv), and make the meet conditions of §3 items 9 and 11 read "known to overlap", as items 4 and 14 do. *Permits*: descriptive text that agrees with the ratified items. *Excludes*: definitions that teach superseded mechanics. *Rejected*: deleting the glossary entries (they carry the terminology boundaries that AGENTS.md §2 item 3 asks to record). **Reopen if:** a descriptive passage again disagrees with a ratified item it describes. | done: [`core.md` §3](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) items 9 and 11; [`glossary.md`](glossary.md) (commit "spec: write ratified readings into items 5 and 14 and flag pending audits", commit "docs: update four glossary entries to the ratified semantics") |
| `audit-declare-monotone-revocation` | **Under `monotoneOnly`, a boundary edit can withdraw or disable a constraint that `Retract` and `Withdraw` may not touch.** `monotoneOnly` refuses `Retract` and `Withdraw` (`core.md` §4 item 13, "forbid `Retract` and `Withdraw`"), but `#syncBoundaries` in `src/engine.ts` stages every change of the boundary system as a `Declare` without checking what it removes. Three edits each lose a conclusion: `withdrawCover` on the boundary system removes a cover as `Withdraw` would; a new boundary below a cover's target, of unknown overlap with every cell, leaves the cover unverified; and a registered meet makes every boundary below both members of its pair refine it (item 4), which can give the meet, as a cover's target, such a new sub-boundary. In each case `T ⊩ P`, grounded through the cover, returns to `Open` in an engine created with `monotoneOnly`. Found on 2026-11-28 while closing `audit-evidence-label-integrity`, reproduced at commit `ea8198d`. Executable reproduction: [`repro-monotone-edits-disable-cover`](design-review.md#repro-monotone-edits-disable-cover). | **Decided (Norman, 2026-11-28).** Under `monotoneOnly`, a `Declare` may only add to `Σ`. The kernel refuses to stage boundary edits that withdraw a registered cover, leave a cover witnessed at the current stage unwitnessed, or invalidate a closure ([`audit-top-domain-quantifiers`](design-review.md#audit-top-domain-quantifiers)); the error names the constraint, nothing is recorded, and the engine refuses every transition and evaluation until the boundary system restores it, for example by registering the cover again or by declaring structure that settles the new sub-boundary's overlap with a cell. A new `Collision` stays admitted, as after `Observe`, since `No-Gluts` governs it. *Permits*: `monotoneOnly` to mean that no constraint of `C_B` loses its standing, whichever route the change takes. *Excludes*: [`repro-monotone-edits-disable-cover`](design-review.md#repro-monotone-edits-disable-cover). *Rejected*: staging the edit and marking the inquiry as no longer monotone, so the closure checks of item 13 refuse it (the engine keeps running, but `monotoneOnly` guarantees nothing); refusing only `withdrawCover` and documenting the effect of new structure on cover validity as non-monotone (leaves two of the three reproductions). **Reopen if:** a `Declare` admitted under `monotoneOnly` removes a `Live` conclusion other than through a new `Collision`, or a refused `Declare` withdraws or invalidates nothing. | done: [`core.md`](../spec/core.md) §2 item 7, transition 7, and §4 item 13 (commit "feat: refuse Declare stages that revoke constraints under monotoneOnly", commit "spec: give the top boundary the union domain and restrict Declare under monotone growth") |
| `audit-top-domain-quantifiers` | **Quantifiers over `⊤_B` range over no handle, so a closure of `⊤_B` grounds every universal over it.** Item 6 lets an observation on `⊤_B`, "which keeps no handle registry", name "the handles of every declared boundary", but `handlesOf(⊤_B)` in `src/boundary.ts` returns that empty registry, and the kernel and the oracle both enumerate a quantifier's instances through it. After `CloseDomain(⊤_B)`, `∀(x : ⊤_B) Q(x)` is `Grounded` with no witness, as over an empty domain, and stays `Grounded` beside a `Live` `−Q(h1)` on `⊤_B`, since no instance can serve as its counterexample. Item 7 states that a closure "anchors the handle set it witnessed and becomes invalid if `Dom(D)` changes", but the kernel records only the closed domain, so nothing would notice a change of `Dom(⊤_B)`, the one domain a `Declare` can change. Found on 2026-11-28 with [`audit-declare-monotone-revocation`](design-review.md#audit-declare-monotone-revocation), reproduced at commit `ea8198d`. Executable reproduction: [`repro-top-closure-grounds-universal`](design-review.md#repro-top-closure-grounds-universal). | **Decided (Norman, 2026-11-28).** `Dom(⊤_B)` is the union of the domains of the declared boundaries, for quantifiers as for observations. A declared boundary's domain never changes, so `Dom(⊤_B)` is the only domain a transition changes: it grows when a `Declare` adds a boundary with a new handle. `CloseDomain(D)` records the handle set of `Dom(D)` it witnessed and gates enumeration only while `Dom(D)` equals that set; an invalid closure stays a constraint of `C_B` that `Withdraw` can name, and under `monotoneOnly` a `Declare` that invalidates one is refused. The kernel and the oracle both read `Dom(⊤_B)` through `handlesOf`. *Permits*: universals and existentials over the widest boundary, whose enumeration sees every handle an observation there may name. *Excludes*: [`repro-top-closure-grounds-universal`](design-review.md#repro-top-closure-grounds-universal). *Rejected*: refusing `⊤_B` as a quantifier or closure domain (loses quantification over the one boundary every observation may use). **Reopen if:** an observation on `⊤_B` may name a handle that a quantifier over `⊤_B` does not range over, or a closure gates enumeration over a handle set other than the one it witnessed. | done: [`core.md`](../spec/core.md) §2 item 6 and item 7, transition 5; `test/oracle/AMBIGUITIES.md` `reading-top-domain-and-closures` (commit "feat: range quantifiers over the top boundary across every declared handle and anchor closures", commit "spec: give the top boundary the union domain and restrict Declare under monotone growth", commit "test: record the oracle's reading of the top-boundary domain and closures in force") |
| `audit-composite-key-collision` | **Internal keys joined with a separator collide, so a meet is not the greatest lower bound, an invalid cover is witnessed, and congruence chains through terms that differ.** Boundary identifiers are strings, which may hold the NUL character, but `src/boundary.ts` keys a pair of boundaries by its members joined with `"\0"` (`pairKey`), a cover by its sorted cells joined the same way (`coverSignature`) and a base change by its target and that signature, and `#computeUp` splits a registered meet's key at `"\0"` to recover its pair. Distinct pairs or covers then share a key. (a) After `declareDisjoint("a", "b\0c")`, `meetStatus("a\0b", "c")` reads that declaration and returns `disjoint`, although `E`, declared under `a\0b` and `c`, lies below both: the meet is not the greatest lower bound of `core.md` §2 item 4. (b) With `{x\0y, z} ▷ T` registered, `judgeCover` finds `{x, y\0z} ▷ T` invalid while `isWitnessedCover` reports it witnessed, against item 5, by which an invalid cover witnesses nothing. (c) `src/deduction.ts` keys a theorem's ground dependencies and the covers a derivation uses the same way, so the grounds `(B, +, s\0+\0R)` and `(B\0+\0s, +, R)` merge into one, and the theorem outlives the retraction of the second. (d) `src/engine.ts` looks up the next step of `≈` transitivity by boundary and handle joined with NUL, so `a ≈_x y\0z` and `z ≈_{x\0y} w`, which share no term, ground `a ≈_x w` on `x\0y`; and it keys a witnessing entry by its slot and its leaves joined with a comma, so an observation named `a,b` hides the entry that rests on the observations `a` and `b`. The engine also joins with NUL the cover signatures that `#revocation` compares under `monotoneOnly` and the handle set a closure anchors, and the oracle in `test/oracle/pi-sigma.ts` joins its row and congruence keys the same way, so the differential suite agrees with the kernel on (d). Found on 2026-11-29 during the survivor triage of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), reproduced at commit `04020bb`. Executable reproduction: [`repro-nul-joined-keys-merge`](design-review.md#repro-nul-joined-keys-merge). | **Decided (Norman, 2026-11-29).** Every internal composite key is built with an encoding that cannot collide, `JSON.stringify` of the list of its parts, and a pair is read back by parsing its key; the API places no new restriction on identifiers. *Permits*: boundary, relation and handle identifiers of any string, NUL included, with meets, covers and dependencies kept apart. *Excludes*: [`repro-nul-joined-keys-merge`](design-review.md#repro-nul-joined-keys-merge); two distinct pairs, covers, dependencies or handle sets under one key. *Rejected*: refusing identifiers that hold NUL (narrows the types the API declares to protect an internal representation, and every module that builds keys would need the same check); another separator (any character a string may hold collides in the same way, as the comma of the witness key shows). **Reopen if:** two distinct pairs, covers, ground dependencies or handle sets are found under one internal key. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) items 4 and 5, bound to `test/composite-keys.test.ts`; `src/boundary.ts`, `src/deduction.ts`, `src/engine.ts` and `test/oracle/pi-sigma.ts` (commit "feat: build internal composite keys as JSON so no two of them collide", commit "spec: bind the level, top-boundary meet and key collision tests to CORE-3 to CORE-5") |
| `audit-top-boundary-meet` | **A registered meet whose pair holds `⊤_B` need not be the greatest lower bound.** `core.md` §2 item 4 makes a registered meet the greatest lower bound of its pair, and `defineMeet` in `src/boundary.ts` enforces it by inferring that every boundary below both members lies below the meet, refusing the meet when two distinct boundaries would then refine each other. That check skips `⊤_B`, and a boundary declared with `parents: []` has no `⊤_B` in its up-set, although `refines(x, ⊤_B)` holds for every `x`. So `defineMeet(⊤_B, ⊤_B, M)` is accepted for any `M`: `meetStatus(⊤_B, ⊤_B)` still returns `⊤_B`, while every boundary but `⊤_B`, those defined later included, is inferred to refine `M`, which acts as a second top, against `⊤_B ⊓ ⊤_B = ⊤_B`. For `X` declared with `parents: []` and `m` below it, `defineMeet(X, ⊤_B, m)` is accepted, where with the default parents the same call is refused; `X` then lies below both members of the pair but not below their registered meet. Found on 2026-11-29 during the survivor triage of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), reproduced at commit `04020bb`. Executable reproduction: [`repro-top-pair-meet-below-glb`](design-review.md#repro-top-pair-meet-below-glb). | **Decided (Norman, 2026-11-29).** Every boundary's up-set holds `⊤_B`, a boundary declared with `parents: []` included, and the check of inferred refinement no longer skips `⊤_B`. `defineMeet(a, a, m)` and `defineMeet(a, ⊤_B, m)` are then accepted only for `m = a`, `a = ⊤_B` included. *Permits*: `parents: []` as a root directly under `⊤_B`; a meet registered for a pair that holds `⊤_B` when it is the pair's greatest lower bound. *Excludes*: [`repro-top-pair-meet-below-glb`](design-review.md#repro-top-pair-meet-below-glb); a boundary other than `⊤_B` that `⊤_B` refines. *Rejected*: requiring `meetId = a` in `defineMeet` whenever `a ⊑ b` (repairs the meet while the up-sets still disagree with `refines` on `⊤_B`); refusing a pair that holds `⊤_B` unless the meet is its other member (the same repair, for `⊤_B` alone). **Reopen if:** a meet is registered for a pair of which it is not the greatest lower bound, or an up-set and `refines` disagree on whether one boundary lies below another. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 4, bound to `test/top-boundary-meet.test.ts`; `src/boundary.ts` (commit "feat: keep the top boundary in every up-set and check meets above it", commit "spec: bind the level, top-boundary meet and key collision tests to CORE-3 to CORE-5") |
| `audit-reflection-level-domain` | **The Curry firewall accepts reflection levels that are not natural numbers.** `core.md` §1 item 3 gives every item and judgment a level `n ∈ ℕ`, and `checkRecursiveDefinitionSystem` in `src/syntax.ts` refuses a definition whose own level is not a non-negative integer, but checks neither a reflection's level nor the values of `externalLevels`, both typed `number`. Every comparison with `NaN` is false, so `K (level 1) := Refl_NaN(B ⊩- K)`, the Liar-shaped self-reference that every integer level refuses, passes with `minLevel: NaN`, and so does a status reflection at level `NaN`; `Refl_1.5` passes at level 3, and external levels of `NaN` and `-1` pass. Evaluation in `src/engine.ts` and `refl-intro` in `src/deduction.ts` refuse a non-integer level for the reflection they evaluate, but compare it with the level of its target, which a `NaN` level nested inside makes `NaN`: `Refl_0@Σ_0(B ⊩+ Refl_NaN(B ⊩+ P))` receives a value and passes `refl-intro`, where both refuse `Refl_0@Σ_0(B ⊩+ Refl_0(B ⊩+ P))`. Found on 2026-11-29 during the survivor triage of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), reproduced at commit `04020bb`. Executable reproduction: [`repro-non-natural-reflection-levels`](design-review.md#repro-non-natural-reflection-levels). | **Decided (Norman, 2026-11-29).** Every reflection level and external level is held, as a definition's own level is, to a non-negative integer. `checkRecursiveDefinitionSystem` refuses any other value with `stratification-violation`, the violation it gives a definition's invalid level, since a level outside `ℕ` defeats the stratification comparisons; evaluation gives no value to, and `refl-intro` refuses, a reflection whose item holds a reflection of any other level. Integer levels behave as before. *Permits*: the comparisons of §1 item 3 to decide every reflection that reaches them. *Excludes*: [`repro-non-natural-reflection-levels`](design-review.md#repro-non-natural-reflection-levels); a level outside `ℕ` that passes a stratification check. *Rejected*: a new violation kind (the failure is one of stratification, reported as such for a definition's own level, and a new kind widens `WellFormedResult` for every caller); checking levels in the constructors `refl` and `reflStatus` (they check nothing else about an item, and an item of the declared type need not come from them). **Reopen if:** a level outside `ℕ` reaches a stratification comparison without being refused, or an integer level is refused that the comparisons of §1 item 3 admit. | done: [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3, bound to `test/reflection-levels.test.ts`; `src/syntax.ts`, `src/engine.ts` and `src/deduction.ts` (commit "feat: refuse reflection and external levels outside the natural numbers", commit "spec: bind the level, top-boundary meet and key collision tests to CORE-3 to CORE-5") |
| `audit-item-key-injectivity` | **`itemKey` writes names as they are, so items whose names hold its punctuation share a key, and the kernel takes them for one item.** `itemKey` in `src/syntax.ts` is the identity the kernel, the proof checker and the oracle give an item. It joins relation, role and handle names with `(`, `:`, `,` and `)`, and writes the names of a congruence, of a quantifier's variable and domain, of a reflection's boundary and of a reference between the spaces and symbols of their forms, all unescaped. Names are arbitrary strings, so `P(a: "b,c:d")` and `P(a: b, c: d)` both read `P(a:b,c:d)`, and the congruences `a ≈_{B x} b` and `a ≈_B {x b}` both read `(a ≈_B x b)`; observing `+` of the first atom and `−` of the second on one boundary gives a `Collision` between two different items. Likewise `collectRelations` writes the congruence on `B` as `≈_B`, which is also the name of a relation one may declare, so M1(i)'s checks of the target relation take one for the other. Found on 2026-11-29 while closing [`audit-composite-key-collision`](design-review.md#audit-composite-key-collision), reproduced at commit `2022a7c`. Executable reproduction: [`repro-key-punctuation-merges-items`](design-review.md#repro-key-punctuation-merges-items). | **Decided (Norman, 2026-11-29).** `itemKey` writes a name as a JSON string literal when the name is empty or holds whitespace, a quote, or one of the characters that delimit names or open a form in a key, `( ) [ ] , : @ ~ ∀ ∃ ≈ ⊓ ⊩ ∧ ∨ →`, and as it is otherwise, so the key of an item whose names hold none of them is unchanged. `collectRelations` writes a relation by the same rule, and a congruence as `≈_` followed by its boundary so written: a relation name that holds `≈` is quoted, and never reads as a congruence. *Permits*: names of any string, with keys that read back to one item; the keys of items with ordinary names, which tests and messages quote, kept as they are. *Excludes*: [`repro-key-punctuation-merges-items`](design-review.md#repro-key-punctuation-merges-items); two items, or a relation and a congruence, under one key. *Rejected*: quoting every name, or keying an item by its JSON (every key that tests, messages and documents quote would change); refusing names that hold the punctuation (narrows the types the API declares, as [`audit-composite-key-collision`](design-review.md#audit-composite-key-collision) declined to). **Reopen if:** two distinct items of the declared types share a key, a relation and a congruence share an entry of `collectRelations`, or an item whose names hold none of the listed characters changes its key. | done: the items of [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) items 1 and 2 now have one key each in `src/syntax.ts` (`nameKey`, `itemKey`, `collectRelations`), and M1's checks of the target relation in `src/engine.ts` read it, tested by `test/item-key.test.ts` (commit "feat: quote names that hold the item key's punctuation so keys stay injective") |
| `audit-closure-pass-bound` | **The cover closure gives up after a pass bound that nothing shows sufficient.** `witnessedCoversOf` in `src/boundary.ts` closes the witnessed covers under Transitivity and Meet-Stability pass by pass, and throws "did not converge" after `2·|𝔅| + 3` passes, which its comment calls a resource limit reported under item 14. No input is known on which the bound binds: 15,000 random boundary systems and families built for long derivations all converged within 8 passes, where the bound allowed 25 to 87, so no test can observe it, and its 8 mutants survive every run (run 46213935195). Nor is it proved: each pass extends every derivation by a step, but how high a minimal derivation can grow where base changes and transitivity interleave is not bounded. A bound that is neither needed nor proved may refuse a closure that terminates. Found on 2026-11-29 during the survivor triage of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding), at commit `2022a7c`. No reproduction: no input is known on which the bound binds. | **Decided (Norman, 2026-11-29).** The closure runs until a pass adds no cover, with no pass bound; the cell cap `MAX_COVER_CELLS` stays, reported where it would cut the closure short. The closure terminates: `admit` only adds covers and never removes one, the covers of a boundary are sets of at most 16 defined boundaries, of which there are finitely many, and `baseChanged` only grows, so each pass either adds a cover or is the last. *Permits*: every closure to complete, whatever the depth of its derivations. *Excludes*: a closure refused for its depth alone; code whose effect no known input can observe. *Rejected*: keeping the bound and proving it (no proof was found); a larger bound (as unproved, and as unobservable). **Reopen if:** the closure is found not to terminate, or its running time on boundary systems in use calls for a reported resource limit. | done: the closure of [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 5 in `src/boundary.ts` (`witnessedCoversOf`), its termination argued in the code, tested by `test/cover-closure.test.ts` (commit "test: pin the cover closure's fixed point on derivations of many steps", commit "feat: close the witnessed covers until a pass adds none, without a pass bound") |
| `audit-alpha-equivalent-items` | **Items that differ only in the names of their bound handle variables are two items to the kernel and the oracle, so renaming a binder hides a conflict.** `core.md` §1 items 1 and 2 give the syntax handle variables and the binders `∀(x : D)` and `∃(x : D)`, and §5 item 14 builds `U(Σ, Q)`, its rows and `Collision` over items, but no sentence says when two items are the same item. The kernel (`src/engine.ts`, `src/deduction.ts`, `src/specializations.ts`) and the clean-room oracle (`test/oracle/pi-sigma.ts`) take two items for one exactly when their `itemKey` (`src/syntax.ts`) agree, and `itemKey` writes the name of a bound variable. So `∀(x : D) P(s: x)` and `∀(y : D) P(s: y)` have two rows: observing `+` of the first and `−` of the second on one boundary gives `Grounded` and `Excluded` and no `Collision`, a gap in No-Gluts; an observation of one gives the other nothing; and the proof checker refuses a step whose item differs from the one its rule expects only in a bound name. `substituteHandle` avoids capture by renaming an inner binder `x` to `x_1` when it substitutes a handle `x` under it, and that renaming changes the instance's item as well. Found on 2026-11-29 during phase 2 of [`formal-lean-sealing`](design-review.md#formal-lean-sealing), while translating `Π(Σ)` into Lean with locally nameless binders, and reproduced at commit `59fd51e`. Executable reproduction: [`repro-bound-renaming-hides-conflict`](design-review.md#repro-bound-renaming-hides-conflict). | **Decided (Norman, 2026-11-29).** Two items that differ only in the names of the handle variables their quantifiers bind are the same item (α-equivalence), wherever the specification compares items: in `U(Σ, Q)`, its rows, observations and `Collision` (item 14), and where a rule of items 11 and 12 matches one item against another. A quantifier binds its variable in its body and in its constraint `[δ]`; free handles and the names of relations, roles, boundaries and references count as written. This is a convention adopted on purpose and flagged under AGENTS.md §2 item 1: first-order syntax and the λ-calculus read bound variables so, and it is chosen here because the alternative leaves [`repro-bound-renaming-hides-conflict`](design-review.md#repro-bound-renaming-hides-conflict)'s gap open, not because it is inherited. "The same item" is syntactic: the calculus has no way to tell the two apart. It brings back nothing of the quarantined *Identity / Object* of [`docs/glossary.md`](glossary.md), and handles still relate only through `≈_B`. The kernel and the oracle compare items by `alphaKey` (`src/syntax.ts`), the JSON of a tree that holds each bound occurrence as the depth of its binder and each binder without its name, and show each class by the member with the least `itemKey`, which every order of building `U(Σ, Q)` reaches alike; `itemKey` stays the key that messages, history and reports show. *Permits*: observations, constraints, theorems, proof steps and queries that spell an item's bound variables any way; capture renaming that changes no item. *Excludes*: [`repro-bound-renaming-hides-conflict`](design-review.md#repro-bound-renaming-hides-conflict); opposite records of one item escaping `Collision` through a renamed binder; two rows for one item. *Rejected*: letting binder names count (keeps [`repro-bound-renaming-hides-conflict`](design-review.md#repro-bound-renaming-hides-conflict)'s gap: any conflict can be hidden by renaming a binder, and the capture renaming of `substituteHandle` changes items that nothing asked to change); writing a canonical renaming of binders into `itemKey` (every key that tests, messages, documents and the oracle's ground program quote for a quantified item would change, as [`audit-item-key-injectivity`](design-review.md#audit-item-key-injectivity) declined for its own fix). **Reopen if:** two items that differ only in the names of bound variables receive different statuses, rows or proof-step verdicts; two items that differ otherwise (a free handle, a name, or the binder an occurrence refers to) share an `alphaKey`; or the member shown for a class depends on the order in which `U(Σ, Q)` is built. | done: Sameness Up to Bound Variables in [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 2; `alphaKey` in `src/syntax.ts`, by which `src/engine.ts`, `src/deduction.ts`, `src/specializations.ts` and the oracle compare items (`reading-alpha-equivalent-items` of `test/oracle/AMBIGUITIES.md`); tested by `test/alpha-equivalent-items.test.ts` and the `alpha-variants` suite of `test/differential.test.ts` (commit "spec: take items up to the renaming of bound handle variables", commit "feat: take items up to renaming of bound handle variables", commit "test: alpha-equivalent items share a key, a row and a proof step", commit "test: compute Π(Σ) in the oracle over items up to renaming of bound variables") |
| `audit-item-key-role-order` | **`itemKey` orders an atom's roles with `localeCompare`, which ties distinct names, so one atom has two keys and its opposite records escape `Collision`.** `itemKey` in `src/syntax.ts` sorts the roles of an atom by role, then by handle, with `String.prototype.localeCompare`. Under ICU some distinct strings compare equal: an ignorable character such as NUL, or canonically equivalent sequences such as `é` and `e` followed by U+0301. The sort is stable, so two roles that tie on both keep the order they were given in, and `P(r: a, r\0: a\0)` and `P(r\0: a\0, r: a)`, one atom by the role-indexed form of `core.md` §1 item 1, read `P(r:a,r\u0000:a\u0000)` and `P(r\u0000:a\u0000,r:a)`. Observing `+` of the first and `−` of the second on one boundary gives `Grounded` and `Excluded` and no `Collision`. The order also follows the locale the process runs in. Found on 2026-11-29 while fixing [`audit-alpha-equivalent-items`](design-review.md#audit-alpha-equivalent-items), reproduced at commit `59fd51e`. Executable reproduction: [`repro-locale-compare-ties-roles`](design-review.md#repro-locale-compare-ties-roles). | **Decided (Norman, 2026-11-29).** Roles are ordered by UTF-16 code units: in `itemKey`, which shows items, by their names, role first and handle second; in `alphaKey`, which decides whether two items are the same, by the JSON of each role and its handle, which begins with the role. Either order ties only identical role-handle pairs. Names are compared exactly as written, with no Unicode normalization: `é` and `e` followed by U+0301 stay two names. Names are opaque identifiers that an inquiry declares, as [`audit-composite-key-collision`](design-review.md#audit-composite-key-collision) kept them when it left names unrestricted: two handles whose names look alike but differ in code units were declared apart, each with its own individuation criterion (`core.md` §2 item 6), so keeping them apart hides no conflict. *Permits*: one key for an atom, whatever order its roles come in and whatever locale runs the kernel. *Excludes*: [`repro-locale-compare-ties-roles`](design-review.md#repro-locale-compare-ties-roles); a key that depends on the order of roles or on the locale. *Rejected*: imitating `localeCompare` and its ties in `alphaKey` (keeps [`repro-locale-compare-ties-roles`](design-review.md#repro-locale-compare-ties-roles)'s gap); normalizing names (every entry point, from observations and constraints to domains, proofs and queries, would have to apply it alike, or it recreates the kind of mismatch fixed here, and it would merge handles declared apart). **Reopen if:** an atom has two keys, a key depends on the locale or on the order of the roles given, or two names that differ in code units are taken for one. | done: the role order of `itemKey` and `alphaKey` in `src/syntax.ts`, both sorted by `Array.prototype.sort` with no comparator, which orders strings by code units, under the role-indexed form of [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 1; tested by `test_an_atom_has_one_key_whatever_the_order_of_its_roles` in `test/item-key.test.ts` (commit "feat: take items up to renaming of bound handle variables", commit "test: alpha-equivalent items share a key, a row and a proof step", commit "feat: sort an atom's roles in itemKey with no comparator") |
| `audit-mt4-selective-survival` | **MT-4 (3), Selective Survival, is false as stated.** It said that when `Σ₁` adds `Observe⁻(B₂, A, w)` to `Σ₀`, with `B₁ ⊓ B₂ = ⊥_B`, every ground `(B₁, ±Y [π])` `Live` in `Σ₀` whose provenance DAG `π` has no node `(B_sup, X)` with `B₂ ⊑ B_sup` stays `Live` in `Σ₁`. Reading it against item 14 to prove it in Lean found two states that refute it; `decide` checks both on the Lean translation, and `evalPi` accepts both. (a) *A node with a sub-boundary that overlaps `B₂`.* The boundaries are `⊤_B`, `B_mid`, `B₁ ⊑ B_mid`, `B₂` and `B_mid ⊓ B₂`, with `B₁ ⊓ B₂ = ⊥_B`. `Σ₀` observes `+P` on `B_mid`, so `live(B₁, +, P)` holds by heredity, through nodes on `B_mid` and `B₁`, neither above `B₂`. `Σ₁` adds `-P` on `B₂`; heredity carries it onto `B_mid ⊓ B₂`, where it collides with the inherited `+P`, the collision obstructs `B_mid`, and `live(B₁, +, P)` becomes false. This is the upstream quarantine of item 10 working as designed, so the hypothesis was wrong, not the program: a collision obstructs every boundary above its own, so a node is at risk when it has a sub-boundary at or below `B₂`, not only when it lies above `B₂`. (b) *A collision already in `Σ₀`.* The boundaries `⊤_B`, `B₁` and `B₂`, with `B₁` and `B₂` disjoint, and `Dom(⊤_B)` a single closed handle. `Σ₀` has `+(P ∨ C)`, `+(P → E)`, `+(C → E)` and `-E` on `⊤_B`, and `-∀(x : ⊤_B ⊓ [E]) R(x)` on `B₁`. `∨E` grounds `+E` on `⊤_B`, which collides with `-E`, so `-E` is not `Live`, and `-∀…` on `B₁` is `Live` from its Base node alone. `Σ₁` adds `-(P ∨ C)` on `B₂`: the collision on `(B₂, P ∨ C)` obstructs `(⊤_B, P ∨ C)`, `∨E` no longer fires, `-E` becomes `Live`, `∀` generic grounds `+∀…` on `⊤_B`, heredity carries it onto `B₁`, and `-∀…` on `B₁` is no longer `Live`. Removing a record can free another, so `Σ₁` can gain `Live` records. The test bound to MT-4 (`test_quarantine_upstream_obstruction_and_selective_survival` in `test/calculus-and-quarantine.test.ts`) missed both: its `Σ₀` is collision-free (it asserts `snap0.isCollisionFree()`), which rules out (b), and no node of its DAG has a sub-boundary that overlaps `B₂`, which rules out (a). | **Decided (Norman, 2026-11-30).** Restate (3) with the premises its proof needs, and prove it in Lean to `Proved`. The premises: no `(B, X)` is in `Collision` in `Σ₀`; `A` already belongs to `U(Σ₀, Q)`; no witnessed cover of a boundary not at or below `B₂` has a cell at or below `B₂`; and no node of `π` lies on a boundary with a non-empty sub-boundary at or below `B₂`. The node condition says "non-empty" because `⊥_B` lies below every boundary and would otherwise leave no node allowed. The Lean theorem covers observations of either polarity added on boundaries at or below `B₂`, which includes the "derived exclusions native to `B₂`" of the first statement, and needs no disjointness of `B₁` and `B₂`. *Permits*: the survival of every ground whose DAG keeps clear of the boundaries at or below `B₂`, from a collision-free `Σ₀`. *Excludes*: a survival claim for nodes with a sub-boundary at or below `B₂`, or from a `Σ₀` that already has a `Collision`. *Rejected*: withdrawing (3) from MT-4 into a later claim (the restated claim is provable now, and the counterexamples show what each premise is for); keeping the first statement as `Tested` (it is false, and a bound test that passes on states it never reaches is no evidence for it). **Reopen if:** a model of witnessed covers lets the cover condition be dropped (the MT-5 phase of [`formal-lean-sealing`](design-review.md#formal-lean-sealing)), or a state that meets the restated premises loses a clear ground. | done: MT-4 (3) in [`metatheory.md` §3](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability), `Proved` by `pi_mt4_selective_survival` of `formal/ULFormal/Pi/MT4.lean`; the two states are `upstream_counterexample`, `ancestor_counterexample₀` and `ancestor_counterexample₁` of `formal/ULFormal/Pi/ExamplesMT34.lean` (commit "feat: prove MT-3 and MT-4 for Π(Σ) in Lean", commit "test: exhibit states for the MT-3 and MT-4 readings in Lean", commit "spec: raise MT-3 and MT-4 to Proved by their Lean theorems") |
| `audit-mt9b-statement` | **MT-9b's open statement cannot be proved as written.** Stating MT-9b for a proof against the rule table of `core.md` §5 item 14 found five gaps. (1) (C3) fixes `B*` "with finest congruence `≈_{B*}`", which reads either as identity of handles or as the congruence that its grounded equivalences generate. MT-9 uses only substitutivity and holds under either reading, but MT-9b must fix one, as the maintainer's review of MT-9 noted. Identity of handles would import a unique-names assumption (AGENTS.md §2 item 1) and refuse every state that grounds `+(a ≈_{B*} b)` for distinct handles, which the kernel's `UL-Classical` check (`src/specializations.ts`) accepts; no test pins either reading. (2) "The base agrees with these valuations on every boundary" says nothing for a boundary with no atomic cell below it, nor of witnessed covers whose cells the atomic cells do not refine. (3) Each `v₀^c` values only the items "over `Dom(c)`", but downward heredity carries a ground `+R(h)` from a boundary above `c` down to `c` even when `h ∉ Dom(c)`, so agreement must speak of such items on `c`. (4) Every quantifier domain is assumed closed and non-empty, which `Σ` need not be and the rules do not need. (5) "Closing `Σ` under the rules of §3 together with (C6) and (C7)" is not a program of item 14, so it has no well-founded model whose `Collision` the result could speak of. | **Decided (Norman, 2026-11-30).** (1) (C3) takes the congruence of `B*` to be the one its grounded equivalences generate: the least congruence on `Dom(B*)` that relates `t` and `u` whenever `B* ⊩⁺ t ≈_{B*} u`, which is identity of handles when no equivalence between distinct handles is grounded. WE-4 restates (C3) and follows. (2) MT-9b adds Coverage and requires agreement on every boundary: every boundary has an atomic cell below it, and each atomic cell below the target of a witnessed cover refines one of the cover's cells. Every `Σ` meets Coverage, because `𝔅(Σ)` is finite and a witnessed cover is valid (item 5); it is stated because the proof takes the cells and covers as given. (3) Each `v₀^c` is total: it values every closed atom and congruence item, whatever handles it names, independently of the order of an atom's roles. Its congruence part is symmetric and transitive for every boundary `D`, and also reflexive on `Dom(D)` and substitutive when `c ⊑ D`, as the rules of item 14 use it. (4) Closed, non-empty domains are not a hypothesis of MT-9b, whose valuations range over `Dom(D)` as `Σ` holds it; they stay in (C3) for MT-9. (5) Conclusion (c) states the closure: (a) Soundness and (b) No-Gluts still hold when the records `(c, v^c(A), A)`, for every cell `c` and every item `A` of `U(Σ, Q)`, are added to `Π(Σ)` as facts; these contain every record that (C5)–(C7) require on the cells. MT-9b becomes `Tested` with a property test bound to it. A Lean proof against the rule table follows, and MT-9b becomes `Proved` once the maintainer has reviewed it. *Permits*: grounded identifications of distinct handles on an atomic cell under `UL-Classical`; empty or unclosed quantifier domains under MT-9b's hypotheses. *Excludes*: a unique-names reading of (C3); a statement of MT-9b about a closure that has no well-founded model. *Rejected*: identity of handles for (C3) (it imports a unique-names assumption, refuses states the kernel accepts, and would need a kernel change); closed, non-empty domains as a hypothesis of MT-9b (it only weakens the result, since the quantifier rules are sound for any `Dom(D)`); adding `→`-introduction instances to `Π(Σ)` for (C6) (it changes item 14 in order to state a metatheorem about it). **Reopen if:** a proof of MT-9b against item 14 fails on a rule that these hypotheses do not cover, or the `UL-Classical` check comes to require identity of handles. | done: (C3) in [`core.md` §4](../spec/core.md#4-boundary-specialization-theorems) item 13 and its restatement in [`worked-examples.md`](../spec/worked-examples.md) WE-4; MT-9b in [`metatheory.md` §5](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation), `Tested` by `test/mt9b-valuations.test.ts` (commit "test: check MT-9b on bases that agree with cell valuations", commit "spec: state MT-9b and read the congruence of (C3) as generated") |
| `audit-reflection-first-values` | **A transition can give a reflection item its first value, which MT-4 (3) and MT-6 (1)–(2) did not allow for.** Every transition starts a new stage ([core.md](../spec/core.md) §2 item 7), and a stage-indexed reflection `Refl_k@Σ_t(J)` takes a value only once `t` lies below the current stage (§1 item 3). A reflection of `U(Σ, Q)` that reads the current stage of `Σ` therefore has no value in `Σ` and takes its first value in the state after any transition, as a fact of the Structural row of item 14, although the transition added no observation or constraint for it; the kernel places that fact on every boundary of `𝔅(Σ)`. Writing the argument for the reflection values of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values) found two states, both reproduced against the kernel at commit `2419af8` and kept in `test/reflection-transitions.test.ts`. (a) *MT-4 (3).* `B₁` and `B₂` are declared disjoint. `Σ₀` observes `+R` on `B₁`, where `R` reflects `+P` on `B₁` at the current stage of `Σ₀`, at which `P` is not observed. `R` has no value in `Σ₀`, which has no `Collision`, and `+R` on `B₁` is `Live` from its Base node alone. `Σ₁` adds `Observe⁻(B₂, A, w)` for an item `A` of `Q`. In `Σ₁`, `R` takes `-`, which collides with `+R` on `B₁` and leaves it `Quarantined`, although every premise of (3) as restated by [`audit-mt4-selective-survival`](design-review.md#audit-mt4-selective-survival) holds; this meets that entry's reopening condition. (b) *MT-6.* On a single boundary `B`, `(B, R)` is `Grounded` solely through the base leaf `wr`, with `R` as in (a): `Retract(wr)` leaves `(B, R)` `Excluded`, not `Open`, against (1). With `+R [gp]` and `-R [gn]` in `Collision`, `Retract(gn)` leaves `(B, R)` in `Collision`, since `R` takes `-`, against (2). The tests bound to MT-4 and MT-6 missed both because their states hold no reflection that reads the current stage. | **Decided (Norman, 2026-11-30).** MT-4 (3) and MT-6 (1)–(2) take one more premise: no stage-indexed reflection item `Refl_k@Σ_t(J)` of `U(Σ, Q)` reads the current stage of the state before the transition (`Σ₀` in MT-4). Under it, the two states give every reflection the same value: a reflection on an earlier stage reads a frozen stage, and one on a later stage has no value in either. A reflection value gives its slot the rules of a base observation (`audit-lean-theorem-values`), so MT-4 (3) stays `Proved` by `pi_mt4_selective_survival`, read for the states that hold those observations in place of the values. MT-6 stays `Tested`: the premise removes this cause, and its proof is to check that nothing else breaks (1) and (2). The case is resolved here rather than by reopening `audit-mt4-selective-survival`, since MT-6 shares its cause. `test/reflection-transitions.test.ts` binds both states to the claims, each beside the same state with the reflection reading another stage, where the result holds. The proofs of MT-7 and MT-8b, which also speak of transitions, are to check the same case. *Permits*: MT-4 (3) and MT-6 (1)–(2) across every transition that gives no reflection its first value, including states with stage-indexed reflections on other stages. *Excludes*: a survival or cancellation claim across a transition that values a reflection for the first time. *Rejected*: excluding stage-indexed reflection items from `U(Σ, Q)` altogether (stronger than needed: a reflection on another stage keeps its value across the transition); a premise on the provenance of the ground alone (a new value can reach a ground whose provenance names no reflection, through a rule such as Scoped Cut, whose conclusion drops the reflection); changing item 3 so that a transition does not value a reflection on the stage it leaves (cross-stage reflection exists to read the stage before). **Reopen if:** a transition that gives no reflection its first value still breaks MT-4 (3) or MT-6 (1)–(2), or a model of reflection values in Lean (the second route of `audit-lean-theorem-values`) shows that the premise does not make the two states give the same values. | done: MT-4 (3) in [`metatheory.md` §3](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability) and MT-6 (1)–(2) in [`metatheory.md` §4](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization), bound to `test/reflection-transitions.test.ts` (commit "test: show that a first reflection value breaks MT-4 (3) and MT-6", commit "spec: restate MT-4 (3) and MT-6 for first reflection values") |
| `audit-eigenvariable-reflection` | **The proof checker lets a schematic sub-proof read a stage-indexed reflection value of its eigenvariable, and so derives false theorems from no premise.** `refl-intro` in `src/deduction.ts` checks the boundaries of a reflection against `Σ_t` (`isReflectionWellScopedAtStage`) and reads the value of its target there, but looks neither at the handles of the target nor at the eigenvariables in scope. An eigenvariable `α` lies in no domain and has no record at `Σ_t`, so `Refl_0@Σ1(B ⊩+ P(α))` takes `-`, the value of an absent record ([core.md](../spec/core.md) §1 item 3), and `∀I` generalises that value over every handle of `Dom(B)`, including those whose record at `Σ1` is `Live`. Reproduction: `B` admits `a` and has `P` native, on an engine with `monotoneOnly`; stage 1 observes `+P(a)` and stage 2 observes `+Q`. Inside `∀I` on `α`, `refl-intro` on `Refl_0@Σ1(B ⊩+ P(α))` and `flip-intro` give `B ⊩+ ∀(x : B) ~Refl_0@Σ1(B ⊩+ P(x))`; `∀E` at `a` and `flip-elim` give `B ⊩- Refl_0@Σ1(B ⊩+ P(a))`, with no base observation, ground or cover required, in `UL-Core`, `UL-Minimal` and `UL-Intuitionistic` alike. Admitted, the theorem collides with the structural value `+` of that reflection (§5 item 14, Structural row). The collision is permanent: the theorem names nothing that `Retract` or `Withdraw` can disable, and the reflection reads a frozen stage; every later `UL-Minimal` derivation on that engine is refused `mode-precondition`. It is no explosion: no arbitrary item follows. The same holds for a status reflection (`Refl_0@Σ1(B : P(α) == Open)`), for a nested reflection, and inside `∃E` on the witness variable `γ` (variants A–D of the verification; one `∃E` variant collides only once a later `CloseDomain(B)` closes the domain). `live-ground` reaches the same value without `refl-intro`: `verifyDerivation` adds every cited item to the universe of the current snapshot, which gives every stage-indexed reflection in it a structural value, so citing `B ⊩+ ~Refl_0@Σ1(B ⊩+ P(α))`, or a compound that holds such a reflection, inside `∀I` or `∃E` gives the same collision (L1–L5). Read literally, the specification licenses every step: neither §1 item 3 nor the `∀I` and `∃E` clauses of §3 item 12 restrict a reflection whose target names the eigenvariable, so the rule set as specified is unsound, and the kernel implements it faithfully. MT-8a's guarantee fails in substance: a theorem that the checker accepts and admits under `UL-Minimal` breaks the `No-Gluts` that MT-8a assumes, although the statement, being conditional, is not literally false, and no test bound to it combines `∀I` or `∃E` with reflection. MT-2 is not violated (no Curry derivation arises, and the items are well stratified), though the "fixed atomic predicate" of its sketch holds only for a closed `J`; MT-8b is not violated, since the theorem's record is `Quarantined` by its own collision. Two side issues: `exists-elim` checks only its conclusion for escape, so a ground naming `γ` reaches the required grounds (L5); and `recordTheorem` applies no many-sorted check, so a theorem brings into the handles `Σ` tracks a handle outside every domain (case E, `refl-intro` on a free `zzz`, sound in value) or an eigenvariable named by a required ground (case F), against the *Excludes* of [`audit-free-handle-policy`](design-review.md#audit-free-handle-policy). Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, finding F-1); the `live-ground` route and the side issues were found while reproducing it. Executable reproduction: [`repro-eigenvariable-reflection-theorem`](design-review.md#repro-eigenvariable-reflection-theorem). | **Decided (Norman, 2026-11-30).** `refl-intro` and `live-ground` refuse an item in which an eigenvariable or witness variable in scope occurs inside a reflection sub-item, the target of a reflection and a nested reflection included; one check serves both rules. §1 item 3 states the restriction: such a reflection has no value valid for every handle the variable stands for. §3 item 12 states it for the sub-proofs of `∀I` and `∃E`, and adds to `∃E` that `γ` escapes neither into `E` nor into the grounds the derivation requires. No eigenvariable, witness variable or handle outside every domain enters `Σ` through a recorded theorem: admission refuses a theorem whose item or required grounds name one. MT-8a gains bound tests, which CORE-3 and CORE-12 also bind: refusals of `refl-intro` and `live-ground` under `∀I` and `∃E`, in the polarity, status and nested forms; accepted controls (`refl-intro` on a concrete handle inside a `∀I` body, and case F); and variants A and B refused end to end in `UL-Minimal`, with the engine collision-free. `Π(Σ)` does not change: a cited item whose reflections name no variable in scope stays parametric, since every rule of item 14 that inspects a handle needs it in a domain, and the reflection value is the one rule that concludes from absence. *Permits*: reflections on concrete handles inside a schematic sub-proof, and on a handle declared after the reflected stage (G1); cited items with no reflection on a variable in scope, such as case F (`∀(x : B) ~(P(x) ∧ R)` from `-R`), which the checker still accepts. *Excludes*: variants A–D and L1–L5 ([`repro-eigenvariable-reflection-theorem`](design-review.md#repro-eigenvariable-reflection-theorem)); a witness variable in the required grounds; free handles and eigenvariables entering `Σ` (cases E and F). *Rejected*: the external review's fix, `refl-intro` alone refusing a target that names a variable in scope (A), which L1–L5 defeat; B and C, which refuse in `refl-intro` alone a handle absent from the domains of `Σ_t` or outside every current domain, and fall to L1–L5 as well; B2, the engine giving no value to a reflection whose target names a handle outside every domain of `Σ_t`, which changes `Π(Σ)` (G1 and case E become `Open`) and rests on domain monotonicity; `reading-polarity-flips-in-universe`, `live-ground` refusing any item that names a variable in scope, which refuses the parametric case F in the checker as well, where it has no other route, whereas this resolution refuses only its admission and leaves open a way to state its dependency without the eigenvariable. Losses: generic reflection facts over a variable (G2, `∀(x : B) Refl_0@Σ1(B : (P(x) ∧ ⊥) == Excluded)`), still provable for each concrete handle; and the admission of a theorem such as case F, whose required ground names its eigenvariable. **Reopen if:** a schematic sub-proof reads another value that is not closed under substituting a handle of the domain for its variable, a ratified derivation needs a generic reflection fact, or one needs a theorem such as case F admitted. | done: [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3 and [`core.md` §3](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) item 12, bound under CORE-3, CORE-12 and [`metatheory.md`](../spec/metatheory.md) MT-8a to `test/eigenvariable-reflection.test.ts`; `src/deduction.ts` and `src/engine.ts` (commit "feat: refuse a reflection on a scoped variable in refl-intro and live-ground", commit "feat: keep the witness variable out of the grounds exists-elim requires", commit "feat: admit no theorem that names a handle outside every domain", commit "spec: restrict reflections on scoped variables and let congruence rewrite to them") |
| `audit-equiv-subst-eigenvariable` | **`equiv-subst` refuses to rewrite to an eigenvariable in scope, so the schematic substitutivity of `≈_B` is not derivable.** `equiv-subst` in `src/deduction.ts` accepts a new handle only if some non-empty declared boundary admits it. An eigenvariable or witness variable is fresh against every registered domain handle, so it never passes, while `equiv-refl`, `forall-elim` and `exists-intro` accept a scoped eigenvariable (`isAdmissibleTerm`). Reproduction: `D` admits `a` and has `P` native, with `+P(a)` observed. `∀(x : D ⊓ [x ≈_D a]) P(x)` from `P(a)`, rewriting `a ↦ α` under the constraint hypothesis `α ≈_D a`, is refused `type-mismatch`, `α` being "the handle of no declared boundary"; so are `∀(x : D) ((a ≈_D x) → P(x))` and the `∃E` analogue that rewrites to `γ`, and nothing else in the checker derives them, while the opposite direction, `α ↦ a`, is accepted. [core.md](../spec/core.md) §2 item 6 makes `≈_B` substitutive for every native relation, and §3 item 12 lets `∀E` instantiate "across any active scoped eigenvariable", so the checker refuses what the specification allows. The loss is of completeness only, not of soundness: an eigenvariable stands for every handle of its domain, each a handle of `𝔅(Σ)` whose rewrite the evaluation program follows, and it cannot escape, since `forall-intro` matches its body against the template exactly and `exists-elim` checks the conclusion. MT-8a covers `{∧, ∨, →, ∀, ∃, ⊥}`, not `≈`, and is not falsified. The restriction comes from [`audit-deduction-freshness-and-congruence`](design-review.md#audit-deduction-freshness-and-congruence) (`done`), whose rule "to a handle of a domain in `𝔅(Σ)`" was written for free constants ([`repro-freshness-ignores-retracted`](design-review.md#repro-freshness-ignores-retracted), and oracle readings `reading-universe-congruence-rewrites` and `reading-congruence-rule-rewrite`) and did not consider eigenvariables. Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, finding F-2). Executable reproduction: [`repro-equiv-subst-eigenvariable`](design-review.md#repro-equiv-subst-eigenvariable). | **Decided (Norman, 2026-11-30).** `equiv-subst` also rewrites to an eigenvariable or witness variable in scope, which stands for a handle of its domain; every other new handle is still a handle of a declared boundary. This amends the resolution of `audit-deduction-freshness-and-congruence`, whose rule becomes "to a handle of a domain in `𝔅(Σ)`, or to an eigenvariable in scope". That entry stays `done` and its row is not edited; its reopening condition, a derivation that needs a multi-position rewrite, is not what this case raises. §3 item 12 states the clause next to the `∀E` sentence, and the reason of the `@assert-count` binding of `test_eigenvariable_freshness_and_one_position_congruence` under §2 item 6 ("…to a handle of a declared boundary") follows it. That test gains the rewrite to `α` under the constraint hypothesis (accepted, admitted and `Live`), a rewrite to an undeclared constant, and a rewrite to `α` with no `α` in scope (both refused). *Permits*: the schematic substitutivity of `≈_B`, such as `∀(x : D ⊓ [x ≈_D a]) P(x)` from `P(a)`, and its `∃E` analogue. *Excludes*: rewrites to undeclared constants and to variables out of scope. *Rejected*: sorting the new handle by the domain of the `≈` premise (`isAdmissibleTerm`), which would also change rewrites to concrete handles and depart from item 14's "a handle of a boundary in `𝔅(Σ)`". Not ruled here: `equiv-subst` rewrites atoms only, so `≈` transitivity under hypotheses is not derivable in the checker, a separate completeness gap. **Reopen if:** a rewrite to a variable in scope yields a conclusion that some instance of the variable does not support. | done: [`core.md` §3](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) item 12 ([CORE-12](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus.5)), and the reason of the binding of `test_eigenvariable_freshness_and_one_position_congruence` under §2 item 6 (CORE-6); `src/deduction.ts` (commit "feat: let equiv-subst rewrite to an eigenvariable in scope", commit "spec: restrict reflections on scoped variables and let congruence rewrite to them") |
| `audit-m1-guard-bypasses` | **The M1 guards of `refineBoundary` count the template variable as a handle, read a handle's kind on one boundary, and miss `≈` literals and quantifier constraints.** (1) *Template variable (F-3.1).* M1(ii) in `src/engine.ts` collects the handles of the criterion before it determines the template variable, so a contingent handle whose identifier equals that variable blocks δ: with a contingent `x` in `Dom(Swan)`, δ = `~Habitat(x, Australia)` is refused `M1-contingent-excision`, although no occurrence of `x` in δ denotes the handle; `criterionVariable: "y"` works around it. Over-blocking only. (2) *Kinds read on one boundary (F-3.2), the major part.* M1(ii) and M1(iii) read a handle's kind on `fromBoundary` alone, and let δ name handles outside its domain. A declared domain never changes ([core.md](../spec/core.md) §2 item 6), so `Dom(Swan)` never gains the handle `tag_7` of a sibling `Registry`; but heredity is not many-sorted: an observation of `+(swan_402 ≈_⊤ tag_7)` on `⊤_B` gives `Swan` a `Live` record of it, which is the `Live -δ(swan_402)` that M1(iv) asks for. With `-(swan_101 ≈_⊤ tag_7)` observed for M1(iii), δ = `~(x ≈_⊤ tag_7)` is admitted whether `Registry` declares `tag_7` contingent or structural, while the direct δ = `~(x ≈_⊤ swan_402)` is refused. That is the bare tag excision `x ≉ specimen_402` that M1(ii) exists to block, and with a contingent `tag_7`, δ names "a handle its boundary declares contingent", against MT-7 (3). A sub-boundary may also redeclare a contingent handle as structural, since `defineBoundary` checks only domain membership: `Swan2 ⊑ Swan` declares `swan_402` structural, and `RefineBoundary(Swan2 → Swan2_Rest)` with δ = `~(x ≈_Swan2 swan_402)` is admitted with no other evidence, M1(ii) and M1(iii) both skipped and M1(iv) met by the structural `t ≈_B t`. The specification says neither whether a handle's kind is relative to a boundary nor which boundary "its boundary" means in MT-7 (3). (3) *M1(i) (F-3.3).* (a) The literal collection has no case for `≈`, so neither δ nor the antecedent of a link yields a `≈` literal: δ = `(x ≈_D c)` beside a `Live` `(u ≈_D c) → P(u)` is admitted, though `+P(u)` is `Live` from `+(u ≈_D c)`, and so is δ = `Q(x)` through `Q(u) → (u ≈_D c)` and `(u ≈_D c) → P(u)`, against MT-7 (2); the atom analogues are refused `M1-circular`. The external review held that `≈_B` could be a target relation; in the kernel it cannot: a `≈_D` target is refused `M1-target-absent`, since `nameKey` quotes the relation's name and the occurrence check never matches; the specification is silent on it. (b) A quantifier's `domainConstraint` is skipped: δ = `∃(y : Swan ⊓ [Marked(x)]) ~⊥` and δ = `~∀(y : Swan ⊓ [Marked(x)]) ⊥` are admitted beside a `Live` `Marked(swan_101) → White(swan_101)`, while `Marked(x)` and `∃(y : Swan) (Marked(x) ∧ ~⊥)`, of the same meaning, are refused; the checker's `∃E` derives `Swan ⊩+ White(swan_101)` from `+δ(swan_101)`, so δ entails `+A`, against MT-7 (2). (c) The antecedent of every `→` contributes with flipped polarity, so δ = `(Marked(x) → ⊥) → ⊥` is refused beside a `Live` `Marked(swan_101) → White(swan_101)`, although under item 14 `+δ` yields only `-(Marked(x) → ⊥)`, from which no rule reaches `+Marked(x)`: over-blocking, on a gap, since M1(i) speaks of "the literals of δ" and nowhere defines them. Affects CORE-7 (M1) and MT-7 (2) and (3). Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, findings F-3.1 to F-3.3); the relabelling of a kind was found while reproducing them. Executable reproduction: [`repro-m1-guard-bypasses`](design-review.md#repro-m1-guard-bypasses). | **Decided (Norman, 2026-11-30).** (1) M1(ii) skips the template variable: `refineBoundary` determines it first and drops it from the handles of δ. No occurrence of the variable denotes a handle, so no contingent constant passes; no specification change is needed, and a test admits δ beside a contingent handle named `x`. (2) Every handle that δ names, besides its variable and the variables its own quantifiers bind, lies in `Dom(fromBoundary)` and is not contingent there, the many-sorted reading that [`audit-free-handle-policy`](design-review.md#audit-free-handle-policy) gave `Observe±`. Contingent status is inherited by sub-boundaries: a handle contingent on `D` is contingent on every `D' ⊑ D`. The kernel checks this where it checks domain monotonicity, in `defineBoundary` and for the refinements that a registered meet infers, so a sub-boundary that redeclares a contingent handle as structural is refused, which closes the relabelling for M1(ii) and M1(iii) at once. A handle outside `Dom(fromBoundary)` is refused with a reason of its own, not called contingent. §2 item 6 states the inheritance, M1(ii) in §2 item 7 the handles δ may name, and MT-7 (3) that "its boundary" is the refined boundary, with the kinds it inherits. (3) M1(i) collects `≈` literals as `±≈_D`, and writes atom literals and the target through `nameKey`, as `collectRelations` does, so an atom named `≈_D` cannot meet a `≈` literal; a quantifier contributes its `domainConstraint` with classical polarity, a `∀` with flipped and an `∃` with kept polarity, the treatment the kernel gives the antecedent of a `→`. §2 item 7 states the conservative reading that (c) leaves open: the start set of M1(i) is δ's signed literals under classical polarity, a deliberate over-approximation of what `+δ` yields under item 14, so the guard may refuse more than it must, as it refuses `(Marked(x) → ⊥) → ⊥`. Part (3) meets the reopening condition of [`audit-m1-indirect-overblocking`](design-review.md#audit-m1-indirect-overblocking), "a criterion that aliases the target passes", and is resolved here rather than by reopening it. Tests bound to CORE-7 and MT-7 cover each part, `test_m1_indirect_reference_through_registered_links` gains (a) and (b), and `test_domain_monotonicity_rejects_sub_boundary_handles` (CORE-6) gains the inherited kinds. *Permits*: criteria that use structural constants of `B`'s own operations; a template variable of any name; criteria from which no collected path reaches the target. *Excludes*: excision by an alias outside `Dom(fromBoundary)`, by a relabelled kind, or through `≈` literals and quantifier constraints ([`repro-m1-guard-bypasses`](design-review.md#repro-m1-guard-bypasses)). *Rejected*: the external review's fixes for (2): reading the kind on `⊤_B`, whose registry keeps the kind of the first declaring boundary, so a handle that an earlier boundary declares structural would pass the direct excision (read from the code, not run); and reading it on every boundary that marks the handle contingent, alone, which closes the contingent alias and the relabelling but admits the structural alias. Evaluating M1(i) by the exact eliminations of item 14 is not adopted: more code and more mutants for a guard that may err towards refusing. **Reopen if:** a ratified refinement is refused only by the conservative reading of (c), or a criterion entails `+A` by a path M1(i) does not collect. | done: [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) items 6 and 7 ([CORE-6](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.3), [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4)) and [`metatheory.md` §4](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization) MT-7 (3), with `test_m1_ii_names_only_non_contingent_handles_of_the_refined_boundary` bound under CORE-7 and MT-7; `src/boundary.ts` and `src/engine.ts`, which refuse a handle outside `Dom(fromBoundary)` as `M1-foreign-handle` (commit "feat: inherit contingent status in sub-boundaries", commit "feat: let M1(ii) admit only non-contingent handles of the refined boundary", commit "feat: collect ≈ literals and quantifier constraints in M1(i)", commit "spec: state the handles δ may name and the inheritance of contingent status") |
| `audit-native-relation-inheritance` | **Native relations follow declared parents only, not the refinements that a registered meet infers.** `defineBoundary` in `src/boundary.ts` copies the native relations of the declared parents when a boundary is defined, while handles follow its whole up-set, the inferred meets included: by the default at definition, and by refusing a meet whose inferred refinement breaks domain monotonicity. `hasNativeRelation` reads the stored set. Reproduction: `A` and `B` admit `t, u, v`; `D` refines both, admits `t, u` and declares `R` native; `M` is declared under `A` and `B`, and `defineMeet(A, B, D)` makes `M ⊑ D` by inference. Whether the meet is registered before or after `M`, `M` admits `t, u` and `hasNativeRelation(M, R)` is false, so with `t ≈_M u` and `R(t)` observed on `M`, `R(u)` stays `Open` on `M` and the checker refuses `equiv-subst` as `non-native-relation`; with `M` declared under `D`, `R(u)` is `Grounded` and the rewrite is accepted. When the meet comes first, one `defineBoundary` call cuts `M`'s handles down to `D`'s through the inferred meet and ignores `D`'s native relations: nativeness is no function of `⊑`. An equivalence indexed by `D` already rewrites on `M`, since the side condition `B ⊑ D` of the Congruence row of [core.md](../spec/core.md) §5 item 14 counts inferred refinement, so only an equivalence indexed by the lower boundary is affected. The specification never states that native relations are inherited: CORE-6 states the inheritance of handles, the inferred meet included, with no counterpart for native relations, though its Multi-Granularity Isolation and the "counts wherever refinement does" of CORE-4 suggest it, and only two mutant-killing tests with no `@assert-count` binding pin inheritance from declared parents. No ratified claim is falsified; the kernel is inconsistent on a gap. The oracle reads `hasNativeRelation` from the same boundary system and the Lean export tabulates the same call, so the differential suite and the `formal` check share the input and cannot catch it. Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, finding F-6). Executable reproduction: [`repro-native-relations-ignore-meet`](design-review.md#repro-native-relations-ignore-meet). | **Decided (Norman, 2026-11-30).** CORE-6 gains, beside Domain Monotonicity, the sentence that a boundary's native relations include those of every boundary it refines, declared or inferred by a registered meet (item 4), so a sub-regime keeps the relations of the coarser one and may add finer ones (Multi-Granularity Isolation); `@assert-count` binds it to the new tests. The kernel stores the relations each boundary declares, and `hasNativeRelation(b, r)` reads over the boundaries above `b`: it holds when some boundary of the up-set of `b` declares `r`, and the copy over declared parents goes. The answer then follows the current `⊑` in either order of registration and grows with the up-sets, never shrinking, so a `Declare` of a meet widens Congruence and revokes nothing; an archived stage keeps its earlier answer through its clone, and `⊤_B` and `⊥_B` keep no native relation. The oracle and the Lean export read `hasNativeRelation` from the boundary system and so follow without change; the Lean proofs take `native` as an arbitrary predicate and are unaffected. Only direct tests discriminate: at the boundary level (the meet before and after `M`, a control declared under `D`, and nothing from a boundary outside the up-set), in the engine (a `Live` `R(u)` on `M`, absent at the stage before the meet), and in the checker (`equiv-subst` with `t ≈_M u` accepted). *Permits*: native relations that follow refinement however it was established. *Excludes*: two registries with the same `⊑` and the same declarations that disagree on nativeness ([`repro-native-relations-ignore-meet`](design-review.md#repro-native-relations-ignore-meet)). *Rejected*: computing native relations from the up-set at definition (fixes only the meet-first order, so the result depends on the order of registration); freezing them and refusing a meet whose inferred refinement leaves a sub-boundary without a relation native above it (refuses legitimate meets over metadata); native relations strictly per boundary, with no inheritance (contradicts the Multi-Granularity reading and the pinned tests). **Reopen if:** a ratified example needs a sub-boundary that lacks a relation native to a boundary above it. | done: [CORE-6](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.3) in `core.md` §2 item 6 states the inheritance, with the three tests of `test/native-relation-inheritance.test.ts` bound under it, and `hasNativeRelation` in `src/boundary.ts` reads over the up-set (commit "feat: inherit native relations along every refinement", commit "spec: inherit native relations, read kinds on ⊤_B, and keep constraints many-sorted") |
| `audit-boundary-sync-reads` | **Four public reads of the engine skip the pending `Declare`, and one of them answers by the stale stage.** `#syncBoundaries` in `src/engine.ts` turns boundary edits made outside a transition into a `Declare` stage ([core.md](../spec/core.md) §2 item 7) before most public calls, but `incompatibilitiesInForce`, `collapsesInForce`, `mentionedHandles` and `isReflectionWellScopedAtStage` do not call it. The external review's premise holds for the first two; its implied consequence, stale constraint lists, does not. Only `addIncompatibility`, `addStructuralCollapse` and `withdraw` write those lists, each after a sync, and no boundary edit changes them: the verification found them identical before every kind of boundary edit, after it and after the sync. The one difference is which calls surface an error: under `monotoneOnly`, after an edit that revokes a cover, both return their lists while `constraintKind`, `stage` and `evaluate` throw. A nit. `mentionedHandles` reads the current boundaries and is never stale. The related defect: `isReflectionWellScopedAtStage` compares against the unsynced stage, so after `defineBoundary("New")` outside a transition it answers `false` for stage `s + 1` and `New`, and `true` once a call such as `stage` has synced. Its internal callers sync first, and a caller learns stage numbers only from syncing calls, so the impact is low and no claim is falsified. Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, finding F-7); the reflection-scope read was found while checking it. Executable reproduction: [`repro-reads-skip-boundary-sync`](design-review.md#repro-reads-skip-boundary-sync). | **Decided (Norman, 2026-11-30).** Every public read of the boundary system through the engine applies a pending `Declare` first, or is listed beside `#syncBoundaries` with the reason it needs none. `isReflectionWellScopedAtStage` syncs first, tested by the sequence of [`repro-reads-skip-boundary-sync`](design-review.md#repro-reads-skip-boundary-sync). `incompatibilitiesInForce` and `collapsesInForce` either sync, with a test that pins their throw under a revoking `monotoneOnly` edit, the only behaviour that tells the call apart, or are listed: no boundary edit changes the constraints they return. `mentionedHandles` is listed, or syncs: it reads the current boundaries. *Permits*: reads that answer as of the stage a syncing call would record. *Excludes*: an answer that flips with whether an unrelated call has synced ([`repro-reads-skip-boundary-sync`](design-review.md#repro-reads-skip-boundary-sync)). *Rejected*: leaving the non-syncing reads undocumented (the next read added has no rule to follow). **Reopen if:** a read that skips the sync returns a result that a syncing call contradicts. | done: every public method of `InquiryEngine` in `src/engine.ts` applies a pending `Declare` first, the rule stated beside `#syncBoundaries` with the readonly fields as the only reads that skip it, and `test_engine_reads_apply_a_pending_declare` is bound under [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) (commit "feat: apply a pending Declare before every engine read", commit "spec: inherit native relations, read kinds on ⊤_B, and keep constraints many-sorted") |
| `audit-cover-id-reuse` | **A cover registered on the boundary system under the identifier of a constraint in force is never recorded, so `Withdraw` cannot name it.** The reuse check of `#syncBoundaries` in `src/engine.ts` skips every identifier that a constraint already holds in force, so a cover registered directly under the identifier of an incompatibility, a collapse or a closure in force is neither recorded nor refused. Reproduction: incompatibility `c7` is in force on `X`, which has the disjoint sub-boundaries `C1` and `C2`, each with `+P(a)` observed; `registerCover(X, [C1, C2], "c7")` is called on the boundary system. After the sync, `constraintKind("c7")` is still `incompatibility`, and the cover glues `+P(a)` on `X`. `withdraw("c7")` removes the incompatibility; a second `withdraw("c7")` returns `false`, and the cover stays registered and keeps gluing. After any later boundary edit, every `evaluate()` throws that the cover reuses a constraint identifier, until the cover is withdrawn on the boundary system. This breaks the `Declare` transition of CORE-7, by which "a cover registered this way is a constraint that `Withdraw` can name", and what [`audit-boundary-mutation-staging`](design-review.md#audit-boundary-mutation-staging) permits, every cover withdrawable; the reuse error meant to fire at once fires only after an unrelated edit. [`audit-identifier-reuse`](design-review.md#audit-identifier-reuse) made base observation and theorem identifiers unique for the life of an inquiry, as constraint identifiers are; this is a path on which a constraint identifier is not. Found on 2026-11-30 while checking F-7 of the external review of v0.5.0, reproduced at commit `695091d`. Executable reproduction: [`repro-cover-under-constraint-id`](design-review.md#repro-cover-under-constraint-id). | **Decided (Norman, 2026-11-30).** A cover registered on the boundary system under an identifier that this inquiry has used, for a constraint in force or withdrawn, is refused: the next syncing call throws the reuse error at once, as it already does for a withdrawn identifier, and the earlier constraint keeps its kind. Only an identifier already recorded as a cover passes the check. This is the rule of `audit-identifier-reuse` (identifiers unique for the life of an inquiry, reuse refused) carried to directly registered covers. A test bound to CORE-7, beside `test_boundary_edits_become_declare_stages`, registers a cover under the identifier of an incompatibility, of a collapse and of a closure in force, and checks the throw and the kind kept. *Permits*: covers registered directly under fresh identifiers, each a constraint that `Withdraw` can name. *Excludes*: a cover in force that no constraint identifier names ([`repro-cover-under-constraint-id`](design-review.md#repro-cover-under-constraint-id)). *Rejected*: recording the cover beside the earlier constraint under one identifier (one identifier would name two constraints, and `Withdraw` would have to choose between them). **Reopen if:** a ratified workflow needs to register a cover directly under an identifier the inquiry has used. | done: `#syncBoundaries` in `src/engine.ts` passes only an identifier recorded as a cover, and `test_a_directly_registered_cover_takes_an_unused_identifier` is bound under [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) (commit "feat: refuse a directly registered cover under a used identifier", commit "spec: inherit native relations, read kinds on ⊤_B, and keep constraints many-sorted") |
| `audit-top-boundary-kind` | **`RefineBoundary` from `⊤_B` reads a handle's kind from the first boundary that declares it, so declaration order decides whether a bare tag excision passes.** `⊤_B` keeps no handle registry ([core.md](../spec/core.md) §2 item 6): `handlesOf(⊤_B)` in `src/boundary.ts` gives each handle of `Dom(⊤_B)` the spec of the first boundary, in declaration order, that admits it, and M1(ii) and M1(iii) read the kind there when `⊤_B` is the refined boundary. With a sibling `Catalog` that declares `swan_402` structural before `Swan` declares it contingent, `RefineBoundary(⊤_B → Rest)`, where `Rest ⊑ Swan` drops `swan_402`, with δ = `~(x ≈_⊤ swan_402)` and only `-White(swan_402)` observed on `⊤_B`, is admitted: M1(ii) and M1(iii) take `swan_402` for structural, and the reflexive `swan_402 ≈_⊤ swan_402` gives the `Live -δ(swan_402)` that domain binding asks for. Declared in the other order, the same refinement is refused `M1-contingent-excision`. This is the bare tag excision `x ≉ specimen_402` that M1(ii) exists to block, admitted or refused by the order of two `Declare` transitions. The specification does not say what kind a handle has on `⊤_B`, and the inheritance of contingent status that [`audit-m1-guard-bypasses`](design-review.md#audit-m1-guard-bypasses) rules runs from a boundary to its sub-boundaries, so it does not reach `⊤_B`, which lies above every boundary. Affects CORE-6, CORE-7 (M1(ii) and M1(iii)) and MT-7 (3) and (4). Found on 2026-11-30 while closing `audit-m1-guard-bypasses`; reproduced at commit `86151a9` and with that entry's fixes. Executable reproduction: [`repro-top-refinement-handle-kind`](design-review.md#repro-top-refinement-handle-kind). | **Decided (Norman, 2026-11-30).** The conservative reading: on `⊤_B` a handle is contingent when any declared boundary declares it contingent, and structural only when every boundary that admits it declares it structural. The reading belongs to `⊤_B` alone and does not propagate to siblings: each declared boundary keeps the kind it declares or inherits. M1(ii) and M1(iii) then refuse the excision of [`repro-top-refinement-handle-kind`](design-review.md#repro-top-refinement-handle-kind) in either declaration order. It follows `audit-m1-guard-bypasses` in a later pull request on the boundary registry, with a test bound to CORE-6 and CORE-7 and the statement in §2 item 6. *Permits*: a handle that is contingent in one regime and structural in another, each regime keeping its own kind; refinements from `⊤_B` whose criterion names only handles that no boundary declares contingent. *Excludes*: a bare tag excision from `⊤_B` that passes by declaration order ([`repro-top-refinement-handle-kind`](design-review.md#repro-top-refinement-handle-kind)). *Rejected*: one global kind per handle, which would deny a handle different natures in different regimes; fixing it inside the pull request of `audit-m1-guard-bypasses`, whose scope the ruling on F-3 fixed. **Reopen if:** a ratified refinement from `⊤_B` is refused only because an unrelated boundary declares a handle contingent, or another read of a handle's kind on `⊤_B` depends on declaration order. | done: [CORE-6](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.3) in `core.md` §2 item 6 states the kind on `⊤_B`, which `handlesOf(⊤_B)` in `src/boundary.ts` reports, with `test_a_handle_on_top_is_contingent_when_any_boundary_declares_it_contingent` bound under CORE-6 and `test_m1_from_top_refuses_a_contingent_excision_in_either_declaration_order` under [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) (commit "feat: read a handle on ⊤_B as contingent when any boundary declares it so", commit "spec: inherit native relations, read kinds on ⊤_B, and keep constraints many-sorted") |
| `audit-lean-seams` | **Two seams between the Lean proofs and their claims: MT-4 (3) is proved over `U(Σ, Q)` read as a list, and the α-variant states never reach the Lean comparison.** (a) Lean's `dedupB` (`formal/ULFormal/Finite.lean`) keeps the last occurrence of a repeated element, and `State.addObs` (`formal/ULFormal/Pi/MT4.lean`) appends the added observations, so in the roots of `univ` (`formal/ULFormal/Pi/Universe.lean`) an item that an added observation repeats moves later, and an observation of an item already observed reorders `univ`. `pi_mt4_selective_survival` takes the premise "`A` already belongs to `U(Σ₀, Q)`" of MT-4 (3) as `univ (σ.addObs extra) Q = univ σ Q`, an equality of lists, which such a state fails although its universe has the same members. The `Proof:` line of MT-4 discloses this reading, adding that Lean does not prove that `U(Σ, Q)` as a set determines the rules of `Π(Σ)`; the theorem holds, but its premise is narrower than the claim's. (b) `ALPHA_SUITE` (id 4, `test/differential-states.ts`), the states whose items spell bound variables differently ([`audit-alpha-equivalent-items`](design-review.md#audit-alpha-equivalent-items)), was kept out of `SUITES` "so that the Lean work chooses when", and no comparison under `test/formal/` runs it; only `test/differential.test.ts` does. The α-class matching of `test/formal/lean-pi.ts` therefore never meets two members of one class. Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, findings F-4 (2) and F-5). The review's F-4 (1), that no Lean theorem covers the Theorem row, is the open theorem part of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values), already tracked there, and needs no new work; its F-4 (3) is answered below. | **Decided (Norman, 2026-11-30).** (a) Prove in Lean that the members of `univ` depend only on the members of the roots, that the rules of `pi` depend only on the members of `U`, and that `IsWFM` is invariant between programs with the same members, so that `pi_mt4_selective_survival` reads the premise of (3) as membership; then drop the list-equality caveat from the `Proof:` line of MT-4. Until then MT-4 stays `Proved` with the caveat it states. (b) Wire `ALPHA_SUITE` into the formal differential: the comparisons under `test/formal/` run it after `SUITES` and report it on its own, as they do `UNDETERMINED_SUITE`, so their figures for `SUITES` stay comparable with earlier runs. *Permits*: MT-4 (3) for every pair of states whose universes have the same members; a comparison that exercises the α-class matching it relies on. *Excludes*: a `Proof:` line whose theorem assumes more than its claim states; a suite kept out of the comparison it was built for. *Rejected*: the review's F-4 (3), moving the proof of MT-9 into Lean, which is not needed: [`milestone-v1-evidence`](design-review.md#milestone-v1-evidence) accepts for `v1.0` a written proof that the maintainer reviewed, which MT-9 has. **Reopen if:** the member-set lemmas fail for a reason the list order does not explain, or an α-variant state shows a Lean value that differs from the oracle's or the kernel's. | done: (a) MT-4 (3) read over the items of `U(Σ, Q)` in [`metatheory.md` §3](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability), bound to `formal/ULFormal/Pi/Members.lean`, `formal/ULFormal/Pi/MT4.lean` and `formal/ULFormal/Pi/ExamplesMT34.lean`, with the list-equality caveat dropped from its `Proof:`; (b) `ALPHA_SUITE` run and reported on its own by `test/formal/lean-wfs.ts` and `test/formal/lean-pi.ts`, 79 of its 100 states compared and none disagreeing (commits "test: compare the alpha-variant states with Lean", "feat: state MT-4 (3) for Π(Σ) over the items of the universe", "test: exhibit a state whose universe the new observation reorders", "docs: describe MT-4 (3) over the items of the universe in Lean") |
| `audit-stale-descriptions` | **Three texts describe the repository as it no longer is.** (1) The header of `formal/ULFormal/MT1.lean` says that reading MT-1 for `Π(Σ)` needs the translation of item 14 into a `Program`, "which is not part of this library yet"; `ULFormal.Pi.Program` translates it, and `formal/ULFormal/Pi/MT1.lean` proves MT-1 for it. (2) Rows `tension-syntactic-intro-cover-gluing` and `tension-output-collapse-proxies` of [`metatheory.md`](../spec/metatheory.md) §6 still say that MT-8 and MT-7 were promoted to `Consensus`, the label that [`audit-evidence-label-integrity`](design-review.md#audit-evidence-label-integrity) retired for the claim status ladder. (3) The header comment of `test/formal/lean-pi.ts` says "Today no state holds two members of one α-class", which wiring `ALPHA_SUITE` (`audit-lean-seams`) makes false. No claim and no label depends on them. Raised by an external review of v0.5.0 (commit `695091d`, 2026-11-30, finding F-8). | **Decided (Norman, 2026-11-30).** Each text is corrected in the pull request that touches its area, not separately: (1) and (3) with the Lean work of `audit-lean-seams`; `tension-syntactic-intro-cover-gluing`, whose row names schematic `∀I` and MT-8, with `audit-eigenvariable-reflection`; `tension-output-collapse-proxies`, whose row names M1(iii) and MT-7, with `audit-m1-guard-bypasses`. The entry is `done` when all three are corrected. *Permits*: descriptions that state what the repository holds. *Excludes*: a header or audit row that names a retired label or a missing module. *Rejected*: a pull request of its own (each text sits in a file that one of those pull requests changes anyway). **Reopen if:** one of those pull requests merges without its correction. | done: (1) in [`formal/ULFormal/MT1.lean`](../formal/ULFormal/MT1.lean) (commit "docs: describe MT-4 (3) over the items of the universe in Lean") and (3) in [`test/formal/lean-pi.ts`](../test/formal/lean-pi.ts) (commit "test: compare the alpha-variant states with Lean"), with [`audit-lean-seams`](design-review.md#audit-lean-seams); `tension-syntactic-intro-cover-gluing` and `tension-output-collapse-proxies`, which now say that MT-8a, MT-8b and MT-7 stand at `Tested`, with [`audit-m1-guard-bypasses`](design-review.md#audit-m1-guard-bypasses) (commit "spec: state the handles δ may name and the inheritance of contingent status"). `tension-syntactic-intro-cover-gluing` moved to the pull request of `audit-m1-guard-bypasses` because the pull request of [`audit-eigenvariable-reflection`](design-review.md#audit-eigenvariable-reflection) merged without it. |
| `audit-constraint-foreign-handles` | **`addStructuralCollapse` and `addIncompatibility` accept items that name a handle outside every domain.** Observations are many-sorted ([`audit-free-handle-policy`](design-review.md#audit-free-handle-policy)) and admission refuses a recorded theorem that names a handle outside `Dom(⊤_B)` ([`audit-eigenvariable-reflection`](design-review.md#audit-eigenvariable-reflection)), but the two constraint transitions in `src/engine.ts` check only that their boundary is defined and not `⊥_B`. With `B` admitting `d1` and no boundary admitting `zz`, `addStructuralCollapse("B", ~(d1 ≈_B zz))` is accepted: the collapse supplies `-~(d1 ≈_B zz)`, polarity flip makes `+(d1 ≈_B zz)` `Live` on `B`, and `zz` enters `mentionedHandles`; `addIncompatibility` accepts `P(zz)` on either side. An observation of the same congruence is refused. The items of both constraints are tracked, so `zz` enters `U(Σ, ∅)`, and the premise of query conservativity in [core.md](../spec/core.md) §5 item 14, that every handle the items of `Σ` name belongs to a domain of `𝔅(Σ)`, fails for a state that transitions alone built; the program fixture of `audit-eigenvariable-reflection` used this path to make such a congruence `Live`. The specification does not say which handles a constraint may name: §2 items 6 and 7 make observations many-sorted and §3 item 12 holds recorded theorems to `Dom(⊤_B)`, with no counterpart for `Constrain` or for a structural collapse, which no transition of item 7 names. The other constraints of `C_B` need no such rule: `WitnessCover` and `CloseDomain` name boundaries, not handles. Found by the maintainer on 2026-11-30 and reproduced against the kernel at commit `ec8dc8f`. Executable reproduction: [`repro-constraint-foreign-handles`](design-review.md#repro-constraint-foreign-handles). | **Decided (Norman, 2026-11-30).** An incompatibility `A ⊥_B C` and a structural collapse `B ⊓ [A] = ⊥_B` name, outside the quantifiers binding them, only handles of `Dom(⊤_B)`: `addIncompatibility` and `addStructuralCollapse` refuse an item that names a handle outside every domain, before they claim the identifier, so a refused constraint leaves `Σ` as it was. This is the many-sorted rule that `audit-free-handle-policy` gives `Observe±` and `audit-eigenvariable-reflection` gives theorem admission, with the bound of the latter: a constraint on `B` may name a handle of another boundary's domain, as a recorded theorem on `B` may, since heredity brings to `B` records that name such handles ([`audit-m1-guard-bypasses`](design-review.md#audit-m1-guard-bypasses)) and a constraint must be able to meet them. §2 item 7 states the rule at `Constrain`, which also names the structural collapse among the constraints it registers, and a test bound to CORE-7 refuses each kind of item and admits a handle of another domain, a bound variable and a handle that a later `Declare` adds. *Permits*: constraints over the individuals of any declared regime, `⊤_B` included, and schematic items whose variables their own quantifiers bind. *Excludes*: a constraint that brings into `Σ` a handle no domain registers, and with it a `Live` congruence to such a handle ([`repro-constraint-foreign-handles`](design-review.md#repro-constraint-foreign-handles)). *Rejected*: accepting such a constraint with a warning (the handle still enters `U(Σ, ∅)`, and a warning binds no later reader); holding a constraint on `B` to `Dom(B)`, the bound of `Observe±` (refuses constraints on the records that heredity brings to `B` from a coarser boundary); a free logic for constraints alone (the reason `audit-free-handle-policy` rejects it holds here too). **Measured (2026-11-30).** Four fixtures relied on such constraints. The differential generator and the MT-9b sampler now draw the handles of their constraints from `Dom(⊤_B)`, the program fixture takes its congruence from the query, and the two checker fixtures for eigenvariable freshness take their handle from the universal of an admitted `RefineBoundary`, which `Σ` tracks whatever handles it names, a transition outside this ruling. **Reopen if:** a ratified example needs a constraint that names an individual before any boundary admits it. | done: [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) in `core.md` §2 item 7 (`Constrain`), and `addIncompatibility` and `addStructuralCollapse` in `src/engine.ts`, with `test_constraints_name_only_handles_of_a_domain` bound under CORE-7 (commit "test: stop building foreign handles into Σ through constraints", commit "feat: refuse constraints that name a handle outside every domain", commit "spec: inherit native relations, read kinds on ⊤_B, and keep constraints many-sorted") |
| `audit-refinement-universal-foreign-handles` | **`RefineBoundary` tracks its universal and criterion whatever handles they name.** `refineBoundary` in `src/engine.ts` holds `originalUniversal` to M2, which asks only that the universal be `Excluded` on the refined boundary, and then tracks the universal and the criterion's instance at each handle of that boundary, but checks neither against the domains of `𝔅(Σ)`. With `Swan` admitting `s1`, `s2` and `zero`, `Rest ⊑ Swan` admitting `s1` and `s2`, and `-White(zero)` observed on `Swan`, the universal `∀(x : Swan) (White(x) ∧ Z(zz))`, where no boundary admits `zz`, is `Excluded` by `-White(zero)` alone and passes M2; the refinement by `~(x ≈_Swan zero)` is admitted, and `zz` enters `mentionedHandles` and, since the universal is tracked, `U(Σ, ∅)`. An observation that names `zz` is refused ([`audit-free-handle-policy`](design-review.md#audit-free-handle-policy)), and so is a constraint ([`audit-constraint-foreign-handles`](design-review.md#audit-constraint-foreign-handles), whose measurement found two checker fixtures for eigenvariable freshness that take their handle from such a universal). This is the transition left by which a handle no domain registers enters `Σ`, so the premise of query conservativity in [core.md](../spec/core.md) §5 item 14, that every handle the items of `Σ` name belongs to a domain of `𝔅(Σ)`, still fails for a state that transitions alone built. §2 item 7 states M1 and M2 for `RefineBoundary` but no rule for the handles its universal and criterion may name. Found on 2026-11-30 while closing the external review of v0.5.0, and reproduced against the kernel at commit `d834123`. Executable reproduction: [`repro-refinement-foreign-handle`](design-review.md#repro-refinement-foreign-handle). | **Decided (Norman, 2026-11-30).** The universal and the criterion of `RefineBoundary` name, besides the variables their own quantifiers bind and the criterion's template variable, only handles of `Dom(⊤_B)`: `refineBoundary` refuses a request whose universal or criterion names a handle outside every domain, before M2 and before it tracks anything, so a refused refinement leaves `Σ` as it was. This is the many-sorted rule of `audit-constraint-foreign-handles`, with its bound: the universal of a refinement of `B` may name a handle of another boundary's domain, as a constraint on `B` may, since heredity brings to `B` records that name such handles. The specification states the rule with `RefineBoundary` in §2 item 7, and a test refuses a foreign handle in the universal and in the criterion and admits a handle of another domain and the bound and template variables. The two checker fixtures that take their handle from such a universal need another source first. *Permits*: refinements whose universal and criterion range over the individuals of any declared regime, `⊤_B` included. *Excludes*: an admitted refinement that brings into `Σ` a handle no domain registers ([`repro-refinement-foreign-handle`](design-review.md#repro-refinement-foreign-handle)). *Rejected*: holding the universal and the criterion to `Dom(B)` of the refined boundary (it refuses universals that meet the records heredity brings to `B` from a coarser boundary, the reason `audit-constraint-foreign-handles` bounds constraints by `Dom(⊤_B)`); relying on M2 (it asks only for exclusion, which one counterexample gives whatever else the universal names); exempting refinements as transitions that track items without asserting them (tracking alone puts the handle into `U(Σ, ∅)`). **Reopen if:** a ratified example needs a refinement whose universal or criterion names an individual before any boundary admits it. | done: [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) in `core.md` §2 item 7 (`RefineBoundary`), and `refineBoundary` in `src/engine.ts`, with `test_refinements_name_only_handles_of_a_domain` bound under CORE-7. No transition now carries into `Σ` a handle that no domain registers, so the two checker fixtures for eigenvariable freshness name theirs through the `mentionedHandles` of an engine that adds it, and the loop of `mentionedHandles` over the tracked items, which adds nothing its loop over the boundaries does not, has its mutants marked equivalent (commit "test: name the freshness fixtures' foreign handle through mentionedHandles", commit "feat: refuse refinements that name a handle outside every domain", commit "spec: hold refinements to Dom(⊤_B) and items to the boundaries Σ declares") |
| `audit-undeclared-boundary-references` | **The entry points accept items that name a boundary nobody declared.** An item names boundaries in its congruences (`a ≈_D b`), its quantifier domains (`∀(x : D)`, `∃(x : D)`) and its reflections (`Refl_k@Σ_t(D ⊩± A)`), at any depth. `observePositive`, `observeNegative`, `addIncompatibility`, `addStructuralCollapse` and `recordTheorem` in `src/engine.ts` check the boundary they act on but not the boundaries their items name. With only `B` declared, an observation of `+(d1 ≈_Nowhere d2)` on `B` is accepted and the congruence is `Grounded` on `B`, a ground under no declared regime; `∀(x : Nowhere) P(x)` is accepted as an observation, as a side of an incompatibility and as a recorded theorem, and `d1 ≈_Nowhere d1` as a structural collapse. Once a quantifier over `Nowhere` is tracked, every `evaluate()` throws `Unknown boundary "Nowhere"`, whatever it queries; `RefineBoundary` throws the same error when M2 evaluates a universal that names such a domain, a refusal by accident rather than by rule. Under `monotoneOnly`, where `Retract` and `Withdraw` are refused, the items cannot be removed, and only a later `Declare` of a boundary named `Nowhere` restores evaluation: a boundary declared to repair the state, not for the inquiry. [core.md](../spec/core.md) §5 item 14 builds `U(Σ, Q)` over `𝔅(Σ)`, the boundaries declared in `Σ`, and §2 items 6 and 7 and §3 item 12 hold the handles of observations, constraints and recorded theorems to its domains, but no sentence holds the boundaries an item names to `𝔅(Σ)`. Found on 2026-11-30 while closing the external review of v0.5.0; already so at commit `ec8dc8f`, and reproduced against the kernel at commit `d834123`. Executable reproduction: [`repro-undeclared-boundary-items`](design-review.md#repro-undeclared-boundary-items). | **Decided (Norman, 2026-11-30).** Every entry point refuses an item that names a boundary not declared in `𝔅(Σ)`: the boundary of a congruence, the domain of a quantifier and the boundary of a reflection, at any depth of the item, the items of a reflection's judgment included. The rule covers `Observe±`, both constraints, theorem admission, `RefineBoundary` (its universal and its criterion) and the derivations of the proof checker. Each refuses before it claims an identifier or starts a stage, so a refused item leaves `Σ` as it was, as the many-sorted rules of [`audit-free-handle-policy`](design-review.md#audit-free-handle-policy) and `audit-constraint-foreign-handles` do for handles. The specification states the rule with `𝔅(Σ)` or at the transitions of §2 item 7, and a test refuses each kind of reference at each entry point. *Permits*: items over any declared boundary, `⊤_B` included, and over a boundary from the `Declare` that introduces it on. *Excludes*: a transition after which every evaluation throws, and a ground under no declared regime ([`repro-undeclared-boundary-items`](design-review.md#repro-undeclared-boundary-items)). *Rejected*: reading an undeclared boundary as an empty one (it would answer for a regime that does not exist, and a later `Declare` of that name would change the reading of items already in `Σ`); refusing at evaluation, as now (an accepted transition then blocks every reading, under `monotoneOnly` until an arbitrary `Declare`); checking `Observe±` alone (the same items reach `Σ` through constraints, theorems, refinements and derivations). **Reopen if:** a ratified example needs an item that names a boundary before any `Declare` introduces it. | done: [CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics.4) in `core.md` §2 item 7 and [CORE-12](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus.5) in §3 item 12 (Declared boundaries), and `observePositive`, `observeNegative`, `addIncompatibility`, `addStructuralCollapse`, `recordTheorem` and `refineBoundary` in `src/engine.ts` and `verifyDerivation` in `src/deduction.ts`, with `test_transitions_refuse_undeclared_boundaries` bound under CORE-7 and `test_derivations_refuse_undeclared_boundaries` under CORE-12. Admission also refuses a theorem that requires a cover whose target or cell is undeclared, and the checker gives a cover step with an undeclared cell a violation, where evaluation and the cover check threw. `⊥_B` lies outside `𝔅(Σ)` and is refused too, and a query that names an undeclared boundary still throws `Unknown boundary` at `evaluate` (commit "feat: refuse items that name a boundary Σ does not declare", commit "spec: hold refinements to Dom(⊤_B) and items to the boundaries Σ declares") |
| `audit-query-conservativity-cycles` | **Query conservativity fails with every handle in a domain: a query can close a negative cycle through the slots of `Σ`.** The query conservativity sentence of [CORE-14](../spec/core.md#5-evaluation-program) (core.md §5 item 14, `[Tested]`) says that when every handle the items of `Σ` and of `Q` name belongs to a domain of `𝔅(Σ)`, adding items to `Q` changes neither the local status nor the authority of any slot over `U(Σ, ∅)`, nor `No-Gluts`. Let `X` admit only `b` and be closed, observe `+P(b)` and `−Q(b)` on `X`, and record a theorem `+Q(b)` on `X` grounded on `+P(b)`: then `(X, P(b))` is `Grounded`, with `+P(b)` `Live`. The query `∀(x : X ⊓ [~Q(x)]) ~P(x)` names only `b` and `X`, yet with it `(X, P(b))` is `Collision`, with `+P(b)` `Undetermined`. The query brings `~Q(b)`, `~P(b)` and the constrained universal into `U(Σ, Q)`. `Live` `+P(b)` gives `+Q(b)`, so `~Q(b)` collides, and the domain constraint holds at `b` only in the over-approximation. There `∀` generic holds through its negative instance, `∀E` gives `+~P(b)` through its positive one, and `flip-elim` gives `−P(b)`; the possible collision of `P(b)` then blocks `Live` `+P(b)`. This is a negative cycle through the queried items, which the well-founded model leaves undefined, and an undefined `coll` reads `Collision`. The oracle agrees with the kernel, so `Π(Σ)` as specified behaves so; the comparison of `test/differential.test.ts` checks the sentence, but its default seeds miss the pattern, and at `UL_FUZZ_MULTIPLIER=100` ten seeds of the alpha-variant, quantifier and undetermined suites fail it (for example `UL_FUZZ_SEED=1856376480` and `UL_FUZZ_SEED=1706804182`). It was already so at v0.4.0 and v0.5.0. This meets the reopening condition of [`audit-unverified-cover-authority`](design-review.md#audit-unverified-cover-authority), "query conservativity fails with valid covers alone", here with no cover at all. Found on 2026-11-30 during the survivor triage of the v0.6.0 mutation run, and reproduced against the kernel at commit `cecee24`. Executable reproduction: [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot). | **Decided (Norman, 2026-11-30).** The maintainer chose stratified query evaluation and narrowed the premise of MT-4 (3) to `U(Σ₀, ∅)`. Queries are evaluated above `Σ`: when `Q` is not empty, a rule instance whose conclusion lies in `U(Σ, ∅)` takes every premise from `U(Σ, ∅)`, and one with a premise outside it does not exist; a Scoped Cut over an ambiguous pair that would be such an instance needs no meet, and `U(Σ, ∅)` is that of the stage evaluated. A queried item still reads every record of `Σ`. The rules with heads over `U(Σ, ∅)` are then those of `Π(Σ)` with `Q = ∅`, with bodies over `U(Σ, ∅)`, so by the splitting property of the well-founded semantics their atoms take the same values whatever `Q` holds: query conservativity follows from the program, for every query and whatever handles it names, and `Π(Σ)` with `Q = ∅` is unchanged. The instances this removes (`flip-elim`, `∧E`, `∀E`, `∨E`, Scoped Cut, `imposs-excl` and Congruence through a queried item) are detours that add nothing in a two-valued model; [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot)'s, `∀E` after the vacuous branch of `∀` generic, fires in none. *Permits*: queried items that read `Σ`, including a queried constrained universal grounded generically or refuted by a counterexample, and queries that name handles outside every domain. *Excludes*: any effect of a query on the local status or authority of a slot of `U(Σ, ∅)`, or on `No-Gluts` ([`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot)). *Rejected*: dropping only `∀E` from queried universals (it fixes [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot) and every failing seed, but the sentence would rest on a case analysis of item 14 that each new rule must repeat, not on a property of the semantics); reading an undefined `coll` other than as `Collision` (authority still changes, and a genuine symmetric conflict would no longer read as one); reading `Π(Σ)` by its stable models (they may not exist, they are NP-hard to compute, and MT-1 and the Lean proofs rest on the well-founded model); stating the sentence with a premise that excludes such loops (it gives up the conflicted states where conservativity matters, leaves reflection values and the `No-Gluts` checks depending on what is asked, and its premise cannot be checked without computing the model). Cost: a queried item and the same item tracked can read differently, since a tracked item still feeds back into `Σ`; the loop of [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot) with the universal tracked is [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report). MT-4 (3) over `U(Σ, Q)` asks the items of the added observations to lie in `U(Σ₀, ∅)`, which is `U(Σ₀, Q)` when `Q` is empty: an observation of an item that was only queried moves it below the queries and changes which instances exist, and keeping the premise `U(Σ₀, Q)` would need a proof that the instances it adds are detours. This is a limit of the proof, not a refutation: no state is known in which (3) fails over `U(Σ₀, Q)`. The maintainer ruled the same day that MT-5 (2) take a proviso too: if `E` lies in `U(Σ, ∅)`, so do `A ∨ C`, `A → E` and `C → E`, which always holds when `Q` is empty; otherwise the `∨E` instance on `B` does not exist. It is also a limit of the proof, not a refutation, and [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) tracks the full proofs of both. [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot) records the behavior this resolution removes, so its assertions fail once the resolution lands, as designed. This settles the reopening of [`audit-unverified-cover-authority`](design-review.md#audit-unverified-cover-authority) that this entry met, without changing that decision. **Amended (Norman, 2026-12-06).** Two claims above are wrong. The instances the stratification removes are not detours that add nothing in a two-valued model: in [`repro-observing-queried-item`](design-review.md#repro-observing-queried-item) the removed `∀E`, through a queried constrained universal glued over a valid cover with a vacuous cell, would make `+W` `Live` on `B₁` in a collision-free `Σ₁` whose well-founded model is two-valued. And MT-4 (3) over `U(Σ₀, Q)` is refuted, not a limit of the proof: in [`repro-observing-queried-item`](design-review.md#repro-observing-queried-item), `W` lies in `U(Σ₀, Q)` only, every other premise holds, and a query-level answer `Live` in `Σ₀` is false in `Σ₁` (`queriedAll_refutes` in `formal/ULFormal/Pi/ExamplesMT4Q.lean`). So the premise `U(Σ₀, ∅)` is necessary. The proviso of MT-5 (2) was a limit of the proof, and `pi_mt5_or_elim_full` removes it. The stratification stays, as the price paid on purpose for query conservativity, which it gives for every query; the answer that [`repro-observing-queried-item`](design-review.md#repro-observing-queried-item) loses is a query-level one, and the items of `Σ` keep zero-leakage. [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) records both resolutions. Its closing meets the third reopening condition below; the maintainer reviewed it on 2026-12-06, and it does not reopen this entry. **Reopen if:** a query changes the local status or authority of a slot of `U(Σ, ∅)`, or `No-Gluts`, under the stratified program; a ratified worked example or proof needs a conclusion about an item of `Σ` that only a queried item supplies; [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) closes; or the resolution of [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report) changes `Π(Σ)` so that queried items can feed back without breaking query conservativity. | done: [CORE-14](../spec/core.md#5-evaluation-program.1) in `core.md` §5 item 14 (Universe, Atoms and Query conservativity), and [MT-4](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.1) (3) and [MT-5](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.2) (2) in `metatheory.md` with their provisos; `src/engine.ts` and `test/oracle/pi-sigma.ts` (`reading-queries-above-sigma` of `test/oracle/AMBIGUITIES.md`), with `test/query-stratification.test.ts`, the replayed seeds and the planted query cycles of `test/differential.test.ts`, and query conservativity checked on every differential state; the stratified `pi` of `formal/ULFormal/Pi/Program.lean` and `pi_query_conservative` in `formal/ULFormal/Pi/Query.lean`, compared by `test/formal/lean-pi.ts`. [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) tracks the full proofs of MT-4 (3) and MT-5 (2) (commit "feat: evaluate queries above Σ so that a query supplies nothing to the slots of Σ", commit "feat: evaluate queries above Σ in the Lean translation", commit "test: compare the Lean evaluator on states that plant a query cycle", commit "test: check query conservativity whatever handles the items name", commit "spec: evaluate queries above Σ and narrow MT-4 (3) to U(Σ₀, ∅)", commit "spec: ask MT-5 (2) for its items in U(Σ, ∅) when E lies there", commit "docs: track the full proofs behind the MT-4 (3) and MT-5 (2) provisos") |
| `audit-wfs-collision-over-report` | **`Π(Σ)` reports `Collision` where no two-valued model of it has one, and tracking an item that has no record of its own can cause it.** [CORE-14](../spec/core.md#5-evaluation-program) (core.md §5 item 14, `[Tested]`) reads `Π(Σ)` in its well-founded model and reports `Collision` when `coll(B, A)` is true or undefined, "so a possible conflict is never hidden". The well-founded model does not reason by cases. A cycle through a single `not obs` literal whose positive part needs both an atom `L` and its failure therefore stays undefined, though every two-valued model of the program settles it. Take the `Σ` of [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot): `X` admits only `b` and is closed, `+P(b)` and `−Q(b)` are observed, and a theorem `+Q(b)` is grounded on `+P(b)`. There `(X, P(b))` is `Grounded`, with `+P(b)` `Live`. Observe `+(R(b) ∨ ∀(x : X ⊓ [~Q(x)]) ~P(x))`, with no query. The universal gets no record of its own, yet `(X, P(b))` reads `Collision` with `+P(b)` `Undetermined`, and no `−P(b)` record is present. Observing the universal negatively and retracting that observation has the same effect, and so does registering the universal as a side of an incompatibility. The same transitions with another item in its place leave `(X, P(b))` `Grounded`. The cycle is [`repro-query-changes-sigma-slot`](design-review.md#repro-query-changes-sigma-slot)'s, with the universal tracked instead of queried. A `−P(b)` record needs `∀` generic through its vacuous branch at `b`. That branch's premise `−~Q(b)` needs `L = live(X, +, P(b))`, which gives `+Q(b)`, and also the failure of `L`, without which `~Q(b)` collides. No quantifier is needed either. Observe `+P`, `+(P → C)` and `−C` on `B`: `(B, P)` is `Grounded` with `+P` `Live`, since the counterexample `−(P → C)` quarantines `+(P → C)`. Registering `C ⊥_B P` makes `(B, P)` `Collision` with `+P` `Undetermined`, and `(B, C)` `Collision` with `−C` `Undetermined`. A `−P` record needs `+C`, `+C` needs a `Live` `+(P → C)`, and that needs `+P` not to be `Live`. In each case the oracle's ground program has exactly one stable model, and in it `P(b)` (resp. `P`) is `Live` and does not collide; for [`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot) this was checked on theorem-free variants, since the oracle has no theorems. Random states with two handles were also checked: 20,000 states, of which those with at most 14 undefined `obs` atoms were enumerated. Of their 2,931 undefined `coll` atoms, 1,284 were false in every stable model. Principle 4's tie-break ("report the weaker status") supports the reading. MT-6 (2) ([`audit-mt6-retraction-overclaim`](design-review.md#audit-mt6-retraction-overclaim)) and the expectation that tracking an item changes nothing by itself cut the other way. Once [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles) is resolved by stratified queries, a query no longer causes this; tracking still does. It was already so at v0.4.0, v0.5.0 and v0.6.0. Found on 2026-11-30 while proposing a resolution of [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles), and reproduced against the kernel at commit `2376924`. Executable reproductions: [`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot) and [`repro-cycle-without-quantifier`](design-review.md#repro-cycle-without-quantifier). | **Decided (Norman, 2026-11-30).** The maintainer chose to keep the well-founded reading and restate MT-6. `Π(Σ)` keeps its well-founded reading, and item 14 says what a possible conflict is: one that the well-founded model leaves undefined, including some that no two-valued model of `Π(Σ)` has, as in [`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot) and [`repro-cycle-without-quantifier`](design-review.md#repro-cycle-without-quantifier); tracking an item that has no record of its own (a disjunct of an observation, the item of a retracted observation, a side of an incompatibility) can close such a cycle. This applies Principle 4's tie-break: where the well-founded model cannot settle a conflict, the weaker status is reported. *Permits*: a reading for every state, the minimal inconsistent record `+∀(x : X) Q(x)` with `Q(a) ⊥_X Q(b)` included; `Π(Σ)`, the kernel, the oracle and the Lean proofs as they are. *Excludes*: a conflict that the well-founded model leaves possible being reported as settled. *Rejected*: dropping the vacuous branch of `∀` generic (it breaks MT-9's vacuous grounding and every constrained universal whose constraint fails somewhere); letting `∀E` use only records that `∀` generic did not produce (`∧I` then `∧E` returns such a record unmarked, so the mark must pass through every rule, and [`repro-cycle-without-quantifier`](design-review.md#repro-cycle-without-quantifier) has no quantifier); reading `Π(Σ)` by its stable models (206 of 815 enumerated random states with an undefined `coll` have none; finding one is NP-complete; MT-1's iteration bound and the Lean proofs rest on the well-founded model; MT-6 stays false on [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict) and [`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion)); clearing an undefined `coll` that every stable model makes false (the same search, and a status that depends on whether it succeeds). [`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot) and [`repro-cycle-without-quantifier`](design-review.md#repro-cycle-without-quantifier) record the readings this resolution keeps, so they still pass. **Reopen if:** a ratified worked example or proof needs a conclusion that only a two-valued reading of `Π(Σ)` supplies; or a decision requires tracking an item with no record to change nothing. | done: [CORE-14](../spec/core.md#5-evaluation-program.1) in `core.md` §5 item 14 (Reporting), with `test_tracking_an_item_with_no_record_can_close_a_possible_conflict` ([`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot)) and `test_a_possible_conflict_needs_no_quantifier` ([`repro-cycle-without-quantifier`](design-review.md#repro-cycle-without-quantifier)) in `test/possible-conflicts.test.ts` bound under it, which check that the one two-valued model of each has no collision on the slot (commit "docs: record the ruling on the well-founded reading and MT-6", commit "test: check MT-6 on the relaxation Π⁺(Σ) and pin R33–R37", commit "spec: say what a possible conflict is and restate MT-6 on Π⁺(Σ)") |
| `audit-mt6-retraction-overclaim` | **MT-6 (1) and (2) claim more than `Π(Σ)` gives: a retraction can reinstate an exclusion that it suppressed, and can leave a collision in place.** MT-6 ([metatheory.md](../spec/metatheory.md) §4, `[Tested]`) makes two claims, both for states in which no stage-indexed reflection item reads the current stage. In (1): if `(B, A)` was `Grounded` (resp. `Excluded`) in `Σ` solely via a unique base leaf `g`, then in `Retract(g)(Σ)` its status becomes `Open`, never `Excluded` (resp. `Grounded`). In (2): if `(B, A)` was in `Collision` between `+A [g⁺]` and `−A [g⁻]`, then `Retract(g⁻)` removes the collision and restores `Live` authority to `+A [g⁺]` and to the derivations that depend solely on `g⁺` and other `Live` leaves. Its proof sketch shows only that `Retract` adds no leaf. It does not show what the evaluation then derives from the leaves that remain. **(1) fails in the two-valued sense.** Observe `+A [g]` and `+C` on `B`, register `A ⊥_B C`, and record a theorem `−C` that names `g`; Incompatibility derives it from `+A`. Then `(B, A)` is `Grounded` solely via `g`, and `+C` is `Quarantined`. After `Retract(g)` the theorem is disabled and `+C` is `Live`, so `(B, A)` is `Excluded`, with `−A` `Live`. **(2) fails in two ways.** First, with `+A [gp]`, `−A [gn]`, `+C` and `A ⊥_B C`, `(B, A)` collides and `+C` stays `Live`. After `Retract(gn)`, `−A` keeps a source in `+C`, and `+A` and `+C` exclude each other, so `(B, A)` and `(B, C)` both read `Collision`. The oracle's program then has two stable models, one for each side. Second, take the `Σ` of [`repro-tracked-universal-changes-slot`](design-review.md#repro-tracked-universal-changes-slot) and add `−P(b) [wn]`. Then `(X, P(b))` collides between `+P(b) [wp]` and `−P(b) [wn]`, each with its base observation as its only ground. After `Retract(wn)` no `−P(b)` record is present, yet `(X, P(b))` stays `Collision` with `+P(b)` `Undetermined`, through the cycle of [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report). So (2) fails even when `−A` has no ground other than `g⁻`. Random states show how common this is. On 30,000 random states in which a base `+A` and a base `−A` collide, retracting `−A` left `+A` without `Live` authority in 4,837. In 2,466 of them `coll(B, A)` was true, in 1,472 it was undefined, and in 899 `(B, A)` no longer collided but a collision on a sub-boundary still obstructed `+A`. The bound tests exercise states in which the claims hold. MT-7, MT-8a and MT-8b were checked against the same cycles and hold. The exclusion of a universal by a counterexample rests on a record premise, which no cycle removes. `No-Gluts` already fails on an undefined `coll`. A `Live` theorem record needs every required ground true in the well-founded model. It was already so at v0.4.0, v0.5.0 and v0.6.0. Found on 2026-11-30 while proposing a resolution of [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles), and reproduced against the kernel at commit `2376924`. Executable reproductions: [`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground), [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict) and [`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion). | **Decided (Norman, 2026-11-30).** The maintainer chose to keep the well-founded reading and restate MT-6. MT-6 (1) and (2) are restated on the negation-free relaxation `Π⁺(Σ)` of `Π(Σ)`, which reads every `not obs` literal as satisfied; this is the derivability of MT-1 (2). (1): `Retract(g)` and `Withdraw(c)` add nothing to `Σ` and only remove rule instances of `Π`, so a record present afterwards is derivable in `Π⁺(Σ)`. A retraction reveals what a conflict suppressed ([`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion)) but creates nothing, and a slot `Grounded` or `Excluded` solely via `g` becomes `Open` unless a record of it stays derivable in `Π⁺` afterwards. (2): if no `(B', −, A)` with `B' ⊑ B` is derivable in `Π⁺(Retract(g⁻)(Σ))`, the collision is gone and `+A [g⁺]` is `Live`, as is every record derived from `Live` leaves through slots with no conflict derivable in `Π⁺`. Both keep the reflection premise of [`audit-reflection-first-values`](design-review.md#audit-reflection-first-values). (2) follows from MT-1 (2) (`pi_mt1_underivable_false`) for the state after the retraction. MT-6 stays `Tested`, bound to a property test over random states and to [`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground), [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict) and [`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion), whose premises fail; a Lean proof of (2) is a follow-up. *Permits*: a premise decidable in polynomial time; MT-6 (2) reaching `Proved` without a Lean model of transitions. *Excludes*: a claim that a retraction restores what the remaining records cannot support even in the relaxation ([`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground) and [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict)). *Rejected*: the premise "`−A` has no ground other than `g⁻`" ([`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground) meets it and fails); a premise on the stable models (they may not exist and are NP-hard to find); withdrawing (1) and (2) (the restated claims hold and keep the point of pure cancellation). [`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground), [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict) and [`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion) refute the earlier wording, so they still pass. **Reopen if:** the restated (1) or (2) fails on a state; or the resolution of [`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report) changes `Π(Σ)`. | done: [MT-6](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization.1) (1) and (2) in `metatheory.md`, with the property tests over random states and the tests of [`repro-retract-only-negative-ground`](design-review.md#repro-retract-only-negative-ground), [`repro-retract-keeps-symmetric-conflict`](design-review.md#repro-retract-keeps-symmetric-conflict) and [`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion) in `test/mt6-retraction.test.ts` bound under it, and `test/pi-relaxation.ts` for `Π⁺`. MT-6 stays `Tested`; a Lean proof of (2) through `pi_mt1_underivable_false` is a follow-up (commit "docs: record the ruling on the well-founded reading and MT-6", commit "test: check MT-6 on the relaxation Π⁺(Σ) and pin R33–R37", commit "spec: say what a possible conflict is and restate MT-6 on Π⁺(Σ)") |
| `formal-query-stratification-provisos` | **Two Lean proofs stop short of their full statements under stratified queries.** Since [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles), `pi σ Q` keeps an instance that concludes over `U(Σ, ∅)` only when its premises lie in `U(Σ, ∅)`, and two `Proved` results of [metatheory.md](../spec/metatheory.md) carry a proviso that is a limit of their Lean proofs, not a known failure: no state is known that breaks either full statement, and both are believed true. *MT-4 (3)* asks the added item to belong to `U(Σ₀, ∅)`, not `U(Σ₀, Q)`: an observation of an item that was only queried moves it into the lower stratum and changes which instances exist, and taking back `U(Σ₀, Q)` needs a detour-elimination proof that the instances it adds change no `Live` ground. *MT-5 (2)* asks that `A ∨ C`, `A → E` and `C → E` lie in `U(Σ, ∅)` when `E` does, which always holds when `Q` is empty. Dropping it needs the laws `ReflOn` and `B ⊓ B = B`, which the specification's proof sketch uses and the Lean `BoundaryAlgebra` does not state, and a lemma that a conditional outside `U(Σ, ∅)` has no true record. Without those laws the Lean statement fails. With a queried disjunction: `bounds = {0}`, `refines 0 0 = false`, `meet 0 0` unknown, `+A`, `+(A → E)` and `+(C → E)` on `0`, and `Q = [A ∨ C]` make `live(0, +, A ∨ C)` true and `live(0, +, E)` false. With a queried conditional, the lemma is false without `ReflOn`: with `+δ(h)` and `-δ(h)` on `b` and `refines b b = false`, `coll(b, δ(h))` obstructs nothing on `b`, so a queried `∀(x : D[δ]) (P(x) → E)` over a closed `D = {h}` is grounded by its vacuous branch and `∀E` makes the queried `P(h) → E` true. The entry is `done` when both proofs land in Lean under the `formal` check and MT-4 (3) and MT-5 (2) drop their provisos. Opened on 2026-11-30, when the maintainer ruled on MT-5 (2), with no release target. **Amended (Norman, 2026-12-06).** The premise of this entry holds for MT-5 (2) only. MT-4 (3) over `U(Σ₀, Q)` is false: [`repro-observing-queried-item`](design-review.md#repro-observing-queried-item) gives a state that meets every other premise of (3), with a valid cover and closed universes, in which a queried constrained universal glued over a cover with a vacuous cell gives `W` on `B₁` by `∀E`, `Live` in `Σ₀`, and `-W` added on a `B₂` disjoint from the cover moves `W` into `U(Σ₁, ∅)`, where that instance is removed and `W` on `B₁` is false. So no detour-elimination proof exists, and the premise `U(Σ₀, ∅)` is necessary. Found on 2026-12-06 while designing the full proofs, and reproduced against the kernel at commit `8244fde`. | **Decided (Norman, 2026-12-06).** The resolution changes: this entry first asked for both full proofs, and the maintainer ruled the new condition. *MT-4 (3)* keeps its premise that the added items belong to `U(Σ₀, ∅)`, and its `Proof:` replaces the sentence that no state was known by the refutation: `queriedAll_refutes` (`formal/ULFormal/Pi/ExamplesMT4Q.lean`) meets every other premise of `pi_mt4_selective_survival_closed` and every law that `pieval` checks, and `test_mt4_selective_survival_needs_items_of_sigma` reproduces the case in the kernel and the oracle ([`repro-observing-queried-item`](design-review.md#repro-observing-queried-item)). The case is a query-level answer reclassified when its item enters `Σ`; the items of `Σ` keep zero-leakage. *MT-5 (2)* drops its proviso: `pi_mt5_or_elim_full` and `pi_mt5_gluing_full` (`formal/ULFormal/Pi/MT5Q.lean`) prove it under `B ⊓ B = B` on `𝔅(Σ)` (`MeetSelf`), a hypothesis of the theorems, not a field of `BoundaryAlgebra`, and under `State.ReflItems`, that every reflection value is a stage-indexed reflection, as [core.md](../spec/core.md) §1 item 3 computes it. `State.ReflItems`, like `MeetSelf`, is a hypothesis of the theorems, not part of the type of `State` (Norman, 2026-12-06). Their lemma `piOn₂_upper_imp_not_tru` (`formal/ULFormal/Pi/Upper.lean`) says that no rule introduces a conditional above the lower stratum. `BoundaryAlgebra.lawsB` gains the check `meetSelf`, so `pieval` checks the law on every state it evaluates, and `test/formal/lean-pi.ts` requires every law of `lawsB` by name. `MeetSelf` is needed relative to the theorem's own hypotheses: `meetNotSelf_values` gives an algebra that meets every other law (2) takes, fails `MeetSelf`, and breaks (2); that algebra also fails Meet-Stability, which (2) does not take. The entry is `done` when MT-5 (2) is proved in full in Lean (`pi_mt5_or_elim_full`) and MT-4 (3)'s premise is shown necessary (`queriedAll_refutes`, the kernel test), under the `formal` check, and both claims say so. *Permits*: MT-5 (2) for every query, with no premise on `U(Σ, ∅)`. *Excludes*: reading MT-4 (3) over `U(Σ₀, Q)`; a `Proof:` line that calls the premise of MT-4 (3) a limit of the proof. *Rejected*: a detour-elimination proof of some premise between `U(Σ₀, ∅)` and `U(Σ₀, Q)` (some 3000 lines of Lean with an uncertain outcome, for a premise no claim needs); `MeetSelf` as a field of `BoundaryAlgebra` (the structure is plain data: the field would break every algebra literal of the examples and `pieval`'s algebra read from JSON, and the counterexample needs an algebra without the law); retyping Lean's `State` so that its reflection values can only be stage-indexed reflections (`Item.refl`) (declined by Norman, 2026-12-06: `State.reflections` holds the values as data of `Σ`, as the kernel computes them from its archived stages and as `pieval` reads them from JSON); keeping the proviso of MT-5 (2) (the full proof exists). **Reopen if:** a state meets the hypotheses of `pi_mt5_or_elim_full` and breaks MT-5 (2); the kernel gives a reflection value that is not a stage-indexed reflection; or the stratification of queries changes. | done: [MT-5](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.2) (2) in `metatheory.md` without its proviso, proved by `pi_mt5_or_elim_full` and `pi_mt5_gluing_full` (`formal/ULFormal/Pi/MT5Q.lean`, with `formal/ULFormal/Pi/Upper.lean`) under `MeetSelf` and `State.ReflItems`, with `meetNotSelf_values` showing `MeetSelf` needed; and [MT-4](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.1) (3) in `metatheory.md` with its premise `U(Σ₀, ∅)` shown necessary by `queriedAll_refutes` (`formal/ULFormal/Pi/ExamplesMT4Q.lean`) and `test_mt4_selective_survival_needs_items_of_sigma` ([`repro-observing-queried-item`](design-review.md#repro-observing-queried-item)), each bound to its claim. `BoundaryAlgebra.lawsB` checks `meetSelf`, and `test/formal/lean-pi.ts` requires every law of `lawsB` by name (commit "feat(formal): check B ⊓ B = B among the laws of the boundary algebra", commit "feat(formal): prove MT-5 (2) for Π(Σ) without the premise on U(Σ, ∅)", commit "test: reproduce MT-4 (3) losing a query-level answer when its item enters Σ", commit "feat(formal): show that MT-4 (3) needs the observed items in U(Σ₀, ∅)", commit "test(formal): require the laws of pieval by name, not by count", commit "spec: prove MT-5 (2) in full and show MT-4 (3)'s premise necessary") |
| `audit-reflection-reduction-strata` | **The written argument by which four `Proved` results cover reflection values equates `Π(Σ)` with a program it is not, now that queries are evaluated above `Σ`.** The `Proof:` lines of MT-1, MT-3, MT-4 and MT-5 ([metatheory.md](../spec/metatheory.md)) and the part of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values) on reflection values carry the theorems of the Lean translation over to states with stage-indexed reflection items in one step: a reflection value `(B, p, R)` gives its slot the two rules of a Base instance there, and `R` already belongs to `U(Σ, Q)`, "so `Π(Σ)` with its reflection values is `Π(Σ')`" for the state `Σ'` that holds the base observation of `R` with polarity `p` on `B` in place of each value. The step held while `Π(Σ)` read every instance over one universe. Since [`audit-query-conservativity-cycles`](design-review.md#audit-query-conservativity-cycles), an instance whose conclusion lies in `U(Σ, ∅)` exists only when all its premises do (`pi σ Q` is `piOn₂ σ (univ σ []) (univ σ Q)` in Lean), and observing `R` moves it into `U(Σ', ∅)`. When `R` is only queried, `Π(Σ')` therefore lacks instances that `Π(Σ)` has. With `Q = [~R]`, `R` and `~R` lie above `U(Σ, ∅)`, and the flip instance `rec(B, −, R) ← rec(B, +, ~R)` is a rule of `Π(Σ)`; in `Σ'`, `R` lies in `U(Σ', ∅)` and `~R` does not, so the instance is dropped, and with `Q = [R ∧ C]` so is the `∧E` instance into `R`. The step's equation is false, so the four `Proof:` lines read theorems about `Π(Σ')` as theorems about `Π(Σ)`. No result is known to fail: `Σ'` read with the strata of `Σ`, `piOn₂ Σ' (univ Σ []) (univ Σ Q)`, has the rules of `Π(Σ)` with its values, and Lean proves several of the cited results for arbitrary strata (`piOn₂_mt4_selective_survival`, `piOn₂_mt5_base_change`, `piOn₂_mt5_or_elim`), but MT-1 and MT-3 are stated only for `pi σ Q`, and `recordRules_atoms`, which MT-3 (1) cites beside `pi_mt3_non_explosion`, only for the unstratified `piOn σ U`. Found by an outside review of v0.7.0 on 2026-12-05 and reproduced at commit `2b8d61d`: the kernel gives `R` a value, and the ground program of the oracle (`PiModel.groundProgram`), which gives `R` none (`reading-no-theorem-reflection-values` of `test/oracle/AMBIGUITIES.md`) but builds the rest of item 14's table, holds the flip instance for `Σ` and not for `Σ'`. Executable reproduction: [`repro-observing-queried-reflection`](design-review.md#repro-observing-queried-reflection). | **Decided (Norman, 2026-12-05).** The step's target becomes `piOn₂ Σ' (univ Σ []) (univ Σ Q)`: the state that holds the values as base observations, read with the strata of `Σ`. The Lean theorems that the four `Proof:` lines cite are stated for arbitrary strata, `piOn₂ σ U₀ U`, with the `pi σ Q` forms as corollaries; `recordRules_atoms` is stated so that it covers `recordRules (pi σ Q)` directly. The `Proof:` lines and the reflection part of `audit-lean-theorem-values` then state the step once: a reflection value gives its slot the rules of a base observation and tracks no item; so `Π(Σ)` with its values is `piOn₂ Σ' (univ Σ []) (univ Σ Q)`, where `U(Σ', Q)` has the items of `U(Σ, Q)` since each reflection item already belongs to `U(Σ, Q)`; and the theorems hold for every state and every pair of strata, under the hypotheses on the strata that the step names. The claims' statements do not change. *Permits*: the four `Proved` labels on a step whose equation holds, for every state with stage-indexed reflection items, including a query that names only a reflection. *Excludes*: a `Proof:` line that cites theorems about another program than `Π(Σ)`. *Rejected*: keeping `Π(Σ')` as the target and proving that the instances it lacks change no value (the detour elimination that [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) tracked, much more proof for the same claims, and since 2026-12-06 known to fail in general: [`repro-observing-queried-item`](design-review.md#repro-observing-queried-item) gives a state in which an instance the stratification removes would change a value); keeping reflection items out of `Q` (the argument would then cover only states that no query reaches); adding reflection values to the Lean translation (the second route of `audit-lean-theorem-values`, larger than the repair needs). **Reopen if:** a rule of `Π(Σ)` with its reflection values is found that `piOn₂ Σ' (univ Σ []) (univ Σ Q)` lacks, or the converse, or a theorem a `Proof:` line cites fails for the strata the step uses. | done: the `Proof:` lines of [MT-1](../spec/metatheory.md#1-well-foundedness--fixed-point-semantics.1), [MT-3](../spec/metatheory.md#2-self-reference--triviality-resistance.2), [MT-4](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.1) and [MT-5](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.2) and the reflection part of `audit-lean-theorem-values` state the step with the target `piOn₂ (Σ.addObs extra) (univ Σ []) (univ Σ Q)`, `extra` holding the values as base observations. `formal/ULFormal/Pi/MT1.lean`, `MT3.lean` and `MT4.lean` prove the cited theorems of MT-1, MT-3 and MT-4 (1) and (2) for every pair of strata with no hypothesis on them, with the `pi σ Q` forms as corollaries under their own names, and `recordRules_atoms` covers `recordRules (pi σ Q)` directly. The stratified theorems of MT-5, already there, need `LowClosed` and `E ∈ U`, which read only the algebra and the strata; MT-4 (3) applies `piOn₂_mt4_selective_survival` with the strata of `Σ₀`; MT-9b does not use the step (commit "feat: prove MT-1, MT-3 and MT-4 (1)-(2) for every pair of strata in Lean", commit "spec: state the reflection step of four proofs with the strata of Σ") |
| `audit-query-undeclared-boundary-divergence` | **A query that names an undeclared boundary gets three readings: the kernel answers, the oracle throws, and Lean refuses or answers by the kind of reference.** [`audit-undeclared-boundary-references`](design-review.md#audit-undeclared-boundary-references) made every transition and the proof checker refuse an item that names a boundary outside `𝔅(Σ)`, and left evaluation as it was. [CORE-14](../spec/core.md#5-evaluation-program) (core.md §5 item 14) refuses an evaluation only when its `Q` brings in a member that quantifies over a boundary outside `𝔅(Σ)` other than `⊥_B`, and reads "a congruence rewrite or a reflection on such a boundary, or a quantifier inside a reflection's judgment" as a member with no record. With `X` declared, admitting `b`, and `+P(b)` observed on `X`, `Q = [b ≈_Nowhere b]` reads `Open` in the kernel, as `test_a_query_that_quantifies_over_an_undeclared_boundary_is_refused` asserts; the oracle's `buildUniverse` (`test/oracle/pi-sigma.ts`) throws `Unknown boundary "Nowhere"` from a call of `handlesOf` made for that effect, the refusal `reading-invalid-states-rejected` of `test/oracle/AMBIGUITIES.md` records for `≈` subscripts; and Lean's `checkPi` (`formal/ULFormal/Pi/Program.lean`) returns `.error (.itemBoundary "Nowhere")` through `Item.needsBoundary`. A reflection on `Nowhere`, or one whose judgment quantifies over it, reads `Open` in the kernel and passes both the oracle and Lean, since neither looks at a reflection's boundary or judgment. The three-way comparison never met the difference: the differential generator (`test/differential-states.ts`) names only declared boundaries. Found by an outside review of v0.7.0 on 2026-12-05 and reproduced at commit `2b8d61d`, the reflection cases while checking it. Executable reproduction: [`repro-query-undeclared-boundary`](design-review.md#repro-query-undeclared-boundary). | **Decided (Norman, 2026-12-05).** The review's route B: the specification and the kernel refuse as well. An evaluation is an entry point like the others: it refuses a query member that names a boundary outside `𝔅(Σ)` other than `⊥_B`, in the sense of the ruling of `audit-undeclared-boundary-references`: the boundary of a congruence, the domain of a quantifier and the boundary of a reflection, at any depth, the items of a reflection's judgment included. `⊥_B` and `⊤_B` keep their current readings. Item 14 states the refusal in place of the sentence that refuses only quantifiers; the kernel's evaluation entries call the declared-boundary walk of the transitions; the oracle refuses by an explicit walk of its own over the members of `Q`, and `reading-invalid-states-rejected` extends to them; and the three-way comparison samples queries that name an undeclared boundary and requires every side to refuse them. *Permits*: queries over any boundary of `𝔅(Σ)` and over `⊥_B`, read as before. *Excludes*: three answers to one query; an answer for a regime that does not exist, which a later `Declare` of the name would change. *Rejected*: route A, keeping item 14's sentence and narrowing the oracle and Lean to refuse only quantifiers (evaluation would stay the one entry point that accepts what the transitions refuse, and `Open` would answer for an undeclared regime); refusing congruences alone (a reflection on an undeclared boundary is the same class, and all three accepted it). **Reopen if:** a ratified example needs to query an item that names a boundary before any `Declare` introduces it. | done: [CORE-14](../spec/core.md#5-evaluation-program.1) in `core.md` §5 item 14 (Universe) refuses an evaluation whose `Q` has a member naming a boundary outside `𝔅(Σ)` other than `⊥_B` at any depth. `#evaluateRecord` in `src/engine.ts` checks the queried items with the walk of the transitions, `undeclaredBoundaryIn` in `test/oracle/pi-sigma.ts` with a walk of its own (`reading-invalid-states-rejected` of `test/oracle/AMBIGUITIES.md`), and `checkState` in `formal/ULFormal/Pi/Program.lean` with `Item.boundaries`. `test_a_query_that_names_an_undeclared_boundary_is_refused` and `test_oracle_refuses_items_naming_undeclared_boundaries` are bound under CORE-14, and the planted queries of `undeclaredBoundaryQueries` are refused by the kernel and the oracle in `test/differential.test.ts` and by all three in `test/formal/lean-pi.ts` (commit "test: refuse in the oracle every item that names an undeclared boundary", commit "spec: refuse a query that names an undeclared boundary at any depth", commit "feat: refuse in the Lean evaluator every item that names an undeclared boundary", commit "test: plant queries that name an undeclared boundary in the comparisons") |
| `audit-mt7-statement` | **MT-7 (1) and (5) claim more than the kernel and `Π(Σ)` give, and (4) and the Formal Horizon Corollary leave open what a `Proved` label would cover.** MT-7 ([metatheory.md](../spec/metatheory.md) §4, `[Tested]`) takes a counterexample `B ⊩⁻ A(w)` that puts `(B, ∀(x : B) A(x))` into `Excluded` or `Collision`. **(1)** says the universal "remains `Excluded`" in every downstream state "unless `w` itself is explicitly withdrawn via `Retract`". The premise itself allows `Collision`, and an admitted refinement leaves the universal there ([`repro-refinement-stays-in-collision`](design-review.md#repro-refinement-stays-in-collision)); from `Excluded`, an admitted refinement followed by a later `Observe⁺` of the universal reaches `Collision` with nothing retracted ([`repro-later-observe-collides`](design-review.md#repro-later-observe-collides)). `Retract` names a base observation, not a handle, and a derived counterexample can disappear without one: with `Black(swan_402) ⊥ White(swan_402)` registered and `+Black(swan_402)` observed, `-White(swan_402)` is `Live` and derived, the refinement is admitted, and a later `Observe⁻(Swan, Black(swan_402))` quarantines its premise and leaves the universal `Open` ([`repro-derived-counterexample-vanishes`](design-review.md#repro-derived-counterexample-vanishes)). What holds is weaker in status and narrower in premise: the `-` record of the universal stays while a base counterexample observation on `B` or a boundary above it stays in force. The `M2` sentence of CORE-7 ([core.md](../spec/core.md) §2 item 7), "remains `Excluded (-)`", says the same as (1). **(5)** says that every excised handle, "the counterexample `w` included", carries `Live -δ` on `B`, and that "a criterion that the counterexample satisfies, or that was never tested against it, is refused". The kernel never learns which handle is the counterexample, since `M2` checks only the status of the universal: a refinement that excises only the structural handle `Australia` by `δ = ~IsRegion(x)` keeps the counterexample `swan_402`, against which `δ` was never tested, and is admitted, with the universal on the refined boundary still `Excluded` ([`repro-refinement-keeps-counterexample`](design-review.md#repro-refinement-keeps-counterexample)). The ruling of [`audit-m1-criterion-decoupling`](design-review.md#audit-m1-criterion-decoupling) spoke of every excised handle. **(4)** does not say on which boundary the witness `+δ(u)` must be `Live`; the kernel reads it on `B`. **The Formal Horizon Corollary** asserts (a) and (b), which decided instances prove, and closes with a sentence on demarcation that is not a mathematical statement, which a `Proved` label on MT-7 would claim to cover. Found on 2026-12-06 while designing the Lean proof of MT-7, and reproduced against the kernel at commit `198f4e6`. Executable reproductions: [`repro-refinement-stays-in-collision`](design-review.md#repro-refinement-stays-in-collision), [`repro-later-observe-collides`](design-review.md#repro-later-observe-collides), [`repro-derived-counterexample-vanishes`](design-review.md#repro-derived-counterexample-vanishes) and [`repro-refinement-keeps-counterexample`](design-review.md#repro-refinement-keeps-counterexample). | **Decided (Norman, 2026-12-06).** The premise of MT-7 names a base counterexample observation `Observe⁻(B₀, A(w), g)` on `B` or a boundary `B₀` above it, and (1) reads: `(B, ∀(x : B) A(x))` stays refuted, keeping its `-` record and so `Excluded` or in `Collision`, in every downstream state unless `g` is retracted. The `M2` sentence of CORE-7 is reworded the same way. (5) speaks of every excised handle, as the ruling of `audit-m1-criterion-decoupling` did: every excised handle carries `Live -δ` on `B`, so the counterexample `w` does too when it is excised, and a criterion that an excised handle satisfies, or that was never tested against it, is refused. The kernel does not change: a refinement that keeps `w` leaves the universal refuted on the refined boundary too, so it immunizes nothing. (4) reads the witness `+δ(u)` and the survivors' `-δ(v)` on `B`. (a) and (b) of the Formal Horizon Corollary are proved by decided examples, and its closing sentence becomes a Remark of MT-7 whose own text says that the label does not cover it, since saying so only in the `Proof:` line is not enough. *Permits*: MT-7 at `Proved` on Lean theorems that state (1) as worded, for every request, with (2)–(5) read off the admission check and the check's agreement with the kernel tested. *Excludes*: a claim that the universal stays `Excluded` ([`repro-refinement-stays-in-collision`](design-review.md#repro-refinement-stays-in-collision) and [`repro-later-observe-collides`](design-review.md#repro-later-observe-collides)), that only a `Retract` ends a refutation whose counterexample is derived ([`repro-derived-counterexample-vanishes`](design-review.md#repro-derived-counterexample-vanishes)), or that the counterexample is always excised ([`repro-refinement-keeps-counterexample`](design-review.md#repro-refinement-keeps-counterexample)). *Rejected*: keeping "remains `Excluded`" for an `Excluded` premise and `RefineBoundary` alone (a universe-extension lemma in Lean, estimated at 800 to 1500 lines, and still false after a later `Observe⁺`, [`repro-later-observe-collides`](design-review.md#repro-later-observe-collides)); refusing by default-deny a refinement that keeps a handle `h` with a present `rec(B, -, A(h))` (a new violation code and a kernel change before MT-7, for refinements that immunize nothing); moving the Corollary's closing sentence into [`zetetic-friction-source`](design-review.md#zetetic-friction-source). [`repro-refinement-stays-in-collision`](design-review.md#repro-refinement-stays-in-collision), [`repro-later-observe-collides`](design-review.md#repro-later-observe-collides), [`repro-derived-counterexample-vanishes`](design-review.md#repro-derived-counterexample-vanishes) and [`repro-refinement-keeps-counterexample`](design-review.md#repro-refinement-keeps-counterexample) refute the earlier wording, so they still pass. **Reopen if:** a state refutes the restated (1); the kernel admits a refinement that excises a handle without `Live -δ` on `B`; or a refinement that keeps a counterexample handle leaves the universal on the refined boundary `Grounded`. | done: [MT-7](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization.2) in `metatheory.md`, `Proved`, with its premise, (1), (4) and (5) restated and the Corollary's closing sentence a Remark outside the label, and the `M2` sentence of CORE-7 in [`core.md` §2](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) item 7 and the `M2` entry of [`glossary.md`](glossary.md) reworded the same way. [`repro-refinement-stays-in-collision`](design-review.md#repro-refinement-stays-in-collision), [`repro-later-observe-collides`](design-review.md#repro-later-observe-collides), [`repro-derived-counterexample-vanishes`](design-review.md#repro-derived-counterexample-vanishes) and [`repro-refinement-keeps-counterexample`](design-review.md#repro-refinement-keeps-counterexample) are named cases of `test/random-refinements.ts`, which `test/mt7-non-erasure.test.ts` runs on the kernel and the refinement suite of `test/formal/lean-pi.ts` compares with Lean (commit "spec: raise MT-7 to Proved and restate (1), (4) and (5) as ruled", commit "test: name the MT-7 reproductions R40 to R43") |
| `audit-mt2-statement` | **MT-2's conditions admit a Liar that the kernel refuses, (2) and CORE-3 each name the contravariant positions otherwise than the kernel flags them, and the conclusion names an interpretation that nothing defines.** MT-2 ([metatheory.md](../spec/metatheory.md) §2, `[Tested]`) said that a definition system obeying (1) Level Stratification and (2) Mutual Strict Positivity "admits a well-founded denotational interpretation across the stratified hierarchy `M₀ ⊆ M₁ ⊆ ... ⊆ M_ω`", blocking Curry's Paradox. **G1**: `X(1) := Refl_0(B ⊩⁻ Y)`, `Y(0) := X` meets (1), since its one reflection reads `Y` at level 0 inside a definition of level 1, and (2), since neither edge is contravariant; yet it is a Liar, with no model at `B`: `X` is refuted there exactly when `Y`, which is `X`, has no negative witness there. The kernel refuses it only by CORE-3's other condition, level stratification "across every referenced definition": `Y`'s declared level 0 is below the level 1 of its body ([`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection)). **Contravariant positions**: (2) flagged a polarity flip only when "unguarded" and feeding "a conditional or negative position", and the kernel flags every flip on a cycle (`K := ~~K` and `K := A ∨ ~K` are refused with `polarity-flip`); CORE-3 ([core.md](../spec/core.md) §1 item 3) flagged the domain of a universal quantifier only, and the kernel flags an existential's as well (`K := ∃(y : B ⊓ [K]) Z` is refused with `boundary-promotion`) ([`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip)). **The conclusion**: `UL-Core`'s evaluation gives `ref(name)` and a stage-less reflection no value and leaves them `Open` (CORE-3), so the "denotational interpretation" had no definition to be proved against; and no rule of the proof checker unfolds a definition (`checkRecursiveDefinitionSystem` has no caller in `src/`), so the kernel has no derivation for the firewall to block. Found on 2026-12-06 while designing the Lean proof of MT-2, and reproduced against the kernel at commit `fcbe945`. Executable reproductions: [`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection) and [`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip). | **Decided (Norman, 2026-12-06).** (1) gains a second clause: every definition's level is at least the level of its body, read with the levels of the definitions it references, which is CORE-3's level stratification across every referenced definition. (2) and CORE-3 name the contravariant positions as the kernel flags them, each naming a domain constraint once: left of `→`, inside a polarity flip `~`, and inside a quantifier's domain constraint `[δ]`, universal or existential. The kernel does not change. The system is finite, with distinct names. The conclusion is stated in a semantics of the formal layer defined for MT-2, which `UL-Core`'s evaluation does not use and whose clauses MT-2 states in a sub-bullet of its own, so that the claim reads without Lean and the Lean definitions implement that text: `→` and the constrained quantifiers read every boundary `B' ⊑ B`, as the Scoped Conditional of CORE-12 reads downward, and no persistence is claimed. In every frame the system has a model, built level by level, in which every equation holds and each recursive component is least over the names outside it; no calculus sound for the semantics derives an item that reads no defined name where that item is not verified. No model of the proof checker is built. The four bindings of operational cross-stage reflection in `test/reflection.test.ts` leave MT-2 and stay under CORE-3, which states cross-stage evaluation; MT-2 keeps the two bindings of `test/syntax-and-curry.test.ts`, gains [`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection) and [`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip) and the Lean theorems, and its `Proof:` says only that the comparison tests that `checkDefs` decides as the kernel does. *Permits*: MT-2 at `Proved` on Lean theorems over every admissible system and every frame, with the formation check proved to be the conditions and its agreement with the kernel tested. *Excludes*: a claim that the earlier (1) and (2) suffice (G1, [`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection)); a reading of (2) or CORE-3 under which `K := ~~K`, `K := A ∨ ~K` or `K := ∃(y : B ⊓ [K]) Z` is admissible ([`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip)); a reading of the conclusion as a statement about `UL-Core`'s evaluation or its proof checker. *Rejected*: a model of the proof checker that unfolds definitions (no rule of the checker does, so it would prove a property of rules the kernel lacks); narrowing the kernel's check to the earlier wording of (2) or CORE-3 (a kernel change that admits more systems, for no claim that needs them); keeping the conclusion as "a well-founded denotational interpretation" with its clauses only in Lean (the claim would not read without Lean). [`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection) and [`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip) refute the earlier wording, so they still pass. **Reopen if:** the kernel admits a system that fails the restated (1) or (2), or refuses one with distinct names that meets them; an admissible system is found with no model in some frame; or a rule of the proof checker comes to unfold definitions. | done: [MT-2](../spec/metatheory.md#2-self-reference--triviality-resistance.1) in `metatheory.md`, `Proved`, with (1), (2), its system and its conclusion restated and the semantics of the formal layer stated in a sub-bullet, and the Strict Positivity bullet of CORE-3 in [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3 reworded the same way as (2). [`repro-liar-through-reflection`](design-review.md#repro-liar-through-reflection) and [`repro-kernel-flags-every-flip`](design-review.md#repro-kernel-flags-every-flip) are `test_level_cover_refuses_a_liar_through_a_reflection` and `test_strict_positivity_flags_every_flip_and_both_domain_constraints` of `test/syntax-and-curry.test.ts`, bound to both claims (commit "test: reproduce the MT-2 audit on the kernel", commit "spec: raise MT-2 to Proved and restate it as ruled") |
| `audit-definition-min-level` | **`checkRecursiveDefinitionSystem` reports a `minLevel` that reads the system's own definitions at level 0.** When the formation check admits a system, it returns `minLevel`, the largest level of a body. It read each body with the external levels alone, so a reference to a definition of the same system counted 0, while the level cover that the check enforces reads it at that definition's level: `A(5) := A0`, `K(5) := A` reported 0, and 5 when `A` is an external name of level 5 ([`repro-min-level-reads-zero`](design-review.md#repro-min-level-reads-zero)). No claim of `spec/` states `minLevel` and nothing in `src/` reads it, but the Lean check `checkDefs` (`formal/ULFormal/Pi/Defs.lean`) copied the reading, and the definitions suite of `test/formal/lean-pi.ts` compared it. Found on 2026-12-06 while proving MT-2 in Lean, and reproduced against the kernel at commit `06ae9f1`. Executable reproduction: [`repro-min-level-reads-zero`](design-review.md#repro-min-level-reads-zero). | **Decided (Norman, 2026-12-06).** `minLevel` reads each body as the level cover does, with the levels of the system's definitions and of the external names, in the kernel and in `checkDefs` alike, so `K` above reports 5 either way. *Permits*: a `minLevel` that agrees with the level the check itself requires. *Excludes*: a reported level below what the system's own references need. *Rejected*: dropping `minLevel` from the result (`WellFormedResult` is shared with the single-definition check, so every caller and its tests would change for no claim that needs it); keeping the reading and documenting it (the check would report a level that contradicts the one it enforces). [`repro-min-level-reads-zero`](design-review.md#repro-min-level-reads-zero) records the earlier reading, so it fails from this change on. **Reopen if:** a claim of `spec/` comes to state `minLevel`, or the comparison finds the kernel and `checkDefs` apart on it. | done: `checkRecursiveDefinitionSystem` in [`src/syntax.ts`](../src/syntax.ts) and `minLevel` in [`formal/ULFormal/Pi/Defs.lean`](../formal/ULFormal/Pi/Defs.lean) read each body as the level cover of [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3 does, with both cases of [`repro-min-level-reads-zero`](design-review.md#repro-min-level-reads-zero) in `test_integer_levels_keep_their_stratification` of `test/reflection-levels.test.ts` (commit "fix: read minLevel as the level cover reads it") |
| `audit-formal-layer-observed-values` | **CORE-3 says that stage-less reflections and recursive references receive no value, yet an observed one takes the status of its record.** CORE-3 ([core.md](../spec/core.md) §1 item 3, Formal-Layer Syntax) said that a stage-less `Refl_k(J)` and a recursive reference `ref(name)` "receive no value in `UL-Core`: evaluation leaves them `Open`", as [`audit-unexecuted-syntax`](design-review.md#audit-unexecuted-syntax) decided, and the sub-bullet of MT-2 on the semantics of the formal layer repeated that they "stay `Open`". With no record of them they are `Open`. But no entry point refuses to observe one, and a record gives it its status as it does any other item: an observed `+Refl_0(B ⊩⁺ A)` with no stage is `Grounded` and `Live`, and an observed `-ref(K)` is `Excluded` ([`repro-stageless-reflection-status`](design-review.md#repro-stageless-reflection-status)); with `+ref(K)` and `+(ref(K) → Z)` observed, modus ponens grounds `Z` and reads no definition. What the kernel never does is read a stage for the one or a definition for the other. Found on 2026-12-06 while designing the Lean proof of MT-2, and reproduced against the kernel at commit `06ae9f1`. Executable reproduction: [`repro-stageless-reflection-status`](design-review.md#repro-stageless-reflection-status). | **Decided (Norman, 2026-12-06).** They have no value *of their own*: evaluation reads no stage for a stage-less reflection and no definition for a reference, so either is `Open` unless a record of `Σ` names it, and a record gives it its status as it does any other item. CORE-3 and MT-2's sub-bullet say so, and the kernel does not change. *Permits*: a record of `Σ` to name any item, these included, as it always could. *Excludes*: reading "no value" as a refusal to observe them, or as a status that evaluation derives for them from a definition or a stage. *Rejected*: refusing to observe them (a new check at every entry point, for no claim that needs it); giving them a value from their definitions or stages (what `audit-unexecuted-syntax` rejected). [`repro-stageless-reflection-status`](design-review.md#repro-stageless-reflection-status) shows the behavior the new wording states, so it still passes. **Reopen if:** an entry point comes to refuse such a record, or evaluation comes to read a definition or a stage for one. | done: [`core.md` §1](../spec/core.md#1-syntax-stratification--content-grammar) item 3, Formal-Layer Syntax, and the sub-bullet of [MT-2](../spec/metatheory.md#2-self-reference--triviality-resistance.1) on the semantics of the formal layer, reworded; [`repro-stageless-reflection-status`](design-review.md#repro-stageless-reflection-status) in `test_reflection_values_and_formal_layer_syntax` of `test/reflection.test.ts`, bound to CORE-3 (commit "test: give an observed formal-layer item the status of its record", commit "spec: say that formal-layer items have no value of their own") |
| `audit-admission-throws` | **`admitVerifiedDerivation` throws, instead of refusing, on a verified derivation that recording a theorem refuses.** Admission verifies a derivation, refuses one that uses `ex-falso-bottom` or names a handle outside every domain, and then calls `recordTheorem`, which throws on what it refuses. Two such results pass verification: a theorem `B ⊩⁺ ⊥` on a non-empty boundary, which `UL-Minimal` verifies under `No-Gluts` from an observed `+((S → S) → ⊥)` by `→E` on the closed `S → S`, and a theorem whose identifier the inquiry has already used. For both, admission throws `recordTheorem`'s error, although it returns its other refusals (`mode-only-rule`, `inadmissible-term`) as results and `core.md` §3 item 12 calls a refused derivation verified but not admitted ([`repro-admission-throws`](design-review.md#repro-admission-throws)). Nothing is recorded, since `recordTheorem` checks before it records. Found on 2026-12-06 while designing the Lean proof of MT-8a, and reproduced against the kernel at commit `53d8723`. Executable reproduction: [`repro-admission-throws`](design-review.md#repro-admission-throws). | **Decided (Norman, 2026-12-06).** Admission refuses whatever recording a theorem refuses, with the violation `unrecordable-theorem` and the reason `recordTheorem` would throw, and records nothing. The engine gives that reason through `theoremRefusal`, which runs the one private check that `recordTheorem` runs, so admission and recording cannot drift apart. *Permits*: a caller to read every verified derivation as admitted or refused, as for the other refusals. *Excludes*: admission throwing on a verified derivation; a second list of checks in admission beside the one of recording. *Rejected*: a check for `+⊥` alone in admission (the used identifier, and any later check of `recordTheorem`, would still throw); catching every error of `recordTheorem` in admission (a fault while recording would become a refusal). [`repro-admission-throws`](design-review.md#repro-admission-throws) records the earlier behavior, so it fails from this change on. **Reopen if:** `recordTheorem` comes to refuse something that `theoremRefusal` does not report, or admission comes to throw on a verified derivation. | done: [`core.md` §3](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus) item 12, Recorded theorems, says that admission refuses what recording a theorem refuses; `admitVerifiedDerivation` in [`src/deduction.ts`](../src/deduction.ts) returns `unrecordable-theorem` with the reason that `theoremRefusal` in [`src/engine.ts`](../src/engine.ts) gives, and both cases of [`repro-admission-throws`](design-review.md#repro-admission-throws) are in `test/admission-refusal.test.ts`, bound to CORE-12 (commit "fix: refuse at admission what recording a theorem refuses", commit "spec: say that admission refuses what recording a theorem refuses") |
| `audit-lean-anonymous-examples` | **Sixteen checks of MT-2's Lean examples are anonymous, so no axiom check or binding sees them, and MT-2 and MT-7 lack non-vacuity witnesses.** Rule (iii) of `formal-lean-sealing` asks that each theorem with a premise come with a concrete instance that meets it, and its rule (c) that the claim bind each `nonvacuous_*` example. `ULFormal.Pi.ExamplesMT2` wrote its 16 checks of the formation check and of the model as `example`s, which Lean checks and then drops from the environment: `#check_all_axioms` never saw them and no `@assert-count` could name them, so deleting one, or proving it by `native_decide`, failed nothing. MT-2 had no `nonvacuous_*` witness, the only result without one, though its admitted systems met the premise `Admissible` through the check. MT-7 had none for `m1m2_sound` or for `refinementObligations_iff`, whose obligation only the kernel tests and the refinement suite of `test/formal/lean-pi.ts` exercised. Raised by an external review of `v0.7.1` (2026-12-06, H-1 and H-2), and confirmed at commit `53d8723`, where `ExamplesMT2.lean` was the one file of `formal/` with an `example`. | **Decided (Norman, 2026-12-06).** Close the class, not the instances. `#check_sources` in `formal/scripts/AxiomCheck.lean` reads every source file of `ULFormal`, registered or not, comments included, and fails on the word `example`, on the words of an unfinished proof (`sorry`, `admit`), of a proof that trusts the compiler (`native_decide`, `+native`, `ofReduceBool`, `trustCompiler`) and of code run while elaborating (`run_cmd`, `run_tac`, `by_elab`, a `#` command); a check worth keeping is a named theorem, which `#check_all_axioms` then checks. The 16 checks become named theorems. MT-2 gains a witness for each of its theorems (`nonvacuous_mt2_*`), `nonvacuous_mt2_least` with a solution above the least one. MT-7 gains `nonvacuous_m1m2_sound` on the admitted proxy, and `nonvacuous_refinement_obligation`, a downstream state that retracts the fabricated record and observes its true values, in which the refinement owes a revision. Each witness is bound. *Permits*: any Lean statement as a named theorem, checked and bindable. *Excludes*: a check that the gate cannot see; those words in a comment of `ULFormal`. *Rejected*: naming the 16 alone (the next anonymous check would escape again); reading Lean's comment syntax to allow the words there (a parser in the gate, for no claim that needs one). **Reopen if:** Lean gains a way to check a statement outside the environment that the words above do not name. | done: `#check_sources` in `formal/scripts/AxiomCheck.lean`, the named checks and witnesses of `ULFormal.Pi.ExamplesMT2` and `ULFormal.Pi.ExamplesMT7Downstream`, and the `Proof:` of [MT-2](../spec/metatheory.md#2-self-reference--triviality-resistance.1) and of [MT-7](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization.2), which bind each witness (commit "feat(formal): name the MT-2 checks and add non-vacuity witnesses for MT-2 and MT-7", commit "chore: refuse anonymous examples and unsafe words in the Lean sources", commit "spec: bind the MT-2 and MT-7 witnesses and record the review of v0.7.1") |
| `audit-mt8a-statement` | **MT-8a assumed a hypothesis its part 1 does not need, called `Scoped Cut` unrestricted where the kernel scopes it, claimed a rejection that holds only for some atoms and that no proof backed, gave the checker Nelson's rules it lacks, and justified part 2 by a reason that fails for the checker.** MT-8a ([metatheory.md](../spec/metatheory.md) §5, `[Tested]`) said that under monotone `Σ` (forbidding `Retract`) and `No-Gluts` no ground is obstructed, every well-founded ground is `Live`, and `Scoped Cut` acts as unrestricted `Cut`; that the checker implements `NJ_min` "with Nelson-style strong negation" and rejects derivations of `A ∨ ~A` and of `A` from `(A → ⊥) → ⊥`; and that `⊥E` keeps `No-Gluts` since no non-empty boundary holds `+⊥` (MT-3), CORE-13 adding "so Modus Ponens never fires from `⊥`". **G1** (part 1): a state with a `Retract` and `No-Gluts` has every present record `Live` ([`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live)), so monotone growth is not needed; and a Cut across disjoint boundaries, or boundaries of unknown overlap, is refused under `No-Gluts` ([`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap)), so `Scoped Cut` stays scoped. **G2** (the rejection): `refl-intro` decides a reflection `R`, so `UL-Minimal` derives `R ∨ ~R` and `((R → ⊥) → ⊥) → R`, and from a `Live` `+P` it derives `P ∨ ~P` ([`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle)); the proof sketch called the rejection "exercised by the bound tests, not proved". **G3** (strong negation): `~` flips the polarity of a judgment and has no rule for the exclusion of a compound: the natural attempt at `~P → ~(P ∧ Q)` is refused, and `-(P ∧ Q)` reaches the checker only as a `Live` ground of `Π(Σ)` ([`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip)). **G4** (part 2): with only `+((S → S) → ⊥)` observed, `No-Gluts` holds and no `+⊥` record is present, yet `UL-Minimal` derives a closed `B ⊩⁺ ⊥` and `UL-Intuitionistic` derives `B ⊩⁺ MoonIsCheese` from it by `⊥E`; what keeps `No-Gluts` is that admission refuses both, as `mode-only-rule` and, since [`audit-admission-throws`](design-review.md#audit-admission-throws), as `unrecordable-theorem` ([`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts)); and `⊥ → MoonIsCheese` is refused without `⊥E` and accepted with it ([`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal)). Also, with `-(S → S)` observed, `UL-Minimal` admits `+(S → S)`, after which `No-Gluts` fails and the mode is refused ([`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts)), so `UL-Minimal` is not closed under admission. Found on 2026-12-06 while designing the Lean proof of MT-8a, whose design note numbers these reproductions R1–R6 (the names `ULFormal.ND.Examples` and `test/formal/lean-pi.ts` keep), and reproduced against the kernel at commit `a751dfa`. Executable reproductions: [`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live), [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle), [`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip), [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal). | **Decided (Norman, 2026-12-06).** MT-8a is restated and raised to `Proved` on Lean theorems. Part 1 holds in every state with `No-Gluts`, whatever its history: no record is obstructed, the well-founded model is two-valued, a record is present exactly when it is `Live`, and every rule instance of item 14 whose premises are present fires, `Scoped Cut` among them; a Cut still needs its two boundaries known to overlap. The checker's rules for `∧`, `∨`, `→`, `∀` and `∃` are those of `NJ_min` read on boundaries, with no rule for `⊥` and `~` a polarity flip; every derivation of `NJ_min` is one it accepts, and every derivation it accepts is sound for bilateral Kripke models of the erased items, whose clauses MT-8a states in a sub-bullet of its own (**Models**), so that the claim reads without Lean. "Rejects" becomes non-derivability for an atom whose relation no cited `Live` ground names outside a reflection, and MT-8a says that `refl-intro` derives `R ∨ ~R`. Part 2 says that `⊥E` leaves `Σ`, `Π(Σ)` and `No-Gluts` as they are because admission never admits a derivation that uses it; that under `No-Gluts` the checker can still derive `B ⊩⁺ ⊥`; that with `⊥E` its rules are those of `NJ`, sound for the models in which `⊥` is never forced; that, by a two-world intuitionistic countermodel, it then accepts no derivation from no `Live` ground of `A ∨ ~A`, `A ∨ (A → ⊥)` or `((A → ⊥) → ⊥) → A`; and that `⊥E` separates the two. CORE-13 aligns the *Consequences* of `UL-Minimal` and the *Closure conditions* and *Consequences* of `UL-Intuitionistic`, and says that `UL-Minimal` is not closed under admission. The kernel does not change. MT-8a keeps its eleven bindings and gains [`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live), [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle), [`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip), [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal), the Lean theorems, the decided examples and a non-vacuity witness for each theorem with a premise; its `Proof:` says that the comparison tests, without proving, that the model decides as the kernel does. *Permits*: MT-8a at `Proved` on Lean theorems over every state with `No-Gluts` and every derivation the model checks, with the model's agreement with `verifyDerivation` and `admitVerifiedDerivation` tested. *Excludes*: a reading of part 1 that needs monotone growth, or of `Scoped Cut` as a Cut across boundaries not known to overlap ([`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live) and [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap)); a claim that the checker rejects `A ∨ ~A` or `((A → ⊥) → ⊥) → A` whatever `A` and its grounds ([`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle)); a claim that the checker has Nelson's rules for compounds ([`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip)); MT-3 as the reason `⊥E` keeps `No-Gluts` for the checker ([`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts)). *Rejected*: a written proof (long and unchecked over 21 rule kinds, where a Lean route compared with the kernel exists); a model of the accepted shapes alone (it models no refusal, so the comparison could not check refused derivations); a Kripke semantics over handles (substitution lemmas for a sharper condition that the claim does not need); linking the checker's `Live` grounds to `Π(Σ)` inside Lean (the kernel's link, already tested); the converse inclusion, every accepted derivation being one of `NJ_min` (it needs the Kripke completeness of `NJ_min`); a model refuting `~A → ~(A ∧ C)` from no ground ([`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip) shows the behavior, and no claim needs the theorem). [`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live), [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle), [`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip), [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal) show the behavior the new wording states, so they still pass. **Reopen if:** the comparison finds the model and the kernel apart on a derivation; the checker gains a rule for `⊥`, for the exclusion of a compound, or one under which admission admits a derivation that uses `⊥E`; or the mode precondition of `UL-Minimal` changes. | done: [MT-8a](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation.1) in `metatheory.md`, `Proved`, with part 1, its rule set and part 2 restated and its models stated in a sub-bullet, and the `UL-Minimal` and `UL-Intuitionistic` bullets of CORE-13 in [`core.md` §4](../spec/core.md#4-boundary-specialization-theorems) item 13 aligned, with the sentence that `UL-Minimal` is not closed under admission. [`repro-retract-state-all-live`](design-review.md#repro-retract-state-all-live), [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle), [`repro-strong-negation-is-flip`](design-review.md#repro-strong-negation-is-flip), [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal) are the tests of `test/mt8a-statement.test.ts`, bound to MT-8a, and the second part of [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) is bound to CORE-13 (commit "test: reproduce the MT-8a statement gaps", commit "spec: prove MT-8a with the ruled wording") |
| `audit-stale-texts-at-v1` | **Four texts lag behind the repository of v1.0.0.** (1) The proof of MT-4 says that every derivation the proof checker admits is chained, which is tested, "and MT-8a's model of the proof checker would prove it": the model, `ULFormal.ND`, exists and does not prove it. (2) The summary of `src/engine.ts` in `README.md` says that stage-less reflections and `ref` items "stay `Open`", the wording that [`audit-formal-layer-observed-values`](design-review.md#audit-formal-layer-observed-values) replaced with "no value of their own". (3) The MT-7 section of [`formal/README.md`](../formal/README.md) lists the examples on the swan inquiry without `nonvacuous_m1m2_sound` and `nonvacuous_refinement_obligation`, the two witnesses MT-7 binds. (4) Neither README says that a full `lake build` needs about 12 GB of memory, as `formal.yml` measured with `LEAN_NUM_THREADS=1`. No claim and no label depends on them. (1)–(3) were raised by an external review of v1.0.0 (2026-12-07, findings I-1, I-4 and I-3); it also found that the list of reproduction commits stopped at `53d8723`, which the slug rename had already replaced with the commit under each reproduction's title (commit "docs: name the audit reproductions by slug"). (4) was found while checking that review. | **Decided (Norman, 2026-12-07).** Each text is corrected to what the repository holds, in one pull request, and the proof that (1) lacks becomes its own entry, [`formal-derivations-chained`](design-review.md#formal-derivations-chained). *Permits*: texts that state what the repository holds and what rebuilding it takes. *Excludes*: a text that credits a module with a proof it does not give. *Rejected*: a patch release for these alone (none changes a normative statement); proving the chaining in the same pull request (a Lean proof, not a correction of wording). **Reopen if:** one of the corrected texts again names a proof the repository lacks or a value the kernel does not give. | done: (1) in the proof of [MT-4](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.1) (commit "spec: say that MT-8a's model does not yet prove the chaining of derivations"), (2) in `README.md`, (3) and (4) in [`formal/README.md`](../formal/README.md) (commit "docs: correct the texts the review of v1.0.0 found stale") |
| `formal-derivations-chained` | **That every derivation the proof checker admits is chained is tested, not proved.** The Lean proof of MT-4 takes `State.ThmChained` as a condition of a valid `Σ`, which `checkState` checks before `evalPi` evaluates (`checkState_chained`): each premise of a recorded theorem lies on a boundary that its own boundary reaches by `Climb`. The kernel records a theorem only from a derivation its proof checker admits, and MT-4's proof in [`metatheory.md`](../spec/metatheory.md) argues that each rule of the checker, read from conclusion to premises, moves only so; `test/theorem-chained.test.ts` tests that of the kernel. `ULFormal.ND`, the model of the proof checker in which MT-8a is proved, now exists, so the argument can be proved there. Raised by an external review of v1.0.0 (2026-12-07, finding I-1). | **Decided (Norman, 2026-12-07).** Prove in Lean, over `ULFormal.ND`, that each derivation the model accepts is chained in the sense of `Climb`, and cite that proof in MT-4's proof in place of the test. Until then MT-4's proof says that the model does not yet prove it. MT-4 stays `Proved` meanwhile: its Lean proof holds for every state `checkState` accepts, and `checkState` refuses a state with a theorem that is not chained. *Permits*: the condition to be discharged, by proof, for the derivations the proof checker admits. *Excludes*: reading the test, or the existence of the model, as that proof. *Rejected*: dropping the condition from MT-4's Lean statement (a state built outside the proof checker can hold an unchained theorem, and the condition is what `checkState` enforces); leaving the test as the only evidence (MT-8a's model puts a proof within reach). **Reopen if:** a rule of the proof checker places a premise where `Climb` does not reach, so that the kernel admits a theorem that `checkState` refuses. | decided |

### Audit Reproductions

Each snippet reproduces the kernel behavior cited by an implementation entry above, at the commit that entry names, or the one given under the snippet's title. Each is self-contained: save it as a `.ts` file in the repository root and run `node <file>.ts` with the Node version `npm test` uses (Node 22+ with type stripping). Every assertion records the current, defective behavior, so a snippet that starts failing means the behavior has changed.

#### repro-m1-accepts-satisfied-criterion

**M1 accepts a criterion that the excised counterexample satisfies**

At commit `785b74e`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "Feathered"],
  handles: [
    { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
  ],
});
b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
const e = new InquiryEngine(b);
const rel = (name: string, handle: string) => atom(name, [{ role: "subject", handle }]);
const auth = (handle: string) => ({ handle, criterion: "I_Swan" });
e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
e.observePositive("Swan", rel("Feathered", "swan_101"), "f101", auth("swan_101"));
e.observePositive("Swan", rel("Feathered", "swan_402"), "f402", auth("swan_402"));

const res = e.refineBoundary({
  fromBoundary: "Swan",
  toBoundary: "Swan_Rest",
  originalUniversal: forall("x", "Swan", rel("White", "x")),
  targetRelation: "White",
  criterionItem: rel("Feathered", "x"),
});
assert.equal(res.ok, true); // refinement admitted
const excised = rel("Feathered", "swan_402");
assert.equal(e.evaluate([excised]).isLive("Swan", "+", excised), true); // yet the excised handle satisfies δ
```

#### repro-cover-survives-disjoint-boundary

**A cover survives a sub-boundary disjoint from every cell; `statusOf` ignores obstruction**

At commit `785b74e`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, or } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
b.defineBoundary("C1", { parents: ["B"] });
b.defineBoundary("C2", { parents: ["B"] });
b.declareDisjoint("C1", "C2");
const e = new InquiryEngine(b);
e.witnessCover("B", ["C1", "C2"]);
b.defineBoundary("B3", { parents: ["B"] });
b.declareDisjoint("B3", "C1");
b.declareDisjoint("B3", "C2");
assert.equal(b.isWitnessedCover("B", ["C1", "C2"]), true); // still accepted as exhaustive

const P = atom("P");
const Q = atom("Q");
const PQ = or(P, Q);
e.observePositive("C1", P, "p1");
e.observePositive("C2", Q, "q2");
let s = e.evaluate([PQ]);
assert.equal(s.statusOf("B3", PQ), "Grounded"); // disjunction grounded on B3 ...
assert.equal(s.statusOf("B3", P), "Open"); // ... with neither disjunct known there
assert.equal(s.statusOf("B3", Q), "Open");

e.observeNegative("B3", P, "np3");
e.observeNegative("B3", Q, "nq3");
s = e.evaluate([PQ]);
assert.equal(s.statusOf("B3", PQ), "Collision");
for (const bd of ["B", "C1", "C2", "B3"]) {
  assert.equal(s.isCollided(bd, P), false); // no disjunct collides anywhere
  assert.equal(s.isCollided(bd, Q), false);
}
assert.deepEqual(s.revisionObligations().map((r) => r.boundary), ["B3"]);

// audit-status-obstruction-mismatch
assert.equal(s.statusOf("B", PQ), "Grounded");
assert.equal(s.isObstructed("B", PQ), true);
assert.equal(s.isLive("B", "+", PQ), false);
```

#### repro-unregistered-meet-as-disjoint

**No registered common sub-boundary is read as disjointness; meet can be ambiguous**

At commit `785b74e`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Lab");
b.defineBoundary("Field");
const e = new InquiryEngine(b);
e.observePositive("Lab", atom("P"), "lab");
e.observeNegative("Field", atom("P"), "field");
assert.equal(b.meet("Lab", "Field"), "⊥_B"); // never declared disjoint
assert.equal(e.evaluate().isCollisionFree(), true);

b.defineBoundary("LabField", { parents: ["Lab", "Field"] });
assert.equal(e.evaluate().isCollisionFree(), false); // the same evidence now collides

b.defineBoundary("LabField2", { parents: ["Lab", "Field"] });
assert.throws(() => b.meet("Lab", "Field"), /Ambiguous meet/); // ⊓ is not total
```

#### repro-empty-domain-classical-values

**Quantifiers over empty domains stay `Open` in `UL-Core` but take classical values in the `UL-Classical` evaluator**

At commit `7fd4c6d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { evaluateClassicalSpecialization } from "./src/specializations.ts";
import { atom, exists, forall, itemKey } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B_star", {
  nativeRelations: ["P", "Q"],
  handles: [{ id: "a", criterion: "I_a", kind: "structural" }],
});
b.defineBoundary("Empty", { handles: [] });
const e = new InquiryEngine(b, { monotoneOnly: true });
const of = (rel: string, handle: string) => atom(rel, [{ role: "subject", handle }]);
const P = of("P", "a");
const Q = of("Q", "a");
e.observeNegative("B_star", P, "np"); // no handle satisfies δ := P(x)
e.observeNegative("B_star", Q, "nq");
const restricted = forall("x", "B_star", of("Q", "x"), of("P", "x")); // empty D_δ
const allEmpty = forall("x", "Empty", of("Q", "x")); // empty Dom(D)
const someEmpty = exists("x", "Empty", of("Q", "x")); // empty Dom(D)
const someRestricted = exists("x", "B_star", of("Q", "x"), of("P", "x")); // empty D_δ, non-empty Dom(D)
const items = [restricted, allEmpty, someEmpty, someRestricted];

const s = e.evaluate(items);
assert.equal(s.statusOf("B_star", restricted), "Open"); // no +∀ without a +δ witness
assert.equal(s.statusOf("B_star", allEmpty), "Open"); // no +∀ over an empty domain
assert.equal(s.statusOf("B_star", someEmpty), "Open"); // no -∃ over an empty domain either
assert.equal(s.statusOf("B_star", someRestricted), "Excluded"); // -∃ when Dom(D) is non-empty

const cl = evaluateClassicalSpecialization(e, "B_star", [P, Q], items);
assert.equal(cl.ok, true);
if (cl.ok) {
  const pol = (item: (typeof items)[number]) => cl.results.get(itemKey(item))?.polarity;
  assert.equal(pol(restricted), "+"); // classical vacuous truth
  assert.equal(pol(allEmpty), "+");
  assert.equal(pol(someEmpty), "-");
  assert.equal(pol(someRestricted), "-");
}
```

#### repro-unverified-cover-no-gluts

**An unverified cover makes `No-Gluts` depend on the query set**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, or } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
b.defineBoundary("C1", { parents: ["B"] });
b.defineBoundary("C2", { parents: ["B"] });
b.declareDisjoint("C1", "C2");
b.defineBoundary("B3", { parents: ["B"] }); // its overlap with C1 and with C2 is unknown
const e = new InquiryEngine(b);
e.witnessCover("B", ["C1", "C2"]);
const P = atom("P");
const Q = atom("Q");
e.observePositive("C1", P, "p1");
e.observePositive("C2", Q, "q2");
e.observeNegative("B3", P, "np3");
e.observeNegative("B3", Q, "nq3");

const plain = e.evaluate();
assert.equal(plain.coverObligations()[0]?.validity, "unverified");
assert.equal(plain.isCollisionFree(), true); // Q = ∅: no collision
const queried = e.evaluate([or(P, Q)]);
assert.equal(queried.localStatus("B", or(P, Q)), "Grounded"); // through the unverified cover
assert.equal(queried.localStatus("B3", or(P, Q)), "Collision");
assert.equal(queried.isCollisionFree(), false); // querying P ∨ Q creates a collision
```

#### repro-eager-ambiguous-meet-throws

**Evaluation and cover validity throw on ambiguous meets that nothing needs**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

// Evaluation: Lab ⊓ Field is ambiguous, yet no implication is tracked and no opposite records exist.
const b = new BoundarySystem();
b.defineBoundary("Lab");
b.defineBoundary("Field");
b.defineBoundary("M1", { parents: ["Lab", "Field"] });
b.defineBoundary("M2", { parents: ["Lab", "Field"] });
const e = new InquiryEngine(b);
e.observePositive("Lab", atom("P"), "w");
assert.throws(() => e.evaluate(), /Ambiguous meet for "Lab" and "Field"/);

// Cover validity: every sub-boundary of B lies below a cell, so no meet decides anything, yet the
// check computes the ambiguous meet of C1 and C2.
const c = new BoundarySystem();
c.defineBoundary("B");
c.defineBoundary("C1", { parents: ["B"] });
c.defineBoundary("C2", { parents: ["B"] });
c.defineBoundary("S", { parents: ["C1"] });
c.defineBoundary("T1", { parents: ["S", "C2"] });
c.defineBoundary("T2", { parents: ["S", "C2"] });
const id = c.registerCover("B", ["C1", "C2"]);
assert.throws(() => c.coverValidity(id), /Ambiguous meet/);
```

#### repro-theorems-outlive-cover

**Recorded theorems outlive their cover, depend on observation order, and explode after `No-Gluts` breaks**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { and, atom, bottom, implies, or } from "./src/syntax.ts";

const P = atom("P");
const Q = atom("Q");

// (a) A theorem proved through a cover keeps its authority after Withdraw of the cover.
{
  const b = new BoundarySystem();
  b.defineBoundary("B");
  b.defineBoundary("C1", { parents: ["B"] });
  b.defineBoundary("C2", { parents: ["B"] });
  b.declareDisjoint("C1", "C2");
  const e = new InquiryEngine(b);
  const cover = e.witnessCover("B", ["C1", "C2"]);
  e.observePositive("C1", P, "p1");
  e.observePositive("C2", Q, "q2");
  const res = admitVerifiedDerivation(e, {
    kind: "or-cover-intro",
    boundary: "B",
    left: P,
    right: Q,
    cellProofs: [
      { cell: "C1", proof: { kind: "live-ground", boundary: "C1", polarity: "+", item: P } },
      { cell: "C2", proof: { kind: "live-ground", boundary: "C2", polarity: "+", item: Q } },
    ],
  }, "thm");
  assert.equal(res.ok, true);
  e.withdraw(cover);
  assert.equal(e.evaluate([or(P, Q)]).isLive("B", "+", or(P, Q)), true);
}

// (b) live-ground pins the first Live entry: the same facts in two orders react differently to Retract.
{
  const run = (order: readonly string[]): string => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    const e = new InquiryEngine(b);
    for (const id of order) {
      e.observePositive("B", P, id);
    }
    admitVerifiedDerivation(e, {
      kind: "implies-intro",
      boundary: "B",
      assumptionId: "h",
      antecedent: Q,
      body: { kind: "live-ground", boundary: "B", polarity: "+", item: P },
    }, "thm");
    e.retract("w1");
    return e.evaluate([implies(Q, P)]).localStatus("B", implies(Q, P));
  };
  assert.equal(run(["w1", "w2"]), "Open");
  assert.equal(run(["w2", "w1"]), "Grounded");
}

// (c) A UL-Intuitionistic ex-falso theorem names nothing, so after monotone growth breaks No-Gluts
// it turns an excluded C into Collision.
{
  const A = atom("A");
  const C = atom("C");
  const build = (withTheorem: boolean): string => {
    const b = new BoundarySystem();
    b.defineBoundary("B");
    const e = new InquiryEngine(b, { monotoneOnly: true });
    if (withTheorem) {
      const h = { kind: "assume", assumptionId: "h", boundary: "B" } as const;
      const res = admitVerifiedDerivation(e, {
        kind: "implies-intro",
        boundary: "B",
        assumptionId: "h",
        antecedent: and(A, implies(A, bottom())),
        body: {
          kind: "ex-falso-bottom",
          target: C,
          bottomProof: {
            kind: "implies-elim",
            premise: { kind: "and-elim", pair: h, side: "left" },
            conditional: { kind: "and-elim", pair: h, side: "right" },
          },
        },
      }, "thm", "UL-Intuitionistic");
      assert.equal(res.ok, true);
    }
    e.observePositive("B", A, "wa");
    e.observePositive("B", implies(A, bottom()), "wna");
    e.observeNegative("B", C, "wnc");
    return e.evaluate([C]).localStatus("B", C);
  };
  assert.equal(build(false), "Excluded");
  assert.equal(build(true), "Collision");
}
```

#### repro-freshness-ignores-retracted

**Eigenvariable freshness ignores handles named only by a retracted observation**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, implies, itemKey } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("D", { nativeRelations: ["R"], handles: [{ id: "t1", criterion: "I", kind: "structural" }] });
const e = new InquiryEngine(b);
const r = (x: string) => atom("R", [{ role: "arg", handle: x }]);
e.observePositive("D", r("ghost"), "wg");
e.retract("wg"); // R(ghost) stays tracked (core.md §5 item 14)
assert.ok(e.evaluate().universe().map(itemKey).includes(itemKey(r("ghost"))));
const res = admitVerifiedDerivation(e, {
  kind: "forall-intro",
  boundary: "D",
  variable: "x",
  domain: "D",
  eigenvar: "ghost", // not fresh with respect to Σ's tracked items
  templateBody: implies(r("x"), r("x")),
  body: {
    kind: "implies-intro",
    boundary: "D",
    assumptionId: "h",
    antecedent: r("ghost"),
    body: { kind: "assume", assumptionId: "h", boundary: "D" },
  },
}, "thm");
assert.equal(res.ok, true);
```

#### repro-classical-check-misses

**The `UL-Classical` check misses tracked compounds, constraints, short-circuited conflicts and foreign handles**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { evaluateClassicalSpecialization } from "./src/specializations.ts";
import { and, atom, implies, type Item } from "./src/syntax.ts";

const run = (setup: (e: InquiryEngine) => void, atoms: readonly Item[], queries: readonly Item[]): string[] | null => {
  const b = new BoundarySystem();
  b.defineBoundary("Bs", { nativeRelations: ["H"], handles: [{ id: "k", criterion: "I", kind: "structural" }] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  setup(e);
  const res = evaluateClassicalSpecialization(e, "Bs", atoms, queries);
  return res.ok ? [...res.results.values()].map((v) => v.polarity) : null;
};
const [P, Q, A, B, C] = ["P", "Q", "A", "B", "C"].map((n) => atom(n));

// (a) A tracked compound outside the queries: +((P → Q) → P) with -P and -Q, yet v(P → Q) = +.
assert.deepEqual(run((e) => {
  e.observeNegative("Bs", P, "np");
  e.observeNegative("Bs", Q, "nq");
  e.observePositive("Bs", implies(implies(P, Q), P), "w");
}, [P, Q], [implies(P, Q)]), ["+"]);
// (b) A registered incompatibility (P → Q) ⊥ (Q → P), yet both receive +.
assert.deepEqual(run((e) => {
  e.observeNegative("Bs", P, "np");
  e.observeNegative("Bs", Q, "nq");
  e.addIncompatibility("Bs", implies(P, Q), implies(Q, P));
}, [P, Q], [implies(P, Q), implies(Q, P)]), ["+", "+"]);
// (c) Short-circuit: with A excluded, the observed -(B → C) is never compared with v(B → C) = +.
assert.deepEqual(run((e) => {
  e.observeNegative("Bs", A, "na");
  e.observeNegative("Bs", B, "nb");
  e.observeNegative("Bs", C, "nc");
  e.observeNegative("Bs", implies(B, C), "nbc");
}, [A, B, C], [and(A, implies(B, C))]), ["-"]);
// (d) A handle outside Dom(B*) is accepted although (C3) asks for handles of Dom(B*).
const outside = atom("H", [{ role: "arg", handle: "zzz" }]);
assert.deepEqual(run((e) => e.observePositive("Bs", outside, "w"), [outside], [outside]), ["+"]);
```

#### repro-m1-indirect-overblocking

**M1(i) refuses an independent criterion through a shared consequence; empty and mistargeted refinements pass**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, forall, implies } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "Lake", "Alive", "Big"],
  handles: [
    { id: "swan_402", criterion: "I_Swan", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan", kind: "contingent" },
  ],
});
b.defineBoundary("Swan_Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
b.defineBoundary("Swan_Same", { parents: ["Swan"] });
const rel = (name: string, h: string) => atom(name, [{ role: "subject", handle: h }]);
const auth = (h: string) => ({ handle: h, criterion: "I_Swan" });
const base = (): InquiryEngine => {
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "obs_black", auth("swan_402"));
  e.observePositive("Swan", rel("Lake", "swan_101"), "lake101", auth("swan_101"));
  e.observeNegative("Swan", rel("Lake", "swan_402"), "lake402", auth("swan_402"));
  return e;
};
const split = (e: InquiryEngine, to: string, target: string, criterion: string) =>
  e.refineBoundary({
    fromBoundary: "Swan",
    toBoundary: to,
    originalUniversal: forall("x", "Swan", rel("White", "x")),
    targetRelation: target,
    criterionItem: rel(criterion, "x"),
  });

// The criterion Lake is admitted on its own ...
assert.equal(split(base(), "Swan_Rest", "White", "Lake").ok, true);
// ... and refused once two background conditionals share a consequence.
const e = base();
e.observePositive("Swan", implies(rel("Lake", "swan_101"), rel("Alive", "swan_101")), "c1");
e.observePositive("Swan", implies(rel("White", "swan_101"), rel("Alive", "swan_101")), "c2");
const r = split(e, "Swan_Rest", "White", "Lake");
assert.equal(r.ok ? "admitted" : r.violation, "M1-circular");
// A target relation absent from the universal, and a refinement that excises nothing, are admitted.
assert.equal(split(base(), "Swan_Rest", "Big", "Lake").ok, true);
assert.equal(split(base(), "Swan_Same", "White", "Big").ok, true);
```

#### repro-identifier-reuse-erases

**Reusing an identifier erases an observation under `monotoneOnly`, and overwrites a theorem**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b, { monotoneOnly: true });
const [P, Q, X, Y] = ["P", "Q", "X", "Y"].map((n) => atom(n));

e.observeNegative("B", P, "w1");
assert.equal(e.evaluate([P]).localStatus("B", P), "Excluded");
assert.throws(() => e.retract("w1"), /forbidden/); // Retract is refused under monotoneOnly ...
e.observePositive("B", Q, "w1"); // ... but reusing the identifier erases the exclusion
assert.equal(e.evaluate([P]).localStatus("B", P), "Open");

e.recordTheorem("B", "+", X, "t1");
e.recordTheorem("B", "+", Y, "t1"); // the theorem identifier is overwritten as well
assert.equal(e.evaluate([X]).localStatus("B", X), "Open");
```

#### repro-direct-boundary-edits

**Direct boundary edits split `evaluate` from `evaluateAtStage`, and directly registered covers cannot be withdrawn**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, or } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
b.defineBoundary("C1", { parents: ["B"] });
b.defineBoundary("C2", { parents: ["B"] });
b.declareDisjoint("C1", "C2");
const e = new InquiryEngine(b);
e.witnessCover("B", ["C1", "C2"]);
const PQ = or(atom("P"), atom("Q"));
e.observePositive("C1", atom("P"), "p1");
e.observePositive("C2", atom("Q"), "q2");
// Direct boundary edits are no inquiry transition: the stage does not advance.
const stage = e.stage;
b.defineBoundary("B3", { parents: ["B"] });
b.declareDisjoint("B3", "C1");
b.declareDisjoint("B3", "C2");
assert.equal(e.stage, stage);
assert.equal(e.evaluate([PQ]).localStatus("B", PQ), "Open"); // the live boundary system
assert.equal(e.evaluateAtStage(stage, [PQ]).localStatus("B", PQ), "Grounded"); // the stage snapshot
// A cover registered directly on the boundary system cannot be withdrawn through the engine.
const direct = b.registerCover("C1", ["C1"]);
assert.equal(e.withdraw(direct), false);
```

#### repro-undetermined-reflection-excluded

**A reflection on an `Undetermined` record reads `Excluded`**

At commit `2713cba`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, refl } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b);
const [P, Q, X] = ["P", "Q", "X"].map((n) => atom(n));
e.observePositive("B", P, "wp");
e.observePositive("B", Q, "wq");
e.addIncompatibility("B", P, Q); // a symmetric conflict: the authority of +P is undetermined
const t = e.stage;
assert.equal(e.evaluateAtStage(t, [P]).authorityOf("B", "+", P), "Undetermined");
e.observePositive("B", X, "later");
const reflection = refl(1, "B", "+", P, t);
assert.equal(e.evaluate([reflection]).localStatus("B", reflection), "Excluded"); // read as not Live
```

#### repro-monotone-edits-disable-cover

**Boundary edits under `monotoneOnly` withdraw or disable a cover**

At commit `ea8198d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const P = atom("P");
function covered() {
  const b = new BoundarySystem();
  b.defineBoundary("T");
  b.defineBoundary("C1", { parents: ["T"] });
  b.defineBoundary("C2", { parents: ["T"] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  const id = e.witnessCover("T", ["C1", "C2"]);
  e.observePositive("C1", P, "w1");
  e.observePositive("C2", P, "w2");
  assert.equal(e.evaluate([P]).localStatus("T", P), "Grounded"); // through the cover
  return { b, e, id };
}
// Withdraw is refused, but withdrawing the cover on the boundary system is staged as a Declare.
const one = covered();
assert.throws(() => one.e.withdraw(one.id), /forbidden/);
one.b.withdrawCover(one.id);
assert.equal(one.e.evaluate([P]).localStatus("T", P), "Open");
// A new sub-boundary of the target, of unknown overlap with both cells, leaves the cover unverified.
const two = covered();
two.b.defineBoundary("X", { parents: ["T"] });
assert.equal(two.b.coverValidity(two.id).kind, "unverified");
assert.equal(two.e.evaluate([P]).localStatus("T", P), "Open");
// A registered meet makes X, below both A and Bb, refine M: the cover of M loses its witness.
const b = new BoundarySystem();
b.defineBoundary("A");
b.defineBoundary("Bb");
b.defineBoundary("M", { parents: ["A", "Bb"] });
b.defineBoundary("C1", { parents: ["M"] });
const e = new InquiryEngine(b, { monotoneOnly: true });
e.witnessCover("M", ["C1"]);
e.observePositive("C1", P, "w1");
b.defineBoundary("X", { parents: ["A", "Bb"] });
assert.equal(e.evaluate([P]).localStatus("M", P), "Grounded");
b.defineMeet("A", "Bb", "M");
assert.equal(e.evaluate([P]).localStatus("M", P), "Open");
```

#### repro-top-closure-grounds-universal

**A closure of `⊤_B` grounds a universal over it with no witness and beside a counterexample**

At commit `ea8198d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem, TOP_BOUNDARY } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, forall } from "./src/syntax.ts";

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const Q = (x: string) => atom("Q", [{ role: "of", handle: x }]);
const b = new BoundarySystem();
b.defineBoundary("D", { handles: [h("h1")] });
const e = new InquiryEngine(b);
assert.deepEqual(b.handlesOf(TOP_BOUNDARY), []); // although observations on ⊤_B may name h1
const all = forall("x", TOP_BOUNDARY, Q("x"));
e.closeDomain(TOP_BOUNDARY);
assert.equal(e.evaluate([all]).localStatus(TOP_BOUNDARY, all), "Grounded"); // no witness at all
e.observeNegative(TOP_BOUNDARY, Q("h1"), "n1");
assert.equal(e.evaluate([all]).localStatus(TOP_BOUNDARY, all), "Grounded"); // beside −Q(h1)
```

#### repro-nul-joined-keys-merge

**Keys joined with NUL merge distinct pairs, covers, ground dependencies and congruence steps**

At commit `04020bb`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation, type ProofNode } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { and, atom, equiv, type Item } from "./src/syntax.ts";

// (a) The pairs (a, b\0c) and (a\0b, c) share one key: the meet of a\0b and c reads the
// disjointness declared for a and b\0c, although E lies below both.
const m = new BoundarySystem();
for (const id of ["a", "b\0c", "a\0b", "c"]) m.defineBoundary(id);
m.defineBoundary("E", { parents: ["a\0b", "c"] });
m.declareDisjoint("a", "b\0c");
assert.equal(m.refines("E", "a\0b") && m.refines("E", "c"), true);
assert.deepEqual(m.meetStatus("a\0b", "c"), { kind: "disjoint" });
// (b) The covers {x\0y, z} and {x, y\0z} share one signature: the second is invalid, yet witnessed.
const c = new BoundarySystem();
c.defineBoundary("T");
c.defineBoundary("x\0y", { parents: ["T"] });
c.defineBoundary("z", { parents: ["T"] });
c.declareDisjoint("x\0y", "z");
c.defineBoundary("x", { parents: ["x\0y"] });
c.defineBoundary("w", { parents: ["x\0y"] });
c.declareDisjoint("x", "w");
c.defineBoundary("y\0z", { parents: ["z"] });
c.registerCover("T", ["x\0y", "z"]);
assert.deepEqual(c.judgeCover("T", ["x", "y\0z"]), { kind: "invalid", witnesses: ["w"] });
assert.equal(c.isWitnessedCover("T", ["x", "y\0z"]), true);
// (c) The proof checker merges the grounds (B, +, s\0+\0R) and (B\0+\0s, +, R) into one
// dependency, so the theorem outlives the retraction of the second.
const b = new BoundarySystem();
b.defineBoundary("B");
b.defineBoundary("B\0+\0s");
b.defineBoundary("D", { parents: ["B", "B\0+\0s"] });
const e = new InquiryEngine(b);
const left = atom("s\0+\0R");
const right = atom("R");
e.observePositive("B", left, "o1");
e.observePositive("B\0+\0s", right, "o2");
const ground = (boundary: string, item: Item): ProofNode => ({
  kind: "weaken-boundary",
  proof: { kind: "live-ground", boundary, polarity: "+", item },
  toBoundary: "D",
});
const res = admitVerifiedDerivation(e, { kind: "and-intro", left: ground("B", left), right: ground("B\0+\0s", right) }, "thm");
assert.equal(res.ok && res.requiredGrounds.length, 1);
e.retract("o2");
assert.equal(e.evaluate([and(left, right)]).localStatus("D", and(left, right)), "Grounded");
// (d) The next step of ≈ transitivity is looked up by boundary and handle joined with NUL:
// a ≈_x y\0z and z ≈_{x\0y} w, which share no term, ground a ≈_x w on x\0y.
const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const t = new BoundarySystem();
t.defineBoundary("x", { handles: [h("a"), h("y\0z"), h("z"), h("w")] });
t.defineBoundary("x\0y", { parents: ["x"], handles: [h("z"), h("w")] });
const te = new InquiryEngine(t);
te.observePositive("x", equiv("x", "a", "y\0z"), "o1");
te.observePositive("x\0y", equiv("x\0y", "z", "w"), "o2");
const chained = equiv("x", "a", "w");
assert.equal(te.evaluate([chained]).localStatus("x\0y", chained), "Grounded");
```

#### repro-top-pair-meet-below-glb

**A meet registered for a pair that holds `⊤_B` lies below the greatest lower bound**

At commit `04020bb`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem, TOP_BOUNDARY } from "./src/boundary.ts";

// ⊤_B ⊓ ⊤_B is registered as M, although ⊤_B lies below both members and not below M.
const d = new BoundarySystem();
d.defineBoundary("M");
d.defineBoundary("X");
d.defineMeet(TOP_BOUNDARY, TOP_BOUNDARY, "M");
assert.deepEqual(d.meetStatus(TOP_BOUNDARY, TOP_BOUNDARY), { kind: "overlap", meet: TOP_BOUNDARY });
assert.equal(d.refines("X", "M"), true); // every boundary is inferred to lie below M,
d.defineBoundary("Y");
assert.equal(d.refines("Y", "M"), true); // those defined later included,
assert.equal(d.refines(TOP_BOUNDARY, "M"), false); // but not ⊤_B.
// X, declared with no parents, has no ⊤_B in its up-set: X ⊓ ⊤_B is registered as m ⊏ X.
const b = new BoundarySystem();
b.defineBoundary("X", { parents: [] });
b.defineBoundary("m", { parents: ["X"] });
b.defineMeet("X", TOP_BOUNDARY, "m");
assert.deepEqual(b.meetStatus("X", TOP_BOUNDARY), { kind: "overlap", meet: "X" });
assert.equal(b.refines("X", "m"), false); // X lies below X and ⊤_B, but not below their meet.
// With the default parents, the same meet is refused.
const a = new BoundarySystem();
a.defineBoundary("X");
a.defineBoundary("m", { parents: ["X"] });
assert.throws(() => a.defineMeet("X", TOP_BOUNDARY, "m"), /refine each other/);
```

#### repro-non-natural-reflection-levels

**Reflection levels outside ℕ pass the Curry firewall, evaluation and `refl-intro`**

At commit `04020bb`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, checkRecursiveDefinitionSystem, ref, refl, reflStatus } from "./src/syntax.ts";

const K = ref("K");
// An integer level refuses the Liar-shaped K := Refl(B ⊩- K); a NaN level passes it.
assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "-", K) }]).ok, false);
assert.deepEqual(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(NaN, "B", "-", K) }]), { ok: true, minLevel: NaN });
assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: reflStatus(NaN, 0, "B", K, "Excluded") }]).ok, true);
// A fractional reflection level and external levels of NaN and -1 pass as well.
assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 3, body: refl(1.5, "B", "+", atom("Z")) }]).ok, true);
assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 1, body: refl(0, "B", "+", ref("Ext")) }], new Map([["Ext", NaN]])).ok, true);
assert.equal(checkRecursiveDefinitionSystem([{ name: "K", level: 0, body: ref("Ext") }], new Map([["Ext", -1]])).ok, true);
// Evaluation and refl-intro compare an outer level with its target's level, which a NaN level
// nested inside makes NaN: Refl_0 reflects a reflection, which its integer counterpart may not.
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b);
const P = atom("P");
e.observePositive("B", P, "p");
const nestedInteger = refl(0, "B", "+", refl(0, "B", "+", P), 0);
const nestedNaN = refl(0, "B", "+", refl(NaN, "B", "+", P), 0);
assert.equal(e.evaluate([nestedInteger]).localStatus("B", nestedInteger), "Open");
assert.equal(e.evaluate([nestedNaN]).localStatus("B", nestedNaN), "Excluded");
assert.equal(verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: nestedInteger }).ok, false);
assert.equal(verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: nestedNaN }).ok, true);
```

#### repro-key-punctuation-merges-items

**Names that hold the key's punctuation merge distinct items**

At commit `2022a7c`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, collectRelations, equiv, itemKey } from "./src/syntax.ts";

// Names are written as they are, so two items whose names hold the key's punctuation read alike.
const one = atom("P", [{ role: "a", handle: "b,c:d" }]);
const two = atom("P", [{ role: "a", handle: "b" }, { role: "c", handle: "d" }]);
assert.equal(itemKey(one), "P(a:b,c:d)");
assert.equal(itemKey(two), "P(a:b,c:d)");
assert.equal(itemKey(equiv("B x", "a", "b")), itemKey(equiv("B", "a", "x b")));
// The kernel takes them for one item: +P(a: "b,c:d") and -P(a: b, c: d) on B collide.
const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const b = new BoundarySystem();
b.defineBoundary("B", { handles: [h("b,c:d"), h("b"), h("d")] });
const e = new InquiryEngine(b);
e.observePositive("B", one, "o1");
e.observeNegative("B", two, "o2");
assert.equal(e.evaluate([one, two]).localStatus("B", one), "Collision");
// collectRelations writes the congruence on B as the name of a relation one may declare.
assert.deepEqual([...collectRelations(atom("≈_B"))], [...collectRelations(equiv("B", "x", "y"))]);
```

#### repro-bound-renaming-hides-conflict

**Renaming a bound variable makes another item, and hides a conflict**

At commit `59fd51e`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, forall, itemKey, substituteHandle } from "./src/syntax.ts";

// Two spellings of one universal: they differ only in the name of the bound variable.
const fx = forall("x", "D", atom("P", [{ role: "s", handle: "x" }]));
const fy = forall("y", "D", atom("P", [{ role: "s", handle: "y" }]));
const b = new BoundarySystem();
b.defineBoundary("D", { handles: [{ id: "a", criterion: "I(a)", kind: "structural" }] });
b.defineBoundary("B");
const e = new InquiryEngine(b);
e.observePositive("B", fx, "w1");
e.observeNegative("B", fy, "w2");
const snap = e.evaluate();
// Opposite records of one item escape Collision: the kernel keeps two rows apart by itemKey.
assert.notEqual(itemKey(fx), itemKey(fy));
assert.equal(snap.localStatus("B", fx), "Grounded");
assert.equal(snap.localStatus("B", fy), "Excluded");
// Capture-avoiding substitution renames the inner binder, so the instance's key changes too.
const open = forall("x", "D", atom("Q", [{ role: "s", handle: "x" }, { role: "o", handle: "y" }]));
assert.equal(itemKey(substituteHandle(open, "y", "x")), "∀(x_1:D).Q(o:x,s:x_1)");
```

#### repro-locale-compare-ties-roles

**`localeCompare` ties distinct role names, so one atom has two keys**

At commit `59fd51e`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, itemKey } from "./src/syntax.ts";

// localeCompare ties distinct names (NUL is ignorable), and the stable sort keeps their order.
assert.equal("r".localeCompare("r\u0000"), 0);
const one = atom("P", [{ role: "r", handle: "a" }, { role: "r\u0000", handle: "a\u0000" }]);
const two = atom("P", [{ role: "r\u0000", handle: "a\u0000" }, { role: "r", handle: "a" }]);
assert.equal(itemKey(one), "P(r:a,r\u0000:a\u0000)");
assert.equal(itemKey(two), "P(r\u0000:a\u0000,r:a)");
// One atom, two keys: +one and -two on B escape Collision.
const h = (id: string) => ({ id, criterion: `I(${JSON.stringify(id)})`, kind: "structural" as const });
const b = new BoundarySystem();
b.defineBoundary("B", { handles: [h("a"), h("a\u0000")] });
const e = new InquiryEngine(b);
e.observePositive("B", one, "o1");
e.observeNegative("B", two, "o2");
const snap = e.evaluate();
assert.equal(snap.localStatus("B", one), "Grounded");
assert.equal(snap.localStatus("B", two), "Excluded");
```

#### repro-eigenvariable-reflection-theorem

**A reflection on an eigenvariable yields a false theorem from no premise, through `refl-intro` or `live-ground`, and recorded theorems bring foreign handles into `Σ`**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { and, atom, exists, flip, forall, refl } from "./src/syntax.ts";

const P = (h: string) => atom("P", [{ role: "r", handle: h }]);
const R = (h: string) => refl(0, "B", "+", P(h), 1); // Refl_0@Σ1(B ⊩+ P(h))
const setup = () => {
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P"], handles: [{ id: "a", criterion: "c", kind: "structural" }] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.observePositive("B", P("a"), "w1"); // stage 1: +P(a) is Live at Σ1
  e.observePositive("B", atom("Q"), "w2"); // stage 2: Σ1 is frozen
  return e;
};
const universal = (body: object) => ({
  kind: "forall-intro", boundary: "B", variable: "x", domain: "B", eigenvar: "alpha", templateBody: flip(R("x")), body,
});
const instanceAtA = (body: object) => ({ kind: "flip-elim", inner: { kind: "forall-elim", term: "a", universal: universal(body) } });

// (a) refl-intro values P(alpha), absent at Σ1, as "-", and ∀I generalises that value to a, whose
// record at Σ1 is Live: a false theorem from no premise, in UL-Minimal.
{
  const e = setup();
  const proof = instanceAtA({ kind: "flip-intro", inner: { kind: "refl-intro", boundary: "B", reflItem: R("alpha") } });
  const res = verifyDerivation(e, proof, "UL-Minimal");
  assert.ok(res.ok && res.polarity === "-"); // B ⊩- Refl_0@Σ1(B ⊩+ P(a))
  assert.deepEqual([res.requiredBaseIds, res.requiredGrounds], [[], []]);
  assert.equal(admitVerifiedDerivation(e, proof, "t1", "UL-Minimal").ok, true);
  assert.equal(e.evaluate([R("a")]).localStatus("B", R("a")), "Collision"); // with the structural "+"
  const honest = verifyDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: R("a") }, "UL-Minimal");
  assert.equal(honest.ok ? "" : honest.violation, "mode-precondition"); // UL-Minimal is closed for good
}
// (b) live-ground reaches the same value without refl-intro: the current snapshot values every
// reflection in its universe, and every live-ground item joins that universe (L1).
{
  const e = setup();
  const proof = instanceAtA({ kind: "live-ground", boundary: "B", polarity: "+", item: flip(R("alpha")) });
  assert.equal(admitVerifiedDerivation(e, proof, "t1", "UL-Minimal").ok, true);
  assert.equal(e.evaluate([R("a")]).localStatus("B", R("a")), "Collision");
}
// (c) ∃E on a closed domain: the witness variable w escapes into the required grounds (L5).
{
  const e = setup();
  e.closeDomain("B", "closeB");
  const tmpl = and(P("x"), flip(R("x")));
  const proof = {
    kind: "exists-elim", witnessVar: "w", assumptionId: "h",
    existential: {
      kind: "exists-intro", witnessTerm: "a", variable: "x", domain: "B", templateBody: P("x"),
      witnessProof: { kind: "live-ground", boundary: "B", polarity: "+", item: P("a") },
    },
    body: {
      kind: "exists-intro", witnessTerm: "w", variable: "x", domain: "B", templateBody: tmpl,
      witnessProof: {
        kind: "and-intro",
        left: { kind: "assume", assumptionId: "h", boundary: "B" },
        right: { kind: "live-ground", boundary: "B", polarity: "+", item: flip(R("w")) },
      },
    },
  };
  const res = admitVerifiedDerivation(e, proof, "t1", "UL-Minimal");
  assert.ok(res.ok && res.requiredGrounds.some((g) => JSON.stringify(g.item).includes('"w"')));
  assert.equal(e.evaluate([exists("x", "B", tmpl)]).localStatus("B", exists("x", "B", tmpl)), "Collision");
}
// (d) Recorded theorems bring a handle outside every domain (E) and an eigenvariable (F) into Σ.
{
  const e = setup();
  assert.equal(admitVerifiedDerivation(e, { kind: "refl-intro", boundary: "B", reflItem: R("zzz") }, "t1").ok, true);
  assert.equal(e.mentionedHandles().has("zzz"), true);
  const b = new BoundarySystem();
  b.defineBoundary("B", { nativeRelations: ["P", "R"], handles: [{ id: "a", criterion: "c", kind: "structural" }] });
  const f = new InquiryEngine(b, { monotoneOnly: true });
  f.observeNegative("B", atom("R"), "wr");
  const tmpl = flip(and(P("x"), atom("R")));
  const proof = {
    kind: "forall-intro", boundary: "B", variable: "x", domain: "B", eigenvar: "alpha", templateBody: tmpl,
    body: { kind: "live-ground", boundary: "B", polarity: "+", item: flip(and(P("alpha"), atom("R"))) },
  };
  assert.equal(admitVerifiedDerivation(f, proof, "t2", "UL-Minimal").ok, true);
  assert.equal(f.mentionedHandles().has("alpha"), true);
  assert.equal(f.evaluate([forall("x", "B", tmpl)]).localStatus("B", forall("x", "B", tmpl)), "Grounded");
}
```

#### repro-equiv-subst-eigenvariable

**`equiv-subst` refuses to rewrite to an eigenvariable in scope**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv, implies } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("D", { nativeRelations: ["P"], handles: [{ id: "a", criterion: "I(a)", kind: "structural" }] });
const e = new InquiryEngine(b);
const P = (h: string) => atom("P", [{ role: "arg", handle: h }]);
e.observePositive("D", P("a"), "pa");
const universal = (templateBody: object, body: object) => ({
  kind: "forall-intro", boundary: "D", variable: "x", domain: "D", eigenvar: "α", templateBody,
  domainConstraint: equiv("D", "x", "a"), constraintAssumpId: "hδ", body,
});
const hδ = { kind: "assume", assumptionId: "hδ", boundary: "D" };
// ∀(x : D ⊓ [x ≈_D a]) P(x) from P(a): rewriting a ↦ α under the hypothesis (α ≈_D a) is refused,
// although α stands for a handle of D, every instance of which the evaluation program follows.
const toEigen = verifyDerivation(e, universal(P("x"), {
  kind: "equiv-subst", direction: "right-to-left", equivProof: hδ,
  targetProof: { kind: "live-ground", boundary: "D", polarity: "+", item: P("a") },
}));
assert.equal(toEigen.ok ? "" : toEigen.reason, 'equiv-subst rewrites to "α", which is the handle of no declared boundary.');
// The opposite direction, α ↦ a, is accepted.
const fromEigen = verifyDerivation(e, universal(implies(P("x"), P("a")), {
  kind: "implies-intro", boundary: "D", assumptionId: "hp", antecedent: P("α"),
  body: { kind: "equiv-subst", direction: "left-to-right", equivProof: hδ, targetProof: { kind: "assume", assumptionId: "hp", boundary: "D" } },
}));
assert.equal(fromEigen.ok, true);
```

#### repro-m1-guard-bypasses

**M1 counts the template variable, reads a handle's kind on one boundary, and misses `≈` literals and quantifier constraints**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem, TOP_BOUNDARY } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, bottom, equiv, exists, flip, forall, implies, type Item } from "./src/syntax.ts";

const rel = (name: string, ...hs: string[]) => atom(name, hs.map((h, i) => ({ role: i === 0 ? "subject" : `r${i}`, handle: h })));
const req = (from: string, to: string, target: string, criterionItem: Item, rest = {}) => ({
  fromBoundary: from, toBoundary: to, originalUniversal: forall("x", from, rel(target, "x")), targetRelation: target, criterionItem, ...rest,
});
const verdict = (r: { ok: boolean; violation?: string }) => (r.ok ? "admitted" : r.violation);
const c = (id: string) => ({ id, criterion: "I", kind: "contingent" as const });
const s = (id: string) => ({ id, criterion: "I", kind: "structural" as const });
const swans = (extra: ReturnType<typeof c>[] = []) => {
  const b = new BoundarySystem();
  b.defineBoundary("Swan", { nativeRelations: ["White", "Habitat", "Marked"], handles: [c("swan_402"), c("swan_101"), s("AU"), ...extra] });
  b.defineBoundary("Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  return b;
};

// 1. M1(ii) counts the template variable as a handle: a contingent handle named "x" blocks δ.
{
  const e = new InquiryEngine(swans([c("x")]));
  e.observeNegative("Swan", rel("White", "swan_402"), "black");
  e.observeNegative("Swan", rel("Habitat", "swan_101", "AU"), "h101");
  e.observePositive("Swan", rel("Habitat", "swan_402", "AU"), "h402");
  assert.equal(verdict(e.refineBoundary(req("Swan", "Rest", "White", flip(rel("Habitat", "x", "AU"))))), "M1-contingent-excision");
}
// 2. M1(ii) reads a handle's kind on fromBoundary only. tag_7 lies outside Dom(Swan), and the
// heredity of +(swan_402 ≈_⊤ tag_7) from ⊤_B gives M1(iv) its Live -δ(swan_402).
for (const kind of ["contingent", "structural"] as const) {
  const b = swans();
  b.defineBoundary("Registry", { handles: [{ id: "tag_7", criterion: "I", kind }] });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "black");
  e.observePositive(TOP_BOUNDARY, equiv(TOP_BOUNDARY, "swan_402", "tag_7"), "alias");
  e.observeNegative(TOP_BOUNDARY, equiv(TOP_BOUNDARY, "swan_101", "tag_7"), "not_alias");
  assert.equal(verdict(e.refineBoundary(req("Swan", "Rest", "White", flip(equiv(TOP_BOUNDARY, "x", "swan_402"))))), "M1-contingent-excision");
  assert.equal(verdict(e.refineBoundary(req("Swan", "Rest", "White", flip(equiv(TOP_BOUNDARY, "x", "tag_7"))))), "admitted");
}
// A sub-boundary may redeclare a contingent handle as structural, which skips M1(ii) and M1(iii).
{
  const b = swans();
  b.defineBoundary("Swan2", { parents: ["Swan"], handles: [s("swan_402"), c("swan_101"), s("AU")] });
  b.defineBoundary("Swan2_Rest", { parents: ["Swan2"], handleFilter: (h) => h.id !== "swan_402" });
  const e = new InquiryEngine(b);
  e.observeNegative("Swan", rel("White", "swan_402"), "black");
  assert.equal(verdict(e.refineBoundary(req("Swan2", "Swan2_Rest", "White", flip(equiv("Swan2", "x", "swan_402"))))), "admitted");
}
// 3a. M1(i) does not follow ≈ literals: δ = (x ≈_D c) passes beside a Live (u ≈_D c) → P(u).
const linked = () => {
  const b = new BoundarySystem();
  b.defineBoundary("D", { nativeRelations: ["P", "Q"], handles: [s("c"), c("w"), c("u")] });
  b.defineBoundary("D_Rest", { parents: ["D"], handleFilter: (h) => h.id !== "w" });
  const e = new InquiryEngine(b);
  e.observeNegative("D", rel("P", "w"), "cx");
  return e;
};
{
  const e = linked();
  e.observePositive("D", equiv("D", "u", "c"), "e_u");
  e.observeNegative("D", equiv("D", "w", "c"), "e_w");
  e.observePositive("D", implies(equiv("D", "u", "c"), rel("P", "u")), "link");
  assert.equal(e.evaluate([rel("P", "u")]).isLive("D", "+", rel("P", "u")), true); // +δ(u) entails +P(u)
  assert.equal(verdict(e.refineBoundary(req("D", "D_Rest", "P", equiv("D", "x", "c")))), "admitted");
}
// ≈_D cannot be a target relation: the check that the target occurs refuses it.
{
  const e = linked();
  e.observeNegative("D", equiv("D", "w", "c"), "e_w");
  e.observePositive("D", rel("Q", "u"), "q_u");
  e.observeNegative("D", rel("Q", "w"), "q_w");
  const r = e.refineBoundary({ ...req("D", "D_Rest", "P", rel("Q", "x")), originalUniversal: forall("x", "D", equiv("D", "x", "c")), targetRelation: "≈_D" });
  assert.equal(verdict(r), "M1-target-absent");
}
// 3b. M1(i) skips a quantifier's domainConstraint; 3c. it reads -A for the antecedent of every
// conditional, so (Marked(x) → ⊥) → ⊥, which yields no +Marked under item 14, is refused.
{
  const marked = (criterion: Item) => {
    const e = new InquiryEngine(swans());
    e.observeNegative("Swan", rel("White", "swan_402"), "black");
    e.observePositive("Swan", rel("Marked", "swan_101"), "m101");
    e.observeNegative("Swan", rel("Marked", "swan_402"), "m402");
    e.observePositive("Swan", implies(rel("Marked", "swan_101"), rel("White", "swan_101")), "link");
    e.closeDomain("Swan");
    return verdict(e.refineBoundary(req("Swan", "Rest", "White", criterion)));
  };
  assert.equal(marked(rel("Marked", "x")), "M1-circular");
  assert.equal(marked(exists("y", "Swan", flip(bottom()), rel("Marked", "x"))), "admitted");
  const e = new InquiryEngine(swans());
  e.observeNegative("Swan", rel("White", "swan_402"), "black");
  e.addStructuralCollapse("Swan", implies(rel("Marked", "swan_101"), bottom()));
  e.addStructuralCollapse("Swan", rel("Marked", "swan_402"));
  e.observePositive("Swan", implies(rel("Marked", "swan_101"), rel("White", "swan_101")), "link");
  const dd = implies(implies(rel("Marked", "x"), bottom()), bottom());
  assert.equal(verdict(e.refineBoundary(req("Swan", "Rest", "White", dd))), "M1-circular");
}
```

#### repro-native-relations-ignore-meet

**Native relations ignore a refinement that a meet infers**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv } from "./src/syntax.ts";

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const R = (x: string) => atom("R", [{ role: "arg", handle: x }]);
// D refines A and B, admits t and u, and declares R native; M lies below D, by a meet or declared.
const build = (parents: string[], meetFirst: boolean) => {
  const b = new BoundarySystem();
  b.defineBoundary("A", { handles: [h("t"), h("u"), h("v")] });
  b.defineBoundary("B", { handles: [h("t"), h("u"), h("v")] });
  b.defineBoundary("D", { parents: ["A", "B"], nativeRelations: ["R"], handles: [h("t"), h("u")] });
  if (meetFirst) {
    b.defineMeet("A", "B", "D");
    b.defineBoundary("M", { parents });
  } else {
    b.defineBoundary("M", { parents, handles: [h("t"), h("u")] });
    b.defineMeet("A", "B", "D");
  }
  return b;
};
for (const [parents, meetFirst, native] of [[["A", "B"], false, false], [["A", "B"], true, false], [["D"], true, true]] as const) {
  const b = build([...parents], meetFirst);
  assert.equal(b.refines("M", "D"), true); // inferred from the meet, or declared
  assert.deepEqual(b.handlesOf("M").map((x) => x.id), ["t", "u"]); // handles follow D either way
  assert.equal(b.hasNativeRelation("M", "R"), native); // native relations follow declared parents only
  const e = new InquiryEngine(b);
  e.observePositive("M", equiv("M", "t", "u"), "eq");
  e.observePositive("M", R("t"), "rt");
  assert.equal(e.evaluate([R("u")]).localStatus("M", R("u")), native ? "Grounded" : "Open"); // Congruence
  const res = verifyDerivation(e, {
    kind: "equiv-subst", direction: "left-to-right", position: 0,
    equivProof: { kind: "live-ground", boundary: "M", polarity: "+", item: equiv("M", "t", "u") },
    targetProof: { kind: "live-ground", boundary: "M", polarity: "+", item: R("t") },
  });
  assert.equal(res.ok ? "accepted" : res.violation, native ? "accepted" : "non-native-relation");
}
```

#### repro-reads-skip-boundary-sync

**`isReflectionWellScopedAtStage` answers by the unsynced stage, and the in-force lists skip the sync**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const h = (id: string) => ({ id, criterion: `I(${id})`, kind: "structural" as const });
const P = atom("P", [{ role: "arg", handle: "a" }]);
const Q = atom("Q", [{ role: "arg", handle: "a" }]);
// isReflectionWellScopedAtStage reads the unsynced stage: its answer flips after a syncing call.
{
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [h("a")] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P, "w");
  const s = e.stage;
  b.defineBoundary("New", { parents: ["X"] }); // a Declare pending, outside a transition
  assert.equal(e.isReflectionWellScopedAtStage(s + 1, "New", P), false);
  assert.equal(e.stage, s + 1); // syncs: Σ(s+1):Declare(boundaries)
  assert.equal(e.isReflectionWellScopedAtStage(s + 1, "New", P), true);
}
// incompatibilitiesInForce and collapsesInForce do not sync either. Their lists cannot go stale,
// since no boundary edit changes them, but a refused Declare surfaces only on syncing calls.
{
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [h("a")] });
  b.defineBoundary("C", { parents: ["X"] });
  const e = new InquiryEngine(b, { monotoneOnly: true });
  e.addIncompatibility("X", P, Q, "inc1");
  e.addStructuralCollapse("X", Q, "col1");
  b.withdrawCover(e.witnessCover("X", ["C"], "cov1")); // revokes cov1 outside a transition
  assert.deepEqual(e.incompatibilitiesInForce().map((x) => x.id), ["inc1"]);
  assert.deepEqual(e.collapsesInForce().map((x) => x.id), ["col1"]);
  assert.throws(() => e.constraintKind("inc1"), /Declare is forbidden when monotoneOnly is enabled/);
  assert.throws(() => e.evaluate(), /Declare is forbidden when monotoneOnly is enabled/);
}
```

#### repro-cover-under-constraint-id

**A cover registered under the identifier of a constraint in force cannot be withdrawn**

At commit `695091d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("X", { handles: [{ id: "a", criterion: "I(a)", kind: "structural" }] });
b.defineBoundary("C1", { parents: ["X"] });
b.defineBoundary("C2", { parents: ["X"] });
b.declareDisjoint("C1", "C2");
const e = new InquiryEngine(b);
const P = atom("P", [{ role: "arg", handle: "a" }]);
e.addIncompatibility("X", atom("Q", [{ role: "arg", handle: "a" }]), atom("Z"), "c7");
e.observePositive("C1", P, "w1");
e.observePositive("C2", P, "w2");
b.registerCover("X", ["C1", "C2"], "c7"); // directly on the boundary system, under the identifier c7
assert.equal(e.constraintKind("c7"), "incompatibility"); // the sync records no cover, and no error
assert.equal(e.evaluate([P]).isLive("X", "+", P), true); // the cover glues
assert.equal(e.withdraw("c7"), true); // Withdraw names the incompatibility ...
assert.equal(e.withdraw("c7"), false); // ... and cannot name the cover, which still glues
assert.deepEqual(b.registeredCovers().map((c) => c.id), ["c7"]);
assert.equal(e.evaluate([P]).isLive("X", "+", P), true);
b.defineBoundary("Later", { parents: ["C1"] }); // any later boundary edit
assert.throws(() => e.evaluate(), /reuses a constraint identifier of this inquiry/);
```

#### repro-top-refinement-handle-kind

**`RefineBoundary` from `⊤_B` reads a handle's kind from the first boundary that declares it**

At commit `86151a9`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem, TOP_BOUNDARY } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv, flip, forall } from "./src/syntax.ts";

const White = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const swan = (id: string, kind: "structural" | "contingent") => ({ id, criterion: "I_Swan", kind });
// Catalog declares swan_402 structural, Swan declares it contingent; Rest ⊑ Swan drops it.
const refineFromTop = (catalogFirst: boolean) => {
  const b = new BoundarySystem();
  const catalog = () => b.defineBoundary("Catalog", { handles: [swan("swan_402", "structural")] });
  if (catalogFirst) catalog();
  b.defineBoundary("Swan", { nativeRelations: ["White"], handles: [swan("swan_402", "contingent"), swan("swan_101", "contingent")] });
  if (!catalogFirst) catalog();
  b.defineBoundary("Rest", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
  const e = new InquiryEngine(b);
  e.observeNegative(TOP_BOUNDARY, White("swan_402"), "black");
  const r = e.refineBoundary({
    fromBoundary: TOP_BOUNDARY,
    toBoundary: "Rest",
    originalUniversal: forall("x", TOP_BOUNDARY, White("x")),
    targetRelation: "White",
    criterionItem: flip(equiv(TOP_BOUNDARY, "x", "swan_402")),
  });
  return { kind: b.getHandle(TOP_BOUNDARY, "swan_402")!.kind, verdict: r.ok ? "admitted" : r.violation };
};
// On ⊤_B, swan_402 has the kind of the first boundary that declares it, so the bare tag excision
// from ⊤_B passes or fails by declaration order.
assert.deepEqual(refineFromTop(true), { kind: "structural", verdict: "admitted" });
assert.deepEqual(refineFromTop(false), { kind: "contingent", verdict: "M1-contingent-excision" });
```

#### repro-constraint-foreign-handles

**Constraints name handles outside every domain**

At commit `ec8dc8f`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv, flip } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B", { nativeRelations: ["P"], handles: [{ id: "d1", criterion: "I_B", kind: "structural" }] });
const e = new InquiryEngine(b);
const P = (h: string) => atom("P", [{ role: "r", handle: h }]);
// zz lies in no domain, yet both constraint transitions accept items that name it.
e.addStructuralCollapse("B", flip(equiv("B", "d1", "zz")), "k1");
assert.equal(e.evaluate([equiv("B", "d1", "zz")]).isLive("B", "+", equiv("B", "d1", "zz")), true); // -~(d1 ≈_B zz) flips
assert.equal(e.mentionedHandles().has("zz"), true);
assert.equal(e.addIncompatibility("B", P("zz"), P("d1"), "k2"), "k2");
assert.equal(e.addIncompatibility("B", P("d1"), P("zz"), "k3"), "k3");
// An observation of the same item is refused (audit-free-handle-policy).
assert.throws(() => e.observePositive("B", equiv("B", "d1", "zz"), "w"), /Many-sorted observation/);
```

#### repro-refinement-foreign-handle

**`RefineBoundary` tracks a universal that names a handle outside every domain**

At commit `d834123`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { and, atom, equiv, flip, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
const s = (id: string) => ({ id, criterion: "I_Swan", kind: "structural" as const });
b.defineBoundary("Swan", { handles: [s("s1"), s("s2"), s("zero")] });
b.defineBoundary("Rest", { parents: ["Swan"], handles: [s("s1"), s("s2")] });
const e = new InquiryEngine(b);
const White = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const Z = (h: string) => atom("Z", [{ role: "subject", handle: h }]);
e.observeNegative("Swan", White("zero"), "w0");
// zz lies in no domain, yet -White(zero) alone excludes the universal, so it passes M2.
const u = forall("x", "Swan", and(White("x"), Z("zz")));
assert.equal(e.evaluate([u]).localStatus("Swan", u), "Excluded");
const r = e.refineBoundary({ fromBoundary: "Swan", toBoundary: "Rest", originalUniversal: u, targetRelation: "White", criterionItem: flip(equiv("Swan", "x", "zero")) });
assert.equal(r.ok, true);
// The universal is tracked, so zz enters U(Σ, ∅); an observation that names zz is refused (audit-free-handle-policy).
assert.equal(e.mentionedHandles().has("zz"), true);
assert.throws(() => e.observePositive("Swan", Z("zz"), "w1"), /Many-sorted observation/);
```

#### repro-undeclared-boundary-items

**Items that name an undeclared boundary pass the entry points, and evaluation then throws**

At commit `d834123`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
const h = (id: string) => ({ id, criterion: "I_B", kind: "structural" as const });
b.defineBoundary("B", { handles: [h("d1"), h("d2")] });
const e = new InquiryEngine(b, { monotoneOnly: true });
const P = (x: string) => atom("P", [{ role: "r", handle: x }]);
// No boundary Nowhere is declared. A congruence on it is observed and grounded on B.
e.observePositive("B", equiv("Nowhere", "d1", "d2"), "o1");
assert.equal(e.evaluate([equiv("Nowhere", "d1", "d2")]).localStatus("B", equiv("Nowhere", "d1", "d2")), "Grounded");
// A quantifier over it passes Observe±, both constraints and theorem admission.
e.observePositive("B", forall("x", "Nowhere", P("x")), "o2");
e.addIncompatibility("B", forall("x", "Nowhere", P("x")), P("d1"), "k1");
e.addStructuralCollapse("B", equiv("Nowhere", "d1", "d1"), "k2");
e.recordTheorem("B", "+", forall("x", "Nowhere", P("x")), "t1");
// From then on every evaluation throws, and under monotoneOnly neither Retract nor Withdraw removes the items.
assert.throws(() => e.evaluate(), /Unknown boundary "Nowhere"/);
assert.throws(() => e.retract("o2"), /monotoneOnly/);
assert.throws(() => e.withdraw("k1"), /monotoneOnly/);
```

#### repro-query-changes-sigma-slot

**A query that names only declared handles changes the status of a slot of `Σ`**

At commit `cecee24`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall } from "./src/syntax.ts";

const P = (x: string) => atom("P", [{ role: "arg", handle: x }]);
const Q = (x: string) => atom("Q", [{ role: "arg", handle: x }]);
const b = new BoundarySystem();
b.defineBoundary("X", { handles: [{ id: "b", criterion: "I(b)", kind: "structural" }] });
const e = new InquiryEngine(b);
e.observePositive("X", P("b"), "wp");
e.observeNegative("X", Q("b"), "wq");
// +Q(b) is a theorem grounded on +P(b). Every handle lies in Dom(X), and X is closed.
e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
e.closeDomain("X");
const plain = e.evaluate();
assert.equal(plain.localStatus("X", P("b")), "Grounded");
assert.equal(plain.authorityOf("X", "+", P("b")), "Live");
// The query ∀(x : X ⊓ [~Q(x)]) ~P(x) names only b and X, yet it changes the slot (X, P(b)) of U(Σ, ∅).
const snap = e.evaluate([forall("x", "X", flip(P("x")), flip(Q("x")))]);
assert.equal(snap.localStatus("X", P("b")), "Collision");
assert.equal(snap.authorityOf("X", "+", P("b")), "Undetermined");
```

#### repro-tracked-universal-changes-slot

**Tracking a universal that has no record of its own changes the status of a slot of `Σ`**

At commit `2376924`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall, or } from "./src/syntax.ts";

const P = (x: string) => atom("P", [{ role: "arg", handle: x }]);
const Q = (x: string) => atom("Q", [{ role: "arg", handle: x }]);
const R = (x: string) => atom("R", [{ role: "arg", handle: x }]);
const S = (x: string) => atom("S", [{ role: "arg", handle: x }]);
const ALL = forall("x", "X", flip(P("x")), flip(Q("x")));
// The Σ of repro-query-changes-sigma-slot: X admits only b and is closed; +P(b), −Q(b), and a theorem +Q(b) grounded on +P(b).
const sigma = (): InquiryEngine => {
  const b = new BoundarySystem();
  b.defineBoundary("X", { handles: [{ id: "b", criterion: "I(b)", kind: "structural" }] });
  const e = new InquiryEngine(b);
  e.observePositive("X", P("b"), "wp");
  e.observeNegative("X", Q("b"), "wq");
  e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
  e.closeDomain("X");
  return e;
};
const plain = sigma().evaluate();
assert.equal(plain.localStatus("X", P("b")), "Grounded");
assert.equal(plain.authorityOf("X", "+", P("b")), "Live");
// With no query, observing +(R(b) ∨ ∀(x : X ⊓ [~Q(x)]) ~P(x)) tracks the universal, which gets no record of its own.
const e1 = sigma();
e1.observePositive("X", or(R("b"), ALL), "wor");
const s1 = e1.evaluate();
assert.equal(s1.localStatus("X", P("b")), "Collision");
assert.equal(s1.authorityOf("X", "+", P("b")), "Undetermined");
assert.equal(s1.hasRecord("X", "-", P("b")), false);
assert.equal(s1.hasRecord("X", "+", ALL), false);
// Observing the universal negatively and retracting that observation leaves it tracked, with the same effect.
const e2 = sigma();
e2.observeNegative("X", ALL, "wa");
e2.retract("wa");
const s2 = e2.evaluate();
assert.equal(s2.localStatus("X", P("b")), "Collision");
assert.equal(s2.authorityOf("X", "+", P("b")), "Undetermined");
// The same observation with S(b) in place of the universal leaves (X, P(b)) as it was.
const e3 = sigma();
e3.observePositive("X", or(R("b"), S("b")), "wor");
assert.equal(e3.evaluate().localStatus("X", P("b")), "Grounded");
```

#### repro-cycle-without-quantifier

**Without a quantifier, a cycle through one `not obs` literal reads `Collision` where no two-valued model has one**

At commit `2376924`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, implies } from "./src/syntax.ts";

const P = atom("P");
const C = atom("C");
const sigma = (incompatible: boolean): InquiryEngine => {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  const e = new InquiryEngine(b);
  e.observePositive("B", P, "wp");
  e.observePositive("B", implies(P, C), "wpc");
  e.observeNegative("B", C, "wc");
  if (incompatible) e.addIncompatibility("B", C, P);
  return e;
};
// Without an incompatibility, the counterexample −(P → C) quarantines +(P → C), so Scoped Cut gives no +C.
const plain = sigma(false).evaluate();
assert.equal(plain.localStatus("B", P), "Grounded");
assert.equal(plain.authorityOf("B", "+", P), "Live");
assert.equal(plain.localStatus("B", implies(P, C)), "Collision");
assert.equal(plain.localStatus("B", C), "Excluded");
// With C ⊥_B P, a −P record needs +C, which needs a Live +(P → C), which needs +P not to be Live.
// No quantifier is involved, yet (B, P) reads Collision and (B, C) loses its Live exclusion.
const snap = sigma(true).evaluate();
assert.equal(snap.localStatus("B", P), "Collision");
assert.equal(snap.authorityOf("B", "+", P), "Undetermined");
assert.equal(snap.hasRecord("B", "-", P), false);
assert.equal(snap.localStatus("B", C), "Collision");
assert.equal(snap.authorityOf("B", "-", C), "Undetermined");
```

#### repro-retract-only-negative-ground

**Retracting the only ground of `−A` leaves `(B, A)` in `Collision`**

At commit `2376924`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall, or } from "./src/syntax.ts";

const P = (x: string) => atom("P", [{ role: "arg", handle: x }]);
const Q = (x: string) => atom("Q", [{ role: "arg", handle: x }]);
const R = (x: string) => atom("R", [{ role: "arg", handle: x }]);
const ALL = forall("x", "X", flip(P("x")), flip(Q("x")));
const b = new BoundarySystem();
b.defineBoundary("X", { handles: [{ id: "b", criterion: "I(b)", kind: "structural" }] });
const e = new InquiryEngine(b);
e.observePositive("X", P("b"), "wp");
e.observeNegative("X", Q("b"), "wq");
e.recordTheorem("X", "+", Q("b"), "t", [], [{ boundary: "X", polarity: "+", item: P("b") }]);
e.closeDomain("X");
e.observePositive("X", or(R("b"), ALL), "wor");
e.observeNegative("X", P("b"), "wn");
// (X, P(b)) is in Collision between +P(b) [wp] and −P(b) [wn], and each side has its base observation as its only ground.
const before = e.evaluate();
assert.equal(before.localStatus("X", P("b")), "Collision");
assert.deepEqual(before.allGrounds("X", "+", P("b")).map((g) => g.provenance), [{ kind: "base", baseId: "wp" }]);
assert.deepEqual(before.allGrounds("X", "-", P("b")).map((g) => g.provenance), [{ kind: "base", baseId: "wn" }]);
// MT-6 (2) says Retract(wn) removes the collision and restores Live authority to +P(b) [wp]. It does neither.
e.retract("wn");
const after = e.evaluate();
assert.equal(after.hasRecord("X", "-", P("b")), false);
assert.equal(after.localStatus("X", P("b")), "Collision");
assert.equal(after.authorityOf("X", "+", P("b")), "Undetermined");
```

#### repro-retract-keeps-symmetric-conflict

**Retracting `−A [g⁻]` leaves a symmetric incompatibility in `Collision`**

At commit `2376924`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const A = atom("A");
const C = atom("C");
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b);
e.observePositive("B", A, "gp");
e.observeNegative("B", A, "gn");
e.observePositive("B", C, "gc");
e.addIncompatibility("B", A, C);
// (B, A) is in Collision between +A [gp] and −A [gn]; +A is Quarantined, so +C stays Live.
const before = e.evaluate();
assert.equal(before.localStatus("B", A), "Collision");
assert.equal(before.authorityOf("B", "+", A), "Quarantined");
assert.equal(before.localStatus("B", C), "Grounded");
assert.equal(before.authorityOf("B", "+", C), "Live");
// MT-6 (2) says Retract(gn) removes the collision and restores Live authority to +A [gp].
// −A keeps a source in +C, and +A and +C now exclude each other: both slots read Collision.
e.retract("gn");
const after = e.evaluate();
assert.equal(after.localStatus("B", A), "Collision");
assert.equal(after.authorityOf("B", "+", A), "Undetermined");
assert.equal(after.localStatus("B", C), "Collision");
```

#### repro-retract-reinstates-exclusion

**Retracting the only ground of `+A` reinstates an exclusion of `A`**

At commit `2376924`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom } from "./src/syntax.ts";

const A = atom("A");
const C = atom("C");
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b);
e.observePositive("B", A, "g");
e.observePositive("B", C, "gc");
e.addIncompatibility("B", A, C);
// A theorem −C naming the base observation g; Incompatibility derives it from +A.
e.recordTheorem("B", "-", C, "t", ["g"], []);
// (B, A) is Grounded solely via g: no −A record, and g is the only ground of +A. +C is Quarantined.
const before = e.evaluate();
assert.equal(before.localStatus("B", A), "Grounded");
assert.deepEqual(before.allGrounds("B", "+", A).map((g) => g.provenance), [{ kind: "base", baseId: "g" }]);
assert.equal(before.hasRecord("B", "-", A), false);
assert.equal(before.localStatus("B", C), "Collision");
// MT-6 (1) says that in Retract(g)(Σ) the status of (B, A) becomes Open, never Excluded.
// Retracting g disables the theorem, +C becomes Live, and the Incompatibility excludes A.
e.retract("g");
const after = e.evaluate();
assert.equal(after.localStatus("B", A), "Excluded");
assert.equal(after.authorityOf("B", "-", A), "Live");
assert.equal(after.localStatus("B", C), "Grounded");
```

#### repro-observing-queried-reflection

**Observing a reflection item that is only queried drops instances of `Π(Σ)`**

At commit `2b8d61d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, itemKey, refl } from "./src/syntax.ts";
import { evaluatePi, type PiObservation } from "./test/oracle/pi-sigma.ts";

const P = atom("P");
const C = atom("C");
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b);
e.observePositive("B", P, "wp");
e.observePositive("B", C, "wc");
// R reflects +P on B at stage 1, below the current stage 2, so the kernel gives R the value +.
const R = refl(1, "B", "+", P, 1);
const Q = [flip(R)];
assert.equal(e.evaluate(Q).localStatus("B", R), "Grounded");
// Whether the ground program that the oracle builds by item 14's table holds the flip instance
// rec(B, -, R) <- rec(B, +, ~R). The oracle gives R no value (reading-no-theorem-reflection-values); a value would only add rules.
const hasFlipInstance = (observations: readonly PiObservation[]): boolean => {
  const g = evaluatePi({ boundaries: b, observations, queries: Q }).groundProgram();
  const head = g.atoms.indexOf(`rec(B, -, ${itemKey(R)})`);
  const premise = g.atoms.indexOf(`rec(B, +, ${itemKey(flip(R))})`);
  assert.ok(head >= 0 && premise >= 0);
  return g.rules.some((r) => r.head === head && r.pos.length === 1 && r.pos[0] === premise);
};
const sigma: PiObservation[] = [
  { boundary: "B", polarity: "+", item: P },
  { boundary: "B", polarity: "+", item: C },
];
// Π(Σ): R and ~R lie above U(Σ, ∅), so the instance is a rule.
assert.equal(hasFlipInstance(sigma), true);
// Π(Σ'), with the value of R as the base observation +R: R lies in U(Σ', ∅) and ~R does not, so
// the instance is dropped, and Π(Σ) with its reflection values is not Π(Σ').
assert.equal(hasFlipInstance([...sigma, { boundary: "B", polarity: "+", item: R }]), false);
```

#### repro-query-undeclared-boundary

**A query that names an undeclared boundary reads `Open` in the kernel and is refused by the oracle**

At commit `2b8d61d`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, equiv, forall, refl } from "./src/syntax.ts";
import { evaluatePi } from "./test/oracle/pi-sigma.ts";

const b = new BoundarySystem();
b.defineBoundary("X", { handles: [{ id: "b", criterion: "I_X", kind: "structural" }] });
const e = new InquiryEngine(b);
const P = (x: string) => atom("P", [{ role: "r", handle: x }]);
e.observePositive("X", P("b"), "wp");
const observations = [{ boundary: "X", polarity: "+" as const, item: P("b") }];
const oracle = (q: ReturnType<typeof atom>) => evaluatePi({ boundaries: b, observations, queries: [q] });
// No boundary Nowhere is declared. A congruence on it reads Open in the kernel; the oracle throws
// from handlesOf, and Lean's checkPi returns .error (.itemBoundary "Nowhere") (Item.needsBoundary).
for (const q of [equiv("Nowhere", "b", "b"), equiv("Nowhere", "b", "c")]) {
  assert.equal(e.evaluate([q]).localStatus("X", q), "Open");
  assert.throws(() => oracle(q), /Unknown boundary "Nowhere"/);
}
// A reflection on Nowhere, or one whose judgment quantifies over it, reads Open in the kernel and
// passes the oracle; Item.needsBoundary does not look at a reflection either.
for (const q of [refl(1, "Nowhere", "+", P("b"), 0), refl(1, "X", "+", forall("x", "Nowhere", P("x")), 0)]) {
  assert.equal(e.evaluate([q]).localStatus("X", q), "Open");
  assert.doesNotThrow(() => oracle(q));
}
```

#### repro-refinement-stays-in-collision

**An admitted refinement leaves a universal in `Collision`, which the premise of MT-7 allows**

At commit `198f4e6`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "Habitat"],
  handles: [
    { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
  ],
});
b.defineBoundary("Swan_NonAU", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
const white = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const habitat = (h: string) => atom("Habitat", [{ role: "subject", handle: h }, { role: "region", handle: "Australia" }]);
const allWhite = forall("x", "Swan", white("x"));
const auth = (h: string) => ({ handle: h, criterion: "I_Swan(cygnus)" });
const e = new InquiryEngine(b);
e.observePositive("Swan", allWhite, "w_gen_swan");
e.observeNegative("Swan", white("swan_402"), "obs_tue", auth("swan_402"));
e.observeNegative("Swan", habitat("swan_101"), "obs_eu_habitat", auth("swan_101"));
e.observePositive("Swan", habitat("swan_402"), "obs_402_au_habitat", auth("swan_402"));
const status = () => e.evaluate([allWhite]).localStatus("Swan", allWhite);
// The counterexample collides with the observed universal, as the premise of MT-7 allows.
assert.equal(status(), "Collision");
const r = e.refineBoundary({ fromBoundary: "Swan", toBoundary: "Swan_NonAU", originalUniversal: allWhite, targetRelation: "White", criterionItem: flip(habitat("x")) });
assert.equal(r.ok, true);
// The earlier (1) said the universal "remains Excluded"; it stays in Collision.
assert.equal(status(), "Collision");
```

#### repro-later-observe-collides

**A later `Observe⁺` of the universal puts a refined slot in `Collision`, with nothing retracted**

At commit `198f4e6`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "Habitat"],
  handles: [
    { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
  ],
});
b.defineBoundary("Swan_NonAU", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
const white = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const habitat = (h: string) => atom("Habitat", [{ role: "subject", handle: h }, { role: "region", handle: "Australia" }]);
const allWhite = forall("x", "Swan", white("x"));
const auth = (h: string) => ({ handle: h, criterion: "I_Swan(cygnus)" });
const e = new InquiryEngine(b);
e.observeNegative("Swan", white("swan_402"), "obs_tue", auth("swan_402"));
e.observeNegative("Swan", habitat("swan_101"), "obs_eu_habitat", auth("swan_101"));
e.observePositive("Swan", habitat("swan_402"), "obs_402_au_habitat", auth("swan_402"));
const status = () => e.evaluate([allWhite]).localStatus("Swan", allWhite);
assert.equal(status(), "Excluded");
const r = e.refineBoundary({ fromBoundary: "Swan", toBoundary: "Swan_NonAU", originalUniversal: allWhite, targetRelation: "White", criterionItem: flip(habitat("x")) });
assert.equal(r.ok, true);
assert.equal(status(), "Excluded");
// A later observation of the universal; the counterexample obs_tue is not retracted.
e.observePositive("Swan", allWhite, "w_gen_swan_later");
assert.equal(status(), "Collision");
```

#### repro-derived-counterexample-vanishes

**A derived counterexample disappears after an admitted refinement, with nothing retracted**

At commit `198f4e6`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "Black", "Habitat"],
  handles: [
    { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
  ],
});
b.defineBoundary("Swan_NonAU", { parents: ["Swan"], handleFilter: (h) => h.id !== "swan_402" });
const white = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const black = (h: string) => atom("Black", [{ role: "subject", handle: h }]);
const habitat = (h: string) => atom("Habitat", [{ role: "subject", handle: h }, { role: "region", handle: "Australia" }]);
const allWhite = forall("x", "Swan", white("x"));
const auth = (h: string) => ({ handle: h, criterion: "I_Swan(cygnus)" });
const e = new InquiryEngine(b);
e.addIncompatibility("Swan", black("swan_402"), white("swan_402"), "inc_black_white");
e.observePositive("Swan", black("swan_402"), "obs_black", auth("swan_402"));
e.observeNegative("Swan", habitat("swan_101"), "obs_eu_habitat", auth("swan_101"));
e.observePositive("Swan", habitat("swan_402"), "obs_402_au_habitat", auth("swan_402"));
const before = e.evaluate([allWhite]);
// The counterexample -White(swan_402) is Live, derived from +Black(swan_402) by the incompatibility.
assert.equal(before.isLive("Swan", "-", white("swan_402")), true);
assert.equal(before.localStatus("Swan", allWhite), "Excluded");
const r = e.refineBoundary({ fromBoundary: "Swan", toBoundary: "Swan_NonAU", originalUniversal: allWhite, targetRelation: "White", criterionItem: flip(habitat("x")) });
assert.equal(r.ok, true);
// A later observation quarantines +Black(swan_402); nothing is retracted, yet the refutation is gone.
e.observeNegative("Swan", black("swan_402"), "obs_not_black", auth("swan_402"));
assert.equal(e.evaluate([allWhite]).localStatus("Swan", allWhite), "Open");
```

#### repro-refinement-keeps-counterexample

**An admitted refinement keeps the counterexample, against which its criterion was never tested**

At commit `198f4e6`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, flip, forall } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("Swan", {
  nativeRelations: ["White", "IsRegion"],
  handles: [
    { id: "swan_402", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "swan_101", criterion: "I_Swan(cygnus)", kind: "contingent" },
    { id: "Australia", criterion: "I_Region(AU)", kind: "structural" },
  ],
});
b.defineBoundary("Swan_NoRegion", { parents: ["Swan"], handleFilter: (h) => h.id !== "Australia" });
const white = (h: string) => atom("White", [{ role: "subject", handle: h }]);
const isRegion = (h: string) => atom("IsRegion", [{ role: "subject", handle: h }]);
const allWhite = forall("x", "Swan", white("x"));
const e = new InquiryEngine(b);
e.observeNegative("Swan", white("swan_402"), "obs_tue", { handle: "swan_402", criterion: "I_Swan(cygnus)" });
e.observePositive("Swan", isRegion("Australia"), "obs_au_region");
assert.equal(e.evaluate([allWhite]).localStatus("Swan", allWhite), "Excluded");
// δ = ~IsRegion(x) excises only the structural handle Australia, which carries Live -δ.
const r = e.refineBoundary({ fromBoundary: "Swan", toBoundary: "Swan_NoRegion", originalUniversal: allWhite, targetRelation: "White", criterionItem: flip(isRegion("x")) });
assert.equal(r.ok, true);
// The counterexample swan_402 is kept, and δ(swan_402) was never tested; the earlier (5) said such a
// criterion is refused. The universal on the refined boundary stays Excluded, so nothing is immunized.
assert.deepEqual(e.boundaries.handlesOf("Swan_NoRegion").map((h) => h.id), ["swan_402", "swan_101"]);
const delta402 = flip(isRegion("swan_402"));
const snap = e.evaluate([delta402]);
assert.equal(snap.isLive("Swan", "+", delta402) || snap.isLive("Swan", "-", delta402), false);
const allWhiteRest = forall("x", "Swan_NoRegion", white("x"));
assert.equal(e.evaluate([allWhiteRest]).localStatus("Swan_NoRegion", allWhiteRest), "Excluded");
```

#### repro-liar-through-reflection

**A Liar through a reflection meets the earlier (1) and (2) of MT-2, and only the level of `Y` refuses it**

At commit `fcbe945`.

```ts
import assert from "node:assert/strict";
import { checkRecursiveDefinitionSystem, ref, refl } from "./src/syntax.ts";

// G1: X(1) := Refl_0(B ⊩⁻ Y), Y(0) := X. The one reflection reads Y at level 0 inside X at level 1
// (0 ≤ 0 < 1), and neither edge is contravariant, so the earlier (1) and (2) hold. Yet it is a Liar:
// X is refuted at B exactly when Y, which is X, has no negative witness at B.
const r = checkRecursiveDefinitionSystem([
  { name: "X", level: 1, body: refl(0, "B", "-", ref("Y")) },
  { name: "Y", level: 0, body: ref("X") },
]);
// The kernel refuses it only by CORE-3's level stratification across every referenced definition.
assert.equal(r.ok, false);
assert.equal(r.ok ? "" : r.reason, 'Definition "Y" declared level 0 is below required body level 1.');
```

#### repro-kernel-flags-every-flip

**The kernel flags every polarity flip on a cycle, and the domain constraint of an existential**

At commit `fcbe945`.

```ts
import assert from "node:assert/strict";
import { atom, checkRecursiveDefinitionSystem, exists, flip, or, ref, type Item } from "./src/syntax.ts";

const verdict = (body: Item): string => {
  const r = checkRecursiveDefinitionSystem([{ name: "K", level: 0, body }]);
  return r.ok ? "ok" : r.violation;
};
// The earlier (2) flagged only a flip "that feeds a conditional or negative position"; the kernel
// flags every flip on a cycle.
assert.equal(verdict(flip(flip(ref("K")))), "polarity-flip");
assert.equal(verdict(or(atom("A"), flip(ref("K")))), "polarity-flip");
// CORE-3 flagged only a universal quantifier's domain; the kernel flags an existential's as well.
assert.equal(verdict(exists("y", "B", atom("MoonIsCheese"), ref("K"))), "boundary-promotion");
```

#### repro-min-level-reads-zero

**`minLevel` reads a definition of the system at level 0**

At commit `06ae9f1`.

```ts
import assert from "node:assert/strict";
import { atom, checkRecursiveDefinitionSystem, ref } from "./src/syntax.ts";

// K reads A, a definition of the system at level 5, yet minLevel reads A with the external levels
// alone, where A has none, and counts it 0.
assert.deepEqual(
  checkRecursiveDefinitionSystem([
    { name: "A", level: 5, body: atom("A0") },
    { name: "K", level: 5, body: ref("A") },
  ]),
  { ok: true, minLevel: 0 },
);
// The same body reports 5 when A is an external name of level 5.
assert.deepEqual(
  checkRecursiveDefinitionSystem([{ name: "K", level: 5, body: ref("A") }], new Map([["A", 5]])),
  { ok: true, minLevel: 5 },
);
```

#### repro-stageless-reflection-status

**An observed stage-less reflection or recursive reference takes the status of its record**

At commit `06ae9f1`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, ref, refl } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
const stageless = refl(0, "B", "+", atom("A"));
const recursive = ref("K");
const e = new InquiryEngine(b);
// With no record of them, both are Open, as CORE-3 says.
const before = e.evaluate([stageless, recursive]);
assert.equal(before.localStatus("B", stageless), "Open");
assert.equal(before.localStatus("B", recursive), "Open");
// Observed, each takes the status of its record, as any other item does.
e.observePositive("B", stageless, "w_s");
e.observeNegative("B", recursive, "w_k");
const after = e.evaluate([stageless, recursive]);
assert.equal(after.localStatus("B", stageless), "Grounded");
assert.equal(after.localStatus("B", recursive), "Excluded");
```

#### repro-admission-throws

**Admission throws on a verified derivation that recording a theorem refuses**

At commit `53d8723`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, bottom, implies } from "./src/syntax.ts";

const S = atom("S");
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b, { monotoneOnly: true });
e.observePositive("B", implies(implies(S, S), bottom()), "w");
assert.equal(e.evaluate([implies(S, S)]).isCollisionFree(), true);
const tautology = {
  kind: "implies-intro",
  boundary: "B",
  assumptionId: "a",
  antecedent: S,
  body: { kind: "assume", assumptionId: "a", boundary: "B" },
} as const;
// UL-Minimal verifies B ⊩⁺ ⊥ by →E on the closed S → S, and admission throws recordTheorem's error.
const closedBottom = {
  kind: "implies-elim",
  premise: tautology,
  conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(implies(S, S), bottom()) },
} as const;
const verified = verifyDerivation(e, closedBottom, "UL-Minimal");
assert.equal(verified.ok && verified.item.kind, "bottom");
assert.throws(() => admitVerifiedDerivation(e, closedBottom, "t_bot", "UL-Minimal"), /Unsatisfiable item "⊥" admits no positive witness on non-empty boundary "B"/);
// So does a second admission under an identifier already used.
assert.equal(admitVerifiedDerivation(e, tautology, "t1").ok, true);
assert.throws(() => admitVerifiedDerivation(e, tautology, "t1"), /Theorem identifier "t1" is already used in this inquiry/);
```

#### repro-retract-state-all-live

**A state with a `Retract` has `No-Gluts`, and every present record in it is `Live`**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, implies } from "./src/syntax.ts";

const [P, Q, S] = [atom("P"), atom("Q"), atom("S")];
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b); // not monotoneOnly, so Retract is allowed
e.observePositive("B", P, "w_p");
e.observePositive("B", implies(P, Q), "w_pq");
e.observeNegative("B", S, "w_s");
e.retract("w_p");
e.observePositive("B", P, "w_p2");
const snap = e.evaluate();
assert.equal(snap.isCollisionFree(), true);
for (const boundary of b.nonEmptyBoundaries()) {
  for (const item of snap.universe()) {
    for (const polarity of ["+", "-"] as const) {
      assert.ok([null, "Live"].includes(snap.authorityOf(boundary, polarity, item)));
    }
  }
}
assert.equal(snap.authorityOf("B", "+", Q), "Live"); // the conclusion of the Scoped Cut
// The checker's UL-Minimal mode keeps CORE-13's closure conditions, monotone growth among them.
const ground = { kind: "live-ground", boundary: "B", polarity: "+", item: Q } as const;
const r = verifyDerivation(e, ground, "UL-Minimal");
assert.equal(r.ok ? "accepted" : r.violation, "mode-precondition");
```

#### repro-cut-needs-known-overlap

**Under `No-Gluts`, a Cut still needs its two boundaries known to overlap**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, implies } from "./src/syntax.ts";

const [P, Q] = [atom("P"), atom("Q")];
const b = new BoundarySystem();
for (const id of ["L", "M", "N", "K"]) b.defineBoundary(id);
b.declareDisjoint("L", "M");
b.defineBoundary("LK", { parents: ["L", "K"] });
b.defineMeet("L", "K", "LK");
const e = new InquiryEngine(b, { monotoneOnly: true });
e.observePositive("L", P, "w_p");
for (const other of ["M", "N", "K"]) e.observePositive(other, implies(P, Q), `w_pq_${other}`);
assert.equal(e.evaluate().isCollisionFree(), true);
const cut = (other: string) => {
  const r = verifyDerivation(e, {
    kind: "implies-elim",
    premise: { kind: "live-ground", boundary: "L", polarity: "+", item: P },
    conditional: { kind: "live-ground", boundary: other, polarity: "+", item: implies(P, Q) },
  }, "UL-Minimal");
  return r.ok ? r.boundary : r.violation;
};
assert.equal(cut("M"), "disjoint-meet");
assert.equal(cut("N"), "unknown-meet");
assert.equal(cut("K"), "LK");
```

#### repro-refl-intro-excluded-middle

**`refl-intro` decides a reflection, so `UL-Minimal` derives `R ∨ ~R` and `((R → ⊥) → ⊥) → R`**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, bottom, flip, implies, refl } from "./src/syntax.ts";

const [P, S] = [atom("P"), atom("S")];
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b, { monotoneOnly: true });
e.observePositive("B", S, "w_s");
e.observePositive("B", atom("Tick"), "w_t");
const no = refl(0, "B", "+", S, 0); // S had no record at Σ0: refl-intro gives -R
const yes = refl(0, "B", "+", S, 1); // S was Live at Σ1: refl-intro gives +R
const accepted = (proof: Parameters<typeof verifyDerivation>[1]) => verifyDerivation(e, proof, "UL-Minimal").ok;
assert.ok(accepted({ kind: "or-intro", side: "right", other: no, witness: { kind: "flip-intro", inner: { kind: "refl-intro", boundary: "B", reflItem: no } } }));
assert.ok(accepted({ kind: "or-intro", side: "left", other: flip(yes), witness: { kind: "refl-intro", boundary: "B", reflItem: yes } }));
assert.ok(accepted({ kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: implies(implies(yes, bottom()), bottom()), body: { kind: "refl-intro", boundary: "B", reflItem: yes } }));
// And P ∨ ~P from a Live ground +P, which names P.
e.observePositive("B", P, "w_p");
assert.ok(accepted({ kind: "or-intro", side: "left", other: flip(P), witness: { kind: "live-ground", boundary: "B", polarity: "+", item: P } }));
```

#### repro-strong-negation-is-flip

**`~` flips the polarity of a judgment, with no rule for the exclusion of a compound**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { and, atom, flip } from "./src/syntax.ts";

const [P, Q, S] = [atom("P"), atom("Q"), atom("S")];
const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b, { monotoneOnly: true });
e.observePositive("B", S, "w_s");
const h = { kind: "assume", assumptionId: "h", boundary: "B" } as const;
const verdict = (proof: Parameters<typeof verifyDerivation>[1]) => {
  const r = verifyDerivation(e, proof, "UL-Minimal");
  return r.ok ? "accepted" : r.violation;
};
// Under +~P the checker reaches -P (flip-elim) and back (flip-intro), and has no rule from -P to -(P ∧ Q).
assert.equal(verdict({ kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: flip(P), body: { kind: "flip-intro", inner: { kind: "flip-elim", inner: h } } }), "accepted");
assert.equal(verdict({ kind: "implies-intro", boundary: "B", assumptionId: "h", antecedent: flip(P), body: { kind: "flip-intro", inner: { kind: "and-elim", side: "left", pair: { kind: "flip-elim", inner: h } } } }), "type-mismatch");
// With a ground -P, Π(Σ) excludes P ∧ Q, and the checker may cite that Live ground.
e.observeNegative("B", P, "w_np");
assert.equal(verdict({ kind: "flip-intro", inner: { kind: "live-ground", boundary: "B", polarity: "-", item: and(P, Q) } }), "accepted");
```

#### repro-closed-bottom-under-no-gluts

**Under `No-Gluts` the checker derives a closed `B ⊩⁺ ⊥`, which `⊥E` explodes, and admission keeps `No-Gluts` only for what it refuses**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, bottom, implies } from "./src/syntax.ts";

const S = atom("S");
const engine = () => {
  const b = new BoundarySystem();
  b.defineBoundary("B");
  return new InquiryEngine(b, { monotoneOnly: true });
};
const tautology = { kind: "implies-intro", boundary: "B", assumptionId: "a", antecedent: S, body: { kind: "assume", assumptionId: "a", boundary: "B" } } as const;
const verdict = (r: ReturnType<typeof verifyDerivation>) => (r.ok ? `${r.polarity}${r.item.kind}` : r.violation);
// Only +((S → S) → ⊥) is observed: No-Gluts holds and no record +⊥ is present.
const e = engine();
e.observePositive("B", implies(implies(S, S), bottom()), "w_k");
const snap = e.evaluate([implies(S, S)]);
assert.equal(snap.isCollisionFree(), true);
assert.equal(snap.hasRecord("B", "+", bottom()), false);
const closedBottom = {
  kind: "implies-elim",
  premise: tautology,
  conditional: { kind: "live-ground", boundary: "B", polarity: "+", item: implies(implies(S, S), bottom()) },
} as const;
const explosion = { kind: "ex-falso-bottom", bottomProof: closedBottom, target: atom("MoonIsCheese") } as const;
assert.equal(verdict(verifyDerivation(e, closedBottom, "UL-Minimal")), "+bottom");
assert.equal(verdict(verifyDerivation(e, explosion, "UL-Intuitionistic")), "+atom");
assert.equal(verdict(admitVerifiedDerivation(e, explosion, "t_boom", "UL-Intuitionistic")), "mode-only-rule");
assert.equal(verdict(admitVerifiedDerivation(e, closedBottom, "t_bot", "UL-Minimal")), "unrecordable-theorem");
// UL-Minimal is not closed under admission: with -(S → S) observed, it admits +(S → S).
const e2 = engine();
e2.observeNegative("B", implies(S, S), "w_n");
assert.equal(e2.evaluate().isCollisionFree(), true);
assert.equal(verdict(admitVerifiedDerivation(e2, tautology, "t_taut", "UL-Minimal")), "+implies");
assert.equal(e2.evaluate().isCollisionFree(), false);
assert.equal(verdict(verifyDerivation(e2, tautology, "UL-Minimal")), "mode-precondition");
```

#### repro-ex-falso-separates-minimal

**`⊥E` separates `UL-Minimal` from `UL-Intuitionistic`**

At commit `a751dfa`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { admitVerifiedDerivation, verifyDerivation } from "./src/deduction.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, bottom } from "./src/syntax.ts";

const b = new BoundarySystem();
b.defineBoundary("B");
const e = new InquiryEngine(b, { monotoneOnly: true }); // no ground names MoonIsCheese
const exFalso = {
  kind: "implies-intro",
  boundary: "B",
  assumptionId: "a",
  antecedent: bottom(),
  body: { kind: "ex-falso-bottom", bottomProof: { kind: "assume", assumptionId: "a", boundary: "B" }, target: atom("MoonIsCheese") },
} as const;
const verdict = (r: ReturnType<typeof verifyDerivation>) => (r.ok ? "accepted" : r.violation);
assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Minimal")), "ex-falso-disallowed");
assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Core")), "ex-falso-disallowed");
assert.equal(verdict(verifyDerivation(e, exFalso, "UL-Intuitionistic")), "accepted");
assert.equal(verdict(admitVerifiedDerivation(e, exFalso, "t_efq", "UL-Intuitionistic")), "mode-only-rule");
```

#### repro-observing-queried-item

**Observing an item that was only queried removes the `∀E` instance that gave it, so MT-4 (3) fails over `U(Σ₀, Q)`**

At commit `8244fde`.

```ts
import assert from "node:assert/strict";
import { BoundarySystem } from "./src/boundary.ts";
import { InquiryEngine } from "./src/engine.ts";
import { atom, forall, itemKey, or } from "./src/syntax.ts";
import { evaluatePi, type PiObservation } from "./test/oracle/pi-sigma.ts";

const h = { id: "h", criterion: "I(h)", kind: "structural" } as const;
const unary = (relation: string) => (x: string) => atom(relation, [{ role: "arg", handle: x }]);
const [P, R, D] = [unary("P"), unary("R"), unary("D")];
const ALL = forall("x", "b", or(P("x"), R("x")), D("x")); // ∀(x : b ⊓ [D(x)]) (P(x) ∨ R(x)), only queried
const W = or(P("h"), R("h"));
const base: PiObservation[] = [
  { boundary: "c1", polarity: "+", item: P("h") },
  { boundary: "c2", polarity: "-", item: D("h") }, // shuts the only instance on c2: the universal holds vacuously
  { boundary: "B1", polarity: "+", item: D("h") },
];
const build = (extra: PiObservation[]) => {
  const b = new BoundarySystem();
  b.defineBoundary("b", { handles: [h] });
  b.defineBoundary("B1", { parents: ["b"] });
  b.defineBoundary("c1", { parents: ["B1"] });
  b.defineBoundary("c2", { parents: ["b"] }); // its overlap with B1 is unknown
  b.declareDisjoint("c1", "c2");
  b.defineBoundary("B2", { handles: [h] });
  b.declareDisjoint("b", "B2");
  b.registerCover("b", ["c1", "c2"]);
  const e = new InquiryEngine(b);
  const observations = [...base, ...extra];
  observations.forEach((o, i) =>
    o.polarity === "+" ? e.observePositive(o.boundary, o.item, `w${i}`) : e.observeNegative(o.boundary, o.item, `w${i}`),
  );
  e.closeDomain("b");
  return { b, e, observations };
};
const s0 = build([]);
const s1 = build([{ boundary: "B2", polarity: "-", item: W }]); // Σ₁ adds −W on B2, disjoint from b
assert.equal(s0.b.judgeCover("b", ["c1", "c2"]).kind, "valid");
const tracked = (s: typeof s0) => s.e.evaluate().universe().some((i) => itemKey(i) === itemKey(W));
assert.equal(tracked(s0), false); // W lies in U(Σ₀, Q) only
assert.equal(tracked(s1), true); // and in U(Σ₁, ∅)
const q0 = s0.e.evaluate([ALL]);
const q1 = s1.e.evaluate([ALL]);
assert.ok(q0.isCollisionFree() && q1.isCollisionFree());
assert.equal(q0.authorityOf("B1", "+", W), "Live"); // glued over {c1, c2}, inherited by B1, then ∀E
assert.equal(q1.authorityOf("B1", "+", W), null); // that ∀E now concludes in U(Σ₁, ∅) from a queried premise
assert.equal(q1.localStatus("B1", W), "Open");
for (const [s, q] of [[s0, q0], [s1, q1]] as const) {
  const model = evaluatePi({ boundaries: s.b, observations: s.observations, closedDomains: ["b"], queries: [ALL] });
  const row = model.rows.find((r) => r.boundary === "B1" && itemKey(r.item) === itemKey(W));
  assert.ok(row);
  assert.equal(row.authority["+"], q.authorityOf("B1", "+", W)); // the oracle reads it as the kernel does
}
```

## 8. Verification Process

The entries below record how the kernel is verified beyond `npm run verify`. `mutation-triage-and-sharding` was decided by the maintainer on 2026-11-29 and closed as `done` the same day, once the mutation workflow, its scripts and the README carried it; the maintainer amended it the same day with precise equivalence comments and the removal of redundant code, and again with the diff gate on pull requests that its rule (5) had deferred, which [`governance-pr-flow`](design-review.md#governance-pr-flow) makes a required check; it stays `done`. Its rule (6) also records a behavior of Stryker 10 found during the survivor triage of the same day: a disable comment over the message of a `throw` adds a mutant. `milestone-v1-evidence` was decided by the maintainer on 2026-11-30 and closed as `done` on 2026-12-07, in the pull request that releases `v1.0.0`.

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `mutation-triage-and-sharding` | **The kernel mutation run is slow and uneven, and its survivors carry no rule.** The first full run (run 46152888231, commit `3e9b0df`) split `src/` into five shards by file and line range, which took 33 to 164 minutes each: every mutant ran the whole suite with the test files in parallel while four mutants ran at once, and each of its 70 timeouts waited out a fixed 120 s beside 1.5 times the dry run. The range that split `engine.ts` at line 1150 cut a block in two, so neither shard tested that block's `BlockStatement` mutant: the run tested 5,647 of the 5,648 mutants and said nothing of the missing one. Its 1,885 survivors came with no rule for what a survivor needs, and no run could be limited to what changed since a release. [`audit-evidence-label-integrity`](design-review.md#audit-evidence-label-integrity) settled only that the score is reported, not gated. | **Decided (Norman, 2026-11-29).** This extends [`audit-evidence-label-integrity`](design-review.md#audit-evidence-label-integrity): the mutation score stays a reported metric, not a gate, and survivors never fail a run. (1) *Sharding.* A plan job lists every mutant with Stryker's own instrumenter, times the test command without a mutant, run four times at once as a shard runs its mutants, and runs as many shards as that time needs if no test caught any mutant, at 30 minutes of mutants each and at most 16 (GitHub's free plan runs 20 jobs at once, and other runs may need some). It deals the mutants in pieces, in source order, each to the shard with the fewest mutants so far, so that each shard's count stays near the mean and every region of the kernel is spread over the shards. A piece is every mutant within one syntax node, at most 16, selected by an exact `line:column` range, or, for a node with more mutants within it, that node's own mutants, with a Stryker ignorer leaving what lies within the node and was dealt to another shard. The plan instruments each shard's share as the shard will and fails unless every mutant of the scope lies in exactly one shard; the report job fails when a shard fails or when the shards' reports do not hold the plan's mutants exactly once. (2) *Scopes.* A dispatch takes `full`, every mutant of `src/`; `diff`, the mutants that span a line of `src/` changed since a base, by default the latest `v*` tag; or `list`, the mutants within Stryker `mutate` patterns, to rerun part of the kernel after a change of tests alone. (3) *Speed and timeouts.* Each mutant's test files run one at a time, the slowest last, stopping at the first that fails, each in a `node --test` process whose test runner runs the file itself (`--test-isolation=none`); no fuzz or differential iteration count is lowered for speed. A test that runs past 15 s fails (`--test-timeout`), and a file whose process runs past 30 s is killed and fails, since `node:test` cannot stop a test stuck in synchronous code; so a mutant that loops without end fails a test, with the test or file named, and counts as `Killed`. With four mutants at once on GitHub's runners, the slowest test took up to 3.5 s and the slowest file, `differential`, up to 7.2 s (0.8 s and 1.6 s alone), and a shard's runner may be twice as slow as the plan's: each bound is over four times the slowest seen, where bounds of 5 s and 10 s stopped 16 mutants that no test catches (run 46180440523). With the bounds, run 46182219082 turned all 68 timeouts of run 46176989717, on the same tests, into failed tests, 67 of them by the file bound, and left every other outcome as it was. The plan job reports the slowest test and file with four at once and warns when either has less than twice its time to spare. A mutant's Stryker timeout is 1.5 times the dry run plus 40 s, where the fixed part was 120 s, so that a test stuck in the last file is stopped before it; a `Timeout`, a mutant still running then, is reported apart from `Killed` and never counted as caught. (4) *Triage.* Every surviving mutant is either killed by a test or ignored, one by one, with a written reason, by a `// Stryker disable next-line <Mutator>: <reason>` comment in `src/` that names one mutator. `all`, a disable that runs to a `restore` or the end of the file, `excludedMutations` and any global ignorer are refused: the plan fails on them. These comments land in commits of their own, apart from commits that change code. The report counts `Survived` plus `NoCoverage` as unexplained survivors, `Ignored` excluded, and `Timeout` apart, by file and in all, and a `diff` run lists each unexplained survivor and each `Timeout` with its file, line, mutator and replacement. (5) *Release rule.* Before a `v*` tag, a `diff` run from the previous tag must report no unexplained survivor and no `Timeout`: each is killed by a test or, where no test can tell it from the original, ignored by a disable comment that gives its reason. The rule applies from the first release after v0.3.0. v0.3.0 was checked by hand, against the lines its fixes changed in run 46152888231 and the tests that branch `test/deduction-rule-table` adds; the v0.3.0 tag carries this pipeline. A diff gate on pull requests is deferred to phase 2, when changes go through pull requests. **Amended (Norman, 2026-11-29).** (6) *Precise equivalence comments.* A `// Stryker disable next-line` comment ignores every mutant of its mutator that starts on the line where the node its comment leads starts, so it may stand only where every mutant of that mutator on that line is equivalent; and it reaches only a line that starts a node of its own, which neither `} catch {` nor a link of a method chain does. Where it cannot single out the mutant, a `` // mutation-equivalent next-line <Mutator> `<original>` -> `<replacement>`: <reason> `` comment names it: the mutants of that mutator that start on the first line of code below the comment (such comments stack) and replace the source text `<original>` with `<replacement>`, each written as a code span and compared with its whitespace normalized. The original is required: a logical expression and its leftmost operand start at one position and take the same replacement, and one line may hold several string literals that all become `""`. A Stryker comment can also add a mutant: Stryker 10's `CallExpression` mutator replaces a statement that only throws or calls with `;` only where no other mutant of the statement remains, and it counts only the mutants no Stryker comment ignores, so a `// Stryker disable next-line` comment over the message of a `throw new Error(...)`, often its only other mutant, brings in a new mutant that removes the `throw`; such a message takes a precise comment, which leaves Stryker's own mutants as they are. The plan fails on such a comment that does not read so, and on one that names no mutant, so that a stale comment cannot stay. A Stryker ignorer decides by node, not by mutant, so the plan and the report apply these comments rather than Stryker: the shards run the mutants they name as any other, and the report counts each that survives as `Ignored`, with the reason `mutation-equivalent: <reason>`, where Stryker's own report counts it as `Survived`. When a test kills one of them, or it times out, the report fails: the evidence refutes the comment's reason. This does not let a survivor fail a run; what fails is a reason that no longer holds, and every run checks it again. (7) *Redundant code.* A condition or branch that earlier code of the same function already guarantees may be removed instead of ignored, in a `feat:` commit that says, for each, which earlier line guarantees it and why behavior is unchanged; code that exists only to narrow a type may be rewritten so that it leaves no equivalent mutant, where behavior is unchanged, and otherwise stays with a precise equivalence comment. A guard that rests on another module's behavior stays, with a precise equivalence comment, and so does a check of a proof's runtime shape: a proof is external input, which may come from JSON and need not have its declared types. (8) *Scope of equivalence.* Whether a mutant is equivalent is judged over the inputs the kernel API declares by its TypeScript types, the whole of the proof checker's contract (Norman, 2026-11-29): a mutant that only an input outside those types can tell from the original, such as a JSON `null` where a field is optional, still counts as equivalent, provided its comment's reason states that premise. Checking the shape of a proof at the API's entry is a change of its own, for when proofs are read from outside TypeScript. *Rejected* by the amendment: a Stryker ignorer for these comments (it cannot tell `x → true` from `x → false`, which mutate one node); matching by line, mutator and replacement alone (the cases above); reformatting code so that a Stryker comment reaches a line (a code change made for the tool). *Permits*: a full run within about half an hour (run 46183492834 took 25 minutes, where run 46152888231's slowest shard took 164); a release check that tests only what changed; a reviewer to read, beside its line, why an ignored mutant cannot be told from the original. *Excludes*: a mutant tested twice or not at all without the run failing; a survivor dismissed without a recorded reason; a timeout read as proof that a test caught the mutant; a mutant that loops without end left as a `Timeout` rather than a failed test. *Rejected*: shards by file or by fixed line ranges (uneven, and a range that cuts a node loses its mutants); dealing ranges alone (a range takes everything within a node, so a function body's `BlockStatement` mutant ties the whole function to one shard: one piece of `deduction.ts` held 1,143 of its 1,380 mutants); dealing large pieces whole (run 46172125302 dealt `evaluatePi`'s 1,180 mutants to one of four shards, which ran 54 minutes against 36 to 40 for the others, while run 46176989717, dealt in pieces of 16, ran its eight shards in 14 to 25 minutes, the spread following their runners' speed); sizing shards from one run of the tests alone (four mutants at once take longer each, so run 46172125302's shards ran 36 minutes or more against a plan of 30); `node --test`'s `--test-timeout` alone (it cannot stop a test stuck in synchronous code, as a mutant's endless loop is: a probe of one ran until it was killed from outside); bounds close to the tests' own times (they stop slow but finishing tests under load and count mutants caught that no test catches); `excludedMutations` or a global ignorer for equivalent mutants (it hides them from the review that a comment beside the line keeps); fewer fuzz or differential iterations (it weakens what the score measures); per-test coverage to skip tests (the command runner has none, and changing runners is a larger step); gating on the score (contradicts `audit-evidence-label-integrity`). **Amended (Norman, 2026-11-29).** (9) *Diff gate on pull requests.* The gate that rule (5) deferred to phase 2 runs on every pull request, `.github/workflows/mutation-gate.yml`, and reports the check `mutation gate`, which [`governance-pr-flow`](design-review.md#governance-pr-flow) makes a required check of `main`. It runs the `diff` scope on the lines of `src/` the pull request changes, from the merge base of the base branch and the merge commit GitHub makes of the pull request, which is the base commit the merge was made on; the plan, the shard count and the shards are those of a dispatched run (the workflow calls `.github/workflows/mutation.yml`), and the report, given `--gate`, fails on an unexplained survivor or a `Timeout`, as the release rule (5) does for the diff since the previous tag. A dispatched run still only reports them, and the score stays a reported metric: what the gate refuses is a survivor without a written reason and a timeout read as caught, never a score below a threshold. The gate's summary lists each mutant of the diff that a comment ignores, with the comment's reason, since those reasons now pass a pull request that no code owner reviews. A pull request that changes no line of `src/` holds no mutant and passes. *Rejected*: gating only before a tag (an unexplained survivor would stand on `main` until the release and meet a reviewer far from its change); a gate workflow of its own beside `mutation.yml` (two copies of the plan, shards and report would drift apart). **Amended (Norman, 2026-11-29).** (10) *Stryker starts on every run.* The plan job starts Stryker once with `--dryRunOnly` after the tests pass without it, whatever the scope holds: the dry run instruments `src/`, builds Stryker's sandbox and runs the tests in it once, and runs no mutant. When it fails, the run fails, and both the step and the report job say that Stryker itself cannot start, so a change that leaves Stryker unable to start, such as a dependency update, fails the gate of its own pull request, one that changes no line of `src/` included. It costs one more run of the tests, in Stryker's sandbox. The rule was found when `d63fdf8`, a Dependabot update, moved `typescript` to `^7.0.2`: Stryker 10.1.1 rewrites the sandbox's `tsconfig.json` with `ts.parseConfigFileTextToJson`, which TypeScript 7 removed, so every shard failed before its first mutant. The update's own gate ran no shard, since it changed no line of `src/`, and passed; the next pull request to change `src/` met the failure. *TypeScript version*: `typescript` stays below 7 (`^5.9.3` when this was written, `^6.0.3` from 2026-11-29), and `.github/dependabot.yml` ignores 7 and later until Stryker supports TypeScript 7. Lifting that hold is a change of the gate files like any other, and the dry run shows on its own pull request whether Stryker starts. *Rejected*: starting Stryker only when the scope holds a mutant (that is how this failure passed its own pull request); keeping TypeScript 7 and skipping Stryker's rewrite of `tsconfig.json` by pointing its `tsconfigFile` option at no file (it works around one call instead of running Stryker with a TypeScript release it supports). **Reopen if:** a change that leaves Stryker unable to start passes the gate of its own pull request; a shard's report holds a mutant the plan dealt to another shard, or misses one, without the run failing; a disable comment is found to ignore a mutant that some test can tell from the original; a mutant counted `Killed` only because a test or file ran past its bound survives when run with no other mutant at once; the slowest shard of a full run takes more than twice as long as the fastest beyond what their dry runs' times explain; a `v*` tag is cut while the diff since the previous tag holds an unexplained survivor or a `Timeout`; or proofs start to be read from outside TypeScript, such as from a serialized form, which calls for checking again the scope over which equivalence is judged. | done: [`README.md`](../README.md) Verification; `.github/workflows/mutation.yml`; `scripts/mutation/`; `stryker.config.json` (commit "chore: deal mutation shards evenly by Stryker's own mutant list", commit "chore: set the mutation timeout from the runner's measured test time", commit "chore: time mutation shards as they run and spread costly code over them", commit "docs: record the mutation sharding and triage rules", commit "chore: fail tests that run too long and hold timeouts to the release rule", commit "chore: print the baseline's slowest test and file to the plan job's log", commit "chore: widen the test and file bounds of a mutation run", commit "docs: hold mutation timeouts to the release rule and close mutation-triage-and-sharding", commit "chore: add precise equivalence comments and keep every ignored mutant in the report"); `.github/workflows/mutation-gate.yml` (commit "chore: add the mutation diff gate of pull requests"); the dry run in `.github/workflows/mutation.yml` and `scripts/mutation/report.mjs` (commit "chore: start Stryker in a dry run on every mutation run"); the TypeScript hold in `package.json` and `.github/dependabot.yml` (commit "chore: hold TypeScript at 5.9 until Stryker supports TypeScript 7") |
| `milestone-v1-evidence` | **No criterion says what evidence the specification must carry before a `v1.0` tag.** The tags so far mark changes, and the release rule of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding) gates each tag on the kernel's mutants, but nothing ties a major version to the claim status ladder of `AGENTS.md` §2 item 5. On 2026-11-30, of the 29 claims of `spec/`, the 14 `CORE-n` and the 4 `WE-n` are `Tested`; of the 11 results of `spec/metatheory.md`, MT-1 and MT-9 are `Proved`, MT-2 to MT-8b are `Tested` and have no proof sketch, and MT-9b is `Exploratory`; `test/oracle/AMBIGUITIES.md` holds three `[Exploratory]` readings (`reading-cut-needs-ambiguous-meet`, `reading-local-status-sentence` and `reading-alpha-equivalent-items`); and [`formal-lean-sealing`](design-review.md#formal-lean-sealing) is `decided`. A test bound to a result can refute it on the states it samples but never establishes it for every state. | **Decided (Norman, 2026-11-30).** The specification reaches `v1.0` when (1) no claim of `spec/` and no reading of `test/oracle/AMBIGUITIES.md` is `Exploratory`: each is ratified or withdrawn; (2) every result of `spec/metatheory.md` is `Proved`, by Lean theorems under the *Claim labels* of [`formal-lean-sealing`](design-review.md#formal-lean-sealing) or by a written proof that the maintainer reviewed, as MT-9 is, the route chosen for each result; and (3) every other entry of this ledger is `done` or `superseded`. A definition (`CORE-n`) or a worked example (`WE-n`) needs no more than `Tested`. The `v1.0` tag still follows the release rule, and this entry is `done` once it is made. `v1.0` records the evidence the claims carry; it does not brand the specification final (`AGENTS.md` §1), and a later result or decision may reopen any entry. The order planned on 2026-11-30, which this entry does not bind: the three readings; MT-3, MT-4 and MT-9b, which can reuse the Lean translation of `Π(Σ)`; a model of the cover closure, with MT-5 and the states the Lean comparison now skips; then MT-2, MT-6, MT-7, MT-8a and MT-8b, which need reflection levels, state transitions, the proof checker and recorded theorems in Lean. *Permits*: proving each result by the route that suits it; `v0.x` tags before then, under the release rule. *Excludes*: a `v1.0` tag while a result rests on tests alone, or while a claim or a reading stays `Exploratory`. *Rejected*: clearing only the `Exploratory` items (eight results would rest on sampled tests); requiring Lean for every result (the ladder accepts a written proof that the maintainer reviewed, as for MT-9). **Reopen if:** a result of `spec/metatheory.md` is shown false or unprovable as stated (it is then restated or withdrawn, not left `Tested`), or the maintainer changes what `v1.0` requires. | done: at the release of `v1.0.0`, (1) no claim of [`core.md`](../spec/core.md), [`metatheory.md`](../spec/metatheory.md) or [`worked-examples.md`](../spec/worked-examples.md) and no reading of `test/oracle/AMBIGUITIES.md` is `Exploratory`: of the 29 claims, 18 are `Tested` and 11 `Proved`, and the 44 readings are `Decided`; (2) every result of `metatheory.md` is `Proved`, MT-9 by a reviewed written proof and the others by Lean; and (3) every other entry of this ledger is `done` or `superseded`, `formal-lean-sealing` the last. The entry is marked `done` in the release pull request rather than once the tag is made, since `npm run release-blockers -- --release v1.0.0` refuses a major release while an entry is open; the `v1.0.0` tag goes on the commit that merges it (commit "spec: mark the specification documents as v1.0.0") |

## 9. Repository Governance

The entries below record how changes reach `main`. `governance-pr-flow` was decided by the maintainer on 2026-11-29. Its files reached `main` the same day, the maintainer made the GitHub settings it names, and it closed as `done` on 2026-11-29 once pull request #5, the first the App opened, had merged by rebase after its three required checks passed. This closing change touches a code-owner file and so merged only on the maintainer's approval. The maintainer extended the flow the same day to the organization's other repositories as each allows, and it stays `done`. `governance-release-blockers` was decided by the maintainer on 2026-11-30 and closed as `done` the same day, once its script, its tests and its three points had landed; the two targeted rows of §7 are its first use. `governance-license` was decided by the maintainer on 2026-12-06, after an external review of that day found the public repository without a license, and closed as `done` the same day once its files had landed. `governance-formal-fast-path` was decided by the maintainer on 2026-12-06 and closed as `done` the same day once its workflow change had landed.

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `governance-pr-flow` | **One push to `main` can change the gate that judges it.** Until 2026-11-29 every change reached `main` by a direct push made with the maintainer's fine-grained token (`unbound-logic-agent`), and the checks ran after the push. Nothing kept a push from changing a workflow, `stryker.config.json` or `scripts/mutation/` in the same change as the code they judge, which is the first risk the Mente project's practice names. The release rule of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding) looked at survivors only before a tag, so an unexplained survivor could stand on `main` until the next release; and the workflows named their actions by tags, which an action's owner can move. Phase 1 of the GitHub hardening, the same day, added rulesets (no deletion or force push of `main`; `v*` tags immutable and created only by an administrator), secret scanning with push protection, Dependabot alerts, private vulnerability reporting, a read-only workflow token and the organization's two-factor rule; it left the flow of changes as it was. | **Decided (Norman, 2026-11-29).** Phase 2 of the GitHub hardening, for this repository first and for the organization's other repositories later. (1) *Identity.* Agents push branches and open pull requests as a GitHub App, `unbound-logic-agent`, which the maintainer creates and installs on this repository; no agent pushes to `main`, and no agent uses a personal token. A pull request the App opens is authored by its bot, so the maintainer can approve it as code owner. (2) *Merging.* `main` takes changes only through pull requests, merged by rebase alone, with linear history required and no merge queue. A rebase merge keeps each commit as written, so the commit rules of `AGENTS.md` §5 hold for each commit, and the commits this ledger cites by title stay on `main`. (3) *Required checks.* `verify (22)` and `verify (24)` (`.github/workflows/verify.yml`, `npm run verify` on the merge commit GitHub makes of the pull request), and `mutation gate` (`.github/workflows/mutation-gate.yml`), the diff gate of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding) rule (9): it fails when the plan or a shard fails, when the shards' reports do not hold the plan's mutants exactly once, or when the lines of `src/` the pull request changes hold an unexplained survivor (`Survived` or `NoCoverage`) or a `Timeout`, and a pull request that changes no line of `src/` passes it. **Amended (Norman, 2026-11-29):** `formal` (`.github/workflows/formal.yml`, [`formal-lean-sealing`](design-review.md#formal-lean-sealing)) is a fourth required check from 2026-11-29: it builds the Lean proofs of `formal/`, fails on a declaration that depends on an axiom beyond `propext` and `Quot.sound`, and compares the Lean evaluator with the oracle and the kernel; the ruleset of `main` (6) requires it with the other three. Each required check comes from a workflow that runs on every pull request with no `paths:` filter, since a required check that never reports holds the pull request, and the mutation gate is reported by one job that runs whatever became of the jobs before it (`if: always()`), since GitHub counts a skipped job as passing. `verify` runs on pushes only to `main` and to `v*` tags, so that a branch's push cannot report checks of the same names in place of its pull request's run. (4) *Code owners.* `.github/CODEOWNERS` assigns to the maintainer the gate files, which decide whether a change may merge and which a pull request could otherwise weaken in the same change that relies on them: `.github/`, `scripts/mutation/`, `stryker.config.json`, and what `npm run verify` runs and how strictly (`package.json`, `package-lock.json`, `tsconfig.json`, `.spec-graph.json`, `.spec-guard.json`); the Lean proofs of `formal/`, listed from 2026-11-29 with [`formal-lean-sealing`](design-review.md#formal-lean-sealing), whose axiom check decides what the `formal` check accepts and whose statements fix what a proof proves; the agents' guardrails, `AGENTS.md` and `CLAUDE.md`, and `SECURITY.md`; and the normative files, `spec/`, `docs/design-review.md`, `docs/glossary.md` and `test/oracle/AMBIGUITIES.md`. A pull request that changes one of them needs the maintainer's approval, which is the explicit confirmation of `AGENTS.md` §4 for that change; any other, such as one that changes only `src/` and tests, merges once the required checks pass. (5) *Supply chain.* Every action is pinned by its full commit SHA, with its version in a comment beside it; every checkout keeps no credentials (`persist-credentials: false`); every workflow's token reads only (`contents: read`); no workflow runs on `pull_request_target`; and Dependabot proposes the updates of the actions and of the npm packages weekly, one grouped pull request for each (`.github/dependabot.yml`). `SECURITY.md` sends vulnerability reports to private vulnerability reporting. (6) *Settings outside the repository.* The App and its installation; the ruleset of `main`, which requires a pull request, code owner review, the three required checks from GitHub Actions and linear history; the repository's merge methods, rebase alone; the App's place in the bypass list of the `release-tags-create` ruleset, for release tags; and the Actions policy that requires actions pinned by full SHA are GitHub settings, which the maintainer makes. The App needs the repository permissions Contents (read and write) and Pull requests (read and write), and Workflows (write) only to push a change to `.github/workflows/`. *Permits*: an agent to work and to propose changes without a personal token; a change of `src/` or tests to merge on passing checks without waiting for the maintainer; the maintainer to read every change to what decides a merge, and every change to the specification, before it lands. *Excludes*: a change that weakens a gate landing, unseen, with the code it lets through; an unexplained survivor or a `Timeout` on a changed line of `src/` reaching `main`; a moved tag changing what a workflow runs. It does not exclude a pull request that weakens the tests of code it does not change: the gate then runs no mutant, and only a full run shows the survivors; nor does a code owner read the reason of a disable or precise equivalence comment in `src/`, which the gate lists for the pull request's reviewer. *Rejected*: direct pushes with checks after them (the checks report after the change has landed); squash merges (one commit per pull request, against the small commits of `AGENTS.md` §5 and the commit titles this ledger cites); merge commits (a history that is not linear); a merge queue (one maintainer and few pull requests at once do not need it, and every required workflow would need a `merge_group` trigger); a `paths:` filter on a required workflow (its check never reports for a pull request outside the paths, and the pull request waits, as the Mente project found); code owners for `src/` and tests (every kernel change would wait for the maintainer while the checks and the gate already judge it); `pull_request_target` (it runs with a writing token beside the pull request's code); the maintainer's token for agents (it acts with every right the maintainer has, on every repository it reaches). **Amended (Norman, 2026-11-29), extending the flow to the organization's other repositories as each allows.** `unbound-logic/.github`, which holds the ratified charter, takes this ruleset without required checks, since it has no workflow: pull requests merged by rebase alone with linear history, and a root `CODEOWNERS` that assigns every file to the maintainer, so that every change, the charter included, needs the maintainer's approval. `reviewer-notes` is private, and GitHub's free plan offers no rulesets for private repositories, so its agents only act as the App and push to its `main` directly; it holds reviewers' notes, not normative files. `boundary-spec` is empty: the App is installed on it, and it takes this entry's ruleset and checks with its first commit and its continuous integration, since a pull request cannot create the branch it targets. The App is installed on these three repositories and on this one, the maintainer's fine-grained token is deleted, and the organization requires every action to be pinned to a full commit SHA. *Rejected* by the amendment: making `reviewer-notes` public to enable rulesets (it would publish reviewers' notes), and a paid plan for rulesets on a repository of notes. **Reopen if:** a pull request merges into `main` without each required check reporting success on its head commit; a change to a code-owner file merges without the maintainer's approval; the mutation gate passes a pull request whose changed lines of `src/` hold an unexplained survivor or a `Timeout`; or a required check fails to report on a pull request; `reviewer-notes` becomes public or comes to hold a normative file without taking this flow; or the `main` of `boundary-spec` takes a second commit before this entry's ruleset and checks are in force. | done: [`AGENTS.md`](../AGENTS.md) §4–§5; [`README.md`](../README.md) Verification; `.github/CODEOWNERS`; `.github/dependabot.yml`; `.github/workflows/mutation-gate.yml`; `SECURITY.md`; the GitHub settings of 2026-11-29: the ruleset of `main`, rebase merges alone, and the App `unbound-logic-agent` installed on this repository and in the bypass of `release-tags-create` (commit "chore: pin the workflows' actions by commit SHA and keep no checkout credentials", commit "chore: add the mutation diff gate of pull requests", commit "chore: add Dependabot updates, code owners and a security policy", commit "meta: move the agents' workflow to pull requests", commit "docs: record the pull request flow and the mutation diff gate", commit "chore: move the mutation workflow's artifact actions to their Node 24 releases", commit "chore: give each mutation shard's artifact its own directory"; pull request #5, the first the App opened, merged by rebase once its three required checks passed) |
| `governance-release-blockers` | **Which open rows must close before a release is written nowhere.** A row of this ledger closes when its status becomes `done` or `superseded`, and `decided` is a normal state: [`milestone-v1-evidence`](design-review.md#milestone-v1-evidence) and [`formal-lean-sealing`](design-review.md#formal-lean-sealing) stay `decided` while their phases run. Some rows, though, must close before a given release, as the two entries added to §7 while closing the external review of v0.5.0 must close before v0.7.0. Until 2026-11-30 that was kept only in the memory of the agent that manages the releases: no file said which release a row blocks, and nothing checked it when a `v*` tag was made. spec-graph reads each row's status word and lists the open rows, but knows no release, and the release rule of [`mutation-triage-and-sharding`](design-review.md#mutation-triage-and-sharding) looks only at mutants. | **Decided (Norman, 2026-11-30).** (1) *Syntax.* A row of a register that `.spec-graph.json` names may write its status cell as `<status> (before vX.Y.Z)`, such as `decided (before v0.7.0)`: the row must close before release vX.Y.Z. The leading `v` and all three numbers are required, and matching ignores case and extra spaces inside the parentheses. The pattern is fixed by agreement with the maintainers of spec-graph, whose `statusWord` cuts at whitespace and `(`, so spec-graph reads the status word as before; it is not configurable. (2) *Blockers.* A row is open while `.spec-graph.json` does not mark its status `closes: true` (today `done` and `superseded` close a row). The blockers of a release V are the open rows whose target is at or below V in numeric version order (v0.10.0 above v0.9.0); for a major release (X ≥ 1, Y = 0, Z = 0) they also include every open row with no target, as rule (3) of `milestone-v1-evidence` requires. A target that does not follow the pattern, such as `(before v0.7)`, or that does not follow the status word directly, is malformed: report mode prints it as a warning that names its row, and counts the row as untargeted. (3) *The check.* `scripts/release-blockers.ts` reads the targets. Its report mode lists, per target, the open rows that block it, and the untargeted open rows that block the next major release, and never fails. Its strict mode, `npm run release-blockers -- --release vX.Y.Z`, exits non-zero and lists the blockers while any remain, and fails closed: every malformed target also blocks, whatever the release and the row's status, since the release it meant cannot be read, so a typo never lets a tag pass. (4) *Three points.* `npm run verify` ends with the report mode; the release rule requires the strict mode to pass before a `v*` tag (`AGENTS.md` §4); and `.github/workflows/verify.yml` runs the strict mode with the tag's name on each `v*` tag push, so a tag with blockers turns its verify run red. (5) *Planned switch.* spec-graph plans the same feature, `spec-graph check --release`, for round 30 of `@spec-family/spec-graph`; once a release of it ships the feature, logic-spec runs that command at the three points, sets spec-graph's `malformed-release-target` rule to error for the release gate, as its per-rule severity allows, so that the gate stays fail-closed, and deletes the script. *Permits*: `decided` rows without a target, as before; a target on any row that must close before a given release. *Excludes*: a `v*` tag while a row targeted at or below it is open or any target is malformed, and a major tag while any row is open. *Rejected*: failing CI on every `decided` row (`decided` is a normal state of this ledger); letting a malformed target only warn at a tag (a typo such as `(before v0.7)` would let v0.7.0 pass); relying on the memory of the managing agent (no file records it, and nothing checks it at a tag); GitHub milestones or issues (a second source of truth beside this ledger); a configurable pattern (spec-graph will read the same targets, and a second syntax would split them). **Reopen if:** spec-graph ships release targets, when logic-spec switches to `spec-graph check --release`, with `malformed-release-target` as an error, and deletes the script as (5) plans; or a `v*` tag passes its verify run while a row targeted at or below it is open. | done: [`AGENTS.md`](../AGENTS.md) §4, the release rule; `scripts/release-blockers.ts` with `test/release-blockers.test.ts`; the `release-blockers` and `verify` scripts of `package.json`; the tag step of `.github/workflows/verify.yml` (commit "feat: check the release targets of the design review ledger", commit "test: cover the release-blockers parser, targets and modes", commit "chore: gate v* tags on the release blockers of the ledger", commit "meta: require the release-blockers check before a v* tag") |
| `governance-release-frontmatter` | **The version and date of the specification's documents can fall behind the release they ship in.** Each document of `spec/` opens with a frontmatter that gives its `version` and `date`. The commit that marked them v0.7.1 (`563265e`, 2026-12-05) changed each version and left each date at 2026-11-30, so the documents of v0.7.1 carry a date older than their own text. Nothing checked either field: the release check reads only the ledger. Raised by an external review of `v0.7.1` (2026-12-06, H-5), which proposed setting the dates to 2026-12-06 now. | **Decided (Norman, 2026-12-06).** The release commit sets each version and date together, and the strict mode of `scripts/release-blockers.ts`, which the run of a `v*` tag performs, checks it: each Markdown file directly under `spec/` gives `version: X.Y.Z` equal to the release and a `date` no earlier than the committer date of the last commit that changed the file, which git reads from the whole history the run checks out. A document whose frontmatter lacks either field, or whose last change git cannot give, blocks the release. Between releases the fields keep the values of the last release. *Permits*: a document dated the day its released text was set. *Excludes*: a tag whose documents name another version or an older date. *Rejected*: setting the dates now (the version still says 0.7.1, so the header would date the text of 0.7.1 to a day it does not carry); dropping the `date` field (a reader of one file has the header, not git); checking the fields on every `npm run verify` (between releases they rightly lag the text). **Reopen if:** a document outside `spec/` comes to carry a release version. | done: the strict mode of `scripts/release-blockers.ts`, with its cases in `test/release-blockers.test.ts`, which the run of a `v*` tag performs under [`governance-release-blockers`](design-review.md#governance-release-blockers) (commit "chore: hold the frontmatter of spec/ to the release in release-blockers", commit "spec: bind the MT-2 and MT-7 witnesses and record the review of v0.7.1") |
| `governance-license` | **The public repository grants no license.** Until 2026-12-06 the repository carried no license file, `package.json` named none, and GitHub reported its license as `null`. Copyright law then reserves every right to the authors: others may read the specification, the kernel and the proofs, but may not lawfully copy, adapt or build on them, and a contribution comes with no stated terms. Raised by an external review of 2026-12-06, the second of that day. | **Decided (Norman, 2026-12-06).** The whole repository is licensed under the Apache License, Version 2.0: the specification of `spec/`, the reference kernel and its tests, the Lean proofs of `formal/`, the scripts and the documentation. `LICENSE` holds the license's text unchanged, `package.json` names it by its SPDX identifier `Apache-2.0`, and the License section of `README.md` says what it covers. It lands before the `v1.0` tag, so that the first major release carries terms of reuse. *Permits*: copying, modifying and redistributing any file on the license's terms, which include a patent grant from each contributor; contributions on the same terms, under section 5 of the license. *Excludes*: a file on other terms without a note in the file that says so. *Rejected*: separate licenses for the specification and the code, such as CC BY 4.0 for `spec/` (the claims of `spec/` are bound to tests and proofs, and one license leaves no doubt about a file that crosses that line); MIT (it grants no patent rights, and Apache-2.0 is the license of Lean 4 and of Mathlib, the ecosystem `formal/` belongs to); waiting until after `v1.0` (the first major release would ship with no terms of reuse). **Reopen if:** the organization settles on another license for its repositories, or a file must come in on other terms. | done: the License section of [`README.md`](../README.md#license); `LICENSE`; the `license` field of `package.json` and of `package-lock.json` (commit "chore: license the repository under Apache-2.0") |
| `governance-formal-fast-path` | **Every pull request waits about 15 minutes for `formal`, whatever it changes.** The job has no cache and runs in full on every pull request. On `main` `8244fde` it took 880 s: 319 s to build every Lean module from scratch, 454 s for the comparison of `pieval` with the oracle and the kernel, and 83 s for that of `wfs`. Pull requests that changed only documentation, such as #60 and #63, waited as long. | **Decided (Norman, 2026-12-06).** (1) *Fast path.* On a pull request, the job lists the files its merge commit changes against its first parent, the tip of `main`, with a moved file listed under both paths. When the list is not empty and every file lies under `docs/` or `spec/`, is a Markdown file at the top level or is `LICENSE`, the job passes without building, since none of its steps reads those files. Any other file, an empty list or a checkout that is not a two-parent merge commit runs it in full; pushes to `main` and runs started by hand always run in full. (2) *Cache.* A push to `main` builds from scratch and, once every step has passed, saves `formal/.lake` under the toolchain version and its commit. A full run of a pull request restores the latest such save, so Lake rebuilds only the modules whose sources changed, and a pull request's run never saves one. *Permits*: a documentation or specification change merging without the Lean build; a pull request building on the modules that `main` built and checked. *Excludes*: a pull request that changes any other file passing without the full job; a commit of `main`, and so a tag, resting on an earlier build. *Rejected*: a `paths:` filter (a required check that never reports holds the pull request); restoring the cache on pushes to `main` (each commit of `main` would rest on the build of an earlier one); letting pull requests save the cache (a pull request could plant `.olean` files that Lean loads without rechecking their proofs); running the comparisons in parallel now (not yet measured; a later change may). **Reopen if:** a step of the job comes to read a file the fast path skips, or a pull request passes on a restored build where a clean build fails. | done: the scope, restore and save steps of `.github/workflows/formal.yml`, and the paragraph on `formal` in [`README.md`](../README.md#verification) (commit "chore: let formal pass documentation-only pull requests and reuse main's Lean build") |
| `governance-zenodo-archiving` | **No release of the repository has a persistent identifier to cite.** A reader can cite a tag or a commit, which GitHub serves but does not archive, and the repository had no citation metadata, so GitHub offered no citation and no file named the author. Zenodo archives each GitHub Release of a repository it is enabled for and mints a DOI for that version under one concept DOI for all of them, reading the creators, title, description and keywords from a `CITATION.cff` or a `.zenodo.json` in the released tree; when both exist it reads only `.zenodo.json`. Metadata it refuses fails the archive of that release, and since it reads the tagged tree, the fix needs a new tag. The repository had tags and no GitHub Releases. Proposed by the maintainer on 2026-12-07. | **Decided (Norman, 2026-12-07).** `CITATION.cff` (CFF 1.2.0) is the only metadata file, and it gives only `cff-version`, `message`, `title`, `abstract`, `authors`, `keywords`, `repository-code` and, once Zenodo has minted it, the concept `doi`. It names no `version` and no `date-released`: Zenodo reads neither, and the tag gives the version, so `CITATION.cff` adds no release version outside `spec/` and [`governance-release-frontmatter`](design-review.md#governance-release-frontmatter) stands as decided. It names no `license`: a license id Zenodo does not know fails the archive, whether it accepts `Apache-2.0` as written is not established, and without one it takes the license GitHub detects in `LICENSE`. `test/citation.test.ts` holds the file to this allowlist and to what Zenodo checks, a title of three characters or more and ORCID identifiers that pass their check digit, and fails if a `.zenodo.json` appears. `CITATION.cff` is a code-owner file, since each release publishes it to a permanent public record. Once the checks of a `v*` tag pass, a GitHub Release of that tag, not a draft, is published under the tag's confirmation, and no Release is published for another tag: Zenodo would archive one for an earlier tag, whose tree has no `CITATION.cff`, with the organization as its creator. *Permits*: a DOI for each release from the first one tagged under these rules, and GitHub's citation of the repository. *Excludes*: a second source of the version; a metadata file that Zenodo reads in place of `CITATION.cff`; a Release of any tag but the one just checked. *Rejected*: `.zenodo.json`, beside or instead of `CITATION.cff` (two files to keep equal, and its presence makes Zenodo ignore the other); `version` and `date-released` in `CITATION.cff` with a release check of their parity (Zenodo reads neither, and they would make a document outside `spec/` carry a release version); `license: Apache-2.0` (not shown to be accepted, and a refusal costs a release); adding `CITATION.cff` to the fast path of `formal.yml` (it rarely changes). **Reopen if:** Zenodo fails to archive a release made under these rules, or comes to read a field the file omits. | done: the release step and the code-owner files in [`AGENTS.md` §4](../AGENTS.md#4-workflow--build-from-zero-policy); `CITATION.cff`, `test/citation.test.ts` and `.github/CODEOWNERS` (commit "chore: add CITATION.cff and hold it to what Zenodo reads", commit "meta: own CITATION.cff and publish a GitHub Release after each tag"); the first archive, of v1.0.1, is 10.5281/zenodo.24917492 under the concept DOI 10.5281/zenodo.24917491, which the Citing section of [`README.md`](../README.md#citing) and `CITATION.cff` give (commit "docs: cite the concept DOI Zenodo minted for v1.0.1") |

## 10. Machine-Checked Metatheory

The entries below record how results of [`spec/metatheory.md`](../spec/metatheory.md) are proved in Lean 4 beside the TypeScript kernel and oracle. `formal-lean-sealing` was decided by the maintainer on 2026-11-29 together with its first phase, the package `formal/` ([`formal/README.md`](../formal/README.md)) and its workflow `.github/workflows/formal.yml`, which came with this entry. It closed as `done` on 2026-12-07, once every result of the metatheory was `Proved`, and its rules stay in force for every Lean proof and every claim that cites one (Norman, 2026-12-06). MT-1 cites Lean proofs by `Proof:` and is `Proved` from 2026-11-29, MT-3, MT-4, MT-5 and MT-9b from 2026-11-30, MT-6 from 2026-12-05, and MT-8b, MT-7, MT-2 and MT-8a from 2026-12-06; no other claim of `spec/` cites a Lean proof. `audit-lean-theorem-values` was opened on 2026-11-30, when the maintainer ruled that those theorems cover only states with no recorded theorem; its part on reflection values closed the same day by a written argument that the maintainer reviewed, and the entry closed on 2026-12-06, when the Lean translation came to model recorded theorems and reflection values.

| Key | Problem | Resolution | Status |
| :--- | :--- | :--- | :--- |
| `formal-lean-sealing` | **No result of the metatheory has a machine-checked proof.** MT-9 is `Proved` by a written proof that the maintainer reviewed; every other result of `spec/metatheory.md` is at most `Tested`, exercised by bound tests and by the differential suite that compares the kernel with the clean-room oracle on sampled states, which can refute a universal statement but never establish one. The external review's pre-freeze checklist (item 12) recommends sealing the base results in Lean 4 while the kernel and the oracle stay in TypeScript, as AWS's Cedar pairs a Lean model and its proofs with differential testing of its implementation: differential testing checks that the implementations agree with a reading of the specification, and proofs check that the reading's statements hold for every input. Mechanizing the well-founded semantics is not itself new (Bogaerts and Cruz-Filipe mechanized approximation fixpoint theory in Coq in 2024); what the proofs add here is the specification's own results, beginning with MT-1, on which the reporting of [core.md](../spec/core.md) §5 item 14 rests. | **Decided (Norman, 2026-11-29).** (1) *Place.* The Lean code lives in `formal/` of this repository, a Lake package whose toolchain `formal/lean-toolchain` pins (Lean 4.36.0), so that a change of the specification and the change of its proofs can travel in one pull request. (2) *Foundations.* Lean's core library only, the libraries that come with the toolchain: no Mathlib and no other package. No declaration of the package may depend on an axiom beyond `propext` and `Quot.sound`: not `sorryAx` (an unfinished proof), not `Classical.choice` (and with it excluded middle, so that every case split is decided by a computation), and not the trust in the compiler that `native_decide` adds. (3) *Phases.* Phase 1: the package and its workflow, finite ground normal programs, an executable well-founded semantics, and MT-1 in a general form, for every finite ground normal program. Phase 2: the translation of `Π(Σ)` (item 14) into such a program, MT-1 read for `Π(Σ)`, and a three-way differential comparison of the Lean executable with the oracle and the kernel on the same seeded states. Later phases: MT-3, MT-4, MT-5, MT-8b, MT-9b and Query Conservativity (item 14, Reporting), in an order the maintainer sets. (4) *Toolchains.* The maintainer's machine keeps elan in `D:\packages\elan` for iterating locally; the full build and the axiom check run on GitHub's runners. Four engineering rules hold from phase 1: (i) evaluation is an executable `def`, and the theorems are about that function, not only about a `Prop` relation beside it; (ii) the workflow prints `#print axioms` for each core theorem and fails when a declaration of the package depends on an axiom beyond `propext` and `Quot.sound` (`formal/scripts/AxiomCheck.lean`, which checks every other declaration of the package as well, so a theorem left off its list is still checked), and from 2026-12-06 fails on a source file of the package that holds an anonymous `example`, which Lean checks and then drops, so that no axiom check or binding could see it, or the words of an unfinished proof, of a proof that trusts the compiler or of code run while elaborating (`#check_sources`, [`audit-lean-anonymous-examples`](design-review.md#audit-lean-anonymous-examples)); (iii) each theorem with a premise comes with a concrete program that satisfies the premise non-trivially, so that no premise is vacuous; (iv) from phase 2, binders are encoded locally nameless or as well-scoped De Bruijn indices, and the boundary algebra stands behind a `BoundaryAlgebra` interface; an encoding chosen for the prover never changes the specification's semantics, and the translation carries the burden of matching it. The workflow runs on every pull request and every push to `main` with no `paths:` filter, so that its check `formal` can be required; it is a required check of `main` from 2026-11-29, by the maintainer's decision (`governance-pr-flow` (3)). It installs the Lean release that `formal/lean-toolchain` names by downloading it from GitHub and checking the SHA-256 that GitHub publishes for it, and fails when the workflow's pinned version and `formal/lean-toolchain` differ. *Phase 1 as delivered.* `ULFormal.Semantics` defines the well-founded model without an algorithm, as Van Gelder, Ross and Schlipf (1991) do: the least fixpoint, in the knowledge order, of the operator that pairs `T_P` with the greatest unfounded set, taken over all pairs of sets so that its existence is not presupposed; `ULFormal.AltFixpoint` computes the alternating fixpoint and proves it to be that model. MT-1 (1) is `mt1_wfm_exists_unique`, `mt1_alternating_fixpoint_is_wfm` and `mt1_iteration_bound`; its polynomial time is proved as an iteration bound (at most as many rounds of Γ² as the program has rules, each of at most as many applications of the immediate consequence operator, over lists of at most that many atoms), not as a cost model. MT-1 (2) is `mt1_unfounded_false`, with `mt1_cycle_false` and `mt1_underivable_false` for atoms supported only through cycles and atoms with no derivation from facts. MT-1 (3) is proved in a general form, `mt1_negated_atoms_false`: if every atom that occurs under `not` is false in the model, the model is two-valued and equals the least model of the program with every negative literal deleted; `mt1_negated_atoms_unsupported` derives the premise from rules shaped as `Π(Σ)`'s `obs(B, A) ← coll(B', A)` when no `coll` atom is true or undefined. The `wfs` executable prints the well-founded model of a ground program given as JSON, computed by the same function, for phase 2. *Phase 2, first step.* Before `Π(Σ)` is translated in Lean, the workflow checks the evaluation engine on its own: `test/formal/lean-wfs.ts` gives the oracle's own ground program of every seeded differential state (`PiModel.groundProgram`, an output added to the oracle that changes none of its results) to `wfs`, and requires the Lean model to equal the oracle's atom by atom, and the local status, authorities, obstruction and revision obligations read from it to equal the kernel's for every slot. *Phase 2, second step.* `ULFormal.Pi` translates `Π(Σ)`. Items are locally nameless, so two items that differ only in the names of their bound variables are one item, as the maintainer decided on 2026-11-29 (the kernel and the oracle compare items the same way, up to α-equivalence through `alphaKey`, from pull request #11, [`audit-alpha-equivalent-items`](design-review.md#audit-alpha-equivalent-items)), and each atom lists its roles in a fixed order. `BoundaryAlgebra` is plain data and states no law of item 4: 𝔅(Σ), `⊥_B`, the declared boundaries, refinement, the three-valued overlap with its meet or an ambiguous meet, `Dom`, the native relations and the witnessed covers. `pi σ Q` follows every reading of `test/oracle/AMBIGUITIES.md` but `reading-alpha-equivalent-items` and `reading-queries-above-sigma`, with one rule instance for each choice where a requirement has alternatives (`reading-exists-exclusion-handles`) in place of the oracle's auxiliary atoms, and leaves out the Scoped Cut instances over pairs whose meet is ambiguous; the checked entry point `evalPi` reports such an instance when both its `Live` premises hold in `Γ(∅)` (`reading-ambiguous-meet-error` and `reading-cut-needs-ambiguous-meet`), and it rejects an invalid state (`reading-invalid-states-rejected`) and a universe that did not close within its bound. `ULFormal.Pi.Shape` proves, for every state, the shape of the rules: negation occurs only as `not obs(B, A)` in the `live` rule of an instance that concludes `(B, p, A)`; `coll` and `obs` have exactly the rules of item 14, and neither is a positive premise of another rule; every atom lies in 𝔅(Σ) × U(Σ, Q). *Phase 2, third step.* `ULFormal.Pi.MT1` reads MT-1 for `pi σ Q`: parts 1 and 2 are the general theorems applied to it (`pi_mt1_wfm_exists_unique`, `pi_mt1_alternating_fixpoint`, `pi_mt1_iteration_bound`, `pi_mt1_cycle_false`, `pi_mt1_underivable_false`), and part 3, `pi_mt1_collision_free`, follows from `piOn_neg` and `piOn_obs`: with every `coll` atom false, every `obs` atom is false, the model is two-valued, and it is the least model of the program with every negative literal deleted, which by `piOn_neg_obs` are exactly the `not obs(…)` literals. Part 2's "no derivation from base observations, recorded theorems or structural axioms" is read as no derivation from the facts of `Π(Σ)`, its rules with no positive premise; the fourth step classifies which instances of item 14 give facts. A concrete state meets each reading's premise. The `pieval` executable reads Σ and `Q` as JSON, builds the program with `evalPi`, which returns only `pi σ Q` (`evalPi_ok`), and prints its model computed by `wfs`; `test/formal/lean-pi.ts` gives it every seeded differential state, with the boundaries read from the kernel's boundary system, and requires U(Σ, Q) to be the oracle's as α-classes, the `rec`, `live`, `coll` and `obs` values of each oracle row to equal the Lean slot of its α-class, and the statuses, authorities, obstruction and revision obligations read from them to equal the kernel's. `pi` reads overlaps and meets only through `BoundaryAlgebra`, and `evalPi` checks only the meets a Scoped Cut needs: judging a registered cover and a base change belong to the provider of the witnessed covers, which passes the oracle's ⊆-minimal witnessed covers (equal to the kernel's on every compared state), and the reporting of `OverlapUnknown` reads the model. A state on which the oracle and the kernel stop at an ambiguous meet is compared by where the oracle stops: at a Scoped Cut, Lean must report the same pair; at the reporting of `OverlapUnknown`, Lean must find no Scoped Cut that needs one; at judging a cover or a base change, the state is skipped. A program over a rule limit is skipped too; every skip is counted with its reason, and the script fails when no state is compared, no atom is undefined, or no ambiguous Scoped Cut is matched. With the default suites, 290 of 320 states agree, 1 reports the same ambiguous Scoped Cut, 6 stop only at the reporting, and 23 are skipped at a base change. The existing readings settled one difference: when two boundaries of 𝔅(Σ) are known to overlap at a meet outside 𝔅(Σ), the oracle refuses the state and `pi` left the Scoped Cut out; item 4 makes the meet of a known overlap a declared boundary other than `⊥_B`, a member of 𝔅(Σ) (`reading-top-in-boundary-set` and `reading-overlap-from-meet-status`), so such an algebra describes no valid Σ, and `evalPi` now rejects it (`reading-invalid-states-rejected`). *Phase 2, fourth step.* `ULFormal.Pi.Facts` proves where the facts of `Π(Σ)` come from, the rules with no positive premise from which every derivation that MT-1 (2) speaks of starts: for every state, such a rule is the `rec` or the `live` rule of an instance of item 14 with no requirement, and that instance is Base, Structural (`(B, -, ⊥)`, the two conclusions of a collapse, `t ≈_D t`), `∀` generic or `∃` exclusion over a closed domain `D ≠ ⊥_B` with an empty `Dom(D)`, or `∨` by cover or Cover-Gluing over an empty witnessed cover, which item 5's Non-Vacuity rules out for every boundary of 𝔅(Σ) (`piOn_premise_free`, `piOn_premise_free_of_nonVacuous`); recorded theorems are not modelled (`reading-no-theorem-reflection-values`). The closure of an empty domain is a source that MT-1 (2)'s list (base observations, recorded theorems, structural axioms) does not name, and the maintainer decided on 2026-11-29 that MT-1 (2) keeps its sentence and names it: a record supported only through mutual-support cycles, with no derivation from base observations, recorded theorems or structural axioms, or the closure of an empty domain (`∀` generic and `∃` exclusion over a closed `D` with empty `Dom(D)`), is false in `M`. Read so, part 2 is what Lean proves: by `piOn_premise_free_of_nonVacuous` every fact of `Π(Σ)` is a base observation, a structural axiom or the closure of an empty domain, so a record with no derivation from these has no derivation from the facts and is false (`pi_mt1_underivable_false`). The change of `spec/metatheory.md` comes with the pull request that raises MT-1 to `Proved`, not with this step. *Claim labels.* MT-1 stayed `Tested` until the maintainer's review recorded below. **Amended (Norman, 2026-11-29):** a Lean theorem stands behind `Proof:` in a claim only when all four of these hold: (a) the maintainer has reviewed the Lean statement and the definitions it uses and found that they match the claim; (b) the `formal` check passes, so no declaration depends on an axiom beyond `propext` and `Quot.sound`; (c) the theorems stay checked after the review: the `Proof:` names each module and its theorems; the claim binds each of them, and each `nonvacuous_*` example that meets a premise of one, with an `@assert-count` on the `.lean` file of `formal/` that declares it (for instance `symbol="theorem pi_mt1_collision_free"`), so that renaming or deleting one fails `npm run verify`; the required `formal` check rechecks their axioms and examples on every pull request's head; and a change of their statements changes `formal/`, a code-owner file, so it needs the maintainer's approval; the commit at which the maintainer reviewed them is only a record, and it is the commit at which the theorems landed, not the commit that cites them; (d) the `Proof:` states that the translation's agreement with item 14 is tested by the three-way comparison (`test/formal/lean-pi.ts`), not proved. *MT-1 raised to `Proved` (Norman, 2026-11-29).* The maintainer reviewed the statements MT-1's `Proof:` names, and the definitions they use, at the commits where they landed: `pi_mt1_wfm_exists_unique`, `pi_mt1_alternating_fixpoint`, `pi_mt1_iteration_bound`, `pi_mt1_cycle_false`, `pi_mt1_underivable_false` and `pi_mt1_collision_free` at `132f1c3` (commit "feat: read MT-1 for Π(Σ) in Lean"), and `piOn_premise_free_of_nonVacuous` at `efc004a` (commit "feat: prove in Lean where the premise-free rules of Π(Σ) come from"). These commits are only a record: the claim's `@assert-count` bindings and the `formal` check keep the theorems checked (condition (c)). MT-1 (2) takes the wording decided in the fourth step. *MT-3 and MT-4 raised to `Proved` (Norman, 2026-11-30).* The maintainer reviewed the statements that MT-3's and MT-4's `Proof:` names, and the definitions they use, when approving the pull request that landed them, at the commits where they landed: `pi_mt3_non_explosion`, `recordRules_atoms`, `pi_mt3_bot_not_live`, `piOn_pos_flow`, `pi_mt4_no_premise_on_disjoint`, `pi_mt4_zero_leakage`, `pi_mt4_local_non_obstruction`, `piOn_mt4_selective_survival` and `pi_mt4_selective_survival` at `a0be611` (commit "feat: prove MT-3 and MT-4 for Π(Σ) in Lean"), and the examples that meet their premises and the states that refute MT-4 (3) as first stated at `3f11595` (commit "test: exhibit states for the MT-3 and MT-4 readings in Lean"). MT-3 (1) takes the wording decided on 2026-11-30, by which a collision supplies no premise to any record, and MT-3 (2) is proved without base admissibility. MT-4 (3) takes the restatement of [`audit-mt4-selective-survival`](design-review.md#audit-mt4-selective-survival), and its `pi` form reads "`A` already belongs to `U(Σ₀, Q)`" as equality of the lists `univ` builds. As for MT-1, these commits are only a record. *MT-9b raised to `Proved` (Norman, 2026-11-30).* The maintainer reviewed the statements that MT-9b's `Proof:` names, and the definitions they use, when approving the pull request that landed them, at the commits where they landed: `Item.val_open`, `Item.val_canon`, `piOn_rule_sound`, `piOn_derivable_sound`, `piOn_mt9b_soundness`, `piOn_mt9b_no_gluts`, `pi_mt9b`, `piOn_mt9b_closure` and `atomicCells_atomic` at `e72630e` (commit "feat: prove MT-9b for Π(Σ) in Lean"), and the examples that meet their premises and the state that collides when the base agrees with the valuations on the cells alone at `0309e47` (commit "test: exhibit states for the MT-9b readings in Lean"). MT-9b takes the statement of [`audit-mt9b-statement`](design-review.md#audit-mt9b-statement); the laws of item 4 that its theorems use, and Coverage, are hypotheses. The Lean translation, like the oracle, implements no theorem value and no reflection value (`reading-no-theorem-reflection-values` of `test/oracle/AMBIGUITIES.md`), so the theorems of MT-1, MT-3, MT-4 and MT-9b cover only states with no recorded theorem and no stage-indexed reflection item. The maintainer ruled on 2026-11-30 that each of their `Proof:` lines state this scope and that [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values) track theorem values and reflection values. The same day the maintainer accepted that entry's written argument for reflection values, so those `Proof:` lines now limit the theorems only to states with no recorded theorem and cover stage-indexed reflection items through the argument, MT-4 (3) with the premise of [`audit-reflection-first-values`](design-review.md#audit-reflection-first-values). As for MT-1, these commits are only a record. *MT-5 raised to `Proved` (Norman, 2026-11-30).* The maintainer reviewed the statements that MT-5's `Proof:` names, and the definitions they use, when approving the pull request that landed them, at the commits where they landed: the laws `MeetIn`, `MeetStable` and `Valid`, `allCovers`, `baseChange`, `exists_minimal_sub`, `baseChange_ne_nil`, `piOn_mt5_base_change`, `pi_mt5_base_change`, `piOn_mt5_obs_false`, `piOn_mt5_or_elim`, `pi_mt5_or_elim` and `piOn_mt5_gluing` at `eb6d6b1` (commit "feat: prove MT-5 for Π(Σ) in Lean"), and the examples that meet their premises and the invalid cover under which the record of `∨E` is obstructed at `bf150bd` (commit "test: exhibit states for the MT-5 readings in Lean"). The laws of items 4 and 5 that its theorems use are hypotheses; `pieval` checks them for every state it evaluates, and the three-way comparison requires them of every compared state (`3e0a32a`, commit "test: check the laws of items 4 and 5 on every compared state"). The review covered two readings: "non-empty `B'`" reads `B' ∈ 𝔅(Σ)` (`reading-top-in-boundary-set`), and, since `Π(Σ)` holds `∨`-by-cover instances only over ⊆-minimal witnessed covers (`reading-witnessed-covers` and `reading-minimal-witnessed-covers`), MT-5 (1) is proved as "a ⊆-minimal witnessed cover inside the base change grounds `live(B', +, A ∨ C)`". MT-5's `Proof:` limits the theorems to states with no recorded theorem and covers stage-indexed reflection items through the argument of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values), which applies directly to a claim about a single state. As for MT-1, these commits are only a record. *MT-4 (3) read over the items of `U(Σ, Q)` (Norman, 2026-11-30).* The maintainer reviewed the statements that [`audit-lean-seams`](design-review.md#audit-lean-seams) adds to MT-4's `Proof:`, and the definitions they use, when approving the pull request that landed them, at the commits where they landed: `SameMem`, `isWFM_congr`, `piOn_congr`, `univ_sub_of_closed`, `univ_sameMem`, `univ_addObs_sameMem`, `pi_mt4_selective_survival_closed`, and `pi_mt4_selective_survival` restated to ask only that the two universes have the same items, at `bdb2d05` (commit "feat: state MT-4 (3) for Π(Σ) over the items of the universe"), and the state whose universe the added observation reorders at `a9ddea9` (commit "test: exhibit a state whose universe the new observation reorders"). The three-way comparison runs `ALPHA_SUITE` from `0763369` (commit "test: compare the alpha-variant states with Lean"), and `788ddf4` (commit "docs: describe MT-4 (3) over the items of the universe in Lean") describes the change in `formal/README.md`. MT-4's `Proof:` no longer reads "`A` already belongs to `U(Σ₀, Q)`" as an equality of lists. As for MT-1, these commits are only a record. *MT-6 raised to `Proved` (Norman, 2026-12-05).* The maintainer reviewed the statements that MT-6's `Proof:` names, and the definitions they use, when approving the pull request that landed them (#46), at the commits where they landed: `State.retract`, `Constraint`, `State.withdraw`, `State.observe`, `State.Shrinks`, `retract_shrinks`, `withdraw_shrinks`, `univ_shrinks`, `State.Shrinks.piOn₂_dominated`, `piOn₂_derivable_shrinks`, `piOn₂_mt6_reveal_only`, `pi_mt6_retract_reveal_only`, `pi_mt6_withdraw_reveal_only`, `State.Shrinks.addObs`, `piOn₂_mt6_reveal_only_addObs`, `piOn₂_mt6_open_unless_derivable`, `pi_mt6_open_unless_derivable`, `piOn₂_mt6_reinstatement`, `observation_mem_univ`, `pi_mt6_reinstatement`, `piOn₂_mt6_true_through_safe_slots` and `pi_mt6_true_through_safe_slots` at `2050b6a` (commit "feat: prove MT-6 (1) and (2) for Π(Σ) in Lean"), and the counterexample of MT-6 (3), `pi_mt6_vertical_non_commutative`, with the examples that meet the premises of (1) and (2) at `215ff68` (commit "test: exhibit states for the MT-6 readings in Lean"). The review covered four readings: `Retract` and `Withdraw` name their target by position, where the kernel names it by identifier, and a position that holds nothing changes nothing; `Withdraw` of a cover keeps a sub-family of the witnessed covers, by the written step from item 5 that MT-6's `Proof:` states; (1) is proved for every atom that is not false, and its particular case without the premise that `(B, A)` was `Grounded` or `Excluded` solely via `g`; and (2) is proved of the single state `Σ'` for every positive base observation, with the reflexivity of `⊑` and the observation's boundary in `𝔅(Σ')` as hypotheses, as MT-4 and MT-5 take their laws. Since `Π(Σ)` reads only ⊆-minimal witnessed covers, the rule instances after a `Withdraw` are not all instances before it; the proof and the sketch of (1) argue by domination instead (`State.Shrinks.piOn₂_dominated`). MT-6's `Proof:` limits the theorems to states with no recorded theorem and covers stage-indexed reflection items through the step of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values) as corrected by [`audit-reflection-reduction-strata`](design-review.md#audit-reflection-reduction-strata): (1) applies `piOn₂_mt6_reveal_only_addObs` with the strata of `Σ`, under its premise on reflection items, and (2) speaks of a single state. As for MT-1, these commits are only a record. *MT-8b raised to `Proved`, and the proved results read for recorded theorems and reflection values (Norman, 2026-12-06).* The maintainer reviewed the statements that MT-8b's `Proof:` names, the definitions they use, and the model of item 14's Theorem row and reflection values that the `Proof:` lines of MT-1, MT-3, MT-4, MT-5, MT-6 and MT-9b now rest on, when approving the pull request that landed them (#50), at the commits where they landed: `RecordedTheorem`, `State.theorems`, `BoundaryAlgebra.witnessed`, `RecordedTheorem.inForce`, `RecordedTheorem.prems`, `thmInsts`, `FactSource.thm`, `Climb`, `State.ThmChained`, `checkState_chained`, `State.ThmCoversBelow`, `pi_mt4_zero_leakage` restated for downward heredity, `State.Shrinks` with its fields `witnessed` and `theorems`, `State.Shrinks.inForce`, `Agrees.thm` and `State.freshId` at `6e9863a` (commit "feat: model recorded theorems in the Lean translation and recheck the proved results"); `ThmLive`, `pi_mt8b_live_only_while`, `pi_mt8b_supplies`, `pi_thm_liveRule_mem`, `State.withObs`, `withObs_shrinks`, `pi_withObs` and `pi_mt8b_order_independent`, with the examples that meet their premises and the state whose recorded theorem has a premise on a disjoint boundary, at `4ebb276` (commit "feat: prove MT-8b for Π(Σ) in Lean"); the comparison of recorded theorems with the kernel and the test that the kernel's proof checker records only chained theorems at `b002241` (commit "test: compare recorded theorems of Lean and the kernel, and check they are chained"); `State.reflections`, `reflInsts`, `FactSource.refl`, the field `reflections` of `State.Shrinks` and `Agrees.refl`, with the example of a reflection value, at `486ff14` (commit "feat: model reflection values in the Lean translation"); `BoundaryAlgebra.WitnessedBelow`, `BoundaryAlgebra.CoversWitnessed`, `checkState_coversWitnessed`, `WitnessedBelow.coversBelow` and `WitnessedBelow.thmCoversBelow` at `dfe0b9e` (commit "feat: state the cover premise of MT-4 (3) once in Lean"); and the chained test with one derivation per rule kind at `a803d39` (commit "test: plant one derivation per rule kind in the chained test"). The review covered five readings: MT-4 (1) speaks of inheritance, the instances of downward heredity, as the maintainer ruled on 2026-12-05, since a theorem glued over a witnessed cover and weakened onto one of its cells has a premise on another cell, a derivation that (3) covers; that every recorded theorem is chained, and that every cover the provider lists is judged witnessed, are validity conditions of `Σ`, which `checkState` checks and which the kernel's proof checker is tested, not proved, to meet; `ThmLive` reads the `Live` record of MT-8b as the kernel's `isEntryLive`, and the Theorem rule has premises only for the derivation's leaves, the named observations and the required grounds; reflection values are data of `Σ`, which `Retract` and `Withdraw` keep, reading the premise of MT-6 (1) on reflection items; and `Agrees.refl` holds vacuously under the (C2) of MT-9b. With these, the `Proof:` lines of MT-1, MT-3, MT-4, MT-5, MT-6 and MT-9b drop the limit to states with no recorded theorem and the written reflection step of [`audit-lean-theorem-values`](design-review.md#audit-lean-theorem-values). As for MT-1, these commits are only a record. *MT-7 raised to `Proved`, with its premise, (1), (4), (5) and the Formal Horizon Corollary restated as ruled in [`audit-mt7-statement`](design-review.md#audit-mt7-statement) (Norman, 2026-12-06).* The maintainer reviewed the statements that MT-7's `Proof:` names, and the definitions they use, when approving the pull request that landed them (#52), at the commits where they landed: `BoundaryAlgebra.contingent`, `Refinement`, `State.refinements`, `Item.handles`, `Item.relations`, `Item.lits`, `statusOf`, `Refusal`, `m1m2Refusal`, `m1m2`, `m1m2Verdict`, `State.refine`, `refinementObligations`, `BoundaryAlgebra.Grows`, `Step` and `Reach` at `a37a914` (commit "feat(formal): model RefineBoundary, its record and the M1 + M2 check"); `Step.keeps_observation`, `Reach.grows`, `Reach.tracked_sub`, `Reach.refinements_sub`, `State.refine_tracks`, `State.refine_records`, `Refuted`, `pi_refuted_iff`, `pi_counterexample_refutes`, `pi_mt7_non_erasure`, `refinementObligations_iff`, `LinkReach`, `LinkEdge`, `M1M2Conditions`, `m1m2_sound` and `m1m2_of_verdict`, with the examples of the Formal Horizon Corollary and the state that meets the premises of (1) in `Collision`, at `25939d2` (commit "feat(formal): prove MT-7 for the transitions model"); the refinement suite of the comparison with the kernel and the property test of (1) on the kernel at `cb469b0` (commit "test: compare the M1 + M2 check with the kernel"); and their description in `formal/README.md` at `c49d49c` (commit "docs: describe the MT-7 modules"). The review covered four readings: (1) is proved for every request, admitted or not, from a base counterexample observation on `B` or a boundary above it, for every query, and the status it gives is `Excluded` or `Collision`, not `Excluded` alone (`afterRefine_collision`); (2)–(5) restate conditions of the check, which `m1m2_sound` reads off it over the well-founded models of `Π(Σ)`, while that the check decides as the kernel's `refineBoundary` does, and that the admission alone keeps the status of the universal, are tested, not proved; `RefineBoundary` takes `B'` as declared before and changes no boundary, and a `Declare` or `WitnessCover` downstream is any change of the algebra under which `𝔅(Σ)`, every domain and `⊑` only grow; and (a) and (b) of the Formal Horizon Corollary are decided instances, while its Remark is outside the label. As for MT-1, these commits are only a record. *MT-2 raised to `Proved`, with (1), (2), its system and its conclusion restated as ruled in [`audit-mt2-statement`](design-review.md#audit-mt2-statement) (Norman, 2026-12-06).* The maintainer reviewed the statements that MT-2's `Proof:` names, and the definitions they use, when approving the pull request that landed them (#54), at the commits where they landed: `Def`, `Flags`, `refOccs`, `refls`, `itemLevel`, `levelOf`, `checkDefs`, `LevelStratified`, `LevelCover`, `DepEdge`, `ContraEdge`, `DepReach`, `StrictlyPositive`, `Admissible`, `checkDefs_ok_iff`, `mem_reach` and `strictlyPositive_iff` at `1bf172d` (commit "feat(formal): model definition systems and the formation check"); `Frame`, `ev`, `refNames`, `ev_congr`, `AtRoot`, `ev_mono`, `ev_eq_of_agree`, `rank`, `layer`, `cells`, `stepL`, `lfpL`, `build`, `model`, `Model`, `comp` and `upTo` at `e9cec07` (commit "feat(formal): define a semantics of the formal layer and its level-by-level model"); `not_reach_of_flagged`, `depReach_of_rank`, `atRoot_layer`, `build_upTo`, `mt2_interpretation`, `mt2_least`, `mt2_hierarchy` and `mt2_curry_blocked`, with the examples of the four vectors, G1, the Liar and a domain constraint, at `a0f4080` (commit "feat(formal): prove MT-2 for the definitions model"); the definitions suite of the comparison with the kernel at `9f32f68` (commit "test: compare the formation check with the kernel"); and their description in `formal/README.md` at `c1447b2` (commit "docs: describe the MT-2 modules"). The maintainer reviewed `admissible_upTo` and `mt2_level_model`, with `levelOf_upTo`, `itemLevel_congr` and `refNames_of_refls`, when approving the pull request that raised MT-2 to `Proved`, which landed them with their description in `formal/README.md` in its commit "feat(formal): prove that each level's definitions form a model". The review covered four readings: the semantics is one of the formal layer defined for MT-2, which `UL-Core`'s evaluation does not use, and `ev` implements the clauses of MT-2's sub-bullet, in which `→` and the constrained quantifiers read every `B' ⊑ B` and no persistence along `⊑` is claimed or used; the model is built by ranks (how many defined names each reaches) rather than by levels, `M_n` is the model of the definitions of level at most `n`, which form an admissible system of their own (`mt2_level_model`), and agrees with `M_ω` on their names (`mt2_hierarchy`), and leastness is stated for each component; the conclusion on Curry's Paradox holds for any calculus sound for the semantics, which `mt2_curry_blocked` takes as a hypothesis, and for an item that reads no defined name; and that `checkDefs` decides as the kernel's `checkRecursiveDefinitionSystem` does is tested, not proved. As for MT-1, these commits are only a record. *MT-8a raised to `Proved`, with part 1, its rule set and part 2 restated as ruled in [`audit-mt8a-statement`](design-review.md#audit-mt8a-statement) (Norman, 2026-12-06).* The maintainer reviewed the statements that MT-8a's `Proof:` names, and the definitions they use, when approving the pull request that landed them (#61), at the commits where they landed: `Mode`, `Violation`, `Proof`, `Env`, `Ground`, `Concl`, `Proof.usesExFalso`, `check`, `verify`, `admitDerivation`, `Derives`, `check_derives` and `verify_derives` at `fdd7a34` (commit "feat(formal): model the proof checker"); `Form`, `erase`, `Model`, `Model.Int`, `Forces`, `forces_mono`, `ReflForced`, `derives_sound`, `verify_sound`, `M₁`, `safe_forces`, `chk_mt8a_no_lem`, `chk_mt8a_no_dne`, `chk_mt8a_no_dne_open`, `chk_mt8a_no_efq`, `M₂`, `M₂_int`, `chk_mt8a_int_no_lem`, `chk_mt8a_int_no_wlem`, `chk_mt8a_int_no_dne`, `efqNode`, `chk_mt8a_efq` and `chk_mt8a_admit_no_exfalso` at `38d9ae2` (commit "feat(formal): prove the proof checker sound for bilateral Kripke models"); `Item.wf`, `NJ`, `toCtx`, `nj_simulation` and `nj_verify` at `3b53320` (commit "feat(formal): simulate NJ_min and NJ in the proof checker"); `piOn₂_rec_twin`, `pi_mt8a_live_iff_record`, `pi_mt8a_no_quarantine`, `pi_mt8a_fires` and `pi_mt8a_no_pos_bot`, with their forms for `piOn₂`, at `280725a` (commit "feat(formal): prove MT-8a part 1 for Π(Σ)"); the named checks of [`repro-cut-needs-known-overlap`](design-review.md#repro-cut-needs-known-overlap), [`repro-refl-intro-excluded-middle`](design-review.md#repro-refl-intro-excluded-middle), [`repro-closed-bottom-under-no-gluts`](design-review.md#repro-closed-bottom-under-no-gluts) and [`repro-ex-falso-separates-minimal`](design-review.md#repro-ex-falso-separates-minimal) and the 17 non-vacuity witnesses at `d8031d3` (commit "feat(formal): name the MT-8a checks and witness each premise"); and the derivations suite of the comparison with the kernel, with the description in `formal/README.md`, at `e2299e1` (commit "test(formal): compare the proof checker model with verifyDerivation"). The review covered four readings: part 1 is read for `pi` in every state whose well-founded model makes every `coll` atom false, with no hypothesis on the history, and `pi_mt8a_fires` speaks of the rules of `Π(Σ)`, which hold a `Scoped Cut` instance only for two boundaries known to overlap; the models are those of MT-8a's **Models** sub-bullet, on items with their handles, bound variables and boundaries erased, and `verify_sound` asks a model to force, at every world, the grounds a derivation requires and the value of every stage-indexed reflection, which the statement reads as the `Live` grounds it cites and the values of reflections, and to be intuitionistic in `UL-Intuitionistic`; "rejects" is non-derivability, by the one-world countermodel `M₁` in `UL-Core` and `UL-Minimal` for an atom of a relation that no required ground names outside a reflection, and by the two-world intuitionistic countermodel `M₂` in every mode for derivations that require no ground, while the rule set is the simulation of `NJ` in the checker, its converse not claimed; and part 2 rests on `chk_mt8a_admit_no_exfalso`, a property of admission by its definition, with `pi_mt8a_no_pos_bot` for `Π(Σ)` alone, and that `check`, `verify` and `admitDerivation` decide as the kernel does is tested, not proved. As for MT-1, these commits are only a record. *MT-5 (2) proved without its proviso, and MT-4 (3)'s premise shown necessary, as ruled in [`formal-query-stratification-provisos`](design-review.md#formal-query-stratification-provisos) (Norman, 2026-12-06).* The maintainer reviewed the statements that MT-5's and MT-4's `Proof:` lines newly name, and the definitions they use, when approving the pull request that landed them (#65), at the commits where they landed: `MeetSelf`, `meetSelfB`, `reflOn_of_meetSelf` and `meetSelf_of_check` at `9771c8c` (commit "feat(formal): check B ⊓ B = B among the laws of the boundary algebra"); `State.ReflItems`, `RootsIn`, `NoIntro`, `Blocked`, `piOn₂_not_blocked`, `piOn₂_noIntro_not_tru`, `piOn₂_upper_imp_not_tru`, `piOn₂_mt5_or_elim_full`, `piOn₂_mt5_gluing_full`, `pi_mt5_or_elim_full` and `pi_mt5_gluing_full`, with the witnesses and `meetNotSelf_laws` and `meetNotSelf_values`, at `17fe61f` (commit "feat(formal): prove MT-5 (2) for Π(Σ) without the premise on U(Σ, ∅)"); the kernel test `test_mt4_selective_survival_needs_items_of_sigma` at `0cdd04d` (commit "test: reproduce MT-4 (3) losing a query-level answer when its item enters Σ"); `queriedAll_laws` and `queriedAll_refutes` at `f4cf7f4` (commit "feat(formal): show that MT-4 (3) needs the observed items in U(Σ₀, ∅)"); and the law names of the comparison at `c316991` (commit "test(formal): require the laws of pieval by name, not by count"). As for MT-1, these commits are only a record. *Permits*: universal statements over every finite ground normal program, checked by Lean's kernel; an executable reference with proved behavior for the comparison with the oracle and the kernel; a check that refuses an unfinished, classical or compiler-trusting proof before it merges. *Excludes*: a proof that rests on `sorry`, classical choice or `native_decide` passing the workflow; a premise that no example satisfies; theorems about a definition other than the function that is run. It does not exclude a Lean statement that differs from the claim it is cited for, which only the maintainer's review of the statement catches, nor a translation of `Π(Σ)` that misreads item 14, which phase 2's differential comparison is for. *Rejected*: Mathlib (a large dependency whose releases move under the proofs, built on classical choice, which would make the axiom rule hard to keep, while finite programs need little of it); a repository of its own for the proofs (the specification and its proofs would drift apart and change only through pull requests across repositories); rewriting the kernel in Lean or another language (the TypeScript kernel and oracle stay the fast loop of `npm run verify` and the differential targets); `leanprover/lean-action` and elan in the workflow (the organization allows only GitHub's own actions, pinned by full SHA, and elan downloads the toolchain without checking a digest); proofs by `native_decide` (they trust the compiler); a `paths:` filter on the workflow (a check that does not run on a pull request cannot be required). **Reopen if:** a result a phase sets out to prove cannot be proved without `Classical.choice` or without a library beyond Lean's core, though the specification states it for finite programs; the Lean executable disagrees with the oracle on a program and the disagreement traces to the Lean definitions rather than to the translation or the oracle; the axiom check passes a declaration that depends on an axiom beyond `propext` and `Quot.sound`; or a Lean theorem is found, after a claim cites it, to state something other than the claim. | done: every result of [`metatheory.md`](../spec/metatheory.md) is `Proved`, MT-9 by a written proof that the maintainer reviewed and the other ten by Lean theorems of `formal/` under the *Claim labels* above, the last being MT-5 (2) in full; the rules of this entry stay in force for every Lean proof that a later change adds and every claim that cites one (Norman, 2026-12-06) (commit "spec: prove MT-5 (2) in full and show MT-4 (3)'s premise necessary", commit "docs: mark formal-query-stratification-provisos done") |
| `audit-lean-theorem-values` | **No Lean theorem covers theorem values or reflection values.** Item 14 grounds the conclusion of a recorded theorem from the records of the base observations it names (the Theorem row), and gives reflection items a structural value (the Structural row, item 3). The oracle implements neither (`reading-no-theorem-reflection-values` of `test/oracle/AMBIGUITIES.md`), and neither does the Lean translation `pi` of `ULFormal.Pi.Program`, which the `formal` check compares with the oracle. The theorems that MT-1, MT-3, MT-4 and MT-9b cite by `Proof:` therefore cover only states with no recorded theorem and no stage-indexed reflection item (MT-9b excludes reflection items by (C2)), although MT-1 (2) names recorded theorems among the sources of a derivation and hypothesis 4 of MT-9b names them among the grounds that agree with every cell. The entry is `done` when both parts below are. *Theorem values*: the Theorem row is to be added to the Lean translation together with MT-8b, the dependency soundness of recorded theorems, whose proof needs that rule anyway. MT-1, MT-3, MT-4, MT-6 and MT-9b are then to be checked again. For MT-6 (1), `State.Shrinks` is to carry the recorded theorems: a theorem grounds nothing once an observation it names is retracted or a cover it was recorded through is withdrawn ([`repro-retract-reinstates-exclusion`](design-review.md#repro-retract-reinstates-exclusion)), so the Theorem row is monotone in `G±` and `C_B`, as the sketch of (1) states. MT-4's boundary flow needs the closest look: `piOn_pos_flow` places every premise of a rule on the head's boundary or on a boundary related to it, but the record premises of a theorem name base observations that may lie outside that range, and nothing has yet checked this. Whether the oracle implements theorem values is decided later and is no condition for closing this entry; the comparison of the Lean translation with the kernel can test that it reads the row as item 14 does. *Reflection values*: in `Π(Σ)` a reflection value is a premise-free fact of the Structural row. A stage-indexed `Refl_k@Σ_t(J)` reads an earlier stage, already evaluated, and a reflection item without a stage takes no value (item 3). Either of two routes closes this part: a written argument, reviewed by the maintainer, that these facts change none of the four results; or adding them to the Lean translation as facts. The oracle need not implement the evaluation of reflection. **Reflection values closed by a written argument (Norman, 2026-11-30).** A reflection value `(B, p, R)` gives its slot exactly the two rules of a Base instance there, `rec(B, p, R)` with no premise and `live(B, p, R) ← not obs(B, R)`, and tracks no item. `Π(Σ)` with its reflection values is therefore `piOn₂ (Σ.addObs extra) (univ Σ []) (univ Σ Q)`, where `extra` holds the base observation of `R` with polarity `p` on `B` for each value in place of it, wherever the values lie: the state `Σ' = Σ.addObs extra` read with the strata of `Σ`, the shape in which MT-6 reads it (`piOn₂_mt6_reveal_only_addObs`). `U(Σ', Q)` has the items of `U(Σ, Q)`, since `R` already belongs to `U(Σ, Q)`, which is closed under subformulas; `U(Σ', ∅)` can hold more, since an observation tracks its item, so `Π(Σ')` itself is not that program. The step first read `Π(Σ')` here; [`audit-reflection-reduction-strata`](design-review.md#audit-reflection-reduction-strata) records how that failed once queries were evaluated above `Σ`, and corrected it on 2026-12-05. The Lean theorems of MT-1, MT-3, MT-4, MT-5 and MT-6 that the `Proof:` lines cite are corollaries of theorems proved for every state and every pair of strata (`piOn₂_mt1_*`, `piOn₂_mt3_*`, `piOn₂_mt4_*`, `piOn₂_mt5_*`, `piOn₂_mt6_*`). Their hypotheses on the strata, `LowClosed` and `E ∈ U` for MT-5, the observed item in `U` for MT-6 (2), and none for the others, read only the boundary algebra and the strata, which `Σ'` shares with `Σ`, and their other hypotheses are laws of the boundary algebra, so they hold of that program. MT-1 (2) names both kinds of source, structural axioms (the values in `Σ`) and base observations (the same facts in `Σ'`); `Σ'` keeps the base admissibility of MT-3 (2), since no reflection item is `⊥`; MT-4 (1) and (2) are one-step statements about the rules of a state. MT-9b assumes (C2), so its states hold no reflection item. MT-4 (3) compares two states, and there the argument found that a transition can give a reflection its first value, so that `Σ₁'` holds observations that `Σ₀'` lacks, on boundaries far from `B₂`. [`audit-reflection-first-values`](design-review.md#audit-reflection-first-values) records the counterexample and the premise added to (3), under which both states give every reflection the same value, `Σ₁'` extends `Σ₀'` only by the observations at or below `B₂`, and `piOn₂_mt4_selective_survival` applies with the strata of `Σ₀`, which `Σ₁` shares by the premise of (3) on the universes. MT-6 (1) compares two states as well: under its premise on reflection items, `Σ` and the state after `Retract(g)` or `Withdraw(c)` give every reflection the same value, so one `extra` serves both, the state after with `extra` shrinks `Σ.addObs extra` (`State.Shrinks.addObs`), and `piOn₂_mt6_reveal_only_addObs` applies with the strata of `Σ`, whose items those of the state after share (`univ_shrinks`). MT-6 (2) speaks of a single state. The `Proof:` lines of MT-1, MT-3, MT-4, MT-5 and MT-6 stated this argument until 2026-12-06. **Both parts closed in Lean (Norman, 2026-12-06).** The Lean translation now models the Theorem row and the reflection values, MT-8b is `Proved`, and the `Proof:` lines of MT-1, MT-3, MT-4, MT-5, MT-6 and MT-9b cite theorems that cover recorded theorems and reflection values directly, so they neither state the written argument nor limit the theorems to states with no recorded theorem. By item (3) of [`milestone-v1-evidence`](design-review.md#milestone-v1-evidence), `v1.0` waits until this entry is `done`. Opened on 2026-11-30, when the maintainer ruled that the `Proof:` lines of MT-1, MT-3, MT-4 and MT-9b state this scope and that this entry track the rest; the maintainer set its two parts the same day. | **Decided (Norman, 2026-12-05).** Both parts close by the second route, in the Lean translation: it models the Theorem row (`thmInsts`) and holds the reflection values as data of `Σ` (`State.reflections`, `reflInsts`), as the kernel computes them. Two rulings came with that design: MT-4 (1) speaks of inheritance, the instances of downward heredity, since the rule of a theorem glued over a witnessed cover and weakened onto one of its cells has a premise on another cell, a derivation that (3) covers; and that every recorded theorem is chained (`State.ThmChained`) is a validity condition of `Σ`, like the boundary of an observation, which `checkState` checks and the proof checker meets. **Reopen if:** the comparison of Lean with the kernel disagrees on a recorded theorem or a reflection value; the kernel's proof checker records a theorem that is not chained; or a theorem that a `Proof:` line cites is found to need a state with no recorded theorem or no reflection value. | done: the Lean translation models both (`thmInsts` and `reflInsts` of `formal/ULFormal/Pi/Program.lean`, `State.theorems` and `State.reflections` of `formal/ULFormal/Pi/State.lean`); [MT-8b](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation.2) is `Proved` by `formal/ULFormal/Pi/MT8b.lean`; the `Proof:` lines of [MT-1](../spec/metatheory.md#1-well-foundedness--fixed-point-semantics.1), [MT-3](../spec/metatheory.md#2-self-reference--triviality-resistance.2), [MT-4](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.1), [MT-5](../spec/metatheory.md#3-boundary-algebra-disjoint-isolation--cover-stability.2), [MT-6](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization.1) and [MT-9b](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation.4) cite theorems that cover recorded theorems and reflection values, with no written reflection step, and MT-4 (3) takes its cover premise as `WitnessedBelow`; the theorem suite of `test/formal/lean-pi.ts` compares recorded theorems and reflection values with the kernel, and `test/theorem-chained.test.ts` checks that the kernel's proof checker records only chained theorems (commit "feat: model recorded theorems in the Lean translation and recheck the proved results", commit "feat: prove MT-8b for Π(Σ) in Lean", commit "test: compare recorded theorems of Lean and the kernel, and check they are chained", commit "feat: model reflection values in the Lean translation", commit "feat: state the cover premise of MT-4 (3) once in Lean", commit "test: plant one derivation per rule kind in the chained test", commit "spec: raise MT-8b to Proved and read the proved results for recorded theorems") |
