import ULFormal
import Lean

/-!
# Axiom check

Run from `formal/` with `lake env lean scripts/AxiomCheck.lean`; it fails (exit code 1) on any
error below.

* `#check_axioms` prints `#print axioms` for each named theorem and fails if one depends on an
  axiom other than `propext` and `Quot.sound`.
* `#check_all_axioms` applies the same rule to every declaration of every `ULFormal` module, so a
  theorem missing from the list below is still checked.
* `#check_sources` reads every source file of `ULFormal` and fails on what no axiom check can see:
  an anonymous `example`, which Lean checks and then drops from the environment, so that neither
  check above nor an `@assert-count` binding could notice it deleted or proved by `native_decide`;
  and, as plain words, a proof left unfinished or trusting the compiler, or code run while
  elaborating. A check worth keeping is a named theorem.

The rule forbids `sorryAx` (an unfinished proof), `Classical.choice` (and with it excluded middle
and choice), and `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`, which trusts the
compiler); `formal-lean-sealing` in `docs/design-review.md` records why.
-/

open Lean Elab Command

/-- The only axioms a declaration of `ULFormal` may depend on. -/
def allowedAxioms : List Name := [``propext, ``Quot.sound]

/-- `#check_axioms t₁ t₂ …`: `#print axioms tᵢ` for each, and an error for each that depends on an
axiom outside `allowedAxioms`. -/
elab "#check_axioms " ids:ident* : command => do
  for id in ids do
    elabCommand (← `(#print axioms $id))
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let bad := (← collectAxioms n).toList.filter (· ∉ allowedAxioms)
    unless bad.isEmpty do
      logError m!"{n} depends on forbidden axioms {bad}"

/-- `#check_all_axioms`: an error for each declaration of a `ULFormal` module that depends on an
axiom outside `allowedAxioms`, and a count of the declarations checked. -/
elab "#check_all_axioms" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`ULFormal).isPrefixOf mod do continue
    checked := checked + 1
    let bad := (← collectAxioms n).toList.filter (· ∉ allowedAxioms)
    unless bad.isEmpty do
      failed := failed + 1
      logError m!"{n} (module {mod}) depends on forbidden axioms {bad}"
  if checked == 0 then
    logError "no declaration of a ULFormal module was found"
  else if failed == 0 then
    logInfo m!"{checked} declarations of ULFormal modules depend on no axiom beyond {allowedAxioms}"
  else
    logError m!"{failed} of {checked} declarations of ULFormal modules depend on forbidden axioms"

/-- The words no source file of `ULFormal` may contain, comments included, matched as whole runs of
letters, digits and `_`: `example` (an anonymous check, invisible to the axiom checks), `sorry` and
`admit` (an unfinished proof), `native_decide`, `ofReduceBool` and `trustCompiler` (a proof that
trusts the compiler), and `run_cmd`, `run_tac` and `by_elab` (code run while elaborating). -/
def forbiddenWords : List String :=
  ["example", "sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler", "run_cmd",
    "run_tac", "by_elab"]

/-- The words of a line: its maximal runs of ASCII letters, digits and `_`. -/
def wordsOf (line : String) : List String :=
  let step := fun (acc : List String × List Char) (c : Char) =>
    if c.isAlphanum || c == '_' then (acc.1, c :: acc.2)
    else if acc.2.isEmpty then acc else (String.ofList acc.2.reverse :: acc.1, [])
  let (ws, cur) := line.toList.foldl step ([], [])
  (if cur.isEmpty then ws else String.ofList cur.reverse :: ws).reverse

/-- Why a line of a source file of `ULFormal` is refused, if it is: a forbidden word, `+native`
(`decide +native`, which trusts the compiler), or a command such as `#eval` at its start. -/
def lineRefusal (line : String) : Option String :=
  match (wordsOf line).find? (· ∈ forbiddenWords) with
  | some w => some s!"the word `{w}`"
  | none =>
    if (line.splitOn "+native").length > 1 then some "`+native`"
    else match line.toList.dropWhile Char.isWhitespace with
      | '#' :: c :: _ => if c.isAlpha then some "a `#` command" else none
      | _ => none

/-- The source files of `ULFormal`, run from `formal/`: `ULFormal.lean` and every `.lean` file under
`ULFormal/`. -/
def sourceFiles : IO (Array System.FilePath) := do
  let files ← System.FilePath.walkDir "ULFormal"
  return #[("ULFormal.lean" : System.FilePath)] ++ files.filter (·.extension == some "lean")

/-- `#check_sources`: an error for each line of a source file of `ULFormal` that `lineRefusal`
refuses, and a count of the files read. -/
elab "#check_sources" : command => do
  let files ← liftCoreM (sourceFiles : IO _)
  let mut refused : Nat := 0
  for file in files do
    let text ← liftCoreM (IO.FS.readFile file : IO _)
    let mut n : Nat := 0
    for line in text.splitOn "
" do
      n := n + 1
      if let some why := lineRefusal line then
        refused := refused + 1
        logError m!"{file}:{n}: {why} is not allowed in a source file of ULFormal"
  if files.size ≤ 1 then
    logError "no source file of ULFormal was found; run from formal/"
  else if refused == 0 then
    logInfo m!"{files.size} source files of ULFormal hold no anonymous example, unfinished proof, compiler-trusted proof or elaboration-time code"

open ULFormal ULFormal.Examples

-- MT-1 (1): existence, uniqueness, computation by the alternating fixpoint, iteration bound.
#check_axioms mt1_wfm_exists_unique mt1_alternating_fixpoint_is_wfm mt1_iteration_bound
  isWFM_iff_least_consistent
-- MT-1 (2): anti-circularity.
#check_axioms mt1_unfounded_false mt1_cycle_false mt1_underivable_false mt1_unsupported_false
-- MT-1 (3): programs whose negated atoms are false.
#check_axioms mt1_negated_atoms_false mt1_negated_atoms_unsupported
-- Characterizations the statements rest on.
#check_axioms GUS_unfounded mem_gamma leastModel_isModel leastModel_least IsWFM.of_wfsValue
-- One fixpoint over two programs: no loosening, and what an addition can change.
#check_axioms settled_spec settled_sub_true notFalse_sub_possible certain_sub_true settled_self
  possible_self settled_oneWay possible_oneWay certain_oneWay certain_added
  contesting_readings nonvacuous_no_loosening nonvacuous_oneWay
-- The same over the atoms of `P`, when `P'` has rules outside them.
#check_axioms Derivable.anti_on settled_within settled_true_on notFalse_possible_on certain_true_on
-- Non-vacuity witnesses and examples.
#check_axioms nonvacuous_cycle_false nonvacuous_underivable_false nonvacuous_unsupported_false
  nonvacuous_negated_atoms_false nonvacuous_negated_atoms_unsupported
  evenLoop_undefined evenLoop_negated_atom_not_false oddLoop_undefined definite_wfm_is_leastModel

open ULFormal.Pi in
-- Π(Σ) of item 14: the shape of its rules.
#check_axioms piOn_cases piOn_neg piOn_live piOn_record piOn_coll piOn_coll_mem piOn_obs
  piOn_obs_mem piOn_obs_not_pos piOn_coll_pos piOn_atoms piOn_live_twin

open ULFormal.Pi in
-- Queries evaluated above Σ: the stratified program piOn₂ and its rules.
#check_axioms choices_filter_mono choices_filter_all instRules₂_sub instRules₂_mem instRules₂_self
  piOn₂_self pi_nil mem_piOn₂ mem_piOn₂_iff piOn₂_sub piOn₂_mem piOn₂_lower pi_sub piOn₂_coll_mem
  piOn₂_obs_mem piOn₂_live_twin

open ULFormal.Pi in
-- MT-1 read for Π(Σ), and evalPi returning pi σ Q.
#check_axioms pi_mt1_wfm_exists_unique pi_mt1_alternating_fixpoint pi_mt1_iteration_bound
  pi_mt1_cycle_false pi_mt1_underivable_false piOn_neg_obs pi_obs_false pi_mt1_collision_free
  evalPi_ok piOn₂_mt1_wfm_exists_unique piOn₂_mt1_alternating_fixpoint piOn₂_mt1_iteration_bound
  piOn₂_mt1_cycle_false piOn₂_mt1_underivable_false piOn₂_mt1_obs_false piOn₂_mt1_collision_free

open ULFormal.Pi in
-- The premise-free rules of Π(Σ), the facts MT-1 (2) derives from, a reflection value among them.
#check_axioms nil_mem_choices instances_fact piOn_premise_free piOn_premise_free_of_nonVacuous
  reflInsts_fact

open ULFormal.Pi ULFormal.Pi.Examples in
-- Π(Σ) examples and non-vacuity witnesses.
#check_axioms symmetric_undetermined inherited_quarantined alphaVariants_collide
  ambiguousCut_error ambiguousUnused_checked meetElsewhere_rejected nonvacuous_live nonvacuous_obs
  nonvacuous_coll nonvacuous_pi_cycle_false nonvacuous_pi_underivable_false
  nonvacuous_pi_collision_free vacuous_values nonvacuous_premise_free nonvacuous_premise_free_slot
  bottom_slot_grounds_nothing

open ULFormal.Pi in
-- MT-3 read for Π(Σ): non-explosion and non-witnessing of ⊥.
#check_axioms pi_mt3_non_explosion recordRules_atoms pi_mt3_bot_not_live pi_live_no_opposite
  pi_record_of_live IsWFM.tru_iff_derivable IsWFM.derivable_of_not_fls piOn₂_record_of_live
  derivable_recordRules piOn₂_live_no_opposite piOn₂_mt3_bot_not_live piOn₂_mt3_non_explosion

open ULFormal.Pi in
-- CORE-14: a record is Live exactly when it has a finite derivation from Live premises.
#check_axioms LiveDerivation.live piOn₂_liveDerivation_of_derivable piOn₂_live_iff_derivation
  pi_live_iff_derivation nonvacuous_pi_live_iff_derivation inherited_no_liveDerivation

open ULFormal ULFormal.Pi in
-- U(Σ, Q), Π(Σ) and the well-founded model depend only on members.
#check_axioms SameMem.memB_eq TP_congr Unfounded_congr GUS_congr W_congr isWFM_congr
  instRules_congr heredityInsts_congr orElimInsts_congr shapeInsts_congr equivInsts_congr
  gluingInsts_congr instances_congr piOn_congr mem_addNew_iff mem_dedupB mem_roots mem_growU
  loop_within sub_loop roots_sub_univ univ_sub_of_closed univ_closed univ_sub_univ univ_sameMem
  univ_nil_sub

open ULFormal.Pi in
-- MT-4 (1) and (2) read for Π(Σ): boundary flow and disjoint boundaries.
#check_axioms piOn_pos_flow instances_flowsIn Flow.related pi_premise_meets
  pi_mt4_no_premise_on_disjoint pi_mt4_zero_leakage pi_mt4_local_non_obstruction
  piOn₂_premise_meets piOn₂_mt4_no_premise_on_disjoint piOn₂_mt4_zero_leakage
  piOn₂_mt4_local_non_obstruction heredity_mem_pi Climb.start_below RecordedTheorem.below
  climbStep_sound climbFrom_sound RecordedTheorem.climb_of_chained RecordedTheorem.chained_of_check
  checkState_chained evalPi_chained checkState_coversWitnessed evalPi_coversWitnessed

open ULFormal.Pi in
-- MT-4 (3) read for Π(Σ): locality and selective survival.
#check_axioms Flow.below instances_addObs mem_piOn_addObs piOn_sub_addObs piOn_addObs_local
  piOn_tru_of_collision_free piOn_addObs_coll_false piOn_mt4_selective_survival
  pi_mt4_selective_survival mem_tracked_addObs univ_addObs_sameMem pi_mt4_selective_survival_closed
  mem_piOn₂_addObs piOn₂_sub_addObs piOn₂_addObs_local tru_of_collision_free
  piOn₂_addObs_coll_false piOn₂_mt4_selective_survival piOn₂_congr RecordedTheorem.inForce_addObs
  RecordedTheorem.inForce_addObs_new mem_instances_iff BoundaryAlgebra.WitnessedBelow.coversBelow
  BoundaryAlgebra.WitnessedBelow.thmCoversBelow

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-3 and MT-4 non-vacuity witnesses, and the counterexamples to MT-4 (3) as first stated.
#check_axioms nonvacuous_bot_not_live nonvacuous_non_explosion disjointPair_laws
  nonvacuous_no_premise_on_disjoint nonvacuous_zero_leakage nonvacuous_local_non_obstruction
  surviveExtra_items nonvacuous_selective_survival reorder_univ
  nonvacuous_selective_survival_reordered upstream_counterexample ancestor_counterexample₀
  ancestor_counterexample₁ ancestor_checked

open ULFormal.Pi in
-- Classical valuations of items: instances and canonical order.
#check_axioms Term.resolve_openAt Item.val_openAt Item.val_open sortRoles_perm Item.val_canon

open ULFormal.Pi in
-- MT-9b read for Π(Σ): sound rules, soundness, no gluts, and the cell facts.
#check_axioms atomicCells_atomic choices_sub quantInsts_sound shapeInsts_sound equivInsts_sound
  instances_sound piOn_rule_sound piOn_derivable_sound piOn_mt9b_soundness piOn_mt9b_no_gluts
  piOn_mt1_collision_free pi_mt9b agrees_cellFacts piOn_mt9b_closure derivable_sound_of_sub
  mt9b_soundness_of_sub mt9b_no_gluts_of_sub mt1_collision_free_of_sub

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-9b non-vacuity witnesses, and a base that agrees on the cells alone and collides.
#check_axioms coveredPair_cells coveredPair_laws coveredPair_coverage tableVal_valuations
  agreeing_agrees nonvacuous_mt9b nonvacuous_mt9b_closure glueClash_collides

open ULFormal.Pi in
-- The laws of witnessed covers (item 5) and their checks.
#check_axioms BoundaryAlgebra.minimalCovers_eq BoundaryAlgebra.mem_allCovers
  BoundaryAlgebra.identity_mem_allCovers BoundaryAlgebra.exists_minimal_sub
  BoundaryAlgebra.mem_baseChange BoundaryAlgebra.baseChange_ne_nil BoundaryAlgebra.reflOn_of_check
  BoundaryAlgebra.transOn_of_check BoundaryAlgebra.meetBelow_of_check
  BoundaryAlgebra.disjointBelow_of_check BoundaryAlgebra.cellsBelow_of_check
  BoundaryAlgebra.meetIn_of_check BoundaryAlgebra.valid_of_check BoundaryAlgebra.meetStable_of_check
  BoundaryAlgebra.reflOn_of_meetSelf BoundaryAlgebra.meetSelf_of_check

open ULFormal.Pi in
-- MT-5 read for Π(Σ): base change of a cover-witnessed disjunction, and ∨E gluing.
#check_axioms IsWFM.fls_rule IsWFM.not_fls_of_rule IsWFM.fls_em instRules_mem₂ lowClosed_self
  lowClosed_univ piOn₂_live_down piOn₂_record_not_fls_down piOn₂_neg_false_of_live_imp
  piOn₂_orCover_fires piOn_orCover_fires piOn₂_mt5_base_change piOn_mt5_base_change
  piOn₂_mt5_obs_false piOn_mt5_obs_false piOn₂_mt5_or_elim piOn_mt5_or_elim piOn₂_mt5_gluing
  piOn_mt5_gluing mem_univ_of_imp pi_mt5_base_change pi_mt5_or_elim

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-5 non-vacuity witnesses, and an invalid cover under which the record of ∨E is obstructed.
#check_axioms coverFive_laws split_closed_nil nonvacuous_base_change coveredPair_mt5_laws
  glued_closed_nil glued_lower queried_or_elim_values nonvacuous_or_elim nonvacuous_gluing
  invalidCover_laws invalidGlued_closed invalidGlued_closed_nil invalidGlued_lower
  invalidCover_obstructs

open ULFormal.Pi in
-- No introduction above the lower stratum: a conditional outside U(Σ, ∅) is never Live.
#check_axioms rootsIn_univ RootsIn.tracked NoIntro.not_mem NoIntro.inv_flip NoIntro.inv_and
  NoIntro.inv_all NoIntro.inv_allC NoIntro.not_neg_and NoIntro.not_or NoIntro.not_neg_imp
  NoIntro.not_neg_quant NoIntro.not_ex NoIntro.not_neg_quantC NoIntro.not_exC NoIntro.not_bot
  NoIntro.not_atom NoIntro.not_equiv NoIntro.not_refl NoIntro.down piOn₂_live_clash
  atomBlocked_recAtom usable_choice mem_of_choices_each parent_not_mem root_not_blocked
  obs_mem_tracked incomp_mem_tracked collapse_mem_tracked thm_mem_tracked fact_not_blocked
  equiv_not_blocked heredity_prem_blocked gluing_prem_blocked quantInsts_ex_head
  shape_prem_blocked inst_prem_blocked piOn₂_not_blocked piOn₂_noIntro_not_tru
  piOn₂_upper_imp_not_tru

open ULFormal.Pi in
-- MT-5 (2) read for Π(Σ) in full: ∨E over a cover whose conclusion lies in U(Σ, ∅).
#check_axioms cut_mem piOn₂_cut_self_live piOn₂_gluing_live piOn₂_mt5_or_elim_cut
  piOn₂_mt5_or_elim_full piOn₂_mt5_gluing_full pi_mt5_or_elim_full pi_mt5_gluing_full

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-5 (2) in full: non-vacuity witnesses, a query-level conditional that is never Live, and an
-- algebra without B ⊓ B = B under which ∨E fails on a vacuous cell.
#check_axioms coveredPair_meetSelf queried_checked queried_closed queried_closed_nil
  queried_reflItems queried_strata queried_values queried_cells nonvacuous_or_elim_full
  nonvacuous_gluing_full queriedImp_closed queriedImp_strata nonvacuous_upper_imp meetNotSelf_laws
  notSelf_checked notSelf_closed notSelf_closed_nil meetNotSelf_values

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-4 (3) needs the items of the added observations in U(Σ₀, ∅): a refutation over U(Σ₀, Q).
#check_axioms queriedAll_laws queriedAll_checked queriedAll_derivable queriedAll_values₀
  queriedAll_values₁ queriedAll_clear queriedAll_refutes

open ULFormal ULFormal.Pi in
-- Query conservativity: splitting the well-founded semantics, and the rules over U(Σ, ∅).
#check_axioms derivable_split gamma_split chain_split chain_sub_afpTrue afpTrue_sub_chain
  afpTrue_split wfs_split isWFM_split wfsValue_split mem_orElimInsts mem_of_single
  shapeInsts_key equivInsts_key shapeInsts_lower equivInsts_lower instances_lower piOn_lower
  instances_mono piOn_mono pi_lower_iff pi_split pi_query_conservative pi_query_conservative_model

open ULFormal ULFormal.Pi in
-- MT-6 read for Π(Σ): Retract, Withdraw and what they keep, domination, (1) and (2).
#check_axioms retract_shrinks withdraw_shrinks State.Shrinks.addObs univ_shrinks
  State.Shrinks.minimalCovers_below State.Shrinks.shapeInsts_below State.Shrinks.gluing_dominated
  State.Shrinks.instances_dominated State.Shrinks.piOn₂_dominated Derivable.of_dominated
  Derivable.of_sub piOn₂_derivable_shrinks pi_derivable_shrinks piOn₂_mt6_reveal_only
  pi_mt6_reveal_only pi_mt6_retract_reveal_only pi_mt6_withdraw_reveal_only
  piOn₂_mt6_reveal_only_addObs piOn₂_mt6_open_unless_derivable pi_mt6_open_unless_derivable
  piOn₂_obs_false piOn₂_mt6_true_through_safe_slots pi_mt6_true_through_safe_slots piOn₂_nil_rules
  piOn₂_mt6_reinstatement observation_mem_univ pi_mt6_reinstatement

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-6 non-vacuity witnesses, and the counterexample of MT-6 (3).
#check_axioms derivable_of_gamma not_derivable_of_gamma noOpposite_of_check safe_of_check
  topOnly_refl observeRetract_checked retractObserve_checked vertical_values vertical_readings
  pi_mt6_vertical_non_commutative quarantined_checked reinstated_checked quarantined_values
  reinstated_values nonvacuous_retract_reveal_only unconflicted_checked
  nonvacuous_withdraw_reveal_only coverState_checked coverDropped_checked nonvacuous_cover_withdraw
  nonvacuous_retract_open nonvacuous_reinstatement nonvacuous_true_through_safe_slots

open ULFormal.Pi in
-- MT-8b read for Π(Σ): the record a recorded theorem supplies, its dependencies and the order of
-- observations.
#check_axioms mt8b_live_only_while pi_mt8b_live_only_while mt8b_supplies pi_mt8b_supplies
  thm_liveRule_mem pi_thm_liveRule_mem inForce_withObs instances_withObs piOn₂_withObs withObs_shrinks
  pi_withObs pi_mt8b_order_independent State.Shrinks.inForce State.freshId_ne

open ULFormal.Pi ULFormal.Pi.Examples in
-- Recorded theorem examples: a theorem whose rule crosses disjoint boundaries, and MT-8b witnesses.
#check_axioms crossState_checked crossing_premise crossing_covers crossState_thmLive
  nonvacuous_supplies retracted_checked nonvacuous_live_only_while_retract withdrawn_checked
  nonvacuous_live_only_while_withdraw reordered_sameMem nonvacuous_order_independent
  reflState_checked nonvacuous_reflection_value

open ULFormal.Pi in
-- The three programs of the gate of RefineBoundary and Π(Σ, Q): which lies within which.
#check_axioms loop_mono foldl_add_le univ_mono_roots univ_sub_withOwn State.Within.instances
  evidenceAlg_covers evidencePart_within instances_speaks instRulesContesting_mem settles_sub_speaks
  speaks_sub_contests pi_sub_contests silenced_mono

open ULFormal.Pi in
-- The items and the instances that the gate adds to those of Π(Σ, Q).
#check_axioms univ_withOwn_sub grown_univ Grown.equiv_mem Grown.shape Grown.inside Grown.outside

open ULFormal.Pi in
-- No loosening: over the items of Π(Σ, Q), what is certain in the three programs is true there, and what
-- is not false there is possible.
#check_axioms LiveAll.mem LiveAll.bare LiveAll.recAll own_item_rules gluing_rules LiveAll.live
  RecAll.record mem_thmInsts_withOwn Grown.source Grown.spread Grown.theorem_rule prems_split
  Grown.head_derived obs_heads speaks_derivesWithin noLoosening settled_true_pi
  nonvacuous_grown_univ nonvacuous_recAll speaks_of_liveAll liveAll_of_speaks certain_of_speaks
  nonvacuous_grown_spread nonvacuous_grown_inside nonvacuous_settled_true nonvacuous_noLoosening

open ULFormal.Pi in
-- MT-7 read for the transitions model: RefineBoundary, the M1 + M2 check and downstream states.
#check_axioms BoundaryAlgebra.Grows.refl BoundaryAlgebra.Grows.trans State.tracked_sub Step.grows
  Step.tracked_sub Step.keeps_observation Step.refinements_sub Reach.grows Reach.tracked_sub
  Reach.refinements_sub pi_refine State.refine_records Refusal.verdict_ne_admitted
  m1m2_of_verdict

open ULFormal.Pi in
-- MT-7 (1), Non-Erasure, and the statuses it reads; the revision obligations.
#check_axioms pi_refuted_iff mem_instances_of_base canon_mem_univ pi_counterexample_refutes
  pi_mt7_non_erasure State.keptOf_ok refinementObligations_iff refinementObligations_of_true

open ULFormal.Pi in
-- MT-7 (2)–(5): what the check reads from the three programs of the gate (CORE-23).
#check_axioms gateRead_possible gateRead_certain silence_certain NoLoosening.true_possible
  NoLoosening.false_of_not_possible NoLoosening.true_of_certain RecordedTheorem.inForce_loosened
  canon_mem_univ_of_query gateRead_covers

open ULFormal.Pi in
-- MT-7 (2)–(5): the conditions the M1 + M2 check admits on, and the links that M1(i) follows.
#check_axioms withValues_eq_none withRead_eq_none preRefusal_none parentsRefusal_none
  Item.lits_atoms mem_litAtoms linkMoves_mem
  linkEdge_mem linkStep_sub touchStep_sub touches_mem linkReach_mem
  m1iRefusal_none m1iiRefusal_none m1iiiRefusal_none m1ivRefusal_none m1m2_sound

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-7 examples: the proxy refused and admitted (Corollary (a)), an honest proxy (Corollary (b)),
-- a downstream state for (1), and a bare extensional excision.
#check_axioms lake_refused lake_admitted honest_law_admitted honest_proxy_admitted honest_patterns
  afterRefine_downstream nonvacuous_non_erasure afterRefine_collision excision_named_refused
  lake'_closed₀ lake'_closedBind lake'_closedProbes
  nonvacuous_m1m2_sound owed_downstream owed_obligations nonvacuous_refinement_obligation

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-7 (2) examples: a request refused through each kind of link of CORE-22, and admitted without
-- it; a path as a term, and M1(i) met and not met.
#check_axioms bare_admitted bare_closed conditional_refused conditional_admitted onTarget_refused
  constrained_refused constrained_admitted incompatible_refused incompatible_admitted
  incompatible'_refused incompatible'_admitted nonvacuous_linkReach conditional_not_met
  nonvacuous_nonCircular cell_refused belowTarget_admitted congruence_refused congruence_admitted
  theoremBase_refused theoremBase_admitted theoremGround_refused theoremGround_admitted
  closedReflection_refused closedReflection_admitted reflectionAhead_refused
  reflectionAhead_admitted stageless_admitted reflectionThrough_refused
  reflectionThrough_admitted

open ULFormal.Pi ULFormal.Pi.Examples in
-- What the gate reads (CORE-23): certain beside possible, two parents, a stage without an evaluation, an
-- ambiguous meet, what a proof introduces, and an obligation that is true in Π(Σ, Q).
#check_axioms certain_beside_possible contested_unbound twoParents_refused twoParents_unread
  oneParent_admitted failedStage_refused failedStage_admitted crossedMeet_refused crossedMeet_admitted
  introducedReflection_refused introducedReflection_admitted introducedIdentity_admitted
  requiredIdentity_refused owing_closed nonvacuous_obligation_of_true

open ULFormal.Pi in
-- The sort check of a request, which the M1 + M2 check runs before the others.
#check_axioms Refinement.inSort_eq_true

open ULFormal.Pi in
-- MT-10: transitions as labels, where a refinement's record sits in a run, and the state with a
-- request's records erased.
#check_axioms Label.refinements_apply Label.refine_apply Label.run_refine State.refineAll_nil
  State.refineAll_refine Label.run_split pi_mt10_permute Label.step Step.label Reach.head
  Label.reach_run
  Refinement.sameRequest_self State.noCopy_of_not_mem State.unrefine_of_noCopy
  State.unrefine_refine_same State.unrefine_refine_other Label.unrefine_apply State.NoCopy.apply
  Label.unrefine_apply_of_keeps Label.unrefine_apply_of_drops Label.unrefine_run

open ULFormal.Pi in
-- MT-10 (1)–(4) and C4: standing verdicts, the two orders of a refinement and a transition, and
-- the provenance of a narrowing.
#check_axioms m1m2Refusal_of_verdict pi_unrefine standingRefusal_eq standingRefusal_refine_same
  pi_mt10_admission pi_mt10_run
  pi_mt10_order_admitted pi_mt10_order_admitted_refused pi_mt10_order_refused_admitted
  pi_mt10_standing_sound mem_refinementObligations mem_standingObligations narrowingProvenance_eq
  mem_narrowingProvenance narrowingProvenance_complete standing_in_provenance
  obligation_in_provenance

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-10 examples: a proxy standing at admission, both orders of a refinement and a transition,
-- and each kind of transition that leaves an admitted refinement standing refused.
#check_axioms lake'_noCopy nonvacuous_standing_at_admission nonvacuous_standing_sound
  nonvacuous_run tagged_admitted nonvacuous_order_admitted nonvacuous_permute
  nonvacuous_order_refused_admitted nonvacuous_obligation_in_provenance ground_retracted_refused
  nonvacuous_witness_ground_retracted_after counterexample_retracted_refused
  nonvacuous_counterexample_retracted_after alias_observed_refused nonvacuous_alias_observed_after
  structAlg_grows structLake_admitted contingent_declared_refused nonvacuous_contingent_declare_after
  collapsed_admitted collapse_withdrawn_refused nonvacuous_collapse_withdrawn_after

open ULFormal.Pi in
-- MT-11: steps labelled with their constructor, runs of a set of kinds, one step keeping the frame
-- (0), and what a run without gating steps keeps (a)-(c), for the claimant too.
#check_axioms KeepsFrame.refl KeepsFrame.trans pi_mt11_claimant pi_mt11_claimant_no_observe
  StepK.toStep Step.toStepK ReachBy.toReach pi_mt11_step pi_mt11_step_outside pi_mt11_b
  pi_mt11_a_keeps pi_mt11_a pi_mt11_c shapeInsts_frame pi_mt11_b_enumeration
  pi_mt11_b_enumeration_c pi_mt11_b_covers pi_mt11_claimant_run

open ULFormal.Pi ULFormal.Pi.Examples in
-- MT-11 witnesses: a run of the claimant's kinds on the swan inquiry, and a Retract after which
-- the - record that (a) keeps is gone.
#check_axioms lake_refine_step lakeRun lakeRefinedRun nonvacuous_mt11_step nonvacuous_mt11_step_outside nonvacuous_mt11_run
  nonvacuous_mt11_step_outside_slot
  nonvacuous_mt11 lakeRetracted_no_record retract_control_mt11

open ULFormal.Pi.Defs in
-- MT-2: the formation check is the conditions; the model, its leastness and its hierarchy.
#check_axioms checkDefs_ok_iff mem_reach strictlyPositive_iff ev_congr ev_mono ev_eq_of_agree
  not_reach_of_flagged atRoot_layer mt2_interpretation mt2_least mt2_hierarchy mt2_curry_blocked

open ULFormal.Pi.Defs in
-- MT-2: the definitions of each level are admissible, and their model is a model of them.
#check_axioms itemLevel_congr refNames_of_refls levelOf_upTo admissible_upTo mt2_level_model

open ULFormal.Pi.Defs ULFormal.Pi.Defs.Examples in
-- MT-2 examples: the vectors, G1, the Liar and a domain constraint.
#check_axioms v1_no_model v2_no_model v3_model v4_no_model g1_stratified g1_positive g1_not_cover
  g1_no_model liar_gap_model liar_no_two_valued exC_model v1_refused v2_refused v3_refused
  v4_refused crossStage_checked crossStage_K0_verified crossStage_K1_unverified
  crossStage_K1_unrefuted stream_checked stream_unverified evenOdd_checked evenOdd_E_verified
  evenOdd_O_verified g1_refused liar_refused exC_refused

open ULFormal.Pi.Defs ULFormal.Pi.Defs.Examples in
-- MT-2 non-vacuity witnesses.
#check_axioms crossStage_admissible nonvacuous_mt2_interpretation stream_comp stream_admissible
  nonvacuous_mt2_least nonvacuous_mt2_hierarchy nonvacuous_mt2_level_model
  nonvacuous_mt2_curry_blocked

open ULFormal.ND in
-- MT-8a, the proof checker: every derivation it accepts is one of its rules.
#check_axioms check_derives_cells check_derives verify_derives

open ULFormal.ND in
-- MT-8a for the checker: soundness for bilateral Kripke models, and the countermodels.
#check_axioms forces_mono derives_sound check_sound verify_sound safe_forces M₁_forces
  chk_mt8a_no_lem chk_mt8a_no_dne chk_mt8a_no_dne_open chk_mt8a_no_efq M₂_int M₂_forces
  chk_mt8a_int_no_lem chk_mt8a_int_no_wlem chk_mt8a_int_no_dne chk_mt8a_efq chk_mt8a_admit_no_exfalso

open ULFormal.ND in
-- MT-8a: NJ_min and NJ simulated in the checker.
#check_axioms nj_simulation nj_verify

open ULFormal.ND ULFormal.Pi in
-- MT-4: every derivation the proof checker accepts is chained, and so is the theorem it records.
#check_axioms Climb.trans Climb.mono Climb.covs_sub check_chained_cells check_chained verify_chained
  admitDerivation_chained recorded_chained recordOf_grounds recordOf_covers recordOf_chained
  recordOf_admitted State.thmChained_of_admitted

open ULFormal.Pi in
-- MT-8a part 1: under No-Gluts a state's records are its Live ones and its rules fire.
#check_axioms piOn₂_rec_twin piOn₂_derivable_twins piOn₂_mt8a_live_iff_record pi_mt8a_live_iff_record
  piOn₂_mt8a_no_quarantine pi_mt8a_no_quarantine piOn₂_mt8a_fires pi_mt8a_fires
  piOn₂_mt8a_no_pos_bot pi_mt8a_no_pos_bot

open ULFormal.ND.Examples in
-- MT-8a: the reproductions evaluated, and a non-vacuity witness for each theorem with a premise.
#check_axioms r3_refl_lem_true r3_refl_lem_false r3_refl_dne r3_p_lem r3_undetermined_refused
  r5_closed_bot r5_closed_bot_unrecordable r5_efq r5_efq_not_admitted r6_min_refused r6_core_refused
  r6_int r6_int_not_admitted r2_disjoint_refused r2_unknown_refused r2_overlap pLemC_grounds
  nonvacuous_verify_derives nonvacuous_verify_sound nonvacuous_chk_mt8a_no_lem
  nonvacuous_chk_mt8a_no_dne nonvacuous_chk_mt8a_no_efq dne_assumed nonvacuous_chk_mt8a_no_dne_open
  nonvacuous_chk_mt8a_int_no_lem nonvacuous_chk_mt8a_int_no_wlem nonvacuous_chk_mt8a_int_no_dne
  nonvacuous_chk_mt8a_efq pLem_admitted nonvacuous_chk_mt8a_admit_no_exfalso njTaut njEfq
  nonvacuous_nj_simulation nonvacuous_nj_verify closedAllModel_isWFM closedAll_noGluts
  nonvacuous_pi_mt8a_live_iff_record nonvacuous_pi_mt8a_no_quarantine nonvacuous_pi_mt8a_fires
  nonvacuous_pi_mt8a_no_pos_bot

open ULFormal.ND.ExamplesChained in
-- MT-4: the chaining of admitted derivations, the non-vacuity witnesses, one of them a record in the
-- kernel's shape on a larger algebra.
#check_axioms alg_meetIn alg_meetBelow meetS_overlap env_reads deriv_check deriv_admitted
  deriv_covers obs_live_slot bases_named state_checked nonvacuous_check_chained
  nonvacuous_recordOf_chained nonvacuous_thmChained_of_admitted derivK_admitted derivK_covers
  basesK_named thmK_ne grownAlg_keeps grown_checked nonvacuous_kernel_record_chained
  derivOwn_admitted recordOf_own

#check_all_axioms

#check_sources
