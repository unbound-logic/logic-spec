# Overview of `UL-Core`

A first reading for someone new to the specification. It is non-normative: [`spec/`](../spec/core.md) governs, and this page adds nothing to it. Names such as CORE-14 and MT-7 are items of the [core specification](../spec/core.md) and results of its [metatheory](../spec/metatheory.md), each with the status that its label gives it there. [Related work](related-work.md) says where these ideas appear in the literature, and the [glossary](glossary.md) marks where a familiar word has a local sense.

## What it is for

`UL-Core` is a logic for an inquiry that is still under way. The inquirer enters observations for and against claims, and says where each one holds. `UL-Core` works out what they support, where they conflict, and which results may still be used to infer something further. When an observation is added or taken back, the answer is worked out again.

Three terms carry the rest of this page.

- A **boundary** `B` is the domain or the conditions that a claim is made about: the swans, or water at a pressure of 1 atm. A narrower boundary lies below a broader one and inherits its records ([CORE-4](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics), [CORE-9](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus)).
- An **inquiry state** `Σ` holds what the inquirer has entered: the boundaries and the objects in them (the specification calls these *handles*), observations, and constraints such as "these two claims are incompatible" ([CORE-7](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics)).
- A **record** is what `Σ` supports: that a claim `A` is witnessed on `B`, written `+A`, or that it is excluded there, written `-A`. It rests on one or more grounds: an observation, a record on a broader boundary, or an inference. That `A` is not witnessed does not mean that it is excluded ([CORE-8](../spec/core.md#3-dual-polarity-semantics-provenance--derivation-calculus)).

## Two questions about a claim

`UL-Core` asks two questions about a claim `A` on `B`, and answers them separately ([CORE-14](../spec/core.md#5-evaluation-program), which reads the first answer from its atoms `rec` and `coll`, and the second from `live`).

**What is recorded?** This is the *local status* of `A` on `B`:

| Local status | Records of `A` on `B` |
| :--- | :--- |
| `Open` | none that is settled |
| `Grounded` | `+A` only |
| `Excluded` | `-A` only |
| `Collision` | both, or possibly both |

**May a record be used?** This is its *authority*. A `Live` record may be used as a premise. A `Quarantined` record may not. A record is `Quarantined` when `A` is in a settled conflict on `B` or on some boundary below it, or when every ground it has rests on a `Quarantined` record. Where it cannot be settled whether one of these holds, the record is `Undetermined`, and may not be used either (CORE-10).

The two answers can differ. Let `A` be observed on `B` and excluded on a narrower `B2`, and let `B1` be another part of `B`, disjoint from `B2`:

| Boundary | Local status of `A` | Authority of `+A` |
| :--- | :--- | :--- |
| `B2` | `Collision`: it inherits `+A` and has `-A` of its own | `Quarantined` |
| `B` | `Grounded`: nothing on `B` itself excludes `A` | `Quarantined`: `A` is in `Collision` on a part of `B` |
| `B1`, which only inherits `+A` | `Grounded` | `Quarantined`: it rests only on the record on `B` |
| `B1`, if `A` was also observed there | `Grounded` | `Live` |

A single answer would hide either what was recorded on `B` or the trouble below it. A conflict takes authority from the same claim on every boundary above it, and from what rests only on it. It can also put further claims in conflict, as described below. It does not make everything derivable, and records that it does not reach keep their authority.

**A possible conflict is reported as a `Collision`.** Suppose `A` and `C` are both observed, and are declared incompatible. If `+A` is `Live`, it excludes `C`, which puts `C` in conflict, and then `+C` is not `Live`. In the same way, a `Live` `+C` puts `A` in conflict. So each claim is in conflict only if the other is not, and nothing decides between them. `UL-Core` does not pick a winner. It treats both conflicts as *undefined*, neither settled nor ruled out (its semantics is the three-valued well-founded model of a set of rules), and reports both claims as `Collision`, marked as possible, with `Undetermined` authority. To report `Grounded` would hide a conflict that the records may contain. The price is false alarms: some reported conflicts would not arise in any way of settling the undefined points ([`audit-wfs-collision-over-report`](design-review.md#audit-wfs-collision-over-report)).

**How far a conflict travels from one claim to another** depends on the premises of the rules between them. CORE-14 lists, rule by rule, which premises must be `Live` and which only have to be recorded. Some rules have both, so the premise decides, not the rule.

- A premise that must be `Live` stops a settled conflict. If only `A` and `A → ~Q` (if `A`, then the opposite of `Q`) are observed, they exclude `Q`. If `-A` is observed as well, `A` is in a settled `Collision`, that step is no longer taken, and `Q` is `Open`. Studies of defeasible reasoning call this *ambiguity blocking*.
- A premise that only has to be recorded can pass the conflict on. The same `-A` excludes `A ∧ C` (both `A` and `C`), so if `A ∧ C` was observed, it is in `Collision` too. This is *ambiguity propagation*.
- A possible conflict can pass through premises of both kinds. In the example above, `A` and `C` are incompatible and each is in a possible conflict. If `A → ~Q` and `Q` are observed as well, `Q` is in a possible conflict too. If `A ∧ C` is observed as well, so is `A ∧ C`.

**A conflict on `⊥` reaches further than one might expect.** The absurd claim `⊥` is excluded on every boundary, so its opposite `~⊥` is witnessed there, and other conclusions may rest on that. Suppose that `P` and `P → ⊥` are observed on `B2`, and that nothing else there bears on them. They put `⊥` in a possible conflict there. Its exclusion is then no longer `Live` on `B2`, nor on any boundary that is known to share a part with `B2`, such as `B`. A conclusion that has no other record there, such as `D` drawn from `~⊥ → D`, becomes `Open`, although `D` has nothing else to do with `P`. In this example `B1`, which is disjoint from `B2`, is not affected: `⊥` stays excluded there with a `Live` record, and `D` stays `Grounded`. In other cases the effect can reach `B1`: a record that it only inherits from `B` can lose its authority, as in the table above, and so can what depends on that record. This is how `UL-Core` behaves now; [related work](related-work.md#defeasible-reasoning-and-argumentation) compares it with the postulate of non-interference.

## From a conflict to a narrower claim

A `Collision`, settled or possible, comes with a *revision obligation*, which lasts as long as the conflict (CORE-10). `UL-Core` proposes no repair. What to change is left to the inquirer, who usually takes back an observation or a constraint. If they give up a broad claim, they may want a narrower one in its place.

That step can be abused, since any refuted generalization can be rescued by cutting out whatever refuted it. So a request to narrow a general claim, `RefineBoundary`, passes a gate of two conditions, `M1` and `M2` (CORE-7).

**`M2` is about the old claim.** It must be refuted on its own boundary by what else is recorded, and for certain as [core.md](../spec/core.md) CORE-23 defines it; its own record counts for neither side. A conflict on a part of that boundary is not enough. As the table above shows, it takes authority from the claim about the whole and leaves its local status alone, so a counterexample that was recorded only for a part has to be recorded for the whole as well, usually by entering it there, as the [boiling-point example](../spec/worked-examples.md#1-multi-regime-collision-quarantine--boundary-refinement) does.

**`M1` is about the criterion** that decides which objects are kept. Suppose "all swans are white" is entered for the boundary of all swans, and `swan_402` is observed there not to be white. A single swan is an object on that boundary, not a part of it with records of its own, and one such counterexample refutes the general claim. So the claim is in `Collision` there.

| Criterion: keep the swans that are | Answer of `M1` |
| :--- | :--- |
| white | refused: this repeats the claim |
| not Australian, when it is recorded that whatever is not Australian is white | refused: the criterion is tied to the claim |
| not `swan_402` | refused: this only names the counterexample |
| not Australian, when nothing is recorded about where any other swan lives | refused: no swan that would be kept is known to meet the criterion |
| not Australian, when `swan_402` is known to be Australian and `swan_101` is known not to be | admitted |

The last two rows turn on whether some kept object, not itself a counterexample, is known to meet the criterion. The specification calls this an *independent excess-content witness*. The name recalls what Popper and Zahar asked of a theory that is changed to save it ([related work](related-work.md#narrowing-a-refuted-claim)). `M1` asks for neither: the new claim need not be independently testable or predict anything new, and the witness may have been recorded before the counterexample.

An admission records that the narrowing passed. It is no evidence for the new claim, "all swans that are not Australian are white". That is a claim of its own, and it is `Open` until something supports it. `M2` also keeps the refutation: the narrowing does not erase it, and the old claim stays refuted on its boundary for as long as the observation of `swan_402` stands (MT-7). The old conflict goes on as well. It ends when the inquirer takes back "all swans are white", before or after the request: that claim is then `Excluded`, and has no obligation.

An admitted narrowing is tested again in every later state of the inquiry (CORE-16). If the report that `swan_101` is not Australian is taken back, `M1` would now refuse, and the narrowing is flagged. A flag is a report: it undoes nothing, changes no status, and goes away when the tests are passed again.

This closes a loop. A counterexample on any part takes authority from the claim about the whole, and that is the pressure to narrow it. The gate tests the narrowing. The narrower claim, once something supports it, can be used, and can meet a counterexample of its own.

The gate has limits.

- **It is optional.** A general claim can be entered as an observation, and so can a narrower one, with no request and no flag. The interface of [CORE-21](../spec/core.md#2-boundary-algebra--inquiry-state-dynamics) gives the steps of an inquiry to different parties: the one that requests a narrowing cannot enter observations. The one that enters them can still go round the gate. And "every swan that is not Australian is white", stated about all swans, is another claim and not a narrowing: it needs no request, and it leaves the refuted claim refuted.
- **It reads records, not the world.** It cannot detect a fabricated observation ([MT-7](../spec/metatheory.md#4-inquiry-dynamics--anti-immunization)).
- **It does not check that the counterexample is left out.** A narrowing that keeps it can be admitted, and the narrower claim is then refuted from the start.
- **It cannot tell a law from another name.** `M1` refuses a criterion from which recorded laws, exclusions or theorems lead to the narrower claim, such as "whatever is not Australian is white", although that may be a discovery and not a way round the claim. Nothing in the records tells the two apart, so this is a limit and not an open problem ([`audit-m1-lawful-entailment-overblocking`](design-review.md#audit-m1-lawful-entailment-overblocking)). A tie that nobody recorded passes.
- **It judges one narrowing at a time.** A claim that is narrowed twice can rest on the criterion of the first narrowing, through a tie that was recorded for the last boundary only. Neither narrowing is refused or flagged for it ([`narrowing-in-several-steps`](design-review.md#narrowing-in-several-steps)).
- **It has other open problems.** The specification does not say in so many words when a claim may be narrowed ([`refinement-opening-condition`](design-review.md#refinement-opening-condition)). And where the counterexample was inferred, not observed, the refutation can still be lost. The narrowing itself changes no status, with one exception that it shares with every other step: a record that speaks of what was known so far takes its value once a step is made, and that can take away what the refutation rested on. But the party that asks for the narrowing may also record theorems. A theorem can take such a refutation away, or an exclusion that kept a criterion out ([`audit-theorem-tracking-erasure`](design-review.md#audit-theorem-tracking-erasure)). And where the records leave something undecided, the way a request is written can hide such an exclusion from the check ([`audit-request-item-in-own-check`](design-review.md#audit-request-item-in-own-check)).

## Evaluation and proof

Two parts of `UL-Core` draw conclusions, and they are kept apart.

- **Evaluation** computes the status and authority of claims from `Σ` (CORE-14). It goes case by case through the boundaries and objects that `Σ` declares.
- **The proof checker** checks a derivation that someone has written, in the style of natural deduction. It can establish a general claim without going through the cases, and it may start from `Live` records ([CORE-13](../spec/core.md#4-boundary-specialization-theorems), [MT-8a](../spec/metatheory.md#5-four-tier-specialization--finite-domain-classical-valuation)).

A checked derivation changes no answer of evaluation by itself. It counts only once it is admitted into `Σ` as a theorem. The record that the theorem supplies is `Live` only while the observations and covers that the proof names still stand and the records it started from are still `Live` (MT-8b).

Minimal, intuitionistic and classical reasoning apply under conditions that CORE-13 states. For classical reasoning they include that the state no longer changes, that the domains are finite, and that every atomic claim is settled one way. The classical truth tables then hold (MT-9).

## What it does not claim

- **Completeness.** What the proof checker accepts is sound for the models stated in MT-8a. The specification does not claim, for any semantics, that everything valid can be derived. An earlier claim of that kind, about the intuitionistic case, was withdrawn (MT-8b).
- **Classical first-order logic.** MT-9 is about finite structures. What is valid in all finite structures is not the same as what is valid in all structures (Trakhtenbrot's theorem).
- **Telling a law from an accident.** "Not Australian" may mark a real difference between swans, or it may only happen to separate the swans seen so far. No check on the form of a request can tell which. That is left to new observations (the Remark of MT-7).

## What it leaves out

- **Defaults.** A claim with no record is `Open`. No claim gets a record because its contrary was not recorded.
- **Priorities.** The inquirer cannot rank rules or sources, so no conflict is settled by a priority.
- **Weights.** Observations are not counted or graded. Fifty witnesses against one exclusion are a `Collision`, just as one against one is.
