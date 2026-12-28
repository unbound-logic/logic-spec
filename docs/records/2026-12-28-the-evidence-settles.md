# The evidence settles: what M1 and M2 count as a settled conflict

**Decided:** 2026-12-28 by Norman, in his answers to the manager session's questions on the design. With 「採用 (Recommended)」 ("adopt") he chose that, for `M1` and `M2`, only the evidence settles a conflict. With 「(a) 只拒絕情況一 (Recommended)」 ("refuse only the first case") he chose that a handle on which two records exclude each other through a declared incompatibility cannot be kept, while one with a direct contradiction still can. With 「(a) 可以擋 (Recommended)」 ("it may stand in the way") he chose that every record but the claim's own may contest its refutation. With 「移到下一版 (Recommended)」 ("move it to the next release"), his answer of 2026-12-28 (Taipei), he chose that the reported status is repaired in the next release, and with 「做好就發 (Recommended)」 ("release when it is ready") when this release comes. The texts that go with this decision: 2026-12-28 by Norman, 「A 逐字核准 (Recommended)」 ("approve A word for word") for the texts and 「加上這一條 (Recommended)」 ("add this rule") for the release rule. The Lean statements and definitions it changes: 2026-12-28 by Norman, in his review under `lean-theorem-behind-proof` (a).

## Context

`M1` and `M2` judge what a claimant asks for, and the claimant may add things of its own, such as theorems and the items of its request. The checks read whether a record is `Live`, and a record in a possible conflict is not. So whatever puts an exclusion into a possible conflict takes it out of the check. Two rows of the ledger hold that question, `audit-theorem-tracking-erasure` for a recorded theorem and `audit-request-item-in-own-check` for an item of the request. A third, `refinement-opening-condition`, asks when a claim is refuted enough to be narrowed.

## Options

**The evidence settles (chosen).** The checks read three programs in place of one. The rules that rest on the evidence alone may settle a conflict; the rules that a claimant's additions bring may contest, and may support where they rest on a derivation. What speaks against a request counts as soon as it is possible, what speaks for it only when it is certain. An addition can turn a refusal into an admission only by a checked derivation or a checked narrowing from what the evidence gives, or in the ways CORE-23 items 8 and 9 set apart.

**Refuse the theorem or the request that changes a status ((b) of `audit-theorem-tracking-erasure`).** Rejected: it reads the state once, so a theorem recorded before the exclusion passes, and it needs a standing form of its own.

**Count every exclusion of a kept handle, `Live` or not ((c) of `audit-request-item-in-own-check`).** Rejected: it also refuses a handle whose conflict the evidence itself has settled, and it says nothing of what speaks for a request.

**Two records that exclude each other on a kept handle.** Refusing a direct contradiction as well was offered and not chosen: there both records are observed, so the evidence itself has settled the conflict, and nothing `Live` excludes the handle.

**When a claim counts as refuted.** Two others were offered and not chosen. That no general claim may contest a counterexample: two laws that contradict each other could then both be narrowed, each by the other. That the counterexample must be observed directly: it refuses the usual case, in which a law and an observation give the counterexample.

## Decision

1. CORE-23 defines the acts of the evidence, the boundaries left out, the three programs, what is settled, possible and certain, and what each check reads.
2. `M2` asks for a `-` record of the claim on `B` that is certain, with the claim's own word counted on neither side. `M1` (iii) and (iv), and the obligations, read an exclusion of a kept handle as soon as it is possible, and a witness and the exclusion of an excised handle only when they are certain. `M1` (i) follows the links of every law that is possible.
3. A handle whose exclusion by the criterion is possible and not certain, as when a declared incompatibility sets two observations against each other, can be neither kept nor excised until the evidence settles it. A handle with a direct contradiction can be kept.
4. A refinement target has one parent. While one has more, every request is refused.
5. Before a tag, one green run of the `fuzz` workflow on the commit to be tagged: the property tests of this decision run there with many seeds.

**Scope.** What `M1` and `M2` read. `Π(Σ)`, and with it the reported status of every slot, does not change by this clause. Its repair is a clause of its own and comes later (`audit-theorem-tracking-erasure`).

## Premises

Each was checked on a prototype of the kernel, by the scratch scripts of the design, before Norman was asked; the counts were made again after that. The scripts, the design and its reviews are kept outside the tree.

- A recorded theorem and an item of the request can each put the exclusion of a kept handle into a possible conflict: checked by the tests of the two rows, `test_a_recorded_theorem_can_change_a_verdict_of_m1` and `test_an_item_of_the_request_can_change_a_verdict_of_m1`, before this change turned them round.
- Were the three programs one and the same, the settled and the possible would be what the well-founded model of that program gives: checked by the Lean theorems `settled_self` and `possible_self`.
- For programs that lie in each other, what is certain is true in the well-founded model of the middle one, and what is not false there is possible: checked by the Lean theorems `certain_sub_true` and `notFalse_sub_possible`.
- Of 87 requests written by hand as a user would write them, v1.1.0 admits 76 and this release 69. All 7 are refused by CORE-23, and none by CORE-22: checked by the design's runs of the prototype.
- Of the 1,289 distinct requests that the test suite makes, v1.1.0 admits 535 and this release 363: 155 are refused by CORE-22 and 17 by CORE-23. Most of the 172 come from tests that are newer than v1.1.0, and more than half from those written for CORE-22, so these figures do not say how often a user meets a refusal: checked by the same runs.
- Against the kernel just before CORE-23, which admits 381 of the 1,289, CORE-23 refuses 18, and the same 7 of the 87, most of these 25 until the evidence settles a real conflict: checked by the same runs.
- Of the refinements that the suite records, 16 have a standing refusal and 16 a revision obligation that they did not have under the kernel just before CORE-23. From v1.1.0 far more have a standing refusal, most of them by CORE-22: checked by the same runs.

## Consequences

It permits every narrowing whose support is certain and against which nothing possible speaks. It excludes a narrowing whose admission would rest on a conflict that only the claimant's own additions hold open. A valid move can still be told from noise: a theorem that derives a witness from observations still supports a request, and a conflict that observations settle still excuses.

A conflict that the evidence has not settled can now keep a request out, and some refinements that were admitted carry a standing refusal or an obligation; for whoever upgrades from v1.1.0, most of these refusals come with CORE-22. No record of an inquiry is lost by either. CORE-23 also admits some requests that the kernel just before it refused. In those that `M2` refused, what else is recorded refutes the claim on `B` for certain, and only the claim itself, recorded or derived, or what follows from it, stood in the way of that refutation. The limit on provenance entries now counts only the entries of the state with the claim, and no longer those for what the checks of a request ask besides, so a request that this limit refused can be admitted too.

`2026-12-24-refinements-track-nothing` stays in force. The last of its reopening conditions names a rule on tracking that covers refinements too; CORE-23 changes what the checks read and not what is tracked.

**Reopen if:** a kind of act that belongs to neither side comes into use, so that the list of the acts of the evidence no longer decides it; an honest use needs a claimant's own addition to settle a conflict; or an act of the claimant is found that turns a refusal into an admission in a way CORE-23 does not state.

## Rules changed

- [`release-process`](../rules/release-process.md): [`fuzz-green-before-tag`](../rules/release-process.md#fuzz-green-before-tag), new.
