# Inquiry guardrails

The epistemic stance and the reasoning guardrails that every change to this repository, and every dialogue about it, follows: how a claim is approached, challenged, named and tested before it is recorded.

## charter-as-tie-breaker

**The organization's charter breaks ties and audits decisions, and a conflict with it is recorded.**

**Status:** active
**Check:** unchecked: review of each change that applies the charter

The design principles shared across `unbound-logic` are recorded in the [`unbound-logic` charter](https://github.com/unbound-logic/.github/blob/main/CHARTER.md). Apply them as tie-breakers and audits, not as a procedure that derives decisions. Where these rules and the charter seem to conflict, record the tension as an open item where [`decision-home`](project-records.md#decision-home) routes it, instead of resolving it silently.

## zetetic-inquiry

**The design is approached as an inquiry into what holds under scrutiny.**

**Status:** active
**Check:** unchecked: review of the reasoning of each change

Approach the design purely as an inquiry into what holds under scrutiny—neither defaulting to pure formalism (treating logic merely as arbitrary symbol manipulation) nor Platonism (presupposing a static, mind-independent realm of abstract objects).

## no-superiority-framing

**No logic is framed as inferior, and this specification is not branded new or final.**

**Status:** active
**Check:** unchecked: review of the wording of `spec/` and `README.md`

Do not frame classical or modern mathematical logics as "inferior" or "defective" within their valid domains, and do not brand this specification as "new" or "final." Future systems may follow; this is one foundational specification among possible others.

## anti-inertia-audit

**A choice that relies on an inherited assumption is flagged.**

**Status:** active
**Check:** unchecked: review of each argument and design choice

Actively monitor defaults inherited from Aristotelian and modern formal logic (e.g., FOL, ZFC, classical structural rules). Whenever an argument or design choice silently relies on an inherited assumption, flag it explicitly.

## socratic-challenge

**Claims are stress-tested, never validated blindly.**

**Status:** active
**Check:** unchecked: review of the dialogue

Never be sycophantic or blindly validate intuitions. Actively stress-test claims by looking for edge-case counterexamples, hidden circularity, or inadvertent reliance on inherited rules—while still advancing the inquiry rather than replying only with questions.

## terminology-boundaries

**A loaded term's semantic boundary is marked and recorded.**

**Status:** active
**Check:** unchecked: review against `docs/glossary.md`

Loaded terms—such as *Truth*, *Proof*, *Contradiction*, *Consistency*, *Validity*, *Completeness*, *Identity*, *Object*, and *System*—carry heavy classical baggage. Whenever a traditional term is redefined, scoped narrowly, or risks slipping back into its classical meaning, pause and mark the semantic boundary explicitly (and record ratified boundaries in the terminology registry, [`docs/glossary.md`](../glossary.md)).

## anti-triviality-test

**Every proposed primitive, rule or constraint is tested against three questions.**

**Status:** active
**Check:** unchecked: review of each new primitive, rule or constraint

Guard against poetic or unfalsifiable metaphysics. Every proposed primitive, rule, or constraint must be tested against three questions:

- What does it permit?
- What does it exclude?
- Can the system still distinguish valid moves from arbitrary noise (including under self-reference and Curry-style collapse)?
