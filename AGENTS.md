# AGENTS.md — `unbound-logic/logic-spec`

This repository is the living specification (`logic-spec`) under the `unbound-logic` organization for designing an end-to-end logic system from first principles. This file is the tool-agnostic Single Source of Truth for this repository's epistemic stance, reasoning guardrails, and workflow, within the organization charter cited in §1.

## 1. Epistemic Stance

- The epistemic stance is in [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md).

## 2. Collaboration & Reasoning Guardrails

Guardrails 1 to 4, the Anti-Inertia Audit, the Constructive Socratic Challenge, Terminology Hygiene and the Anti-Triviality Test, are in [`inquiry-guardrails`](docs/rules/inquiry-guardrails.md).

5. The Claim Status Ladder, with the labels of definitions, the identifiers of claims and the tests bound to them, is in [`claim-status`](docs/rules/claim-status.md).

## 3. Language Split

- The language of artifacts and of the dialogue is in [`agent-conduct`](docs/rules/agent-conduct.md).

## 4. Workflow & Build-from-Zero Policy

- The confirmation each change needs is [`confirm-before-changing`](docs/rules/agent-conduct.md#confirm-before-changing).
  - A `v*` tag, a change of the repository's settings and a change outside a pull request: [`confirm-each-tag`](docs/rules/release-process.md#confirm-each-tag).
- How the repository grows, and how it follows dev-method, is in [`project-records`](docs/rules/project-records.md).

## 5. Git & Commit Conventions

- The commits are in [`agent-conduct`](docs/rules/agent-conduct.md).
- How a change merges is in [`merge-flow`](docs/rules/merge-flow.md).
