# Security Policy

## Reporting a vulnerability

Report vulnerabilities privately through GitHub's private vulnerability reporting: open the repository's **Security** tab and choose **Report a vulnerability**, or go to <https://github.com/unbound-logic/logic-spec/security/advisories/new>. Only the maintainer sees the report, and the discussion and any fix stay in that private advisory until it is published. Please do not open a public issue or pull request for a vulnerability before then.

A useful report names the commit or release, the affected file, and the steps or input that show the problem.

## Scope

This repository holds a specification, a TypeScript reference kernel with its tests, and the tooling that verifies them. Reports are welcome for, among others:

- the GitHub Actions workflows in `.github/workflows/`, such as a way for a pull request to read a secret, gain write access, or pass a required check it should fail;
- the repository's supply chain: the pinned actions and the npm packages in `package-lock.json`;
- the reference kernel accepting input in a way a program that relies on it could be harmed by.

A disagreement between the specification and the kernel, or a soundness question about the specification itself, is part of the design work recorded in `docs/design-review.md`; when it is not sensitive, a public issue is the place for it. When in doubt, report privately.

## Supported versions

Fixes land on `main` and in the next release. Earlier releases are not patched.

## Response

The repository has one maintainer, who reads reports as time allows; there is no fixed response time. A confirmed vulnerability is fixed on `main` and disclosed through the advisory, crediting the reporter unless they ask otherwise.
