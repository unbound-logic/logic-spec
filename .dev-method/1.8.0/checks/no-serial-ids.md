---
principle: names-not-numbers
module: core
---
# no-serial-ids

The project names its rules, decisions, todos, quantities and other records by
slugs, and never by a counter. A counter needs somebody to hand out the next
number, so two branches working at once take the same one, and a number says
nothing about what it names.

This check reads the shapes a counter takes when it is written down: a prefix
of capital letters, an optional scope of one or two capitals, and a number,
joined by hyphens, as in `ABC-12` or `ABC-D-12`, anywhere in the tree,
comments included. It leaves out the vendored copy of the method in
`.dev-method`.

The tree is the one every check reads, the same on a laptop as in CI. In a
git work tree it is every file git does not ignore: the files git tracks, and
new files not yet added, so a change is checked before it is committed; a
build's output that `.gitignore` names, such as a local `dist/`, is not read.
Outside a git work tree, build output is told by name instead, at any depth:
`dist`, `build`, `out`, `target`, `vendor`, `coverage` and the other
directories spec-graph's walk skips. Where git fails in a work tree, or cannot
be run where a `.git` is, the tree cannot be told and the run exits 2.
Version control, `node_modules` and another git work tree below the root are
never read, and an `exclude` in the project's own spec-guard configuration
narrows nothing here. The runner says on every run which tree it read.

Identifiers that something outside the project assigns are not serial naming,
and are used as they are. The method leaves out these:

- **The forge's pull request and issue numbers**, `#123`, which this check
  never reads, and the same number written `GH-123`, `PR-123` or `MR-123`.
- **Version numbers**, such as `1.4.2` or `v50.0.1`, which this check never
  reads.
- **Advisory and weakness IDs**: `CVE`, `GHSA`, `RUSTSEC`, `PYSEC`, `GO`,
  `OSV`, `GHSL`, `USN`, `DSA`, `DLA`, `RHSA`, `ALAS`, `MFSA`, `SNYK`, `CWE`
  and `CAPEC`.
- **Standards and algorithms whose name carries a number**, which name no
  record: `UTF`, `UCS`, `ISO`, `IEC`, `IEEE`, `RFC`, `BCP`, `STD`, `ECMA`,
  `ES`, `ANSI`, `NIST`, `FIPS`, `SP`, `PEP`, `JEP`, `JSR`, `KEP`, `EIP`,
  `ERC`, `BIP`, `WCAG`, `SHA`, `MD`, `AES`, `RSA`, `CRC`, `TLS`, `SSL`,
  `DTLS`, `HTTP`, the time offsets `UTC` and `GMT`, and the names `COVID` and
  `GPT`.
- **SPDX licence identifiers**, written as SPDX writes them: every ID on the
  SPDX licence list, version 3.29.0, released on 2026-09-16 and read from
  `https://spdx.org/licenses/licenses.json` on 2026-12-06, such as
  `CC-BY-4.0`, `CC-BY-SA-2.1-JP`, `BSD-3-Clause`, `MPL-2.0` or
  `GPL-2.0-or-later`. The IDs are written out in the expression below, and
  only those are left out: `scripts/spdx-leave-out.mjs`, in the method's
  repository, builds that part from the list, and a later version of the list
  comes in a minor release. An ID is left out where it is a whole token: no
  letter, digit, underscore, dot or hyphen comes before it, and no letter,
  digit, underscore or hyphen comes after it, nor a dot and then a digit. So
  `GPL-30.1`, `MPL-2`, `CC-BY-5.0` and `GPL-2.0-draft` are read as counters,
  while `(MIT OR GPL-2.0-only)`, `LICENSES/CC-BY-4.0.txt` and
  `本作品採用CC-BY-SA-4.0授權` are not. A licence reference, `LicenseRef-` and
  its name, leaves out the ID that ends its name, such as `ORC-1` in
  `LicenseRef-ORC-1.0`, and no other. A licence exception, such as
  `GPL-3.0-linking-exception`, is not on that list, and is declared as an
  external ID.

A project whose tree holds other identifiers from outside, such as a
scanner's check IDs (`DS-0002`), declares them in `dev-method.json`, each as a
pattern a whole ID must match and a `why`:

```json
"externalIds": [{ "pattern": "^DS-[0-9]{4}$", "why": "Trivy's misconfiguration check IDs" }]
```

Two more declarations leave out identifiers that are not records, each by its
prefix, written out: what is left of an ID once its final hyphen and number
are taken off, such as `MT` for `MT-4` or `OI-V` for `OI-V-275`. A
declaration leaves out exactly the IDs whose prefix it names, never a wider
set.

- **Labels**: positions in one reviewed document, such as a paper's numbered
  theorems or a specification's numbered claims, or ordinals that convey a
  sequence. They are left out wherever they are cited:

  ```json
  "labels": [{ "prefix": "MT", "why": "the results of spec/metatheory.md, numbered as a paper numbers its theorems" }]
  ```

- **Product IDs**: the product's own published codes, never reused and
  resolved through a catalogue whose entries carry slug titles, and the
  identifiers of the formats the product handles, with the fixtures that
  prove it. They are left out only in a file that is a declared path or below
  one, cut at a slash:

  ```json
  "productIds": [{ "prefixes": ["ADR", "KEP"], "paths": ["test/fixtures", "src/families.ts"], "why": "the identifier families the product reads in other projects' documents" }]
  ```

  Each path must name a file or a directory of the tree this check reads,
  letter for letter, or the run fails.

spec-guard counts the matches in each file. The runner finds them again with
the same expression, read as JavaScript reads it, as 1.6.0 did, and leaves a
match out in this order: a declared external ID pattern matches it
whole; its prefix is a label's; its prefix is a product ID's and its file is
in that declaration's paths. The runner prints every declaration on every
run, a label, a product ID or a register as JSON writes it, and after this
check how many matches or lines each one left out or refused. One that does
not have the shape [dev-method-json](dev-method-json.md) requires is that
check's finding, so the run fails, and it leaves out nothing. The method's own
list grows only by a minor release; a project's grows in its own
`dev-method.json`, in a pull request a reviewer reads.

A bare letter and number, such as a round written `R12` or a principle written
`P3`, cannot be told from ordinary text (`Q3`, `M1`, `P99`), so it is not read
here: keeping those out is a review judgment. The `quantities` module reads
`Q-` and a number.

A project that renamed the entries of such a register to slugs can keep
numbered ones from coming back. It declares the shape a definition took, as a
JavaScript regular expression, read with the `u` flag and starting with `^`,
that a line is tested against:

```json
"registers": [{ "definition": "^#### R[0-9]+:", "why": "the reproductions of docs/design-review.md, which had numbers" }]
```

The runner holds every alternative of the expression to the start of the
line, as if it were written `^(?:#### R[0-9]+:)`, and then refuses every line
it matches, in the same tree as the rest of this check: every text file git
does not ignore, without `.dev-method`, `node_modules` or another git work
tree below the root. It refuses only the lines the declared expression
matches, so this one leaves a mention such as `R12` in a sentence alone. A
shape that is no regular expression fails the run.

<!-- @assert-absence target="." exclude=".dev-method" regex="true" comments="include" symbol='\b(?=(?:[A-Z]{2,8}(?:-[A-Z]{1,2})?|[A-Z]-[A-Z]{1,2})-[0-9]+\b)(?!(?:GH|PR|MR|CVE|GHSA|RUSTSEC|PYSEC|GO|OSV|GHSL|USN|DSA|DLA|RHSA|ALAS|MFSA|SNYK|CWE|CAPEC|UTF|UCS|ISO|IEC|IEEE|RFC|BCP|STD|ECMA|ES|ANSI|NIST|FIPS|SP|PEP|JEP|JSR|KEP|EIP|ERC|BIP|WCAG|SHA|MD|AES|RSA|CRC|TLS|SSL|DTLS|HTTP|UTC|GMT|COVID|GPT)-)(?!(?<![A-Za-z0-9_.-])(?:AFL-1\.1|AFL-1\.2|AFL-2\.0|AFL-2\.1|AFL-3\.0|AGPL-1\.0|AGPL-1\.0-only|AGPL-1\.0-or-later|AGPL-3\.0|AGPL-3\.0-only|AGPL-3\.0-or-later|APL-1\.0|APSL-1\.0|APSL-1\.1|APSL-1\.2|APSL-2\.0|BOLA-1\.1|BSD-1-Clause|BSD-2-Clause|BSD-2-Clause-Darwin|BSD-2-Clause-FreeBSD|BSD-2-Clause-NetBSD|BSD-2-Clause-Patent|BSD-2-Clause-Views|BSD-2-Clause-first-lines|BSD-2-Clause-pkgconf-disclaimer|BSD-2-Clause-pos-unchanged|BSD-3-Clause|BSD-3-Clause-Attribution|BSD-3-Clause-Clear|BSD-3-Clause-HP|BSD-3-Clause-LBNL|BSD-3-Clause-Modification|BSD-3-Clause-No-Military-License|BSD-3-Clause-No-Nuclear-License|BSD-3-Clause-No-Nuclear-License-2014|BSD-3-Clause-No-Nuclear-Warranty|BSD-3-Clause-Open-MPI|BSD-3-Clause-OpenWebUI|BSD-3-Clause-Sun|BSD-3-Clause-Tso|BSD-3-Clause-acpica|BSD-3-Clause-flex|BSD-4-Clause|BSD-4-Clause-Shortened|BSD-4-Clause-UC|BSD-4\.3RENO|BSD-4\.3TAHOE|BSL-1\.0|BUSL-1\.1|CAL-1\.0|CAL-1\.0-Combined-Work-Exception|CATOSL-1\.1|CC-BY-1\.0|CC-BY-2\.0|CC-BY-2\.5|CC-BY-2\.5-AU|CC-BY-3\.0|CC-BY-3\.0-AT|CC-BY-3\.0-AU|CC-BY-3\.0-DE|CC-BY-3\.0-IGO|CC-BY-3\.0-NL|CC-BY-3\.0-US|CC-BY-4\.0|CC-SA-1\.0|CDDL-1\.0|CDDL-1\.1|CDL-1\.0|CECILL-1\.0|CECILL-1\.1|CECILL-2\.0|CECILL-2\.1|COIL-1\.0|CPAL-1\.0|CPL-1\.0|CPOL-1\.02|DEC-3-Clause|DRL-1\.0|DRL-1\.1|ECL-1\.0|ECL-2\.0|EFL-1\.0|EFL-2\.0|EPL-1\.0|EPL-2\.0|EUPL-1\.0|EUPL-1\.1|EUPL-1\.2|FSL-1\.1-ALv2|FSL-1\.1-MIT|GFDL-1\.1|GFDL-1\.1-invariants-only|GFDL-1\.1-invariants-or-later|GFDL-1\.1-no-invariants-only|GFDL-1\.1-no-invariants-or-later|GFDL-1\.1-only|GFDL-1\.1-or-later|GFDL-1\.2|GFDL-1\.2-invariants-only|GFDL-1\.2-invariants-or-later|GFDL-1\.2-no-invariants-only|GFDL-1\.2-no-invariants-or-later|GFDL-1\.2-only|GFDL-1\.2-or-later|GFDL-1\.3|GFDL-1\.3-invariants-only|GFDL-1\.3-invariants-or-later|GFDL-1\.3-no-invariants-only|GFDL-1\.3-no-invariants-or-later|GFDL-1\.3-only|GFDL-1\.3-or-later|GPL-1\.0|GPL-1\.0\+|GPL-1\.0-only|GPL-1\.0-or-later|GPL-2\.0|GPL-2\.0\+|GPL-2\.0-only|GPL-2\.0-or-later|GPL-2\.0-with-GCC-exception|GPL-2\.0-with-autoconf-exception|GPL-2\.0-with-bison-exception|GPL-2\.0-with-classpath-exception|GPL-2\.0-with-font-exception|GPL-3\.0|GPL-3\.0\+|GPL-3\.0-only|GPL-3\.0-or-later|GPL-3\.0-with-GCC-exception|GPL-3\.0-with-autoconf-exception|HP-1986|HP-1989|IPL-1\.0|LAL-1\.2|LAL-1\.3|LGPL-2\.0|LGPL-2\.0\+|LGPL-2\.0-only|LGPL-2\.0-or-later|LGPL-2\.1|LGPL-2\.1\+|LGPL-2\.1-only|LGPL-2\.1-or-later|LGPL-3\.0|LGPL-3\.0\+|LGPL-3\.0-only|LGPL-3\.0-or-later|LPL-1\.0|LPL-1\.02|LPPL-1\.0|LPPL-1\.1|LPPL-1\.2|LPPL-1\.3a|LPPL-1\.3c|MIT-0|MMPL-1\.0\.1|MPL-1\.0|MPL-1\.1|MPL-2\.0|MPL-2\.0-no-copyleft-exception|MVT-1\.1|NAIST-2003|NASA-1\.3|NBPL-1\.0|NCGL-UK-2\.0|NICTA-1\.0|NLOD-1\.0|NLOD-2\.0|NPL-1\.0|NPL-1\.1|NPOSL-3\.0|NTP-0|OCLC-2\.0|OFL-1\.0|OFL-1\.0-RFN|OFL-1\.0-no-RFN|OFL-1\.1|OFL-1\.1-RFN|OFL-1\.1-no-RFN|OGC-1\.0|OGL-UK-1\.0|OGL-UK-2\.0|OGL-UK-3\.0|OLDAP-1\.1|OLDAP-1\.2|OLDAP-1\.3|OLDAP-1\.4|OLDAP-2\.0|OLDAP-2\.0\.1|OLDAP-2\.1|OLDAP-2\.2|OLDAP-2\.2\.1|OLDAP-2\.2\.2|OLDAP-2\.3|OLDAP-2\.4|OLDAP-2\.5|OLDAP-2\.6|OLDAP-2\.7|OLDAP-2\.8|OLFL-1\.3|OPL-1\.0|OPL-UK-3\.0|OPUBL-1\.0|OSC-1\.0|OSET-PL-2\.1|OSL-1\.0|OSL-1\.1|OSL-2\.0|OSL-2\.1|OSL-3\.0|PDDL-1\.0|PHP-3\.0|PHP-3\.01|PSF-2\.0|QPL-1\.0|QPL-1\.0-INRIA-2004|RPL-1\.1|RPL-1\.5|RPSL-1\.0|SAX-PD-2\.0|SGI-B-1\.0|SGI-B-1\.1|SGI-B-2\.0|SHL-0\.5|SHL-0\.51|SISSL-1\.2|SPL-1\.0|SSPL-1\.0|SUL-1\.0|TGPPL-1\.0|TORQUE-1\.1|TPL-1\.0|UCL-1\.0|UPL-1\.0|VSL-1\.0|YPL-1\.0|YPL-1\.1|ZPL-1\.1|ZPL-2\.0|ZPL-2\.1)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])C-)(?:UDA-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])CC-)(?:BY-1\.0|BY-2\.0|BY-2\.5|BY-2\.5-AU|BY-3\.0|BY-3\.0-AT|BY-3\.0-AU|BY-3\.0-DE|BY-3\.0-IGO|BY-3\.0-NL|BY-3\.0-US|BY-4\.0|BY-NC-1\.0|BY-NC-2\.0|BY-NC-2\.5|BY-NC-3\.0|BY-NC-3\.0-DE|BY-NC-3\.0-IGO|BY-NC-4\.0|BY-ND-1\.0|BY-ND-2\.0|BY-ND-2\.5|BY-ND-3\.0|BY-ND-3\.0-DE|BY-ND-4\.0|BY-SA-1\.0|BY-SA-2\.0|BY-SA-2\.0-UK|BY-SA-2\.1-JP|BY-SA-2\.5|BY-SA-3\.0|BY-SA-3\.0-AT|BY-SA-3\.0-DE|BY-SA-3\.0-IGO|BY-SA-4\.0|PDM-1\.0|SA-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])CC-BY-)(?:NC-1\.0|NC-2\.0|NC-2\.5|NC-3\.0|NC-3\.0-DE|NC-3\.0-IGO|NC-4\.0|NC-ND-1\.0|NC-ND-2\.0|NC-ND-2\.5|NC-ND-3\.0|NC-ND-3\.0-DE|NC-ND-3\.0-IGO|NC-ND-4\.0|NC-SA-1\.0|NC-SA-2\.0|NC-SA-2\.0-DE|NC-SA-2\.0-FR|NC-SA-2\.0-UK|NC-SA-2\.5|NC-SA-3\.0|NC-SA-3\.0-DE|NC-SA-3\.0-IGO|NC-SA-4\.0|ND-1\.0|ND-2\.0|ND-2\.5|ND-3\.0|ND-3\.0-DE|ND-4\.0|SA-1\.0|SA-2\.0|SA-2\.0-UK|SA-2\.1-JP|SA-2\.5|SA-3\.0|SA-3\.0-AT|SA-3\.0-DE|SA-3\.0-IGO|SA-4\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])CC-BY-NC-)(?:ND-1\.0|ND-2\.0|ND-2\.5|ND-3\.0|ND-3\.0-DE|ND-3\.0-IGO|ND-4\.0|SA-1\.0|SA-2\.0|SA-2\.0-DE|SA-2\.0-FR|SA-2\.0-UK|SA-2\.5|SA-3\.0|SA-3\.0-DE|SA-3\.0-IGO|SA-4\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])CERN-)(?:OHL-1\.1|OHL-1\.2|OHL-P-2\.0|OHL-S-2\.0|OHL-W-2\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])CUA-)(?:OPL-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])D-)(?:FSL-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])DL-)(?:DE-BY-2\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])DL-DE-)(?:BY-2\.0|ZERO-2\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])LZMA-)(?:SDK-9\.11-to-9\.20|SDK-9\.22)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])NCGL-)(?:UK-2\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])O-)(?:UDA-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])OGL-)(?:UK-1\.0|UK-2\.0|UK-3\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])OPL-)(?:UK-3\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])OSET-)(?:PL-2\.1)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])QPL-1\.0-)(?:INRIA-2004)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])SAX-)(?:PD-2\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])Sun-)(?:PPP-2000)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])TAPR-)(?:OHL-1\.0)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])Unicode-)(?:DFS-2015|DFS-2016)(?![A-Za-z0-9_-]|\.[0-9])|(?<=(?<![A-Za-z0-9_.-])LicenseRef-[A-Za-z0-9.-]*)(?=(?:[A-Z]{2,8}(?:-[A-Z]{1,2})?|[A-Z]-[A-Z]{1,2})-[0-9]+(?:\.[0-9]+)*(?![A-Za-z0-9.-])))(?:[A-Z]{2,8}(?:-[A-Z]{1,2})?|[A-Z]-[A-Z]{1,2})-[0-9]+\b' reason="a serial ID names something by a counter; name it by its slug instead (names-not-numbers)" -->
