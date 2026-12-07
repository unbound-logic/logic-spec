// Tests of CITATION.cff, the metadata Zenodo reads when it archives a GitHub Release
// (governance-zenodo-archiving in docs/design-review.md). Zenodo reads the file from the released
// tree, so metadata it refuses costs the archive of that release, and the fix needs a new tag. The
// file is held to an allowlist of top-level keys: no version or release date, which Zenodo does not
// read and the tag gives, and no license, whose id Zenodo might not know (without one it takes the
// license GitHub detects). The title has at least three characters and every ORCID passes its check
// digit, as Zenodo requires, and no .zenodo.json may exist, since Zenodo would read it instead.

import assert from "node:assert/strict";
import fs from "node:fs";
import { test } from "node:test";

const root = new URL("../", import.meta.url);

/** The keys the file may give: what Zenodo reads, what CFF requires, and what GitHub shows. */
const ALLOWED = new Set(["cff-version", "message", "title", "abstract", "authors", "keywords", "repository-code", "doi"]);
/** The keys the file must give: CFF's required keys, and the abstract Zenodo uses as description. */
const REQUIRED = ["cff-version", "message", "title", "abstract", "authors"];

function unquote(value: string): string {
  const quoted = /^"(.*)"$/.exec(value) ?? /^'(.*)'$/.exec(value);
  return quoted?.[1] ?? value;
}

/**
 * The top-level keys of a block-style YAML document with their inline values. Every line that is
 * not blank, indented or a comment must be `key:` or `key: value`, so a top-level line of any other
 * form, such as a list item at column 0 or a flow mapping, is refused rather than passed over.
 */
function topLevel(text: string): Map<string, string> {
  const keys = new Map<string, string>();
  for (const [index, line] of text.split(/\r?\n/).entries()) {
    if (line === "" || line.startsWith(" ") || line.startsWith("#")) continue;
    const match = /^([a-z][a-z-]*):(?: (.*))?$/.exec(line);
    if (match === null) throw new Error(`line ${index + 1} is not a top-level key: ${line}`);
    const key = match[1] ?? "";
    if (keys.has(key)) throw new Error(`line ${index + 1} repeats the key ${key}`);
    keys.set(key, unquote((match[2] ?? "").trim()));
  }
  return keys;
}

/** Whether `orcid` is an ORCID iD URL whose last character is its ISO 7064 MOD 11-2 check digit. */
function orcidValid(orcid: string): boolean {
  const match = /^https:\/\/orcid\.org\/(\d{4})-(\d{4})-(\d{4})-(\d{3}[\dX])$/.exec(orcid);
  if (match === null) return false;
  const digits = match.slice(1).join("");
  let total = 0;
  for (const digit of digits.slice(0, 15)) total = (total + Number(digit)) * 2;
  const result = (12 - (total % 11)) % 11;
  return digits[15] === (result === 10 ? "X" : String(result));
}

function citation(): string {
  return fs.readFileSync(new URL("CITATION.cff", root), "utf8");
}

test("CITATION.cff gives only allowlisted keys, and every key the archive needs", () => {
  const text = citation();
  assert.ok(!text.startsWith("﻿"), "CITATION.cff starts with a byte order mark");
  const keys = topLevel(text);
  for (const key of keys.keys()) {
    assert.ok(
      ALLOWED.has(key),
      `CITATION.cff gives "${key}", which the allowlist does not hold: Zenodo reads no version or release date from the file, ` +
        "the tag gives them, and a license id Zenodo does not know fails the archive, while without one it takes GitHub's",
    );
  }
  for (const key of REQUIRED) assert.ok(keys.has(key), `CITATION.cff lacks "${key}"`);
  assert.equal(keys.get("cff-version"), "1.2.0");
  assert.ok((keys.get("title") ?? "").length >= 3, "Zenodo refuses a title shorter than three characters");
  assert.ok((keys.get("abstract") ?? "") !== "", "the abstract is Zenodo's description and is empty");
  assert.equal(keys.get("authors"), "", "authors is a list on the lines below its key");
});

test("CITATION.cff names at least one author, and every ORCID passes its check digit", () => {
  const lines = citation().split(/\r?\n/);
  assert.ok(
    lines.some((line) => /^ +- (family-names|name): \S/.test(line)),
    "no author with a family name or a name",
  );
  const orcids = lines.flatMap((line) => {
    const match = /^ +(?:- )?orcid: (.*)$/.exec(line);
    return match === null ? [] : [unquote((match[1] ?? "").trim())];
  });
  for (const orcid of orcids) assert.ok(orcidValid(orcid), `Zenodo refuses the ORCID ${orcid}`);
});

test("no .zenodo.json replaces CITATION.cff", () => {
  assert.ok(
    !fs.existsSync(new URL(".zenodo.json", root)),
    "Zenodo reads .zenodo.json and ignores CITATION.cff when both exist",
  );
});

test("the checks themselves: ORCID check digits and the top-level reading", () => {
  assert.ok(orcidValid("https://orcid.org/0000-0002-1825-0097"));
  assert.ok(orcidValid("https://orcid.org/0000-0003-4000-106X"));
  assert.ok(!orcidValid("https://orcid.org/0000-0002-1825-0098"));
  assert.ok(!orcidValid("0000-0002-1825-0097"));
  assert.deepEqual([...topLevel('title: "abc"\nauthors:\n  - name: X\n# note\n').entries()], [
    ["title", "abc"],
    ["authors", ""],
  ]);
  assert.throws(() => topLevel("keywords:\n- logic\n"), /line 2 is not a top-level key/);
  assert.throws(() => topLevel("{title: abc}\n"), /line 1 is not a top-level key/);
  assert.throws(() => topLevel("title: a\ntitle: b\n"), /line 2 repeats the key title/);
});
