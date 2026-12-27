// Tests of scripts/check-lines.ts, the check of every rule's Check line (check-lines-name-checks in
// docs/rules/project-records.md): docs/rules holds only topic documents in the Markdown a reader sees
// as the check reads it, no rule line is hidden in fenced code, each rule's lines stand in the
// template's order, a pending rule has a todo for its clock, and each Check line names, in a closed
// grammar, checks that exist and that CI runs where their failure fails the run. The last tests run
// the check over this repository's own tree.

import assert from "node:assert/strict";
import fs from "node:fs";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import { ABSENCE_UNSEEN, absencesOf, callOf, lacksOf, matchesPattern, readForge, RULESET_IDS, type ForgeSetting, ABSENT, canonical, checkLines, ciReach, commandReaches, FORGE, FORGE_CALLS, FORGE_JOB, FORGE_REPO, FORGE_RULESETS, fsTree, MAIN_RULESET_ID, PIN_FILE, bypassText, pinDifferences, pinFindings, readPins, unseenOf, readCheckValue, readYaml, ReadError, type Entry, type ForgeCall, type Reaches, type Tree } from "../scripts/check-lines.ts";

const root = fileURLToPath(new URL("../", import.meta.url));

/** The pin of the forge's answers as this checkout holds it, and the pinned answer of each call. */
const PIN_TEXT = fs.readFileSync(new URL("../scripts/forge-answers.json", import.meta.url), "utf8");
/**
 * The pin a made-up tree holds: this checkout's answers, with the version of each ruleset and the
 * reading of its bypass list fixed here, so that a pin moved to a new version changes no test of them.
 */
const TREE_PIN = ((): string => {
  const pin = JSON.parse(PIN_TEXT) as Record<string, { answer: Record<string, unknown>; bypass?: unknown }>;
  for (const [call, version, held] of [
    ["ruleset-main", "2026-11-29T10:10:31.940Z", "no actor"],
    ["release-tags-create", "2026-12-12T18:41:18.021Z", "only `unbound-logic-agent`"],
    ["release-tags-immutable", "2026-11-28T16:40:24.709Z", "no actor"],
  ] as const) {
    const entry = pin[call] ?? assert.fail(`the pin holds no ${call}`);
    entry.answer["updated_at"] = version;
    entry.bypass = { version, read: "2026-12-13", zone: "+08:00", held };
  }
  return `${canonical(pin)}\n`;
})();
/** The bypass list of the ruleset main as that pin gives it, which every Check line of a made-up tree naming a setting of main names. */
const MAIN_BYPASS = bypassText("main", readPins(TREE_PIN)) ?? assert.fail("the pin of the ruleset main cannot be read");
const PINNED = Object.fromEntries(Object.entries(JSON.parse(PIN_TEXT) as Record<string, { answer: unknown }>).map(([call, pin]) => [call, pin.answer])) as Record<ForgeCall, unknown>;

/** A tree of the given files, of entries that are neither file nor directory, such as links, and of paths that cannot be read. */
function memTree(files: Readonly<Record<string, string>>, others: readonly string[] = [], unreadable: readonly string[] = []): Tree {
  const dirs = new Map<string, Map<string, Entry["kind"]>>();
  const add = (p: string, kind: Entry["kind"]): void => {
    const parts = p.split("/");
    parts.forEach((name, i) => {
      const dir = parts.slice(0, i).join("/");
      const entries = dirs.get(dir) ?? new Map<string, Entry["kind"]>();
      dirs.set(dir, entries);
      entries.set(name, i === parts.length - 1 ? kind : "dir");
    });
  };
  for (const p of Object.keys(files)) add(p, "file");
  for (const p of others) add(p, "other");
  const guard = (p: string): void => {
    if (unreadable.includes(p)) throw new ReadError("cannot be read: EACCES");
  };
  return {
    file: (p) => {
      guard(p);
      return Object.hasOwn(files, p) ? files[p] : undefined;
    },
    dir: (p) => {
      guard(p);
      const entries = dirs.get(p);
      return entries === undefined ? undefined : [...entries].sort().map(([name, kind]) => ({ name, kind }));
    },
  };
}

const front = (fields: string): string => `---\n${fields}\n---\n# a check\n`;

const BASE: Readonly<Record<string, string>> = {
  [PIN_FILE]: TREE_PIN,
  ".github/workflows/ci.yml": `name: ci
# A comment at the top.
on:
  pull_request:
  workflow_dispatch:
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4 # a pinned action
      - name: "verify"
        run: |
          npm ci
          echo "npm run orphan is only text" >> "$GITHUB_STEP_SUMMARY"
          npm run verify
      - working-directory: sub
        run: node tool.ts
  call:
    uses: ./.github/workflows/called.yml
`,
  ".github/workflows/called.yml": `on:
  workflow_call:
jobs:
  inner:
    runs-on: ubuntu-latest
    steps:
    - run: limits=$(node scripts/called.ts --limits)
`,
  ".github/workflows/orphan.yml": `on: workflow_call
jobs:
  lost:
    runs-on: ubuntu-latest
    steps:
      - run: node scripts/lost.ts
`,
  ".github/workflows/scheduled.yml": `on:
  schedule:
    - cron: "17 0 * * *"
  workflow_dispatch:
jobs:
  alarm:
    runs-on: ubuntu-latest
    steps:
      - run: echo decides
`,
  ".github/workflows/manual.yml": `on: [workflow_dispatch]
jobs:
  fuzz:
    runs-on: ubuntu-latest
    steps:
      - run: node scripts/fuzz.ts
`,
  "package.json": JSON.stringify({
    scripts: {
      test: 'node --test "test/*.test.ts"',
      verify: "npm test && npm run lint && npm run dev-method",
      lint: "node scripts/lint.ts",
      prelint: "node scripts/prelint.ts",
      postlint: "node scripts/postlint.ts",
      orphan: "node scripts/orphan.ts",
      "dev-method": "node .dev-method/1.11.0/checks/run.mjs",
    },
  }),
  "dev-method.json": JSON.stringify({
    version: "1.11.0",
    modules: ["decisions"],
    exceptions: [
      { rule: "one-source-of-truth", until: "a-todo", why: "a reason" },
      { rule: "every-obligation-checked", part: "a part", until: "a-todo", why: "a reason" },
    ],
  }),
  ".dev-method/1.11.0/checks/run.mjs": "",
  ".dev-method/1.11.0/checks/rule-checks.md": front("principle: every-obligation-checked\nmodule: decisions"),
  ".dev-method/1.11.0/checks/todo-triggers.md": front("principle: close-what-you-open\nmodule: core"),
  ".dev-method/1.11.0/checks/quantities.md": front("principle: names-not-numbers\nmodule: quantities"),
  ".dev-method/1.11.0/checks/reconciliation.md": front("module: core\nwhen: docs/reconciliation.md"),
  ".dev-method/1.11.0/checks/links-resolve.md": front("principle: one-source-of-truth\nmodule: core"),
  "docs/todo.md": "# Todo\n\n## wire-the-alarm\n\n**Wire the alarm.**\n\n**Next:** 2027-01-04\n\nWork.\n",
  "test/a.test.ts": "",
  "test/.hidden.ts": "",
  "scripts/lint.ts": "",
  "scripts/prelint.ts": "",
  "scripts/postlint.ts": "",
  "scripts/orphan.ts": "",
  "scripts/called.ts": "",
  "scripts/lost.ts": "",
  "scripts/fuzz.ts": "",
  "sub/tool.ts": "",
};

interface RuleParts {
  readonly status?: string;
  readonly depends?: readonly string[];
  readonly text?: string;
}

function rule(slug: string, check: string, parts: RuleParts = {}): string {
  return [`## ${slug}`, "", "**A rule's title.**", "", `**Status:** ${parts.status ?? "active"}`, `**Check:** ${check}`, ...(parts.depends ?? []), "", parts.text ?? "The rule's text.", ""].join("\n");
}

/** A topic document: four lines of prose, then the rules, the first heading on line 5. */
const topic = (...rules: string[]): string => ["# A topic", "", "Prose above the first rule.", "", ...rules].join("\n");

const check = (files: Readonly<Record<string, string>>, base: Readonly<Record<string, string>> = BASE): string[] => checkLines(memTree({ ...base, ...files }));

/** The findings of one rule with this Check value, whose Check line is line 10. */
const checkValue = (value: string, base?: Readonly<Record<string, string>>): string[] => check({ "docs/rules/topic-one.md": topic(rule("some-rule", value)) }, base);

/** The findings of one rule whose text, from line 12, is this, and of a second, valid rule when one is asked for. */
const withText = (text: string, second = false): string[] =>
  check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { text }), ...(second ? [rule("next-rule", "`npm run lint`")] : [])) });

function assertOneFinding(findings: readonly string[], at: string, why: RegExp): void {
  assert.equal(findings.length, 1, findings.join("\n"));
  assert.ok(findings[0]?.startsWith(`${at}: `), findings[0]);
  assert.match(findings[0] ?? "", why);
}

test("a Check line of each kind that resolves has no finding", () => {
  for (const value of [
    "`npm run verify`",
    "`npm run lint`",
    "`npm run prelint`",
    "`npm run postlint`",
    "`test/a.test.ts`",
    "`sub/tool.ts`",
    "`scripts/called.ts`",
    "`scripts/postlint.ts`",
    "job `build` of `.github/workflows/ci.yml`",
    "job `inner` of `.github/workflows/called.yml`",
    "dev-method `rule-checks`",
    "dev-method `todo-triggers`",
    `forge \`main-requires-pull-request\`; unchecked: ${MAIN_BYPASS}`,
    "`npm run verify` (a note); `test/a.test.ts`; unchecked: a reviewer reads the diff; and more",
    "unchecked: a reviewer reads the diff",
  ]) {
    assert.deepEqual(checkValue(value), [], value);
  }
});

test("npm: a script package.json lacks, or one CI does not run, is a finding", () => {
  assertOneFinding(checkValue("`npm run missing`"), "docs/rules/topic-one.md:10", /not run by CI/);
  // orphan is a script, and the run block names it only inside a quoted echo.
  assertOneFinding(checkValue("`npm run orphan`"), "docs/rules/topic-one.md:10", /not run by CI/);
});

test("file: a missing file, or one no node command that CI runs reaches, is a finding", () => {
  assertOneFinding(checkValue("`scripts/nothing.ts`"), "docs/rules/topic-one.md:10", /is not a file/);
  for (const file of ["scripts/orphan.ts", "scripts/fuzz.ts", "scripts/lost.ts", ".github/workflows/ci.yml", "tool.ts"]) {
    const findings = checkValue(`\`${file}\``, { ...BASE, "tool.ts": "" });
    assertOneFinding(findings, "docs/rules/topic-one.md:10", /is not run by CI/);
  }
});

test("job: a job of a workflow that no trigger reaches, or a job a workflow lacks, is a finding", () => {
  for (const value of ["job `fuzz` of `.github/workflows/manual.yml`", "job `lost` of `.github/workflows/orphan.yml`", "job `build` of `.github/workflows/none.yml`"]) {
    assertOneFinding(checkValue(value), "docs/rules/topic-one.md:10", /is not run by CI/);
  }
  assertOneFinding(checkValue("job `nope` of `.github/workflows/ci.yml`"), "docs/rules/topic-one.md:10", /has no job nope/);
});

test("method: a check that dev-method's runner would not run is a finding", () => {
  assertOneFinding(checkValue("dev-method `quantities`"), "docs/rules/topic-one.md:10", /module quantities, which dev-method.json does not list/);
  assertOneFinding(checkValue("dev-method `reconciliation`"), "docs/rules/topic-one.md:10", /only when docs\/reconciliation.md exists/);
  assert.deepEqual(checkValue("dev-method `reconciliation`", { ...BASE, "docs/reconciliation.md": "" }), []);
  assertOneFinding(checkValue("dev-method `links-resolve`"), "docs/rules/topic-one.md:10", /switched off/);
  assertOneFinding(checkValue("dev-method `no-such-check`"), "docs/rules/topic-one.md:10", /has no check no-such-check/);
  const upgraded = { ...BASE, "dev-method.json": BASE["dev-method.json"]?.replace("1.11.0", "1.12.0") ?? "" };
  assertOneFinding(checkValue("dev-method `rule-checks`", upgraded), "docs/rules/topic-one.md:10", /mirrors the runner of 1.11.0 only/);
  const unrun = { ...BASE, "package.json": BASE["package.json"]?.replace(" && npm run dev-method", "") ?? "" };
  assertOneFinding(checkValue("dev-method `rule-checks`", unrun), "docs/rules/topic-one.md:10", /CI does not run .dev-method\/1.11.0\/checks\/run.mjs/);
  // The runner judges the tree only when it is not told to judge one description of a pull request.
  const only = (step: string): string[] => checkValue("dev-method `rule-checks`", { ...unrun, ".github/workflows/extra.yml": `on: push\njobs:\n  t:\n    runs-on: ubuntu-latest\n    steps:\n      - run: ${step}\n` });
  for (const step of ["node .dev-method/1.11.0/checks/run.mjs", "node .dev-method/1.11.0/checks/run.mjs --scheduled"]) assert.deepEqual(only(step), [], step);
  for (const args of ['--pull-request "$GITHUB_EVENT_PATH"', "--description draft.md", "--root elsewhere", "--other", '"$ARGS"', "--scheduled$X", "--scheduled --root elsewhere"]) {
    assertOneFinding(only(`node .dev-method/1.11.0/checks/run.mjs ${args}`), "docs/rules/topic-one.md:10", /CI does not run .dev-method\/1.11.0\/checks\/run.mjs/);
  }
  // The runner reads the frontmatter byte for byte: with CRLF line ends it reads no fields.
  const crlf = { ...BASE, ".dev-method/1.11.0/checks/rule-checks.md": front("principle: every-obligation-checked\nmodule: decisions").replace(/\n/g, "\r\n") };
  assertOneFinding(checkValue("dev-method `rule-checks`", crlf), "docs/rules/topic-one.md:10", /has no check rule-checks/);
});

test("forge: a setting outside the vocabulary is a finding", () => {
  assertOneFinding(checkValue("forge `actions-pinned-by-sha`"), "docs/rules/topic-one.md:10", /not a setting of FORGE/);
});

test("forge: a Check line names after unchecked:, word for word, each part its settings cannot show", () => {
  const MAIN = MAIN_BYPASS;
  assert.deepEqual(checkValue(`forge \`main-requires-pull-request\`; unchecked: who is on ${MAIN}, which the run cannot read`), []);
  for (const value of ["forge `main-requires-pull-request`", "forge `main-requires-pull-request`; unchecked: the bypass list of main"]) {
    assertOneFinding(checkValue(value), "docs/rules/topic-one.md:10", /forge `main-requires-pull-request` cannot show the bypass list of the ruleset `main` at its version of 2026-11-29T10:10:31\.940Z, which held no actor when Norman read it on 2026-12-13, so the Check line names it/);
  }
  // A part is named once for all the settings that cannot show it, and each part on its own.
  const merge = checkValue("forge `main-requires-pull-request`; forge `merge-method-rebase`; forge `merge-method-rebase`; unchecked: review");
  assert.equal(merge.length, 3, merge.join("\n"));
  assert.match(merge[0] ?? "", /forge `main-requires-pull-request`, `merge-method-rebase` cannot show the bypass list of the ruleset `main`/);
  assert.match(merge[1] ?? "", /forge `merge-method-rebase` cannot show whether a branch protection rule of `main` requires a merge queue/);
  assert.match(merge[2] ?? "", /forge `merge-method-rebase` cannot show the repository's merge methods/);
  // Two absences of one thing on one call share the part that names what the call cannot show of it.
  const queue = checkValue(`forge \`merge-method-rebase\`; forge \`main-has-no-merge-queue\`; unchecked: ${MAIN}, the repository's merge methods`);
  assertOneFinding(queue, "docs/rules/topic-one.md:10", /forge `merge-method-rebase`, `main-has-no-merge-queue` cannot show whether a branch protection rule of `main` requires a merge queue, so the Check line names it/);
  // A part counts only after `unchecked:`, not in a holder's note.
  assertOneFinding(checkValue(`forge \`release-tags-immutable\` (names the bypass list of the ruleset \`release-tags-immutable\`); unchecked: review`), "docs/rules/topic-one.md:10", /cannot show the bypass list of the ruleset `release-tags-immutable`/);
  // Every setting names the bypass list of the ruleset it rests on, which the run's token never sees.
  for (const [name, setting] of FORGE) assert.ok(unseenOf(setting, readPins(PIN_TEXT)).includes(bypassText(setting.ruleset, readPins(PIN_TEXT)) ?? "?"), name);
});

test("forge: a setting counts only while CI runs the job that compares it with GitHub", () => {
  const scheduled = BASE[".github/workflows/scheduled.yml"] ?? "";
  const { [".github/workflows/scheduled.yml"]: _, ...gone } = BASE;
  const cases: readonly (readonly [Readonly<Record<string, string>>, RegExp])[] = [
    [gone, /is not run by CI: it does not exist/],
    [{ ...BASE, ".github/workflows/scheduled.yml": scheduled.replace("  alarm:", "  other:") }, /has no job alarm/],
    [{ ...BASE, ".github/workflows/scheduled.yml": scheduled.replace("    runs-on:", "    continue-on-error: true\n    runs-on:") }, /need not pass/],
    [{ ...BASE, ".github/workflows/scheduled.yml": scheduled.replace(/ {2}schedule:\n.*\n/, "") }, /is not run by CI/],
  ];
  for (const [base, why] of cases) {
    const findings = checkValue(`forge \`main-requires-pull-request\`; unchecked: ${MAIN_BYPASS}`, base);
    assertOneFinding(findings, "docs/rules/topic-one.md:10", /is compared with GitHub by the job alarm of \.github\/workflows\/scheduled\.yml, and /);
    assert.match(findings[0] ?? "", why);
  }
  assert.deepEqual(FORGE_JOB, { kind: "job", job: "alarm", workflow: "scheduled.yml" });
});

test("forge: each setting holds on the pinned answer of its call, and every call shows a setting or answers with a ruleset a setting rests on", () => {
  assert.ok(FORGE.size > 0);
  for (const [name, setting] of FORGE) {
    assert.match(name, /^[a-z][a-z0-9]*(?:-[a-z][a-z0-9]*)+$/);
    assert.ok(setting.says.length > 0, name);
    assert.equal(lacksOf(setting, PINNED[callOf(setting)]), undefined, name);
  }
  for (const [call, path] of Object.entries(FORGE_CALLS)) {
    assert.match(call, /^[a-z][a-z0-9]*(?:-[a-z0-9]+)+$/);
    assert.ok(path.startsWith(`${FORGE_REPO}/`), path);
    assert.ok([...FORGE.values()].some((setting) => callOf(setting) === call || FORGE_RULESETS[setting.ruleset] === call), `no setting rests on ${call}`);
  }
  // Each ruleset a setting rests on is answered, as pinned, by its own call.
  for (const [ruleset, call] of Object.entries(FORGE_RULESETS)) assert.equal((PINNED[call] as Json)["name"], ruleset, call);
});

/** The base tree with its pin edited: `edit` takes the parsed pin and returns the text to write, or changes the pin in place. */
const withPin = (edit: (pin: Record<string, Json>) => string | void): Readonly<Record<string, string>> => {
  const pin = JSON.parse(TREE_PIN) as Record<string, Json>;
  const text = edit(pin);
  return { ...BASE, [PIN_FILE]: typeof text === "string" ? text : `${canonical(pin)}\n` };
};
const HOLDS_FORGE = `forge \`main-requires-pull-request\`; unchecked: ${MAIN_BYPASS}`;

test("the pin: a Check line naming a forge setting needs the pin of every call, in canonical form, and no other", () => {
  assert.deepEqual(pinFindings(PIN_TEXT), []);
  assert.deepEqual(checkValue(HOLDS_FORGE, withPin(() => TREE_PIN.replace(/\n/g, "\r\n"))), [], "a carriage return before a line end is no change");
  const { [PIN_FILE]: _, ...gone } = BASE;
  assertOneFinding(checkValue(HOLDS_FORGE, gone), PIN_FILE, /^scripts\/forge-answers\.json: missing; it pins GitHub's answer to each call of FORGE_CALLS/);
  assert.deepEqual(checkValue("`npm run verify`", gone), [], "no forge holder, no pin needed");
  const cases: readonly (readonly [(pin: Record<string, Json>) => string | void, RegExp])[] = [
    [() => "{", /it is not JSON/],
    [() => "[]\n", /it is not an object of the calls of FORGE_CALLS/],
    [(pin) => JSON.stringify(pin), /it is not in canonical form/],
    [(pin) => `${JSON.stringify(Object.fromEntries(Object.entries(pin).reverse()), null, 2)}\n`, /it is not in canonical form/],
    [(pin) => canonical(pin), /it is not in canonical form/],
    [(pin) => void delete pin["ruleset-main"], /it pins release-tags-create, release-tags-immutable, rules-of-main, not exactly the calls of FORGE_CALLS, release-tags-create, release-tags-immutable, rules-of-main, ruleset-main/],
    [(pin) => void (pin["zz-more"] = pin["ruleset-main"]!), /it pins .*zz-more, not exactly the calls of FORGE_CALLS/],
    [(pin) => void (pin["rules-of-main"]!["note"] = "x"), /the pin of rules-of-main holds answer, note, read, not exactly answer, read/],
    [(pin) => void delete pin["rules-of-main"]!["answer"], /the pin of rules-of-main holds read, not exactly answer, read/],
    [(pin) => void (pin["ruleset-main"] = [] as unknown as Json), /the pin of ruleset-main is not an object/],
  ];
  for (const [edit, why] of cases) assertOneFinding(checkValue(HOLDS_FORGE, withPin(edit)), PIN_FILE, why);
});

test("the pin: each entry says who read it, as the UTC time, and GITHUB_TOKEN with its run or the App with none", () => {
  const read = (value: unknown) => withPin((pin) => void (pin["release-tags-immutable"]!["read"] = value));
  for (const ok of [
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN", run: 1 },
    { at: "2026-12-12T19:57:47.123Z", by: "unbound-logic-agent", run: null },
  ]) {
    assert.deepEqual(checkValue(HOLDS_FORGE, read(ok)), [], JSON.stringify(ok));
  }
  for (const bad of [
    "GITHUB_TOKEN",
    { at: "2026-12-12 19:57:47", by: "GITHUB_TOKEN", run: 1 },
    { at: "2026-12-12T19:57:47+08:00", by: "GITHUB_TOKEN", run: 1 },
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN", run: null },
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN", run: 0 },
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN", run: "49019252969" },
    { at: "2026-12-12T19:57:47Z", by: "unbound-logic-agent", run: 1 },
    { at: "2026-12-12T19:57:47Z", by: "App", run: null },
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN" },
    { at: "2026-12-12T19:57:47Z", by: "GITHUB_TOKEN", run: 1, note: "x" },
  ]) {
    assertOneFinding(checkValue(HOLDS_FORGE, read(bad)), PIN_FILE, /the pin of release-tags-immutable says who read it other than as read: \{at, by, run\}/);
  }
});

test("the pin: a pinned list as long as a page of its call holds, or longer, is a finding, since a next page would go unseen", () => {
  const padded = (length: number) =>
    withPin((pin) => {
      const rules = pin["rules-of-main"]!["answer"] as Json[];
      // Rules of the organization, which the ruleset main need not hold.
      while (rules.length < length) rules.push({ type: "required_signatures", ruleset_source_type: "Organization", ruleset_source: "unbound-logic", ruleset_id: 99999999 });
    });
  assert.deepEqual(checkValue(HOLDS_FORGE, padded(99)), []);
  assertOneFinding(checkValue(HOLDS_FORGE, padded(100)), PIN_FILE, /the pinned answer of rules-of-main lists 100 items, as many as a page of its call holds \(per_page=100\) or more/);
});

test("the pin: a pin that does not show a setting of FORGE is a finding that names the setting, whatever Check line names it", () => {
  // The rule gone from the ruleset main, and so from the rules of main.
  const without = (type: string) =>
    withPin((pin) => {
      for (const [call, rules] of [["rules-of-main", pin["rules-of-main"]!["answer"] as Json[]], ["ruleset-main", (pin["ruleset-main"]!["answer"] as Json)["rules"] as Json[]]] as const) {
        const kept = rules.filter((rule) => rule["type"] !== type);
        if (call === "rules-of-main") pin[call]!["answer"] = kept;
        else (pin[call]!["answer"] as Json)["rules"] = kept;
      }
    });
  assertOneFinding(checkValue(HOLDS_FORGE, without("deletion")), PIN_FILE, /the pinned answer of rules-of-main does not show the forge setting `main-blocks-deletion` \(main is never deleted\): no active rule of type deletion of the ruleset main applies to main/);
  const tags = withPin((pin) => void ((pin["release-tags-immutable"]!["answer"] as Json)["enforcement"] = "evaluate"));
  assertOneFinding(checkValue(HOLDS_FORGE, tags), PIN_FILE, /does not show the forge setting `release-tags-immutable`.*is not active/);
});

test("the pin: each ruleset's entry holds Norman's reading of its bypass list, made at the version it pins and dated no earlier than it", () => {
  const entry = (call: string, edit: (pin: Json) => void) => withPin((pin) => void edit(pin[call]!));
  // A new version of a ruleset, with its reading made at it.
  const version = (at: string) => (pin: Json) => {
    (pin["answer"] as Json)["updated_at"] = at;
    (pin["bypass"] as Json)["version"] = at;
  };
  const sameDay = checkValue(HOLDS_FORGE, entry("ruleset-main", (pin) => void ((pin["bypass"] as Json)["read"] = "2026-11-29")));
  assert.ok(sameDay.length === 1 && sameDay[0]!.includes("when Norman read it on 2026-11-29, so the Check line names it"), `a reading on the version's own UTC day stands: ${sameDay.join("\n")}`);
  const cases: readonly (readonly [string, (pin: Json) => void, RegExp, "none"?])[] = [
    ["ruleset-main", (pin) => void delete pin["bypass"], /the pin of ruleset-main holds answer, read, not exactly answer, bypass, read/],
    ["rules-of-main", (pin) => void (pin["bypass"] = { version: "2026-11-29T10:10:31.940Z", read: "2026-12-13", zone: "+08:00", held: "no actor" }), /the pin of rules-of-main holds answer, bypass, read, not exactly answer, read/],
    ["ruleset-main", (pin) => void ((pin["bypass"] as Json)["read"] = "2026-11-28"), /the pin of ruleset-main gives a reading of its bypass list, of 2026-11-28 at UTC\+08:00, made before the version it pins, of 2026-11-29T10:10:31\.940Z, which is 2026-11-29 there/],
    ["release-tags-create", (pin) => void ((pin["bypass"] as Json)["read"] = "2026-12-11"), /made before the version it pins, of 2026-12-12T18:41:18\.021Z, which is 2026-12-13 there/],
    // The edit of 2026-12-12T18:41:18Z UTC fell on 2026-12-13 in Taipei: a reading dated 2026-12-12 there came before it.
    ["release-tags-create", (pin) => void ((pin["bypass"] as Json)["read"] = "2026-12-12"), /of 2026-12-12 at UTC\+08:00, made before the version it pins, of 2026-12-12T18:41:18\.021Z, which is 2026-12-13 there/],
    ["ruleset-main", version("2026-12-14T00:00:00.000Z"), /a reading of its bypass list, of 2026-12-13 at UTC\+08:00, made before the version it pins, of 2026-12-14T00:00:00\.000Z, which is 2026-12-14 there/],
    ["ruleset-main", version("2026-12-12T16:00:00.000Z"), /of 2026-12-13 at UTC\+08:00, made before the version it pins, of 2026-12-12T16:00:00\.000Z, which is 2026-12-13 there/, "none"],
    ["ruleset-main", (pin) => void delete (pin["answer"] as Json)["updated_at"], /the pin of ruleset-main gives no version of its ruleset as updated_at/],
    ["ruleset-main", (pin) => void ((pin["answer"] as Json)["updated_at"] = "2026-11-29"), /gives no version of its ruleset as updated_at/],
    // A version must be a real time: no 25th hour, no leap second, no 30 February (L-1).
    ...["2026-12-12T25:00:00Z", "2026-12-12T23:59:60Z", "2026-02-30T00:00:00.000Z", "2026-12-12T24:00:00Z"].map((at) => ["ruleset-main", version(at), /: the pin of ruleset-main gives no version of its ruleset as updated_at, a UTC time$/] as const),
    ["ruleset-main", (pin) => void ((pin["read"] as Json)["at"] = "2026-12-12T25:00:00Z"), /the pin of ruleset-main says who read it other than as read/],
    // A reading names the version it was made at, the version the entry pins (L-2): a pin moved to a
    // new version, its reading kept, fails, whatever the reading's date.
    ["release-tags-create", (pin) => void (pin["bypass"] = { version: "2026-11-29T07:29:38.045Z", read: "2026-12-13", zone: "+08:00", held: "Repository admin and `unbound-logic-agent`" }), /: the pin of release-tags-create gives a reading of its bypass list made at the version 2026-11-29T07:29:38\.045Z, not at the version it pins, 2026-12-12T18:41:18\.021Z: that version's list has not been read$/],
    ["ruleset-main", (pin) => void ((pin["answer"] as Json)["updated_at"] = "2027-01-05T09:00:00.000Z"), /made at the version 2026-11-29T10:10:31\.940Z, not at the version it pins, 2027-01-05T09:00:00\.000Z/],
    ["ruleset-main", (pin) => {
      (pin["answer"] as Json)["updated_at"] = "2027-01-05T09:00:00.000Z";
      (pin["bypass"] as Json)["read"] = "2099-12-31";
    }, /made at the version 2026-11-29T10:10:31\.940Z, not at the version it pins, 2027-01-05T09:00:00\.000Z/],
    ["ruleset-main", (pin) => void ((pin["answer"] as Json)["name"] = "main-old"), /the pin of ruleset-main is not the answer of the ruleset main/],
    ["release-tags-immutable", (pin) => void (pin["answer"] = []), /the pin of release-tags-immutable is not the answer of the ruleset release-tags-immutable/],
  ];
  for (const [call, edit, why, none] of cases) {
    if (none === undefined) assertOneFinding(checkValue(HOLDS_FORGE, entry(call, edit)), PIN_FILE, why);
    else assert.ok(!checkValue(HOLDS_FORGE, entry(call, edit)).some((finding) => why.test(finding)), String(why));
  }
  // The date is compared in Taipei, the zone every reading gives.
  const zoned = (version: string, read: string, zone: string) =>
    entry("release-tags-create", (pin) => {
      (pin["answer"] as Json)["updated_at"] = version;
      pin["bypass"] = { version, read, zone, held: "only `unbound-logic-agent`" };
    });
  const stale = /the pin of release-tags-create gives a reading of its bypass list, of .* made before the version it pins/;
  const findings = (version: string, read: string, zone: string) => checkValue(HOLDS_FORGE, zoned(version, read, zone)).filter((finding) => finding.startsWith(PIN_FILE));
  assert.deepEqual(findings("2026-12-12T15:59:59.999Z", "2026-12-12", "+08:00"), []);
  assert.match(findings("2026-12-12T16:00:00.000Z", "2026-12-12", "+08:00").join("\n"), stale, "midnight in Taipei is 16:00 UTC");
  assert.match(findings("2026-11-29T20:00:00.000Z", "2026-11-29", "+08:00").join("\n"), stale);
  // No other zone is accepted, so no zone to the west dates a reading before the version.
  const shape = /the pin of release-tags-create says what its bypass list held other than as bypass: \{version, read, zone, held\}, the version of the ruleset Norman read it at, the date he read it, its time zone, \+08:00 since he reads in Taipei/;
  for (const zone of ["-12:00", "+00:00", "+09:00"]) assertOneFinding(findings("2027-01-05T09:00:00.000Z", "2027-01-04", zone), PIN_FILE, shape);
  const MAIN_VERSION = "2026-11-29T10:10:31.940Z";
  const SHAPE = /the pin of ruleset-main says what its bypass list held other than as bypass: \{version, read, zone, held\}/;
  // A reading that names no version.
  assertOneFinding(checkValue(HOLDS_FORGE, entry("ruleset-main", (pin) => void (pin["bypass"] = { read: "2026-12-13", zone: "+08:00", held: "no actor" }))), PIN_FILE, SHAPE);
  // Every other case names the version it pins, so it fails for its own fault alone.
  for (const bypass of [
    "no actor",
    // The version is said, as a real UTC time.
    { version: "2026-11-29", read: "2026-12-13", zone: "+08:00", held: "no actor" },
    { version: "2026-11-29T25:10:31.940Z", read: "2026-12-13", zone: "+08:00", held: "no actor" },
    { version: null, read: "2026-12-13", zone: "+08:00", held: "no actor" },
    { read: "2026-12-13", zone: "+08:00" },
    { read: "2026-12-13", zone: "+08:00", held: "" },
    { read: "2026-12-13", zone: "+08:00", held: "no actor\nand more" },
    { read: "2026-12-13", zone: "+08:00", held: "x".repeat(121) },
    { read: "2026-12-13", zone: "+08:00", held: 0 },
    { read: "2026-13-01", zone: "+08:00", held: "no actor" },
    { read: "2026-02-30", zone: "+08:00", held: "no actor" },
    { read: "2026-12-13T00:00:00Z", zone: "+08:00", held: "no actor" },
    { read: "13 December 2026", zone: "+08:00", held: "no actor" },
    { read: "2026-12-13", zone: "+08:00", held: "no actor", by: "Norman" },
    // The zone is said, as Taipei's offset from UTC and no other.
    { read: "2026-12-13", held: "no actor" },
    ...["", "Z", "UTC", "UTC+8", "+8:00", "+0800", "08:00", "+15:00", "+08:60", "Asia/Taipei", 8, "+00:00", "-05:00", "+09:00", "+08:01", "-08:00"].map((zone) => ({ read: "2026-12-13", zone, held: "no actor" })),
  ]) {
    const full = typeof bypass === "object" && bypass !== null && !Object.hasOwn(bypass, "version") ? { version: MAIN_VERSION, ...bypass } : bypass;
    assertOneFinding(checkValue(HOLDS_FORGE, entry("ruleset-main", (pin) => void (pin["bypass"] = full))), PIN_FILE, SHAPE);
  }
});

test("the pin: a Check line names each bypass list at the version its pin holds, with the reading it holds, so a pin moved to a new version makes the old citation a finding", () => {
  // The settings of main cite the list of main, and each setting of tags the list of its own ruleset.
  const pins = readPins(PIN_TEXT);
  for (const [name, setting] of FORGE) assert.ok(unseenOf(setting, pins).some((part) => part.startsWith(`the bypass list of the ruleset \`${setting.ruleset}\` at its version of `)), name);
  const synthetic = JSON.parse(PIN_TEXT) as Record<string, Json>;
  (synthetic["release-tags-create"]!["answer"] as Json)["updated_at"] = "2030-01-02T03:04:05.000Z";
  synthetic["release-tags-create"]!["bypass"] = { version: "2030-01-02T03:04:05.000Z", read: "2030-01-03", zone: "+08:00", held: "only `someone`" };
  assert.equal(bypassText("release-tags-create", readPins(`${canonical(synthetic)}\n`)), "the bypass list of the ruleset `release-tags-create` at its version of 2030-01-02T03:04:05.000Z, which held only `someone` when Norman read it on 2030-01-03");
  const moved = (read: string) =>
    withPin((pin) => {
      (pin["ruleset-main"]!["answer"] as Json)["updated_at"] = "2027-01-05T09:00:00.000Z";
      pin["ruleset-main"]!["bypass"] = { version: "2027-01-05T09:00:00.000Z", read, zone: "+08:00", held: "no actor" };
    });
  const MOVED = "the bypass list of the ruleset `main` at its version of 2027-01-05T09:00:00.000Z, which held no actor when Norman read it on 2027-01-06";
  assertOneFinding(checkValue(HOLDS_FORGE, moved("2027-01-06")), "docs/rules/topic-one.md:10", new RegExp(`forge \`main-requires-pull-request\` cannot show ${MOVED.replace(/[.*+?^${}()|[\]\\`]/g, "\\$&")}, so the Check line names it`));
  assert.deepEqual(checkValue(`forge \`main-requires-pull-request\`; unchecked: ${MOVED}`, moved("2027-01-06")), []);
  // A pin moved without a new reading fails on its own, whatever the Check lines say.
  assert.ok(checkValue(`forge \`main-requires-pull-request\`; unchecked: ${MOVED}`, moved("2026-12-13")).some((finding) => finding.startsWith(`${PIN_FILE}: the pin of ruleset-main gives a reading of its bypass list, of 2026-12-13 at UTC+08:00, made before`)));
});

test("pinDifferences: a key is present only as an own key, __proto__ included, and absent is not null", () => {
  const proto = JSON.parse('{"__proto__": {}, "a": null}') as unknown;
  assert.deepEqual(pinDifferences(proto, { a: null }), [{ at: "/__proto__", pinned: {}, now: undefined }]);
  assert.deepEqual(pinDifferences({ a: null }, proto), [{ at: "/__proto__", pinned: undefined, now: {} }]);
  assert.deepEqual(pinDifferences({ a: null }, {}), [{ at: "/a", pinned: null, now: undefined }]);
  assert.deepEqual(pinDifferences({ constructor: {} }, {}), [{ at: "/constructor", pinned: {}, now: undefined }]);
  assert.deepEqual(pinDifferences([1, "1"], ["1", 1]), [{ at: "/0", pinned: 1, now: "1" }, { at: "/1", pinned: "1", now: 1 }]);
  assert.deepEqual(pinDifferences({ "a/b": [], "c~d": {} }, { "a/b": {}, "c~d": [] }), [{ at: "/a~1b", pinned: [], now: {} }, { at: "/c~0d", pinned: {}, now: [] }]);
  assert.deepEqual(pinDifferences(PINNED, structuredClone(PINNED)), []);
});

/**
 * Whether a pattern of CODEOWNERS matches a path of the repository, by gitignore's rules: rooted when
 * it holds a slash before its end, a directory when it ends in one, and a `**` segment for any number
 * of directories, none included.
 */
function codeownersMatch(pattern: string, file: string): boolean {
  const body = pattern.replace(/^\//, "").replace(/\/$/, "");
  const rooted = pattern.startsWith("/") || body.includes("/");
  const segments = body.split("/");
  const glob = segments
    .map((segment, i) => {
      const last = i === segments.length - 1;
      if (segment === "**") return last ? ".*" : "(?:.*/)?";
      return `${segment.replace(/[.+^${}()|[\]\\]/g, "\\$&").replace(/\*/g, "[^/]*").replace(/\?/g, "[^/]")}${last ? "" : "/"}`;
    })
    .join("");
  return new RegExp(`^${rooted ? "" : "(?:.*/)?"}${glob}${pattern.endsWith("/") ? "/.*" : "(?:/.*)?"}$`).test(file);
}

/** The owners the last line of a CODEOWNERS text that matches a path gives it, which GitHub applies; undefined when none matches. */
const ownersOf = (text: string, file: string): string[] | undefined =>
  text
    .split(/\r?\n/)
    .map((line) => line.replace(/(^|\s)#.*$/, "").trim())
    .filter((line) => line !== "")
    .map((line) => line.split(/\s+/))
    .filter(([pattern]) => codeownersMatch(pattern ?? "", file))
    .at(-1)
    ?.slice(1);

test("CODEOWNERS: a pattern matches as GitHub reads it, and the last line that matches a path names its owners", () => {
  for (const pattern of ["*", "*.json", "/scripts/", "scripts/", "/scripts/*.json", "scripts/*.json", "/scripts/**", "forge-answers.json", `/${PIN_FILE}`, "/scripts/forge-answers.*", "/scripts/**/forge-answers.json", "**/forge-answers.json", "/**/forge-answers.json", "/**/scripts/**"]) assert.ok(codeownersMatch(pattern, PIN_FILE), pattern);
  for (const pattern of ["/forge-answers.json", "/scripts/mutation/", "/scripts/*.ts", "/script/", "/scripts/forge-answers.json/", "*.md", "/scripts/**/mutation/forge-answers.json", "/**/forge-answers.md"]) assert.ok(!codeownersMatch(pattern, PIN_FILE), pattern);
  assert.ok(codeownersMatch("/scripts/**/forge-answers.json", "scripts/a/b/forge-answers.json"));
  assert.deepEqual(ownersOf(`/scripts/ @a\n/${PIN_FILE} @b\n`, PIN_FILE), ["@b"]);
  assert.deepEqual(ownersOf(`/${PIN_FILE} @b\n/scripts/\n`, PIN_FILE), [], "a later line with no owner undoes it");
  assert.deepEqual(ownersOf(`/${PIN_FILE} @b\n/scripts/**/forge-answers.json\n`, PIN_FILE), [], "a ** segment may stand for no directory");
  assert.deepEqual(ownersOf(`/${PIN_FILE} @b\n*.json @c # data\n`, PIN_FILE), ["@c"]);
  assert.equal(ownersOf("# /scripts/ @a\n", PIN_FILE), undefined);
});

test("the pin is a code-owned file, so no pull request moves it without the code owner", () => {
  assert.deepEqual(ownersOf(fsTree(root).file(".github/CODEOWNERS") ?? "", PIN_FILE), ["@Dancraft3746"], "the last line of CODEOWNERS that matches the pin names the code owner alone");
  assert.equal(fsTree(root).file(PIN_FILE), PIN_TEXT);
});

test("the release gate's scripts and their tests are code-owned, so no pull request weakens the gate without the code owner", () => {
  const codeowners = fsTree(root).file(".github/CODEOWNERS") ?? "";
  for (const file of [
    "scripts/register-form.ts",
    "scripts/release-frontmatter.ts",
    "scripts/release-gate.ts",
    "test/register-form.test.ts",
    "test/release-frontmatter.test.ts",
    "test/release-gate.test.ts",
  ]) {
    assert.deepEqual(ownersOf(codeowners, file), ["@Dancraft3746"], file);
  }
});

test("the class check and its test are code-owned, so no pull request adds to its list of older entries or weakens it without the code owner", () => {
  const codeowners = fsTree(root).file(".github/CODEOWNERS") ?? "";
  for (const file of ["scripts/class-tags.ts", "test/class-tags.test.ts"]) {
    assert.deepEqual(ownersOf(codeowners, file), ["@Dancraft3746"], file);
  }
});

type Json = Record<string, unknown>;
const mainRules = (): Json[] => structuredClone(PINNED["rules-of-main"]) as Json[];
// Where a rule of main comes from, as rules/branches/main says it: the ruleset main, or a ruleset of the organization.
const MAIN_FROM = { ruleset_source_type: "Repository", ruleset_source: "unbound-logic/logic-spec", ruleset_id: MAIN_RULESET_ID };
const ORG_FROM = { ruleset_source_type: "Organization", ruleset_source: "unbound-logic", ruleset_id: 99999999 };
// The rules of main with each rule of `type` moved to a ruleset of the organization.
const elsewhere = (type: string): Json[] => mainRules().map((rule) => (rule["type"] === type ? { ...rule, ...ORG_FROM } : rule));
const without = (type: string): Json[] => mainRules().filter((rule) => rule["type"] !== type);
const withParameter = (type: string, key: string, value: unknown): Json[] =>
  mainRules().map((rule) => (rule["type"] === type ? { ...rule, parameters: { ...(rule["parameters"] as Json), [key]: value } } : rule));
const withChecks = (edit: (checks: Json[]) => unknown): Json[] =>
  mainRules().map((rule) => {
    if (rule["type"] !== "required_status_checks") return rule;
    const parameters = rule["parameters"] as Json;
    return { ...rule, parameters: { ...parameters, required_status_checks: edit(parameters["required_status_checks"] as Json[]) } };
  });
const ruleset = (call: "release-tags-create" | "release-tags-immutable", edit: (answer: Json) => void): Json => {
  const answer = structuredClone(PINNED[call]) as Json;
  edit(answer);
  return answer;
};
const refs = (answer: Json): Json => (answer["conditions"] as Json)["ref_name"] as Json;
const ERROR_BODY = { message: "Not Found", documentation_url: "https://docs.github.com/rest", status: "404" };
// A rule of another type than pull_request that carries the parameters of one.
const NOT_PULL_REQUEST = { type: "required_signatures", parameters: { require_code_owner_review: true, allowed_merge_methods: ["rebase"] }, ...MAIN_FROM };
// The rules of main where "formal" is listed only by a second rule, which is not strict.
const formalApart = (strict: unknown): Json[] => [
  ...withChecks((checks) => checks.filter((check) => check["context"] !== "formal")),
  { type: "required_status_checks", parameters: { strict_required_status_checks_policy: strict, required_status_checks: [{ context: "formal", integration_id: 15368 }] }, ...MAIN_FROM },
];

/** For each setting, answers that must not show it, and what the setting must say of each. */
const BROKEN: Readonly<Record<string, readonly (readonly [unknown, RegExp])[]>> = {
  "main-requires-pull-request": [
    [without("pull_request"), /no active rule of type pull_request of the ruleset main applies to main/],
    [elsewhere("pull_request"), /no active rule of type pull_request of the ruleset main applies to main/],
    // The id of the ruleset main, from another source.
    [mainRules().map((rule) => (rule["type"] === "pull_request" ? { ...rule, ruleset_source_type: "Organization" } : rule)), /no active rule of type pull_request of the ruleset main applies to main/],
    [ERROR_BODY, /the answer is not a list of rules/],
    [[{ parameters: {} }], /rule 0 of the answer has no type/],
    [[{ type: "pull_request", parameters: [] }], /the parameters of rule 0 are not an object/],
    [[{ type: "pull_request", parameters: {} }], /rule 0 of the answer does not say which ruleset it comes from/],
    [[{ type: "pull_request", parameters: {}, ...MAIN_FROM, ruleset_id: "28298472" }], /rule 0 of the answer does not say which ruleset it comes from/],
  ],
  "main-requires-code-owner-review": [
    [withParameter("pull_request", "require_code_owner_review", false), /no active rule of type pull_request of the ruleset main has require_code_owner_review true/],
    [withParameter("pull_request", "require_code_owner_review", "true"), /require_code_owner_review true/],
    [withParameter("pull_request", "dismiss_stale_reviews_on_push", false), /no active rule of type pull_request of the ruleset main has dismiss_stale_reviews_on_push true/],
    [withParameter("pull_request", "dismiss_stale_reviews_on_push", "true"), /dismiss_stale_reviews_on_push true/],
    [elsewhere("pull_request"), /require_code_owner_review true/],
    [without("pull_request"), /require_code_owner_review true/],
    [[...without("pull_request"), NOT_PULL_REQUEST], /require_code_owner_review true/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-requires-checks": [
    [withChecks((checks) => checks.filter((check) => check["context"] !== "formal")), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "formal" and integration_id 15368$/],
    [withChecks((checks) => checks.map((check) => (check["context"] === "formal" ? { context: "formal" } : check))), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "formal" and integration_id 15368$/],
    // The check of the Declaration, dropped, or reported by any source.
    [withChecks((checks) => checks.filter((check) => check["context"] !== "declaration")), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "declaration" and integration_id 15368$/],
    [withChecks((checks) => checks.map((check) => (check["context"] === "declaration" ? { context: "declaration" } : check))), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "declaration" and integration_id 15368$/],
    [withChecks((checks) => checks.map((check) => ({ ...check, integration_id: 1 }))), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "verify \(22\)" and integration_id 15368; no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "verify \(24\)" and integration_id 15368; no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "mutation gate" and integration_id 15368; no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "formal" and integration_id 15368; no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "declaration" and integration_id 15368$/],
    [withChecks((checks) => checks.map((check) => ({ ...check, integration_id: "15368" }))), /context "verify \(22\)" and integration_id 15368;/],
    [without("required_status_checks"), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "verify \(22\)" and integration_id 15368; /],
    [elsewhere("required_status_checks"), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "verify \(22\)" and integration_id 15368; /],
    [withChecks(() => "none"), /^no active rule of type required_status_checks of the ruleset main has required_status_checks listing an element with context "verify \(22\)" and integration_id 15368; /],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-requires-up-to-date": [
    [withParameter("required_status_checks", "strict_required_status_checks_policy", false), /^no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "verify \(22\)"; /],
    [withParameter("required_status_checks", "strict_required_status_checks_policy", "true"), /^no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "verify \(22\)"; /],
    [formalApart(false), /^no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "formal"$/],
    [without("required_status_checks"), /^no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "verify \(22\)"; no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "verify \(24\)"; no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "mutation gate"; no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "formal"; no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "declaration"$/],
    [elsewhere("required_status_checks"), /^no active rule of type required_status_checks of the ruleset main has strict_required_status_checks_policy true and required_status_checks listing an element with context "verify \(22\)"; /],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-has-no-merge-queue": [
    [[...mainRules(), { type: "merge_queue", parameters: { merge_method: "SQUASH" }, ...MAIN_FROM }], /an active rule of type merge_queue applies to main/],
    [[{ type: "merge_queue", ...MAIN_FROM }], /an active rule of type merge_queue applies to main/],
    // A merge queue holds main whichever ruleset requires it, the organization's included.
    [[...mainRules(), { type: "merge_queue", parameters: { merge_method: "SQUASH" }, ...ORG_FROM }], /an active rule of type merge_queue applies to main/],
    [[{ type: "merge_queue" }], /rule 0 of the answer does not say which ruleset it comes from/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-requires-linear-history": [
    [without("required_linear_history"), /no active rule of type required_linear_history of the ruleset main applies to main/],
    [elsewhere("required_linear_history"), /no active rule of type required_linear_history of the ruleset main applies to main/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-blocks-force-push": [
    [without("non_fast_forward"), /no active rule of type non_fast_forward of the ruleset main applies to main/],
    [elsewhere("non_fast_forward"), /no active rule of type non_fast_forward of the ruleset main applies to main/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "main-blocks-deletion": [
    [without("deletion"), /no active rule of type deletion of the ruleset main applies to main/],
    [elsewhere("deletion"), /no active rule of type deletion of the ruleset main applies to main/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "merge-method-rebase": [
    [withParameter("pull_request", "allowed_merge_methods", ["rebase", "squash"]), /no active rule of type pull_request of the ruleset main has allowed_merge_methods \["rebase"\]/],
    // A merge queue would merge by its own method, whichever ruleset requires it.
    [[...mainRules(), { type: "merge_queue", parameters: { merge_method: "REBASE" }, ...MAIN_FROM }], /an active rule of type merge_queue applies to main/],
    [[...mainRules(), { type: "merge_queue", parameters: { merge_method: "REBASE" }, ...ORG_FROM }], /an active rule of type merge_queue applies to main/],
    [elsewhere("pull_request"), /allowed_merge_methods \["rebase"\]/],
    [withParameter("pull_request", "allowed_merge_methods", ["merge"]), /allowed_merge_methods \["rebase"\]/],
    [withParameter("pull_request", "allowed_merge_methods", "rebase"), /allowed_merge_methods \["rebase"\]/],
    [without("pull_request"), /allowed_merge_methods \["rebase"\]/],
    [[...without("pull_request"), NOT_PULL_REQUEST], /allowed_merge_methods \["rebase"\]/],
    [ERROR_BODY, /not a list of rules/],
  ],
  "release-tags-restricted": [
    [ruleset("release-tags-create", (answer) => (answer["enforcement"] = "evaluate")), /the ruleset release-tags-create is not active/],
    [ruleset("release-tags-create", (answer) => (answer["target"] = "branch")), /the ruleset release-tags-create does not target tags/],
    [ruleset("release-tags-create", (answer) => (answer["name"] = "release-tags")), /the answer is not the ruleset release-tags-create \(28298545\)/],
    [ruleset("release-tags-create", (answer) => (answer["id"] = 28298503)), /the answer is not the ruleset release-tags-create \(28298545\)/],
    [ruleset("release-tags-create", (answer) => (refs(answer)["include"] = "refs/tags/v*")), /the ruleset release-tags-create does not include refs\/tags\/v\*/],
    [ruleset("release-tags-create", (answer) => (refs(answer)["exclude"] = ["refs/tags/v0*"])), /the ruleset release-tags-create excludes refs/],
    [ruleset("release-tags-create", (answer) => (refs(answer)["include"] = ["refs/tags/release-*"])), /the ruleset release-tags-create does not include refs\/tags\/v\*/],
    [ruleset("release-tags-create", (answer) => ((answer["conditions"] as Json)["repository_name"] = { include: ["x"] })), /has a condition other than the names of refs/],
    [ruleset("release-tags-create", (answer) => (answer["rules"] = [])), /the ruleset release-tags-create has no rule of type creation/],
    [ruleset("release-tags-create", (answer) => (answer["rules"] = [{ type: "creation" }, 42])), /^rule 1 of the ruleset release-tags-create has no type$/],
    [ruleset("release-tags-create", (answer) => (answer["rules"] = [{ type: "creation", parameters: [] }])), /^the parameters of rule 0 of the ruleset release-tags-create are not an object$/],
    [ruleset("release-tags-create", (answer) => (answer["rules"] = [{ type: "creation", parameters: null }])), /^the parameters of rule 0 of the ruleset release-tags-create are not an object$/],
    [PINNED["release-tags-immutable"], /the answer is not the ruleset release-tags-create/],
    [ERROR_BODY, /the answer is not the ruleset release-tags-create/],
    [[], /the answer is not a ruleset/],
  ],
  "release-tags-immutable": [
    [ruleset("release-tags-immutable", (answer) => (answer["rules"] = [{ type: "deletion" }, { type: "non_fast_forward" }])), /^the ruleset release-tags-immutable has no rule of type update$/],
    [ruleset("release-tags-immutable", (answer) => (answer["rules"] = [{ type: "update" }])), /^the ruleset release-tags-immutable has no rule of type deletion; the ruleset release-tags-immutable has no rule of type non_fast_forward$/],
    [ruleset("release-tags-immutable", (answer) => (answer["rules"] = "none")), /the ruleset release-tags-immutable lists no rules/],
    [ruleset("release-tags-immutable", (answer) => (answer["enforcement"] = "disabled")), /is not active/],
    [ruleset("release-tags-immutable", (answer) => (refs(answer)["exclude"] = "none")), /excludes refs/],
    [PINNED["release-tags-create"], /the answer is not the ruleset release-tags-immutable \(28298503\)/],
    [ruleset("release-tags-immutable", (answer) => (answer["id"] = 28298545)), /the answer is not the ruleset release-tags-immutable \(28298503\)/],
    [ERROR_BODY, /the answer is not the ruleset release-tags-immutable/],
    [[], /the answer is not a ruleset/],
  ],
};

test("forge: each setting tells what an answer that does not show it lacks, for every setting of FORGE", () => {
  assert.deepEqual(Object.keys(BROKEN).sort(), [...FORGE.keys()].sort());
  for (const [name, broken] of Object.entries(BROKEN)) {
    const setting = FORGE.get(name);
    assert.ok(setting !== undefined && broken.length > 0, name);
    for (const [answer, why] of broken) assert.match(lacksOf(setting, answer) ?? "it holds", why, `${name}: ${JSON.stringify(answer).slice(0, 200)}`);
  }
});

// What each setting reads of its call's answer, as paths: a key, "*" for each element of a list, or
// "type=<t>" for each rule of main of type <t>. Every setting of main reads the type and the
// parameters of each rule; a ruleset of tags reads the same fields whatever it says.
const OF_MAIN = [["*", "type"], ["*", "parameters"], ["*", "ruleset_source_type"], ["*", "ruleset_id"]];
const CHECKS = ["type=required_status_checks", "parameters", "required_status_checks"];
const OF_TAGS = [
  ["id"], ["name"], ["target"], ["enforcement"], ["conditions", "ref_name", "include", "*"],
  ["conditions", "ref_name", "exclude"], ["rules", "*", "type"],
];
const READS: Readonly<Record<string, readonly (readonly string[])[]>> = {
  "main-requires-pull-request": OF_MAIN,
  "main-requires-code-owner-review": [...OF_MAIN, ["type=pull_request", "parameters", "require_code_owner_review"], ["type=pull_request", "parameters", "dismiss_stale_reviews_on_push"]],
  "main-requires-checks": [...OF_MAIN, [...CHECKS, "*", "context"], [...CHECKS, "*", "integration_id"]],
  "main-requires-up-to-date": [...OF_MAIN, [...CHECKS, "*", "context"], ["type=required_status_checks", "parameters", "strict_required_status_checks_policy"]],
  "main-has-no-merge-queue": OF_MAIN,
  "main-requires-linear-history": OF_MAIN,
  "main-blocks-force-push": OF_MAIN,
  "main-blocks-deletion": OF_MAIN,
  "merge-method-rebase": [...OF_MAIN, ["type=pull_request", "parameters", "allowed_merge_methods", "*"]],
  "release-tags-restricted": OF_TAGS,
  "release-tags-immutable": OF_TAGS,
};

/** Each path of a JSON value, the value itself first, with the value at it. */
function* paths(value: unknown, at: readonly (string | number)[] = []): Generator<readonly [readonly (string | number)[], unknown]> {
  yield [at, value];
  if (Array.isArray(value)) for (const [i, each] of value.entries()) yield* paths(each, [...at, i]);
  else if (typeof value === "object" && value !== null) for (const [key, each] of Object.entries(value)) yield* paths(each, [...at, key]);
}

const kind = (value: unknown): string => (value === null ? "null" : Array.isArray(value) ? "list" : typeof value);

/** A value of each JSON type other than the type of value: what a confused answer might hold in its place. */
const confused = (value: unknown): readonly unknown[] =>
  [null, String(value), Number.isFinite(Number(value)) ? Number(value) : 1, true, Array.isArray(value) ? { ...value } : {}, [value]].filter((each) => kind(each) !== kind(value));

test("forge: each setting lacks when a field it reads, or a field that holds one, has another type, and only then", () => {
  assert.deepEqual(Object.keys(READS).sort(), [...FORGE.keys()].sort());
  const wrong: string[] = [];
  for (const [name, setting] of FORGE) {
    const pinned = PINNED[callOf(setting)];
    // A path is read when it is, or holds, one that READS names.
    const reads = (at: readonly (string | number)[]): boolean =>
      (READS[name] ?? []).some(
        (read) =>
          at.length <= read.length &&
          at.every((segment, i) => {
            const want = read[i] ?? "";
            if (want === "*") return typeof segment === "number";
            if (want.startsWith("type=")) return i === 0 && typeof segment === "number" && (pinned as Json[])[segment]?.["type"] === want.slice("type=".length);
            return segment === want;
          }),
      );
    for (const [at, value] of paths(pinned)) {
      for (const replacement of confused(value)) {
        const answer = at.length === 0 ? replacement : structuredClone(pinned);
        if (at.length > 0) {
          const parent = at.slice(0, -1).reduce<unknown>((node, segment) => (node as Record<string | number, unknown>)[segment], answer);
          (parent as Record<string | number, unknown>)[at.at(-1) ?? ""] = replacement;
        }
        const lacks = lacksOf(setting, answer) !== undefined;
        if (lacks !== reads(at)) wrong.push(`${name} ${lacks ? "lacks" : "holds"} with ${JSON.stringify(replacement)} at ${at.join(".") || "the answer"}`);
      }
    }
  }
  assert.deepEqual(wrong, []);
  // One strict rule listing a check holds it, whatever another rule that lists it says.
  assert.equal(lacksOf(FORGE.get("main-requires-up-to-date") ?? assert.fail(), formalApart(true)), undefined);
});

test("forge: a setting reads only what it says, so another rule, check or condition value does not touch it", () => {
  const more = [
    ...withChecks((checks) => [...checks, { context: "lint", integration_id: 15368 }]),
    { type: "required_signatures", ...MAIN_FROM },
    // A rule of another ruleset holds no setting of main, nor breaks one, a merge queue aside.
    { type: "pull_request", parameters: { require_code_owner_review: false, allowed_merge_methods: ["squash"] }, ...ORG_FROM },
    { type: "required_status_checks", parameters: { strict_required_status_checks_policy: false, required_status_checks: [{ context: "formal", integration_id: 15368 }] }, ...MAIN_FROM },
  ];
  const create = ruleset("release-tags-create", (answer) => {
    refs(answer)["include"] = ["refs/tags/x*", "refs/tags/v*"];
    answer["current_user_can_bypass"] = "never";
    answer["rules"] = [{ type: "creation" }, { type: "deletion" }];
  });
  for (const [name, setting] of FORGE) {
    const answer = callOf(setting) === "rules-of-main" ? more : callOf(setting) === "release-tags-create" ? create : PINNED[callOf(setting)];
    assert.equal(lacksOf(setting, answer), undefined, name);
  }
});

test("the pin: the pinned ruleset main stands behind the settings of main, as this repository's ruleset main, active on the default branch alone, with exactly the rules main lists from it", () => {
  const ofRuleset = (edit: (answer: Json) => void): Readonly<Record<string, string>> => withPin((pin) => void edit(pin["ruleset-main"]!["answer"] as Json));
  const TIE = "the pinned answer of ruleset-main, the ruleset whose rules the settings of main rest on, ";
  // In any order, and beside the rules of other rulesets.
  assert.deepEqual(checkValue(HOLDS_FORGE, ofRuleset((answer) => void (answer["rules"] = [...(answer["rules"] as Json[])].reverse()))), []);
  assert.deepEqual(checkValue(HOLDS_FORGE, withPin((pin) => void (pin["rules-of-main"]!["answer"] = [...mainRules(), { type: "required_signatures", ...ORG_FROM }]))), []);
  const cases: readonly (readonly [(answer: Json) => void, RegExp])[] = [
    [(answer) => void (answer["enforcement"] = "disabled"), /is not active$/],
    [(answer) => void (answer["enforcement"] = "evaluate"), /is not active$/],
    [(answer) => void (answer["rules"] = []), /does not hold exactly the rules that the pinned rules of main list from it$/],
    [(answer) => void (answer["rules"] = "none"), /does not hold exactly the rules/],
    [(answer) => void (answer["rules"] = (answer["rules"] as Json[]).filter((rule) => rule["type"] !== "deletion")), /does not hold exactly the rules/],
    [(answer) => void (answer["rules"] = [...(answer["rules"] as Json[]), { type: "required_signatures" }]), /does not hold exactly the rules/],
    [(answer) => void (((answer["rules"] as Json[]).find((rule) => rule["type"] === "pull_request")!["parameters"] as Json)["require_code_owner_review"] = false), /does not hold exactly the rules/],
    [(answer) => void (((answer["conditions"] as Json)["ref_name"] as Json)["include"] = ["refs/heads/other"]), /does not cover the default branch alone/],
    [(answer) => void (((answer["conditions"] as Json)["ref_name"] as Json)["include"] = ["~DEFAULT_BRANCH", "refs/heads/other"]), /does not cover the default branch alone/],
    [(answer) => void (((answer["conditions"] as Json)["ref_name"] as Json)["exclude"] = ["refs/heads/main"]), /does not cover the default branch alone/],
    [(answer) => void ((answer["conditions"] as Json)["repository_name"] = { include: ["logic-spec"], exclude: [] }), /does not cover the default branch alone/],
    [(answer) => void (answer["target"] = "tag"), /does not target branches$/],
    [(answer) => void (answer["id"] = 1), /is not the ruleset main \(28298472\) of unbound-logic\/logic-spec$/],
    [(answer) => void (answer["source_type"] = "Organization"), /is not the ruleset main \(28298472\)/],
    [(answer) => void (answer["source"] = "unbound-logic/other"), /is not the ruleset main \(28298472\)/],
    [(answer) => void delete answer["conditions"], /does not cover the default branch alone/],
  ];
  for (const [edit, why] of cases) {
    const findings = checkValue(HOLDS_FORGE, ofRuleset(edit));
    assertOneFinding(findings, PIN_FILE, why);
    assert.ok(findings[0]!.startsWith(`${PIN_FILE}: ${TIE}`), findings[0]);
  }
  // The rules of main moved to a ruleset of the organization, the ruleset main disabled: no setting of
  // main stands on the pin, and neither does the ruleset whose bypass list their Check lines cite.
  const moved = checkValue(
    HOLDS_FORGE,
    withPin((pin) => {
      pin["rules-of-main"]!["answer"] = mainRules().map((rule) => ({ ...rule, ...ORG_FROM }));
      (pin["ruleset-main"]!["answer"] as Json)["enforcement"] = "disabled";
    }),
  );
  for (const name of [...FORGE].filter(([, setting]) => setting.ruleset === "main").map(([name]) => name).filter((name) => name !== "main-has-no-merge-queue")) {
    assert.ok(moved.some((finding) => finding.includes(`does not show the forge setting \`${name}\``)), `${name}: ${moved.join("\n")}`);
  }
  assert.ok(moved.includes(`${PIN_FILE}: ${TIE}is not active`), moved.join("\n"));
  // A rules-of-main that is no list is the settings' finding, not the tie's.
  assert.ok(!checkValue(HOLDS_FORGE, withPin((pin) => void (pin["rules-of-main"]!["answer"] = {}))).some((finding) => finding.includes(TIE)));
});

/** The answer of each call with no rules at all, which shows any absence and no presence of a rule. */
const NO_RULES: Readonly<Record<ForgeCall, unknown>> = {
  "rules-of-main": [],
  "ruleset-main": { ...(PINNED["ruleset-main"] as Json), rules: [] },
  "release-tags-create": { ...(PINNED["release-tags-create"] as Json), rules: [] },
  "release-tags-immutable": { ...(PINNED["release-tags-immutable"] as Json), rules: [] },
};

/**
 * Every type of rule GitHub's REST API lists for a ruleset (the rules API's documentation, read on
 * 2026-12-13), and one it may add later, which a setting must treat as any other.
 */
const RULE_TYPES = [
  ...["creation", "update", "deletion", "required_linear_history", "merge_queue", "required_deployments", "required_signatures", "pull_request", "required_status_checks"],
  ...["non_fast_forward", "commit_message_pattern", "commit_author_email_pattern", "committer_email_pattern", "branch_name_pattern", "tag_name_pattern", "workflows"],
  ...["code_scanning", "code_quality", "code_coverage", "copilot_code_review", "license_compliance_scanning", "file_path_restriction", "max_file_path_length"],
  ...["file_extension_restriction", "max_file_size", "a_type_github_adds_later"],
];

/** The weakest parameters the API allows of the types whose parameters a setting reads: an added rule of the type then shows nothing more. */
const WEAKEST: Readonly<Record<string, Json>> = {
  pull_request: {
    allowed_merge_methods: ["merge", "squash", "rebase"],
    dismiss_stale_reviews_on_push: false,
    require_code_owner_review: false,
    require_last_push_approval: false,
    required_approving_review_count: 0,
    required_review_thread_resolution: false,
  },
  required_status_checks: { required_status_checks: [], strict_required_status_checks_policy: false },
  merge_queue: {
    check_response_timeout_minutes: 60,
    grouping_strategy: "ALLGREEN",
    max_entries_to_build: 5,
    max_entries_to_merge: 5,
    merge_method: "REBASE",
    min_entries_to_merge: 1,
    min_entries_to_merge_wait_minutes: 5,
  },
};

/** A rule of `type`: with its weakest parameters, or, where a setting reads none, with no parameters and with none set. */
const rulesOf = (type: string): Json[] => (WEAKEST[type] === undefined ? [{ type }, { type, parameters: {} }] : [{ type, parameters: WEAKEST[type] }]);

/** The rulesets a rule of main can come from: main, another of the repository, and one of the organization. */
const SOURCES: readonly Json[] = [MAIN_FROM, { ...MAIN_FROM, ruleset_id: 99999998 }, ORG_FROM];

/** The pinned answer of `call` with `rule` added: for rules-of-main once from each source, for a ruleset once in its rules. */
const added = (call: ForgeCall, rule: Json): readonly (readonly [string, unknown])[] =>
  call === "rules-of-main"
    ? SOURCES.map((from) => [`${String(rule["type"])} from ${String(from["ruleset_source_type"])} ${String(from["ruleset_id"])}`, [...mainRules(), { ...rule, ...from }]] as const)
    : [[String(rule["type"]), { ...(PINNED[call] as Json), rules: [...((PINNED[call] as Json)["rules"] as Json[]), rule] }] as const];

test("forge: a setting with no absence still holds when its pinned answer gains a rule of any type, from any ruleset", () => {
  for (const [name, setting] of FORGE) {
    if (absencesOf(setting).length > 0) continue;
    assert.equal(lacksOf(setting, PINNED[callOf(setting)]), undefined, name);
    for (const rule of RULE_TYPES.flatMap(rulesOf)) {
      for (const [what, answer] of added(callOf(setting), rule)) assert.equal(lacksOf(setting, answer), undefined, `${name} holds no absence, but a rule ${what} undoes it`);
    }
  }
  // Twenty-five types the API documents and one it does not yet, none twice.
  assert.equal(new Set(RULE_TYPES).size, 26);
});

test("forge: a setting with an absence fails when its pinned answer gains a rule of the absent type from any ruleset, and names what its call cannot show of it", () => {
  for (const [name, setting] of FORGE) {
    for (const absent of absencesOf(setting)) {
      assert.equal(lacksOf(setting, PINNED[callOf(setting)]), undefined, name);
      for (const rule of rulesOf(absent)) {
        for (const [what, answer] of added(callOf(setting), rule)) assert.notEqual(lacksOf(setting, answer), undefined, `${name} says no rule of type ${absent} applies, but a rule ${what} leaves it shown`);
      }
      assert.ok(unseenOf(setting, undefined).includes(ABSENCE_UNSEEN["rules-of-main"][absent]), `${name}: ${unseenOf(setting, undefined).join("; ")}`);
    }
  }
});

test("forge: a setting that an answer with no rules shows holds an absence", () => {
  for (const [name, setting] of FORGE) {
    if (lacksOf(setting, NO_RULES[callOf(setting)]) === undefined) assert.ok(absencesOf(setting).length > 0, `${name}: an answer with no rules shows it, so it holds an absence`);
  }
  // Today: no merge queue, and a merge by rebase only, which a merge queue would bypass.
  assert.deepEqual([...FORGE].filter(([, setting]) => absencesOf(setting).length > 0).map(([name]) => name).sort(), ["main-has-no-merge-queue", "merge-method-rebase"]);
  const queue = FORGE.get("main-has-no-merge-queue") ?? assert.fail();
  assert.deepEqual(unseenOf(queue, undefined), ["whether a branch protection rule of `main` requires a merge queue"]);
  const rebase = FORGE.get("merge-method-rebase") ?? assert.fail();
  assert.deepEqual(unseenOf(rebase, undefined), ["whether a branch protection rule of `main` requires a merge queue", "the repository's merge methods"]);
});

/** The settings as written in FORGE today, rebuilt as plain objects, with one setting replaced. */
const writtenWith = (name: string, setting: unknown): Record<string, unknown> => ({ ...(JSON.parse(JSON.stringify(Object.fromEntries(FORGE))) as Record<string, unknown>), [name]: setting });

/** What readForge refuses a FORGE with one setting replaced for, or "read" when it reads it. */
const refusal = (setting: unknown, name = "main-requires-checks"): string => {
  const read = readForge(writtenWith(name, setting));
  return read.ok ? "read" : read.why;
};

const STRICT_FORMAL = { strict_required_status_checks_policy: { equals: true }, required_status_checks: { someElement: { fields: { context: { equals: "formal" } } } } };

test("forge: FORGE is read from a JSON copy of plain data, which readForge checked when check-lines loaded", () => {
  const read = readForge(Object.fromEntries(FORGE));
  assert.ok(read.ok, read.ok ? "" : read.why);
  assert.deepEqual(Object.fromEntries(read.value), Object.fromEntries(FORGE));
  // What readForge gives is a copy: no object of it is an object it was given.
  const written = Object.fromEntries(FORGE);
  for (const [name, setting] of read.value) assert.notEqual(setting, written[name], `${name} is read from the object as written, not from its copy`);
  assert.equal(refusal({ says: "x", ruleset: "main", conditions: [{ present: "required_status_checks", where: STRICT_FORMAL }], alsoUnseen: [] }), "read");
});

test("forge: readForge refuses a setting whose data is not what the evaluator would read (C1)", () => {
  const setting = (where: unknown): unknown => ({ says: "x", ruleset: "main", conditions: [{ present: "required_status_checks", where }], alsoUnseen: [] });
  // A literal `__proto__` key sets the prototype, so the pattern would sit where only `in` sees it.
  assert.match(refusal(setting({ __proto__: STRICT_FORMAL })), /^FORGE\.main-requires-checks\.conditions\.0\.where is not a plain object$/);
  // The same key, parsed as an own field, is no name of a field.
  assert.match(refusal(setting(JSON.parse('{"__proto__": {"equals": true}}'))), /where\.__proto__ is not the name of a field/);
  // A getter answers what it likes, to a test and to the evaluator alike.
  const getter = {};
  Object.defineProperty(getter, "required_status_checks", { enumerable: true, get: () => ({ equals: [] }) });
  assert.match(refusal(setting(getter)), /where\.required_status_checks is not a plain field$/);
  // A hidden where would leave a presence of any parameters.
  const hidden = { present: "required_status_checks" };
  Object.defineProperty(hidden, "where", { enumerable: false, value: STRICT_FORMAL });
  assert.match(refusal({ says: "x", ruleset: "main", conditions: [hidden], alsoUnseen: [] }), /conditions\.0\.where is not a plain field$/);
  // A symbol key, a function, a class instance, a number JSON cannot hold, and a value JSON drops.
  const symbol = { says: "x", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [], [Symbol("lacks")]: true };
  assert.match(refusal(symbol), /is not a plain field$/);
  assert.match(refusal({ says: "x", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [], lacks: () => undefined }), /lacks is function, not JSON$/);
  assert.match(refusal({ says: "x", ruleset: "main", conditions: [new Map()], alsoUnseen: [] }), /conditions\.0 is not a plain object$/);
  assert.match(refusal(setting({ strict_required_status_checks_policy: { equals: Number.NaN } })), /equals is not a finite number$/);
  assert.match(refusal(setting({ strict_required_status_checks_policy: { equals: undefined } })), /equals is undefined, not JSON$/);
});

test("forge: readForge refuses data whose JSON copy holds less or other than the data as written (L1, L2)", () => {
  const main = (...conditions: unknown[]): unknown => ({ says: "x", ruleset: "main", conditions, alsoUnseen: [] });
  const rebase = { present: "pull_request", where: { allowed_merge_methods: { equals: ["rebase"] } } };
  // L1: an extra property of a list holds an absence, which the source shows and JSON drops.
  const conditions = Object.assign([rebase], { absent: { absent: "merge_queue" } });
  assert.match(refusal({ says: "x", ruleset: "main", conditions, alsoUnseen: [] }), /^FORGE\.main-requires-checks\.conditions holds own keys that JSON does not keep$/);
  // A hole in a list, which JSON fills with null.
  const holed: string[] = [];
  holed[1] = "rebase";
  assert.match(refusal(main({ present: "pull_request", where: { allowed_merge_methods: { equals: holed } } })), /^FORGE\.main-requires-checks\.conditions\.0\.where\.allowed_merge_methods\.equals holds own keys that JSON does not keep$/);
  // L2: a proxy that shows a walk of its fields one where and gives JSON another.
  const shown = { require_code_owner_review: { equals: true } };
  const given = { dismiss_stale_reviews_on_push: { equals: true } };
  const twoFaced = new Proxy({ present: "pull_request", where: shown }, { get: (target, key, receiver) => (key === "where" ? given : Reflect.get(target, key, receiver)) });
  assert.match(refusal(main(twoFaced)), /^FORGE\.main-requires-checks\.conditions\.0 is a proxy$/);
  // A proxy that shows its first reader one where and every later reader another, so the copy matches what is read after it.
  let reads = 0;
  const turning = new Proxy(
    { present: "pull_request", where: shown },
    {
      getOwnPropertyDescriptor: (target, key) => (key === "where" && reads++ > 0 ? { value: given, writable: true, enumerable: true, configurable: true } : Reflect.getOwnPropertyDescriptor(target, key)),
      get: (target, key, receiver) => (key === "where" ? given : Reflect.get(target, key, receiver)),
    },
  );
  assert.match(refusal(main(turning)), /^FORGE\.main-requires-checks\.conditions\.0 is a proxy$/);
  // A proxy as the whole of FORGE.
  const whole = readForge(new Proxy(Object.fromEntries(FORGE), {}));
  assert.equal(whole.ok ? "read" : whole.why, "FORGE is a proxy");
});

test("forge: readForge refuses every shape but the ones lacksOf reads", () => {
  const main = (...conditions: unknown[]): unknown => ({ says: "x", ruleset: "main", conditions, alsoUnseen: [] });
  const cases: readonly (readonly [unknown, RegExp])[] = [
    // Each pattern is of exactly one kind, and a fields or a where names a field.
    [main({ present: "pull_request", where: {} }), /where names no field$/],
    [main({ present: "pull_request", where: { a: { fields: {} } } }), /where\.a\.fields names no field$/],
    [main({ present: "pull_request", where: { a: {} } }), /where\.a holds nothing, not exactly one of equals, fields and someElement$/],
    [main({ present: "pull_request", where: { a: { equals: 1, fields: { b: { equals: 2 } } } } }), /where\.a holds equals, fields, not exactly one/],
    [main({ present: "pull_request", where: { a: { every: { equals: 1 } } } }), /where\.a holds every, not exactly one/],
    [main({ present: "pull_request", where: { a: { someElement: 1 } } }), /where\.a\.someElement is not a pattern$/],
    [main({ present: "pull_request", where: { "Not-A-Field": { equals: 1 } } }), /is not the name of a field$/],
    // A condition is a presence or, of main alone, an absence of a type of ABSENT.
    [main({ absent: "merge_queue", where: { a: { equals: 1 } } }), /holds absent, where, not exactly absent$/],
    [main({ present: "pull_request", absent: "merge_queue" }), /holds absent, present, not exactly absent$/],
    [main({ absent: "required_signatures" }), /is the absence of a type outside ABSENT$/],
    [main({ present: "pull_request", lacks: "anything" }), /holds lacks, present, not present with or without where$/],
    [main({ present: "" }), /present is not the type of a rule$/],
    [main({ present: "__proto__" }), /present is not the type of a rule$/],
    [main(), /has no conditions$/],
    [{ says: "x", ruleset: "release-tags-create", conditions: [{ absent: "merge_queue" }] }, /is an absence, which only a setting of main holds$/],
    // A setting holds exactly its keys.
    [{ says: "x", ruleset: "release-tags-create", conditions: [{ present: "creation" }], alsoUnseen: [] }, /holds alsoUnseen, conditions, ruleset, says, not exactly conditions, ruleset, says$/],
    [{ says: "x", ruleset: "main", conditions: [{ present: "deletion" }] }, /holds conditions, ruleset, says, not exactly alsoUnseen, conditions, ruleset, says$/],
    [{ says: "x", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [], call: "ruleset-main" }, /not exactly alsoUnseen, conditions, ruleset, says$/],
    [{ says: "x", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [""] }, /alsoUnseen is not a list of parts$/],
    [{ says: " ", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [] }, /says nothing$/],
    [{ says: "x", ruleset: "release-tags", conditions: [{ present: "creation" }] }, /rests on no ruleset of FORGE_RULESETS$/],
    [{ says: "x", ruleset: "toString", conditions: [{ present: "creation" }] }, /rests on no ruleset of FORGE_RULESETS$/],
  ];
  for (const [setting, why] of cases) assert.match(refusal(setting), why, JSON.stringify(setting));
  assert.match(readForge({ "Bad Name": FORGE.get("main-blocks-deletion") }).ok ? "" : "refused", /refused/);
  assert.equal(readForge([]).ok, false);
});

test("forge: a pattern reads only own fields, a missing one matching nothing, compares canonical JSON, and needs every field and some element", () => {
  // A missing field matches nothing, equals null included; an inherited one is missing.
  assert.equal(matchesPattern({ fields: { a: { equals: null } } }, {}), false);
  assert.equal(matchesPattern({ fields: { a: { equals: null } } }, { a: null }), true);
  assert.equal(matchesPattern({ fields: { a: { equals: 1 } } }, Object.create({ a: 1 })), false);
  assert.equal(matchesPattern({ fields: { constructor: { equals: null } } }, {}), false);
  // Canonical JSON: the order of an object's keys does not count, the order of a list does.
  assert.equal(matchesPattern({ equals: { a: 1, b: [1, 2] } }, { b: [1, 2], a: 1 }), true);
  assert.equal(matchesPattern({ equals: [1, 2] }, [2, 1]), false);
  assert.equal(matchesPattern({ equals: 15368 }, "15368"), false);
  // Every field, not the first alone.
  for (const value of [{ a: 1, b: 3 }, { a: 3, b: 2 }, { a: 1 }]) assert.equal(matchesPattern({ fields: { a: { equals: 1 }, b: { equals: 2 } } }, value), false, JSON.stringify(value));
  assert.equal(matchesPattern({ fields: { a: { equals: 1 }, b: { equals: 2 } } }, { a: 1, b: 2, c: 3 }), true);
  // Some element, not every one; and only of a list.
  assert.equal(matchesPattern({ someElement: { equals: 2 } }, [1, 2, 3]), true);
  assert.equal(matchesPattern({ someElement: { equals: 2 } }, [1, 3]), false);
  assert.equal(matchesPattern({ someElement: { equals: 2 } }, { 0: 2 }), false);
  assert.equal(matchesPattern({ fields: { 0: { equals: 2 } } }, [2]), false);
});

test("forge: lacksOf finds a presence in any rule of the ruleset main, never another's, and an absence in any rule of any ruleset", () => {
  const review = FORGE.get("main-requires-code-owner-review") ?? assert.fail();
  const queue = FORGE.get("main-has-no-merge-queue") ?? assert.fail();
  const pullRequest = mainRules().find((rule) => rule["type"] === "pull_request") ?? assert.fail();
  const weaker = { ...pullRequest, parameters: { ...(pullRequest["parameters"] as Json), require_code_owner_review: false } };
  // The witness is any rule of the ruleset main, the last one too.
  assert.equal(lacksOf(review, [{ ...weaker, ...ORG_FROM }, ...without("pull_request"), weaker, pullRequest]), undefined);
  // Only a rule of the ruleset main is a witness: not another ruleset of the repository, nor one of the organization.
  for (const from of [ORG_FROM, { ...MAIN_FROM, ruleset_id: 99999998 }, { ...MAIN_FROM, ruleset_source_type: "Organization" }]) {
    assert.match(lacksOf(review, [...without("pull_request"), weaker, { ...pullRequest, ...from }]) ?? "it holds", /^no active rule of type pull_request of the ruleset main has require_code_owner_review true$/, JSON.stringify(from));
  }
  // Each condition that fails is named, in the order of the setting.
  assert.equal(
    lacksOf(review, without("pull_request")),
    "no active rule of type pull_request of the ruleset main has require_code_owner_review true; no active rule of type pull_request of the ruleset main has dismiss_stale_reviews_on_push true",
  );
  // An absence fails on a rule of its type anywhere in the answer, from any ruleset.
  for (const at of [0, mainRules().length]) {
    const rules = mainRules();
    rules.splice(at, 0, { type: "merge_queue", ...ORG_FROM });
    assert.equal(lacksOf(queue, rules), "an active rule of type merge_queue applies to main", String(at));
  }
  // A rule the reader cannot read is never skipped, wherever it is.
  assert.equal(lacksOf(queue, [...mainRules(), { type: "merge_queue", parameters: "SQUASH", ...MAIN_FROM }]), `the parameters of rule ${mainRules().length} are not an object`);
  assert.equal(lacksOf(queue, [...mainRules(), null]), `rule ${mainRules().length} of the answer has no type`);
  // What a setting says, and its name, are not read.
  for (const [name, setting] of FORGE) {
    const other = { ...setting, says: "anything else" } as ForgeSetting;
    for (const answer of [PINNED[callOf(setting)], NO_RULES[callOf(setting)], ...(BROKEN[name] ?? []).map(([answer]) => answer)]) assert.equal(lacksOf(other, answer), lacksOf(setting, answer), name);
  }
});

test("forge: a setting's call and its ruleset's id follow from the ruleset's name alone", () => {
  for (const [name, setting] of FORGE) {
    const call = callOf(setting);
    assert.equal(call, setting.ruleset === "main" ? "rules-of-main" : FORGE_RULESETS[setting.ruleset], name);
    if (setting.ruleset !== "main") assert.equal(FORGE_CALLS[call], `${FORGE_REPO}/rulesets/${RULESET_IDS[setting.ruleset]}`, name);
  }
  for (const [ruleset, call] of Object.entries(FORGE_RULESETS)) assert.equal((PINNED[call] as Json)["id"], RULESET_IDS[ruleset as keyof typeof RULESET_IDS], ruleset);
  assert.equal(MAIN_RULESET_ID, RULESET_IDS.main);
  // Each type a setting of main may hold absent has what its call cannot show of it.
  for (const type of ABSENT) assert.ok(ABSENCE_UNSEEN["rules-of-main"][type].length > 0, type);
});

test("a Check line outside the grammar is a finding", () => {
  for (const value of [
    "",
    "the verify job",
    "`npm run verify`;`npm run lint`",
    "`npm run verify`; ",
    "`npm run verify`  (two spaces)",
    "`npm run verify` (a (nested) note)",
    "`npm run verify` ()",
    "`npm run verify` and more",
    "unchecked:",
    "unchecked:   ",
    "`../outside.ts`",
    "`scripts/../scripts/lint.ts`",
    "job build of `.github/workflows/ci.yml`",
    "forge main-requires-pull-request",
  ]) {
    const findings = checkValue(value);
    assert.equal(findings.length, 1, `${value}: ${findings.join("\n")}`);
    assert.ok(findings[0]?.startsWith("docs/rules/topic-one.md:10: "), findings[0]);
  }
  assert.deepEqual(readCheckValue("`a.ts` (why); forge `x`").holders, [
    { kind: "file", path: "a.ts" },
    { kind: "forge", setting: "x" },
  ]);
});

test("nothing in docs/rules is hidden in fenced code or a comment", () => {
  const fencedCheck = topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n```text\n**Check:** `npm run verify`\n```" }));
  assertOneFinding(check({ "docs/rules/topic-one.md": fencedCheck }), "docs/rules/topic-one.md:15", /in fenced code/);
  const fencedHeading = topic(rule("some-rule", "`npm run verify`", { text: "Text.\n\n~~~~\n## other-rule\n~~~~" }));
  assertOneFinding(check({ "docs/rules/topic-one.md": fencedHeading }), "docs/rules/topic-one.md:15", /rule heading in fenced code/);
  const comment = topic(rule("some-rule", "`npm run verify`", { text: "Text. <!-- **Check:** `npm run verify` -->" }));
  const findings = check({ "docs/rules/topic-one.md": comment });
  assert.equal(findings.length, 2, findings.join("\n"));
  assert.match(findings[0] ?? "", /^docs\/rules\/topic-one.md:12: raw HTML/);
  assert.match(findings[1] ?? "", /^docs\/rules\/topic-one.md:12: a Status, Check or Depends on line out of its place/);
  const above = check({ "docs/rules/topic-one.md": `<!-- a note -->\n${topic(rule("some-rule", "`npm run verify`"))}` });
  assertOneFinding(above, "docs/rules/topic-one.md:1", /raw HTML/);
  assertOneFinding(withText("```text\n<!-- hidden -->\n```"), "docs/rules/topic-one.md:13", /an HTML comment/);
  // A Check line quoted in a code span is still a Check line out of its place.
  assertOneFinding(withText("Write `**Check:** x` below the title."), "docs/rules/topic-one.md:12", /out of its place/);
});

test("fenced code closes only on a run of its own character, as long or longer, with nothing after it", () => {
  // Each body holds raw HTML that is a finding only if the fence has closed, and a second rule that
  // is a finding only if it has not.
  assert.deepEqual(withText("```text\ncode\n```", true), []);
  assert.deepEqual(withText("````text\n```\n<b>code</b>\n````", true), []);
  assert.deepEqual(withText("````text\n~~~~\n<b>code</b>\n````", true), []);
  assert.deepEqual(withText("~~~\n```\n<b>code</b>\n~~~~~", true), []);
  assert.deepEqual(withText("```text\n``` not a close\n<b>code</b>\n```", true), []);
  // A line that opens with three backticks and has a backtick after them is no fence, but a code span.
  assert.deepEqual(withText("```a`b```", true), []);
  const unclosed = withText("```text\ncode", true);
  assert.ok(unclosed.some((finding) => /rule heading in fenced code/.test(finding)), unclosed.join("\n"));
});

test("docs/rules holds headings, paragraphs, lists, tables and fenced code, and nothing else", () => {
  for (const text of [
    "Text.\n\n### A subheading\n\nMore.",
    "- an item\n  continued\n- another\n  - nested\n    continued\n\n  after a blank\n\n1. first\n   continued\n2) second",
    "| a | b |\n| --- | --- |\n| `x` | y |",
    "Text with `<b>` in a code span, ``a ` <b>`` in a longer one, \\<b> escaped, and [a link](https://example.com).",
    "```html\n<b>code</b>\n    indented in code\n```",
  ]) {
    assert.deepEqual(withText(text), [], text);
  }
  assert.deepEqual(check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`")).replace(/\n/g, "\r\n") }), [], "CRLF line ends");
  const cases: readonly (readonly [string, string, RegExp])[] = [
    ["\uFEFF## hidden-rule", "12", /U\+FEFF/],
    ["Text.\rMore.", "12", /carriage return/],
    ["Text.\u0007", "12", /U\+0007/],
    ["Text.\tMore.", "12", /U\+0009/],
    ["Text.\u200B", "12", /U\+200B/],
    ["Text.\u202E", "12", /U\+202E/],
    ["Text.\u2028", "12", /U\+2028/],
    ["- ## hidden-rule", "12", /a heading in a list item/],
    ["> ## hidden-rule", "12", /a block quote/],
    ["> quoted", "12", /a block quote/],
    ["- > quoted", "12", /a block quote/],
    ["<script>", "12", /raw HTML/],
    ["<pre>", "12", /raw HTML/],
    ["Text <details> more.", "12", /raw HTML/],
    ["Text </b> more.", "12", /raw HTML/],
    ["Text <?php more.", "12", /raw HTML/],
    ["Text.\n\n    indented code", "14", /continues no list item/],
    ["Text.\n ## hidden-rule", "13", /continues no list item/],
    ["- item\n   three spaces", "13", /continues no list item/],
    ["1. item\n  two spaces", "13", /continues no list item/],
    ["- item\n\nParagraph.\n  indented", "15", /continues no list item/],
    ["- item\n\n```text\nx\n```\n  indented", "17", /continues no list item/],
    ["Text.\n\n***", "14", /thematic break/],
    ["Text.\n\n- - -", "14", /thematic break|another list marker/],
    ["Text.\n===", "13", /setext/],
    ["Other rule\n---", "13", /setext/],
    ["[x]: https://example.com", "12", /link reference definition/],
    ["- - x", "12", /another list marker/],
    ["- ```js", "12", /fenced code in a list item/],
    ["  ```text\n  x\n  ```", "12", /an indented fence/],
  ];
  for (const [text, line, why] of cases) assertOneFinding(withText(text), `docs/rules/topic-one.md:${line}`, why);
});

test("docs/rules holds only regular top-level files named <slug>.md", () => {
  const document = topic(rule("some-rule", "`npm run verify`"));
  assertOneFinding(check({ "docs/rules/sub/topic-two.md": document }), "docs/rules/sub", /a subdirectory/);
  assertOneFinding(check({ "docs/rules/topic-two.txt": document }), "docs/rules/topic-two.txt", /not the name of a topic document/);
  for (const name of ["Topic-two.md", "topic.md", "to.md", "topic--two.md", "-topic-two.md"]) {
    assertOneFinding(check({ [`docs/rules/${name}`]: document }), `docs/rules/${name}`, /not the name of a topic document/);
  }
  assert.deepEqual(check({ "docs/rules/topic-2.md": document }), []);
  assertOneFinding(checkLines(memTree({ ...BASE }, ["docs/rules/topic-two.md"])), "docs/rules/topic-two.md", /not a regular file/);
  assertOneFinding(check({ "docs/rules": "" }), "docs/rules", /not a directory/);
  assert.deepEqual(check({}), []);
});

test("a directory or file the check cannot read is a finding", () => {
  const files = { ...BASE, "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`")) };
  assert.deepEqual(checkLines(memTree(files)), []);
  for (const [unreadable, at] of [
    ["docs", "docs"],
    ["docs/rules", "docs/rules"],
    ["docs/rules/topic-one.md", "docs/rules/topic-one.md"],
    ["docs/todo.md", "docs/todo.md"],
    [".github/workflows", ".github/workflows"],
    ["package.json", "package.json"],
    [".github/workflows/ci.yml", ".github/workflows/ci.yml"],
  ] as const) {
    const findings = checkLines(memTree(files, [], [unreadable]));
    assert.ok(findings.length >= 1, unreadable);
    assert.ok(findings.some((finding) => finding.startsWith(`${at}: cannot be read`)), `${unreadable}: ${findings.join("\n")}`);
  }
  assert.throws(() => fsTree(root).file("x\0y"), ReadError);
  assert.equal(fsTree(root).file("no/such/file"), undefined);
  assert.equal(fsTree(root).file("package.json/inside"), undefined);
  assert.equal(fsTree(root).dir("package.json"), undefined);
});

test("a pending rule links a todo that docs/todo.md has", () => {
  const pending = (text: string): string[] => check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`", { status: "pending", text })) });
  assert.deepEqual(pending("In force once [the alarm](../todo.md#wire-the-alarm) is wired."), []);
  assertOneFinding(pending("In force once the alarm is wired."), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
  assertOneFinding(pending("In force once [it](../todo.md#no-such-todo) is done."), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
  assertOneFinding(pending("In force once\n\n```text\n[the alarm](../todo.md#wire-the-alarm)\n```"), "docs/rules/topic-one.md:9", /a pending rule links its todo/);
});

test("each rule's lines stand in the template's order", () => {
  const lines = (...body: string[]): string[] => check({ "docs/rules/topic-one.md": topic(["## some-rule", "", ...body].join("\n")) });
  assert.deepEqual(lines("**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "**Depends on:** [x](topic-one.md#x) (why)", "", "Text."), []);
  assert.deepEqual(lines("**Title.**", "**Status:** active", "**Check:** `npm run verify`", "", "Text."), []);
  const cases: readonly (readonly [readonly string[], string, RegExp])[] = [
    [["**Status:** active", "**Check:** `npm run verify`", "", "Text."], "7", /title/],
    [["**Title:**", "", "**Status:** active", "**Check:** `npm run verify`", "", "Text."], "7", /title/],
    [["**Title.**", "", "**Check:** `npm run verify`", "**Status:** active", "", "Text."], "9", /Status/],
    [["**Title.**", "", "**Status:** active", "", "**Check:** `npm run verify`", "", "Text."], "10", /right after/],
    [["**Title.**", "", "**Status:** draft", "**Check:** `npm run verify`", "", "Text."], "9", /Status/],
    [["**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "Text."], "11", /a blank line follows/],
    [["**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", ""], "5", /no text/],
  ];
  for (const [body, line, why] of cases) {
    const findings = lines(...body);
    assert.ok(findings.length >= 1, body.join(" / "));
    assert.ok(findings[0]?.startsWith(`docs/rules/topic-one.md:${line}: `), `${body.join(" / ")}: ${findings.join("\n")}`);
    assert.match(findings[0] ?? "", why);
  }
  const twice = lines("**Title.**", "", "**Status:** active", "**Check:** `npm run verify`", "", "Text.", "", "**Check:** `npm run lint`");
  assertOneFinding(twice, "docs/rules/topic-one.md:14", /out of its place/);
  const dependsFirst = lines("**Title.**", "", "**Status:** active", "**Depends on:** [x](topic-one.md#x) (why)", "**Check:** `npm run verify`", "", "Text.");
  assert.match(dependsFirst[0] ?? "", /^docs\/rules\/topic-one.md:10: `\*\*Check:\*\*` stands on the line right after/);
  const statusAbove = check({ "docs/rules/topic-one.md": `**Status:** active\n\n${topic(rule("some-rule", "`npm run verify`"))}` });
  assertOneFinding(statusAbove, "docs/rules/topic-one.md:1", /above the first rule/);
});

test("a rule's heading is its slug", () => {
  for (const heading of ["## Some rule", "## single", "## wasmtime-50", "## some-rule ##", "##\tsome-rule"]) {
    const findings = check({ "docs/rules/topic-one.md": topic(rule("some-rule", "`npm run verify`").replace("## some-rule", heading)) });
    assert.ok(
      findings.some((finding) => finding.startsWith("docs/rules/topic-one.md:5: ") && /rule heading is `## <slug>`/.test(finding)),
      `${heading}: ${findings.join("\n")}`,
    );
  }
});

/** What a command list reaches, as `npm:<script> <args>` and the files from the root. */
const show = (reaches: Reaches): string[] => [...reaches.scripts.map((each) => `npm:${[each.script, ...each.args].join(" ")}`), ...reaches.files];

test("bash: only a command in command position runs what it names", () => {
  const tree = memTree(BASE);
  const reaches = (source: string, cwd = ""): string[] => show(commandReaches(source, cwd, tree));
  // verify.yml's own line, which names npm run verify:docs only in the text it echoes.
  const echo = (fsTree(root).file(".github/workflows/verify.yml") ?? "").split("\n").find((line) => line.includes("echo") && line.includes("npm run verify:docs"));
  assert.ok(echo !== undefined);
  assert.deepEqual(reaches(echo), []);
  assert.deepEqual(reaches('echo "npm run lint" && echo \'node scripts/lint.ts\''), []);
  assert.deepEqual(reaches("# npm run lint\necho npm run lint"), []);
  assert.deepEqual(reaches('case "$MODE" in\n  docs) echo docs ;;\n  full) npm run verify ;;\nesac'), ["npm:verify"]);
  assert.deepEqual(reaches("npm \\\n  run lint > out.txt 2>&1"), ["npm:lint"]);
  assert.deepEqual(reaches("node tool.ts", "sub"), ["sub/tool.ts"]);
  assert.deepEqual(reaches("gate=(--gate)\nnode scripts/lint.ts \"${gate[@]}\" $((1 + 2))"), ["scripts/lint.ts"]);
  for (const source of ["cd sub && node tool.ts", 'node "$SCRIPT"', 'npm run "$NAME"', "npm ci", "node ../scripts/lint.ts", "echo ${{ github.ref }} && node ${{ inputs.file }}"]) {
    assert.deepEqual(reaches(source), [], source);
  }
  for (const [source, why] of [
    ["cat <<EOF\nnpm run lint\nEOF", /a here-document/],
    ["echo `npm run lint`", /a backtick substitution/],
    ['echo "unclosed', /an unclosed double quote/],
    ["x=$(node scripts/lint.ts", /where \) belongs/],
    ["diff <(node a.ts) b", /a process substitution/],
    ["f() { npm run lint; }\nf", /a shell function/],
    ["function f { npm run lint; }", /a shell function/],
  ] as const) {
    assert.throws(() => commandReaches(source, "", tree), (e) => e instanceof ReadError && why.test(e.message), source);
  }
});

test("bash: a command counts only where its exit status fails the block", () => {
  const tree = memTree(BASE);
  const cases: readonly (readonly [string, readonly string[]])[] = [
    ["npm run lint", ["npm:lint"]],
    ["npm run lint || true", []],
    ["npm run lint && echo ok || echo failed", []],
    ["npm run lint | tee out.txt", []],
    ["cat list.txt | node scripts/lint.ts", ["scripts/lint.ts"]],
    ["npm run lint &", []],
    ["! npm run lint", []],
    ["if npm run lint; then echo ok; fi", []],
    ["while npm test; do sleep 1; done", []],
    ["until npm test; do sleep 1; done", []],
    ["if true; then npm run lint; elif false; then npm test; else node scripts/lint.ts; fi", ["npm:lint", "npm:test", "scripts/lint.ts"]],
    ["for f in a b; do npm run lint; done", ["npm:lint"]],
    ["npm run lint && echo ok\necho done", []],
    ["echo start\nnpm run lint && echo ok", ["npm:lint"]],
    ["if true; then npm run lint && echo ok; fi\necho done", []],
    ["{ npm run lint && echo ok; }\necho done", []],
    ["(npm run lint && echo ok)\necho done", ["npm:lint"]],
    ["{ npm run lint; echo ok; }", ["npm:lint"]],
    ["! { npm run lint; }", []],
    ["{ npm run lint; } | cat", []],
    ["exit 0\nnpm run lint", []],
    ["if true; then exit 0; fi\nnpm run lint", ["npm:lint"]],
    ["set +e\nnpm run lint", []],
    ["set -o posix\nnpm run lint", []],
    ["set -euo pipefail\nnpm run lint", ["npm:lint"]],
    ["trap 'exit 0' EXIT\nnpm run lint", []],
    ["FOO=1 npm run lint", []],
    ["FOO=1\nnpm run lint", ["npm:lint"]],
    ["x=$(node scripts/lint.ts --limits)", ["scripts/lint.ts"]],
    ["x=$(node scripts/lint.ts; echo done)", []],
    ["x=$(node scripts/lint.ts) y=$(echo done)", []],
    ["x=$(echo start) y=$(node scripts/lint.ts)", ["scripts/lint.ts"]],
    ["x=$(node scripts/lint.ts) || true", []],
    ['echo "$(node scripts/lint.ts)"', []],
    // The idiom of mutation.yml's report step: the status is carried in a variable, which this check does not follow.
    ['node scripts/lint.ts || status=$?\nexit "$status"', []],
  ];
  for (const [source, expected] of cases) assert.deepEqual(show(commandReaches(source, "", tree)), expected, source);
  // Without -e, as npm runs a script, only what ends the list counts.
  for (const [source, expected] of [
    ["npm run lint; npm test", ["npm:test"]],
    ["npm run lint && npm test", ["npm:lint", "npm:test"]],
    ["npm run lint && npm test; echo done", []],
  ] as const) {
    assert.deepEqual(show(commandReaches(source, "", tree, false)), expected, source);
  }
});

test("node and npm: every option is read from an allowlist, and anything else counts nothing", () => {
  const tree = memTree({ ...BASE, "-": "", "scripts\\lint.ts": "" });
  const reaches = (source: string): string[] => show(commandReaches(source, "", tree));
  const cases: readonly (readonly [string, readonly string[]])[] = [
    ["node --test-isolation=none --no-warnings scripts/lint.ts arg", ["scripts/lint.ts"]],
    ["node --test-reporter spec --test test/a.test.ts", ["test/a.test.ts"]],
    ["node --test-reporter=spec --test -- test/a.test.ts", ["test/a.test.ts"]],
    ["node --test test/a.test.ts 'test/*.test.ts' test/none.ts", ["test/a.test.ts", "test/a.test.ts"]],
    ["node --test 'test/*.ts'", ["test/a.test.ts"]],
    ["node --test 'test/.*.ts'", ["test/.hidden.ts"]],
    ["node scripts/lint.ts --test-only", ["scripts/lint.ts"]],
    ["npm run-script lint", ["npm:lint"]],
    ["npm t", ["npm:test"]],
    ["npm test -- test/a.test.ts", ["npm:test test/a.test.ts"]],
  ];
  for (const [source, expected] of cases) assert.deepEqual(reaches(source), expected, source);
  for (const source of [
    "node --test-only --test test/a.test.ts",
    "node --test --test-only test/a.test.ts",
    "node --test test/a.test.ts --test-only",
    "node --test-name-pattern=x --test test/a.test.ts",
    "node --test-name-pattern x --test test/a.test.ts",
    "node --test-skip-pattern=x --test test/a.test.ts",
    "node --test-shard=1/2 --test test/a.test.ts",
    "node --frobnicate=1 scripts/lint.ts",
    "node --no-warnings=1 scripts/lint.ts",
    "node --test=x test/a.test.ts",
    "node --test",
    "node --test-reporter",
    'node --test-reporter "$R" --test test/a.test.ts',
    'node "$FLAG" scripts/lint.ts',
    "node --no-warnings$MORE scripts/lint.ts",
    "node --import ./x.ts scripts/lint.ts",
    "node -r ./x scripts/lint.ts",
    "node -e 'x' scripts/lint.ts",
    "node --eval=x scripts/lint.ts",
    "node -",
    "node 'scripts\\lint.ts'",
    "npm test extra",
    "npm run lint --silent",
    "npm run --silent lint",
    "npm run-script",
    'npm run lint -- "$X"',
  ]) {
    assert.deepEqual(reaches(source), [], source);
  }
  // npm appends the words after -- to the script's command, so a script run with them is not the script.
  const narrowed = (step: string, script = 'node --test "test/*.test.ts"'): { scripts: ReadonlySet<string>; files: ReadonlySet<string> } =>
    ciReach(
      memTree({
        ".github/workflows/t.yml": `on: push\njobs:\n  t:\n    runs-on: ubuntu-latest\n    steps:\n      - run: ${step}\n`,
        "package.json": JSON.stringify({ scripts: { test: script } }),
        "test/a.test.ts": "",
      }),
    );
  assert.deepEqual(reaches("npm test -- --test-only"), ["npm:test --test-only"]);
  for (const step of ["npm test -- --test-name-pattern=x", "npm test -- test/a.test.ts"]) assert.ok(!narrowed(step).scripts.has("test"), step);
  assert.ok(!narrowed("npm test -- --test-only").files.has("test/a.test.ts"));
  assert.ok(narrowed("npm test -- test/a.test.ts").files.has("test/a.test.ts"));
  assert.ok(narrowed("npm test").scripts.has("test"));
  // npm runs a script with sh -c, without -e: only what ends it counts.
  assert.ok(narrowed("npm test", "node --test test/a.test.ts && echo done").files.has("test/a.test.ts"));
  assert.ok(!narrowed("npm test", "node --test test/a.test.ts; echo done").files.has("test/a.test.ts"));
});

/** A workflow with these triggers whose one job runs scripts/fuzz.ts, with lines added to the job and to the step. */
const extra = (on: string, job = "", step = "", runner = "    runs-on: ubuntu-latest\n"): string =>
  `on: ${on}\njobs:\n  extra:\n${runner}${job}    steps:\n      - run: node scripts/fuzz.ts\n${step}`;

test("workflows: only a job that a pull request, a push or the schedule runs, and whose failure fails the run, counts", () => {
  const runs = (workflow: string, base: Readonly<Record<string, string>> = BASE): boolean => {
    const reach = ciReach(memTree({ ...base, ".github/workflows/extra.yml": workflow }));
    assert.deepEqual(reach.findings, []);
    return reach.files.has("scripts/fuzz.ts");
  };
  for (const on of ["push", "pull_request", "[workflow_dispatch, pull_request]", "\n  push:", "\n  pull_request:\n  workflow_dispatch:", '\n  schedule:\n    - cron: "0 3 * * *"']) {
    assert.ok(runs(extra(on)), on);
  }
  for (const on of ["workflow_dispatch", "workflow_call", "[workflow_dispatch]", "\n  push:\n    branches: [main]", '\n  push:\n    tags: ["v*"]', "\n  pull_request:\n    paths: [src/**]", "\n  pull_request:\n    types: [opened]", "\n  schedule: []"]) {
    assert.ok(!runs(extra(on)), on);
  }
  // A pull_request that lists GitHub's three default types, with any other, starts at least the runs one with no filter starts.
  for (const types of ["[opened, synchronize, reopened]", "[opened, edited, reopened, synchronize]", '["opened", labeled, "synchronize", reopened]', "\n      - reopened\n      - opened\n      - synchronize"]) {
    assert.ok(runs(extra(`\n  pull_request:\n    types: ${types}`)), types);
  }
  // Each activity type that GitHub documents may stand beside them, and nothing else.
  for (const type of ["assigned", "unassigned", "labeled", "unlabeled", "opened", "edited", "closed", "reopened", "synchronize", "converted_to_draft", "locked", "unlocked", "enqueued", "dequeued", "milestoned", "demilestoned", "ready_for_review", "review_requested", "review_request_removed", "auto_merge_enabled", "auto_merge_disabled"]) {
    assert.ok(runs(extra(`\n  pull_request:\n    types: [opened, synchronize, reopened, ${type}]`)), type);
  }
  for (const item of [" merged", " ''", "", " '!opened'", " ${{ github.event.action }}", " opened: x", " - edited", " Edited"]) {
    assert.ok(!runs(extra(`\n  pull_request:\n    types:\n      - opened\n      - synchronize\n      - reopened\n      -${item}`)), item);
  }
  for (const [event, settings] of [
    ["pull_request", "types: [synchronize, reopened]"],
    ["pull_request", "types: [opened, reopened, edited]"],
    ["pull_request", "types: [opened, edited, synchronize]"],
    ["pull_request", "types: [Opened, synchronize, reopened]"],
    ["pull_request", "types: opened"],
    ["pull_request", "types: []"],
    ["pull_request", "types:"],
    ["pull_request", "types: [opened, synchronize, reopened]\n    branches: [main]"],
    ["pull_request", "types: [opened, synchronize, reopened]\n    paths: [src/**]"],
    ["pull_request", 'paths-ignore: ["**/*.md"]\n    types: [opened, synchronize, reopened]'],
    ["pull_request_target", "types: [opened, synchronize, reopened]"],
    ["push", "types: [opened, synchronize, reopened]"],
  ] as const) {
    assert.ok(!runs(extra(`\n  ${event}:\n    ${settings}`)), `${event}: ${settings}`);
  }
  assert.ok(runs(extra("push", "    continue-on-error: false\n")));
  assert.ok(!runs(extra("push", "    continue-on-error: true\n")));
  assert.ok(!runs(extra("push", "", "        continue-on-error: true\n")));
  assert.ok(!runs(extra("push", "", "        continue-on-error: ${{ matrix.experimental }}\n")));
  assert.ok(!runs(extra("push", "", "", "    runs-on: windows-latest\n")));
  assert.ok(!runs(extra("push", "", "", "")));
  assert.ok(!runs(extra("push", "", "        working-directory: ../outside\n")));
  assertOneFinding(checkValue("job `extra` of `.github/workflows/extra.yml`", { ...BASE, ".github/workflows/extra.yml": extra("push", "    continue-on-error: true\n") }), "docs/rules/topic-one.md:10", /need not pass/);
  // A workflow runs when a job that counts calls it, and it says workflow_call.
  const reached = (base: Readonly<Record<string, string>>): boolean => ciReach(memTree(base)).files.has("scripts/called.ts");
  assert.ok(reached(BASE));
  assert.ok(!reached({ ...BASE, ".github/workflows/called.yml": BASE[".github/workflows/called.yml"]?.replace("workflow_call", "workflow_dispatch") ?? "" }));
  assert.ok(!reached({ ...BASE, ".github/workflows/ci.yml": BASE[".github/workflows/ci.yml"]?.replace("  call:\n", "  call:\n    continue-on-error: true\n") ?? "" }));
});

test("YAML outside the subset the reader reads is a finding on its workflow", () => {
  const value = "`npm run verify`";
  const bad = (workflow: string): string[] => checkValue(value, { ...BASE, ".github/workflows/bad.yml": workflow });
  assertOneFinding(bad("on: {push: {}}\n"), ".github/workflows/bad.yml:1", /starts with \{/);
  assertOneFinding(bad("on: push\ndefaults:\n  run:\n    shell: pwsh\n"), ".github/workflows/bad.yml", /defaults:/);
  assertOneFinding(bad(extra("push", "    defaults:\n      run:\n        shell: pwsh\n")), ".github/workflows/bad.yml", /defaults: in the job extra/);
  assertOneFinding(bad("on: push\njobs:\n  x:\n    steps:\n      - shell: pwsh\n        run: npm run orphan\n"), ".github/workflows/bad.yml", /shell:/);
  assertOneFinding(bad("on: push\njobs:\n  x:\n    runs-on: ubuntu-latest\n    steps:\n      - run: cat <<EOF\n"), ".github/workflows/bad.yml", /a here-document/);
  assert.deepEqual(readYaml('a: |-\n  one\n\n  two\nb: [x, "y z", \'w\'] # note\nc:\n- d: 1\n  e: "q" # note\n'), new Map<string, unknown>([
    ["a", "one\n\ntwo"],
    ["b", ["x", "y z", "w"]],
    ["c", [new Map([["d", "1"], ["e", "q"]])]],
  ]));
  for (const source of ["a: >\n  x\n", "a: &x 1\n", "a: 1\na: 2\n", "a:\n  b: 1\n   c: 2\n", "---\na: 1\n", "a: b: c\n", "a:\n\t- x\n"]) {
    assert.throws(() => readYaml(source), ReadError, source);
  }
});

test("this repository's workflows are read, and CI runs what they name", () => {
  const reach = ciReach(fsTree(root));
  assert.deepEqual(reach.findings, []);
  assert.deepEqual([...reach.workflows.keys()].sort(), ["declaration.yml", "formal.yml", "mutation-gate.yml", "mutation.yml", "scheduled.yml", "verify.yml"]);
  for (const script of ["verify", "verify:docs", "test", "dev-method", "register-form"]) assert.ok(reach.scripts.has(script), script);
  assert.ok(!reach.scripts.has("mutation"), "npm run mutation is run by no workflow");
  // The tag step runs the release gate as `node scripts/release-gate.ts "$TAG"`: a node file is counted with an argument
  // that expands, an npm script given one after `--` is not, so `npm run release-gate` is the maintainer's command alone.
  assert.ok(!reach.scripts.has("release-gate"), "npm run release-gate is run by no workflow");
  for (const file of ["test/check-lines.test.ts", "scripts/docs-only.ts", "scripts/mutation/confirm.mjs", ".dev-method/1.11.0/checks/run.mjs", "test/formal/lean-wfs.ts", "scripts/release-gate.ts"]) {
    assert.ok(reach.files.has(file), file);
  }
  // The report step carries report.mjs's status in a variable (`|| status=$?`), which this check does not follow.
  assert.ok(!reach.files.has("scripts/mutation/report.mjs"));
});

test("every Check line of docs/rules names checks that CI runs", () => {
  const rules = fsTree(root).dir("docs/rules") ?? [];
  assert.ok(rules.some((entry) => entry.kind === "file" && /^## [a-z]/m.test(fsTree(root).file(`docs/rules/${entry.name}`) ?? "")), "docs/rules holds a rule");
  assert.deepEqual(checkLines(fsTree(root)), []);
});

test("every setting of FORGE is named by a Check line of docs/rules, so the vocabulary holds none for nothing", () => {
  const named = new Set<string>();
  for (const entry of fsTree(root).dir("docs/rules") ?? []) {
    for (const line of (fsTree(root).file(`docs/rules/${entry.name}`) ?? "").split(/\r?\n/)) {
      const value = /^\*\*Check:\*\* (.*)$/.exec(line)?.[1];
      for (const holder of value === undefined ? [] : readCheckValue(value).holders) if (holder.kind === "forge") named.add(holder.setting);
    }
  }
  assert.deepEqual([...named].sort(), [...FORGE.keys()].sort());
});
