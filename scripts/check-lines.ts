// The check of every rule's Check line (check-lines-name-checks in docs/rules/project-records.md),
// run by test/check-lines.test.ts.
//
// dev-method 1.11.0's rule-checks accepts any `**Check:**` line with a non-space on it, wherever it
// stands, and its runner reads only the top-level `*.md` files of docs/rules/. This check holds what
// those leave open, default-deny:
// - docs/rules/ holds only regular files named `<slug>.md`, the method's names of topic documents,
//   and a directory or file it cannot read is a finding;
// - a topic document holds only the Markdown a reader sees as the check reads it: text with no
//   control or format character and no carriage return but before a line end, and only these
//   blocks: headings at the start of their line, paragraphs, lists of paragraphs, tables, and
//   fenced code at the start of its line. Anything else is a finding: raw HTML, a block quote, an
//   indented line that continues no list item, a heading in a list, a thematic break or setext
//   underline, and a link reference definition;
// - no `**Check:**`, `**Status:**` or `**Depends on:**` line stands in fenced code or anywhere but its
//   place, and no `## ` line stands in fenced code;
// - each rule is in the template's order: its `## <slug>` heading, its title in bold,
//   `**Status:** active` or `pending`, `**Check:**` on the next line, any `**Depends on:**` lines
//   each on the next, then a blank line and the rule's text;
// - a pending rule links its todo, `../todo.md#<slug>`, which docs/todo.md has, so the todo's trigger
//   is the rule's clock;
// - each Check line is in the closed grammar below, and each check it names exists and is run by CI;
// - a Check line that names a forge setting names after `unchecked:`, word for word, each part of it
//   the scheduled run cannot see (`unseen` of FORGE below);
// - where a Check line names a forge setting, the pin of GitHub's answers, scripts/forge-answers.json,
//   is in canonical form, pins each call of FORGE_CALLS and nothing else, and shows each setting of
//   FORGE (pinFindings below).
//
// The grammar of a Check line's value; anything else is a finding:
//   Value     := Unchecked | Holder { "; " Holder } [ "; " Unchecked ]
//   Unchecked := "unchecked: " Text                     (Text: what a reviewer looks at)
//   Holder    := Ref [ " (" Note ")" ]                  (Note: no "(", ")" or ";")
//   Ref       := "`npm run <script>`"                                a script of package.json CI runs
//              | "`<path>`"                                          a file CI runs
//              | "job `<id>` of `.github/workflows/<name>.yml`"      a job of a workflow CI runs
//              | "dev-method `<check>`"                              a check of dev-method that runs
//              | "forge `<setting>`"                                 a setting of FORGE below, whose pinned answer a job CI runs compares
//
// What CI runs is read from the files alone, never from git, so that the check runs as well in
// Stryker's sandbox, which copies the tree without .git. A check counts as run only where its failure
// fails the run:
// - a workflow of .github/workflows/ runs when its `on:` names pull_request or push with no filter
//   (no branches, tags, paths or types), or schedule with a cron, or when a job of a workflow that
//   runs calls it, `uses: ./.github/workflows/<name>.yml`, and its own `on:` names workflow_call;
//   workflow_dispatch alone runs nothing. A pull_request whose one setting is a list of `types` that
//   holds GitHub's three defaults, opened, synchronize and reopened, runs too: it starts wherever one
//   with no filter does. A list that lacks one of them is a filter, and a list with an item that is
//   none of the activity types GitHub documents does not count, whatever GitHub does with it;
// - a job or step with `continue-on-error`, and the steps of a job that runs on no `ubuntu-` runner,
//   run nothing this check counts;
// - each `run:` block is parsed as bash, run as `bash -e`, and an npm script as `sh -c`. A command
//   counts only where its exit status fails the block, by -e or as the block's last status: not in a
//   pipeline but last, after a `!`, before a `||`, in the background, in the condition of an `if`
//   or a loop, in a command substitution but the last of an assignment, nor before the last `&&` of
//   a list unless the list ends the block; and nothing counts after a top-level `exit`, or after a
//   `cd`, `set +…`, `trap` or another builtin that changes how later commands run;
// - `npm test` and `npm run <script>` run that script of package.json, with its pre and post
//   scripts, whose commands are read the same way; `-- <args>` are appended to the script's command;
// - `node <file>` runs the file, from the step's working-directory, and `node --test <pattern>…` runs
//   each file a pattern names or matches, `*` in its last segment only. Every option is read from an
//   allowlist, which holds none that narrows the tests that run. dev-method's runner counts only with
//   no argument or `--scheduled` alone: with another it may judge no more than one description;
// - a command with an assignment before it, a word with an expansion, and any command but node and
//   npm run nothing this check counts; a form of YAML or bash it does not read, a shell function
//   among them, is a finding on its file.
// What stays open, which the rule's Check line names for review:
// - whether an `if:` of a workflow, job or step, or a shell `if`, `case` or loop, lets the check
//   run. Every check of verify.yml and formal.yml runs under such a condition, so this check does not
//   evaluate them;
// - the environment a command runs in: `env:`, an `export` or assignment, what an earlier step writes
//   to $GITHUB_ENV or $GITHUB_PATH, and the actions a job uses, which may change what node and npm run
//   (NODE_OPTIONS, for one).

import fs from "node:fs";
import path from "node:path";
import { types } from "node:util";

/** One entry of a directory, and whether it is a regular file, a directory, or anything else, a link included. */
export interface Entry {
  readonly name: string;
  readonly kind: "file" | "dir" | "other";
}

/**
 * The files the check reads, by paths from the repository's root with `/` between segments. Each
 * method gives undefined for a path that names no such thing, and throws when it cannot read one.
 */
export interface Tree {
  /** A regular file's text. */
  file(p: string): string | undefined;
  /** A directory's entries by name. */
  dir(p: string): readonly Entry[] | undefined;
}

/** A form this check does not read, and the line of its file when it has one. */
export class ReadError extends Error {
  readonly line: number | undefined;
  constructor(why: string, line?: number) {
    super(why);
    this.line = line;
  }
}

/** The tree on disk under root. A link is never followed: it is an entry of kind "other". */
export function fsTree(root: string): Tree {
  const at = (p: string): string => path.join(root, ...p.split("/"));
  // The entry's status, or undefined when nothing is there.
  const status = (p: string): fs.Stats | undefined => {
    try {
      return fs.lstatSync(at(p));
    } catch (e) {
      const code = (e as { code?: unknown }).code;
      if (code === "ENOENT" || code === "ENOTDIR") return undefined;
      throw new ReadError(`cannot be read: ${String(code)}`);
    }
  };
  const read = <T>(f: () => T): T => {
    try {
      return f();
    } catch (e) {
      throw new ReadError(`cannot be read: ${String((e as { code?: unknown }).code)}`);
    }
  };
  return {
    file: (p) => (status(p)?.isFile() === true ? read(() => fs.readFileSync(at(p), "utf8")) : undefined),
    dir: (p) =>
      status(p)?.isDirectory() === true
        ? read(() => fs.readdirSync(at(p), { withFileTypes: true }))
            .map((d): Entry => ({ name: d.name, kind: d.isFile() ? "file" : d.isDirectory() ? "dir" : "other" }))
            .sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))
        : undefined,
  };
}

const why = (e: unknown): string => (e instanceof Error ? e.message : String(e));

const located = (file: string, e: unknown): string => (e instanceof ReadError && e.line !== undefined ? `${file}:${e.line}: ${why(e)}` : `${file}: ${why(e)}`);

// ---------------------------------------------------------------------------------------------
// The forge settings a Check line may name, each with the read-only call that shows it, what of it
// no call shows, and what an answer that does not show it lacks. GitHub's answer to each call of
// FORGE_CALLS is pinned whole in scripts/forge-answers.json (PIN_FILE). The job `alarm` of
// .github/workflows/scheduled.yml reads each call on every run of the workflow, with that job's own
// GITHUB_TOKEN, and scripts/scheduled-alarm.ts raises the alarm on an answer that is missing or that
// differs from its pin at any place (pinDifferences below), whichever field it is. So a forge holder
// counts only while CI runs that job (FORGE_JOB).
//
// The pin is the record of what the forge holds. A change GitHub shows on purpose moves the pin, by
// a pull request that the code owner approves, and this check refuses a pin that is not in canonical
// form, that pins other calls than FORGE_CALLS, or that does not show a setting of FORGE (`lacks`,
// which only this check runs: it never decides the alarm). So a setting holds while GitHub's answer
// equals the pin, which the alarm compares, and the pin shows the setting, which this check holds.
//
// The vocabulary is default-deny, and what no call shows stays unchecked. A setting is here only when
// that token reads the rule it says. But a rule of a ruleset binds only the actors outside the
// ruleset's bypass list, and no ruleset shows that token its bypass list. So the pin of each ruleset
// holds Norman's reading of its list, dated, and each rule whose Check line names a setting names
// after `unchecked:` the list of the setting's ruleset at the ruleset's pinned version, with that
// reading (bypassText below), and anything else of the setting the token cannot read (`unseen`). An
// edit of a ruleset moves its `updated_at`, which the pin holds: the alarm then fires, and the pull
// request that moves the pin must give a new reading, which names the new version and is dated no
// earlier than it, and restate it in every Check line that cites the list (readTopic below). What the token cannot
// read at all stays out of FORGE: the repository's merge methods (GitHub shows them only to a token
// that may also write contents), a bypass of the GitHub App (a ruleset shows each caller only its
// own), the App's permissions, and the Actions policy of the repository and of the organization.
//
// Nor does the token read the branch protection rules of the classic kind, which only an admin reads:
// rules/branches/main lists the active rules of every ruleset, the organization's included, but none
// of them. Such a rule only adds restrictions, but it can require a merge queue, so an answer that
// lists no merge queue shows no absence of one. So a setting is data, not a predicate: conditions, each
// a presence, a rule of a type among the rules of the setting's ruleset whose parameters match a
// pattern, or an absence, no rule of a type among the rules of any ruleset. One evaluator, lacksOf,
// gives every verdict from that data, and it reads only the JSON copy of FORGE that readForge checked
// when this module loaded. A presence that holds on an answer holds on the answer with readable rules
// added, since its witness stays; so a setting with no absence holds however many readable rules of
// any kind are added, within the page pinFindings checks, while a rule the reader cannot read makes
// the whole answer a finding. An absence fails only on an added rule of its type, and brings into
// `unseen`, word for word, what its call cannot show of it (ABSENCE_UNSEEN). Whether a presence still
// means what its setting says beside a rule of another type, as a merge by rebase only does not beside
// a merge queue, which is why that setting also holds an absence, no evaluator decides: review does.

export const FORGE_REPO = "repos/unbound-logic/logic-spec";

/** The id of each ruleset the forge settings rest on, by its name. A setting names only its ruleset: its call and the id follow. */
export const RULESET_IDS = { main: 28298472, "release-tags-create": 28298545, "release-tags-immutable": 28298503 } as const;

/** The id of the ruleset main: the settings of main rest on its rules, and their Check lines cite its bypass list. */
export const MAIN_RULESET_ID = RULESET_IDS.main;

/** The read-only calls whose answers are pinned, by the name of the file that holds each answer. */
export const FORGE_CALLS = {
  "rules-of-main": `${FORGE_REPO}/rules/branches/main?per_page=100`,
  "ruleset-main": `${FORGE_REPO}/rulesets/${RULESET_IDS.main}`,
  "release-tags-create": `${FORGE_REPO}/rulesets/${RULESET_IDS["release-tags-create"]}`,
  "release-tags-immutable": `${FORGE_REPO}/rulesets/${RULESET_IDS["release-tags-immutable"]}`,
} as const;

export type ForgeCall = keyof typeof FORGE_CALLS;

const CALLS = Object.keys(FORGE_CALLS) as ForgeCall[];

/** The rulesets the forge settings rest on, each by the call that answers with the ruleset itself. */
export const FORGE_RULESETS = {
  main: "ruleset-main",
  "release-tags-create": "release-tags-create",
  "release-tags-immutable": "release-tags-immutable",
} as const satisfies Readonly<Record<keyof typeof RULESET_IDS, ForgeCall>>;

export type ForgeRuleset = keyof typeof FORGE_RULESETS;

/** The job that compares GitHub's answers with their pins. */
export const FORGE_JOB = { kind: "job", job: "alarm", workflow: "scheduled.yml" } as const;

/** A JSON value, as a pattern compares it. */
export type JsonValue = null | boolean | number | string | readonly JsonValue[] | { readonly [key: string]: JsonValue };

/**
 * What a value must be, of exactly one kind: exactly a JSON value, compared in canonical form; an
 * object with some own fields, each as given, where a missing field matches nothing; or a list with an
 * element as given.
 */
export type Pattern =
  | { readonly equals: JsonValue; readonly fields?: never; readonly someElement?: never }
  | { readonly fields: Fields; readonly equals?: never; readonly someElement?: never }
  | { readonly someElement: Pattern; readonly equals?: never; readonly fields?: never };

/** One field of an object or more, by name, each with what its value must be. */
export type Fields = Readonly<Record<string, Pattern>>;

/** That a rule of type `present` is among the rules of the setting's ruleset, its parameters with the fields `where` gives; any parameters when `where` is left out. */
export interface Presence {
  readonly present: string;
  readonly where?: Fields;
  readonly absent?: never;
}

/** That no rule of type `absent` is among the rules of any ruleset. */
export interface Absence {
  readonly absent: AbsentType;
  readonly present?: never;
  readonly where?: never;
}

export type Condition = Presence | Absence;

/** A setting of main, which rules/branches/main shows: its presences among the rules of the ruleset main, its absences among the rules of every ruleset. */
export interface MainSetting {
  /** What the setting makes true, no more than its conditions show. */
  readonly says: string;
  readonly ruleset: "main";
  readonly conditions: readonly [Condition, ...Condition[]];
  /** What else of the setting its call cannot show, beside its ruleset's bypass list and what each absence brings. */
  readonly alsoUnseen: readonly string[];
}

/** A setting of a ruleset of tags, which the ruleset's own call shows whole: presences only. */
export interface TagSetting {
  /** What the setting makes true, no more than its conditions show. */
  readonly says: string;
  readonly ruleset: TagRuleset;
  readonly conditions: readonly [Presence, ...Presence[]];
}

/** A setting of the forge: data, which lacksOf alone reads. */
export type ForgeSetting = MainSetting | TagSetting;

type TagRuleset = Exclude<ForgeRuleset, "main">;

/** Each type of rule whose absence a setting of main may hold. */
export const ABSENT = ["merge_queue"] as const;

export type AbsentType = (typeof ABSENT)[number];

/**
 * What a call cannot show of each absence a setting of it holds: the sources of a rule of that type
 * beside the rules the call reads, which the job's token cannot read. A type of ABSENT without its text
 * here does not compile.
 */
export const ABSENCE_UNSEEN = {
  "rules-of-main": { merge_queue: "whether a branch protection rule of `main` requires a merge queue" },
} as const satisfies Readonly<Partial<Record<ForgeCall, Readonly<Record<AbsentType, string>>>>>;

/** The call whose answer shows a setting: rules/branches/main for a setting of main, the ruleset itself for a ruleset of tags. */
export const callOf = (setting: ForgeSetting): ForgeCall => (setting.ruleset === "main" ? "rules-of-main" : FORGE_RULESETS[setting.ruleset]);

/** The types of the rules a setting says are absent. */
export const absencesOf = (setting: ForgeSetting): AbsentType[] => setting.conditions.flatMap((condition) => (condition.absent === undefined ? [] : [condition.absent]));

/** The forge settings that rest on the answer of a call: those it shows, and those whose ruleset it answers with. */
export const restingOn = (call: ForgeCall): string[] =>
  [...FORGE].filter(([, setting]) => callOf(setting) === call || FORGE_RULESETS[setting.ruleset] === call).map(([name]) => name);

// ---------------------------------------------------------------------------------------------
// The pin of GitHub's answers.

/** Where GitHub's answer to each call of FORGE_CALLS is pinned, from the root of the repository. */
export const PIN_FILE = "scripts/forge-answers.json";

/** Who read a pinned answer, and when: the UTC time, and the job's GITHUB_TOKEN with its run, or the GitHub App with none. */
export interface PinRead {
  readonly at: string;
  readonly by: "GITHUB_TOKEN" | "unbound-logic-agent";
  readonly run: number | null;
}

/**
 * Norman's reading of a ruleset's bypass list, which no call shows: the version of the ruleset he
 * read it at, its `updated_at`, the date he read it, as his calendar gives it, the time zone of that
 * calendar as an offset from UTC, +08:00 since he reads in Taipei, and what the list held.
 */
export interface BypassReading {
  readonly version: string;
  readonly read: string;
  readonly zone: string;
  readonly held: string;
}

/** GitHub's answer to one call, as pinned, with the reading of the bypass list when the answer is a ruleset's. */
export interface ForgePin {
  readonly answer: unknown;
  readonly read: PinRead;
  readonly bypass?: BypassReading;
}

/** A value, or why it cannot be had. */
export type Got<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly why: string };

const UTC_TIME = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,3})?Z$/;

/** Whether a text is a UTC time of that form that names a real time: no 25th hour, no 30 February. */
const isUtcTime = (text: string): boolean => UTC_TIME.test(text) && !Number.isNaN(Date.parse(text)) && new Date(Date.parse(text)).toISOString().slice(0, 19) === text.slice(0, 19);

/**
 * The canonical text of a JSON value: as JSON.stringify(value, null, 2) writes it, with the keys of
 * every object sorted. The order of a list is kept.
 */
export function canonical(value: unknown, indent = ""): string {
  const inner = `${indent}  `;
  if (Array.isArray(value)) {
    return value.length === 0 ? "[]" : `[\n${value.map((each) => `${inner}${canonical(each, inner)}`).join(",\n")}\n${indent}]`;
  }
  if (isRecord(value)) {
    const keys = Object.keys(value).sort();
    return keys.length === 0 ? "{}" : `{\n${keys.map((key) => `${inner}${JSON.stringify(key)}: ${canonical(value[key], inner)}`).join(",\n")}\n${indent}}`;
  }
  return JSON.stringify(value) ?? "undefined";
}

/** A place where an answer differs from its pin: a JSON Pointer (RFC 6901), and the value at it in each, undefined where it is absent. */
export interface PinDifference {
  readonly at: string;
  readonly pinned: unknown;
  readonly now: unknown;
}

const pointer = (key: string | number): string => `/${String(key).replaceAll("~", "~0").replaceAll("/", "~1")}`;

/**
 * Every place where `now` differs from `pinned`, both parsed JSON: two lists by index, up to the
 * longer; two objects over the union of their own keys, a key one of them lacks being absent there,
 * which is not null; anything else by its canonical text, so a change of type is one place. An
 * absent value's canonical text is `undefined`, which no JSON value has. Empty exactly when the
 * canonical texts of the two are equal.
 */
export function pinDifferences(pinned: unknown, now: unknown, at = ""): PinDifference[] {
  if (Array.isArray(pinned) && Array.isArray(now)) {
    const found: PinDifference[] = [];
    for (let i = 0; i < Math.max(pinned.length, now.length); i++) {
      found.push(...pinDifferences(i < pinned.length ? pinned[i] : undefined, i < now.length ? now[i] : undefined, `${at}${pointer(i)}`));
    }
    return found;
  }
  if (isRecord(pinned) && isRecord(now)) {
    const keys = [...new Set([...Object.keys(pinned), ...Object.keys(now)])].sort();
    return keys.flatMap((key) =>
      pinDifferences(Object.hasOwn(pinned, key) ? pinned[key] : undefined, Object.hasOwn(now, key) ? now[key] : undefined, `${at}${pointer(key)}`),
    );
  }
  return canonical(pinned) === canonical(now) ? [] : [{ at, pinned, now }];
}

const keysOf = (value: Readonly<Record<string, unknown>>): string => Object.keys(value).sort().join(", ");

const DATE = /^\d{4}-\d{2}-\d{2}$/;
const isDate = (text: string): boolean => DATE.test(text) && !Number.isNaN(Date.parse(`${text}T00:00:00Z`)) && new Date(`${text}T00:00:00Z`).toISOString().startsWith(text);

/** The time zone of every reading of a bypass list, as an offset from UTC: Norman reads in Taipei. */
const READING_ZONE = "+08:00";

/** The date in Taipei of a UTC time. */
const dateInTaipei = (time: string): string => new Date(Date.parse(time) + 8 * 60 * 60_000).toISOString().slice(0, 10);

/** The ruleset a call answers with, when it answers with one. */
const rulesetOf = (call: ForgeCall): ForgeRuleset | undefined => (Object.keys(FORGE_RULESETS) as ForgeRuleset[]).find((name) => FORGE_RULESETS[name] === call);

// One call's entry of the pin, or why it is not one. The entry of a ruleset holds the reading of its
// bypass list, which names the version of the ruleset it was made at, the version the entry pins, its
// `updated_at`, so a pin moved to a new version needs a new reading. The reading is dated no earlier
// than the date of that version in Taipei, the zone every reading gives: a date and a time compare only
// in one zone.
function readPin(call: ForgeCall, entry: unknown): Got<ForgePin> {
  const bad = (why: string): Got<ForgePin> => ({ ok: false, why: `the pin of ${call} ${why}` });
  if (!isRecord(entry)) return bad("is not an object");
  const ruleset = rulesetOf(call);
  const keys = ruleset === undefined ? "answer, read" : "answer, bypass, read";
  if (keysOf(entry) !== keys) return bad(`holds ${keysOf(entry) || "nothing"}, not exactly ${keys}`);
  const read = entry["read"];
  const run = isRecord(read) ? read["run"] : undefined;
  const shaped =
    isRecord(read) &&
    keysOf(read) === "at, by, run" &&
    typeof read["at"] === "string" &&
    isUtcTime(read["at"]) &&
    (read["by"] === "GITHUB_TOKEN" ? typeof run === "number" && Number.isSafeInteger(run) && run > 0 : read["by"] === "unbound-logic-agent" && run === null);
  if (!shaped) return bad("says who read it other than as read: {at, by, run}, the UTC time and GITHUB_TOKEN with the number of its run, or unbound-logic-agent with null");
  if (ruleset === undefined) return { ok: true, value: { answer: entry["answer"], read: read as unknown as PinRead } };
  const answer = entry["answer"];
  const version = isRecord(answer) ? answer["updated_at"] : undefined;
  if (!isRecord(answer) || answer["name"] !== ruleset) return bad(`is not the answer of the ruleset ${ruleset}`);
  if (typeof version !== "string" || !isUtcTime(version)) return bad("gives no version of its ruleset as updated_at, a UTC time");
  const bypass = entry["bypass"];
  const readAt = isRecord(bypass) ? bypass["version"] : undefined;
  const date = isRecord(bypass) ? bypass["read"] : undefined;
  const held = isRecord(bypass) ? bypass["held"] : undefined;
  const zone = isRecord(bypass) ? bypass["zone"] : undefined;
  if (
    !isRecord(bypass) ||
    keysOf(bypass) !== "held, read, version, zone" ||
    typeof readAt !== "string" ||
    !isUtcTime(readAt) ||
    typeof date !== "string" ||
    !isDate(date) ||
    zone !== READING_ZONE ||
    typeof held !== "string" ||
    !/^[^\p{Cc}\p{Cf}]{1,120}$/u.test(held)
  ) {
    return bad("says what its bypass list held other than as bypass: {version, read, zone, held}, the version of the ruleset Norman read it at, the date he read it, its time zone, +08:00 since he reads in Taipei, and what the list held, in one line of at most 120 characters");
  }
  if (readAt !== version) return bad(`gives a reading of its bypass list made at the version ${readAt}, not at the version it pins, ${version}: that version's list has not been read`);
  const versionDate = dateInTaipei(version);
  if (date < versionDate) return bad(`gives a reading of its bypass list, of ${date} at UTC${zone}, made before the version it pins, of ${version}, which is ${versionDate} there: that version's list has not been read`);
  return { ok: true, value: { answer, read: read as unknown as PinRead, bypass: { version: readAt, read: date, zone, held } } };
}

/**
 * The bypass list of a ruleset at the version its pin holds, with Norman's reading of it, as a Check
 * line names it after `unchecked:`; undefined when the pin of the ruleset cannot be read, which
 * pinFindings reports.
 */
export function bypassText(ruleset: ForgeRuleset, pins: Readonly<Record<ForgeCall, Got<ForgePin>>>): string | undefined {
  const pin = pins[FORGE_RULESETS[ruleset]];
  if (!pin.ok || pin.value.bypass === undefined || !isRecord(pin.value.answer)) return undefined;
  return `the bypass list of the ruleset \`${ruleset}\` at its version of ${String(pin.value.answer["updated_at"])}, which held ${pin.value.bypass.held} when Norman read it on ${pin.value.bypass.read}`;
}

/**
 * What a Check line that names the setting names after `unchecked:`, word for word: its ruleset's
 * bypass list as the pin gives it, what its call cannot show of each of its absences (ABSENCE_UNSEEN),
 * and what else of it its call cannot show.
 */
export function unseenOf(setting: ForgeSetting, pins: Readonly<Record<ForgeCall, Got<ForgePin>>> | undefined): string[] {
  const bypass = pins === undefined ? undefined : bypassText(setting.ruleset, pins);
  const absences = [...new Set(absencesOf(setting))].map((type) => ABSENCE_UNSEEN["rules-of-main"][type]);
  return [...(bypass === undefined ? [] : [bypass]), ...absences, ...(setting.ruleset === "main" ? setting.alsoUnseen : [])];
}

/**
 * The pin of each call of FORGE_CALLS in the text of PIN_FILE, or why it cannot be read: a text
 * that is not JSON, not in canonical form (canonical above, a line end at the end, a carriage
 * return before a line end aside) or not an object with exactly the calls of FORGE_CALLS gives each
 * call that why.
 */
export function readPins(text: string): Readonly<Record<ForgeCall, Got<ForgePin>>> {
  const all = (why: string): Record<ForgeCall, Got<ForgePin>> => Object.fromEntries(CALLS.map((call) => [call, { ok: false, why }])) as Record<ForgeCall, Got<ForgePin>>;
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch (error) {
    return all(`it is not JSON: ${error instanceof Error ? error.message : String(error)}`);
  }
  if (!isRecord(parsed)) return all("it is not an object of the calls of FORGE_CALLS");
  const pinned = parsed;
  const want = [...CALLS].sort().join(", ");
  if (keysOf(pinned) !== want) return all(`it pins ${keysOf(pinned) || "nothing"}, not exactly the calls of FORGE_CALLS, ${want}`);
  if (text.replace(/\r\n/g, "\n") !== `${canonical(pinned)}\n`) return all("it is not in canonical form: the keys of every object sorted, two spaces of indent as JSON.stringify writes it, and a line end at the end");
  return Object.fromEntries(CALLS.map((call) => [call, readPin(call, pinned[call])])) as Record<ForgeCall, Got<ForgePin>>;
}

/**
 * Why the pin, PIN_FILE's text or undefined when it is missing, does not stand, each as
 * `<PIN_FILE>: <why>`: an entry that cannot be read, a pinned list as long as a page of its call or
 * longer, since a next page would go unseen, each setting of FORGE that the pinned answer of its
 * call lacks, and a pinned ruleset main that does not stand behind the settings of main (mainTie).
 * Empty when it stands.
 */
export function pinFindings(text: string | undefined): string[] {
  if (text === undefined) return [`${PIN_FILE}: missing; it pins GitHub's answer to each call of FORGE_CALLS, which the scheduled run compares`];
  const pins = readPins(text);
  const found = new Set<string>();
  for (const call of CALLS) {
    const pin = pins[call];
    if (!pin.ok) {
      found.add(`${PIN_FILE}: ${pin.why}`);
      continue;
    }
    const page = /[?&]per_page=(\d+)/.exec(FORGE_CALLS[call])?.[1];
    const answer = pin.value.answer;
    if (page !== undefined && Array.isArray(answer) && answer.length >= Number(page)) {
      found.add(`${PIN_FILE}: the pinned answer of ${call} lists ${answer.length} items, as many as a page of its call holds (per_page=${page}) or more, so a next page would go unseen`);
    }
  }
  for (const [name, setting] of FORGE) {
    const call = callOf(setting);
    const pin = pins[call];
    const lacks = pin.ok ? lacksOf(setting, pin.value.answer) : undefined;
    if (lacks !== undefined) found.add(`${PIN_FILE}: the pinned answer of ${call} does not show the forge setting \`${name}\` (${setting.says}): ${lacks}`);
  }
  const rulesOfMain = pins["rules-of-main"];
  const rulesetMain = pins["ruleset-main"];
  const tie = rulesOfMain.ok && rulesetMain.ok ? mainTie(rulesOfMain.value.answer, rulesetMain.value.answer) : undefined;
  if (tie !== undefined) found.add(`${PIN_FILE}: the pinned answer of ruleset-main, the ruleset whose rules the settings of main rest on, ${tie}`);
  return [...found];
}

/** This repository, as a ruleset and the rules from it name their source. */
const FORGE_SOURCE = FORGE_REPO.slice("repos/".length);

/** Whether an entry of an answer of rules/branches/<branch> is a rule of the ruleset main. */
const ofMainRuleset = (entry: unknown): boolean => isRecord(entry) && entry["ruleset_source_type"] === "Repository" && entry["ruleset_id"] === MAIN_RULESET_ID;

// Why the pinned ruleset main does not stand behind the settings of main, or undefined. They read only
// the rules that rules/branches/main lists from the ruleset main, and their Check lines cite its bypass
// list, so its answer must be the ruleset main of this repository, active on the default branch alone,
// and hold exactly those rules, in any order. A rules-of-main that is no list is the settings' finding.
function mainTie(rulesOfMain: unknown, rulesetMain: unknown): string | undefined {
  if (!Array.isArray(rulesOfMain)) return undefined;
  if (!isRecord(rulesetMain)) return "is not a ruleset";
  if (rulesetMain["id"] !== MAIN_RULESET_ID || rulesetMain["name"] !== "main" || rulesetMain["source_type"] !== "Repository" || rulesetMain["source"] !== FORGE_SOURCE) {
    return `is not the ruleset main (${MAIN_RULESET_ID}) of ${FORGE_SOURCE}`;
  }
  if (rulesetMain["target"] !== "branch") return "does not target branches";
  if (rulesetMain["enforcement"] !== "active") return "is not active";
  const conditions = rulesetMain["conditions"];
  const refs = isRecord(conditions) ? conditions["ref_name"] : undefined;
  if (!isRecord(conditions) || keysOf(conditions) !== "ref_name" || !isRecord(refs) || keysOf(refs) !== "exclude, include" || canonical(refs["include"]) !== canonical(["~DEFAULT_BRANCH"]) || canonical(refs["exclude"]) !== "[]") {
    return 'does not cover the default branch alone, by the one condition ref_name with include ["~DEFAULT_BRANCH"] and exclude []';
  }
  const rules = rulesetMain["rules"];
  const listed = rulesOfMain
    .filter(ofMainRuleset)
    .map((entry) => canonical(Object.fromEntries(Object.entries(entry as Record<string, unknown>).filter(([key]) => !["ruleset_id", "ruleset_source", "ruleset_source_type"].includes(key)))))
    .sort();
  const held = Array.isArray(rules) ? rules.map((rule) => canonical(rule)).sort() : undefined;
  if (held === undefined || held.join("\n") !== listed.join("\n")) return "does not hold exactly the rules that the pinned rules of main list from it";
  return undefined;
}

/** The merge methods of the repository, which hold the pull requests to branches no ruleset covers. */
const REPO_MERGE_METHODS = "the repository's merge methods";

/** The GitHub App that must report each required check: GitHub Actions. */
export const ACTIONS_APP_ID = 15368;

/** The checks a pull request to main must pass. */
export const REQUIRED_CHECKS = ["verify (22)", "verify (24)", "mutation gate", "formal", "declaration"] as const;

/** The tags the release rulesets cover. */
const RELEASE_TAGS = "refs/tags/v*";

const isRecord = (value: unknown): value is Readonly<Record<string, unknown>> => typeof value === "object" && value !== null && !Array.isArray(value);

/** A rule as the reader reads it: its type, its parameters, and whether it is of the setting's ruleset. */
interface ReadRule {
  readonly type: string;
  readonly parameters: Readonly<Record<string, unknown>>;
  readonly ofRuleset: boolean;
}

// The parameters of a rule: an object, or none when the rule has no such key; null is not read.
const parametersOf = (rule: Readonly<Record<string, unknown>>): Readonly<Record<string, unknown>> | undefined =>
  rule["parameters"] === undefined ? {} : isRecord(rule["parameters"]) ? rule["parameters"] : undefined;

// The rules an answer of rules/branches/main lists, which are the active ones, each with whether it is
// of the ruleset main, or why the answer cannot be read. A rule the reader cannot read is never skipped.
function branchRules(answer: unknown): readonly ReadRule[] | string {
  if (!Array.isArray(answer)) return "the answer is not a list of rules";
  const rules: ReadRule[] = [];
  for (const [i, each] of answer.entries()) {
    if (!isRecord(each) || typeof each["type"] !== "string") return `rule ${i} of the answer has no type`;
    const parameters = parametersOf(each);
    if (parameters === undefined) return `the parameters of rule ${i} are not an object`;
    if (typeof each["ruleset_source_type"] !== "string" || typeof each["ruleset_id"] !== "number") return `rule ${i} of the answer does not say which ruleset it comes from`;
    rules.push({ type: each["type"], parameters, ofRuleset: ofMainRuleset(each) });
  }
  return rules;
}

// The rules of a ruleset of tags, read by its id, or why it is not the ruleset it must be: the named
// ruleset, active, on the tags RELEASE_TAGS with no exclusion and no other condition. A rule the reader
// cannot read is never skipped.
function tagRules(name: TagRuleset, answer: unknown): readonly ReadRule[] | string {
  const id = RULESET_IDS[name];
  if (!isRecord(answer)) return "the answer is not a ruleset";
  if (answer["id"] !== id || answer["name"] !== name) return `the answer is not the ruleset ${name} (${id})`;
  if (answer["target"] !== "tag") return `the ruleset ${name} does not target tags`;
  if (answer["enforcement"] !== "active") return `the ruleset ${name} is not active`;
  const conditions = answer["conditions"];
  const refs = isRecord(conditions) ? conditions["ref_name"] : undefined;
  if (!isRecord(conditions) || keysOf(conditions) !== "ref_name" || !isRecord(refs)) return `the ruleset ${name} has a condition other than the names of refs`;
  const include = refs["include"];
  const exclude = refs["exclude"];
  if (!Array.isArray(include) || !include.includes(RELEASE_TAGS)) return `the ruleset ${name} does not include ${RELEASE_TAGS}`;
  if (!Array.isArray(exclude) || exclude.length > 0) return `the ruleset ${name} excludes refs`;
  const listed = answer["rules"];
  if (!Array.isArray(listed)) return `the ruleset ${name} lists no rules`;
  const rules: ReadRule[] = [];
  for (const [i, each] of listed.entries()) {
    if (!isRecord(each) || typeof each["type"] !== "string") return `rule ${i} of the ruleset ${name} has no type`;
    const parameters = parametersOf(each);
    if (parameters === undefined) return `the parameters of rule ${i} of the ruleset ${name} are not an object`;
    rules.push({ type: each["type"], parameters, ofRuleset: true });
  }
  return rules;
}

/** Whether a value is as a pattern says. Only own fields count, and a missing field matches nothing, `equals: null` included. */
export function matchesPattern(pattern: Pattern, value: unknown): boolean {
  if (pattern.fields !== undefined) return isRecord(value) && fieldsMatch(pattern.fields, value);
  if (pattern.someElement !== undefined) {
    const element = pattern.someElement;
    return Array.isArray(value) && value.some((each) => matchesPattern(element, each));
  }
  return value !== undefined && canonical(value) === canonical(pattern.equals);
}

const fieldsMatch = (fields: Fields, value: Readonly<Record<string, unknown>>): boolean =>
  Object.entries(fields).every(([key, pattern]) => Object.hasOwn(value, key) && matchesPattern(pattern, value[key]));

// A presence holds when a rule of the setting's ruleset is its witness; an absence when no rule of any
// ruleset has its type.
const holds = (condition: Condition, rules: readonly ReadRule[]): boolean =>
  condition.absent !== undefined
    ? !rules.some((rule) => rule.type === condition.absent)
    : rules.some((rule) => rule.ofRuleset && rule.type === condition.present && (condition.where === undefined || fieldsMatch(condition.where, rule.parameters)));

const fieldsText = (fields: Fields): string => Object.entries(fields).map(([key, pattern]) => `${key} ${patternText(pattern)}`).join(" and ");

function patternText(pattern: Pattern): string {
  if (pattern.fields !== undefined) return `with ${fieldsText(pattern.fields)}`;
  if (pattern.someElement !== undefined) {
    const element = pattern.someElement;
    return element.fields !== undefined ? `listing an element with ${fieldsText(element.fields)}` : `listing an element ${patternText(element)}`;
  }
  return JSON.stringify(pattern.equals);
}

// What an answer lacks of one condition, written from the condition alone.
function lackText(ruleset: ForgeRuleset, condition: Condition): string {
  if (condition.absent !== undefined) return `an active rule of type ${condition.absent} applies to main`;
  const has = condition.where === undefined ? undefined : fieldsText(condition.where);
  if (ruleset === "main") return `no active rule of type ${condition.present} of the ruleset main ${has === undefined ? "applies to main" : `has ${has}`}`;
  return `the ruleset ${ruleset} has no rule of type ${condition.present}${has === undefined ? "" : ` with ${has}`}`;
}

/**
 * What an answer of a setting's call, parsed as JSON, lacks of the setting, read from its conditions
 * alone: why the answer cannot be read, or each condition it does not show, joined by "; ". Undefined
 * when it shows the setting. The one verdict there is: this check runs it on the pin; the alarm never
 * does.
 */
export function lacksOf(setting: ForgeSetting, answer: unknown): string | undefined {
  const rules = setting.ruleset === "main" ? branchRules(answer) : tagRules(setting.ruleset, answer);
  if (typeof rules === "string") return rules;
  const lacking = setting.conditions.flatMap((condition) => (holds(condition, rules) ? [] : [lackText(setting.ruleset, condition)]));
  return lacking.length === 0 ? undefined : lacking.join("; ");
}

// The first of a list and the rest, for a list that must hold one item at least.
function atLeastOne<T>(items: readonly T[]): readonly [T, ...T[]] {
  const [first, ...rest] = items;
  if (first === undefined) throw new Error("a list that must hold one item at least is empty");
  return [first, ...rest];
}

/** The forge settings as written: data, which readForge checks and copies before lacksOf reads any of it. */
const FORGE_WRITTEN: Readonly<Record<string, ForgeSetting>> = {
  "main-requires-pull-request": { says: "a change reaches main only through a pull request", ruleset: "main", conditions: [{ present: "pull_request" }], alsoUnseen: [] },
  "main-requires-code-owner-review": {
    says: "a pull request that changes a file .github/CODEOWNERS assigns merges only once a code owner approves its latest changes",
    ruleset: "main",
    conditions: [
      { present: "pull_request", where: { require_code_owner_review: { equals: true } } },
      { present: "pull_request", where: { dismiss_stale_reviews_on_push: { equals: true } } },
    ],
    alsoUnseen: [],
  },
  "main-requires-checks": {
    says: "a pull request merges only when verify (22), verify (24), mutation gate, formal and declaration pass, each reported by GitHub Actions",
    ruleset: "main",
    conditions: atLeastOne(
      REQUIRED_CHECKS.map((context) => ({
        present: "required_status_checks",
        where: { required_status_checks: { someElement: { fields: { context: { equals: context }, integration_id: { equals: ACTIONS_APP_ID } } } } },
      })),
    ),
    alsoUnseen: [],
  },
  "main-requires-up-to-date": {
    says: "the required checks pass on the pull request brought up to date with main",
    ruleset: "main",
    // GitHub applies the most restrictive of the rules that list a check, so one strict rule holds it.
    conditions: atLeastOne(
      REQUIRED_CHECKS.map((context) => ({
        present: "required_status_checks",
        where: { strict_required_status_checks_policy: { equals: true }, required_status_checks: { someElement: { fields: { context: { equals: context } } } } },
      })),
    ),
    alsoUnseen: [],
  },
  "main-requires-linear-history": { says: "main holds no merge commit", ruleset: "main", conditions: [{ present: "required_linear_history" }], alsoUnseen: [] },
  "main-has-no-merge-queue": { says: "a pull request to main merges without a merge queue", ruleset: "main", conditions: [{ absent: "merge_queue" }], alsoUnseen: [] },
  "main-blocks-force-push": { says: "main is never force-pushed", ruleset: "main", conditions: [{ present: "non_fast_forward" }], alsoUnseen: [] },
  "main-blocks-deletion": { says: "main is never deleted", ruleset: "main", conditions: [{ present: "deletion" }], alsoUnseen: [] },
  "merge-method-rebase": {
    says: "a pull request to main merges by rebase only",
    ruleset: "main",
    conditions: [
      { present: "pull_request", where: { allowed_merge_methods: { equals: ["rebase"] } } },
      // Only: a merge queue would merge by its own method.
      { absent: "merge_queue" },
    ],
    alsoUnseen: [REPO_MERGE_METHODS],
  },
  "release-tags-restricted": { says: "creating a v* tag needs a bypass of the active ruleset release-tags-create", ruleset: "release-tags-create", conditions: [{ present: "creation" }] },
  "release-tags-immutable": {
    says: "a v* tag is never moved or deleted",
    ruleset: "release-tags-immutable",
    conditions: [{ present: "deletion" }, { present: "non_fast_forward" }, { present: "update" }],
  },
};

// Why a value as written is not plain JSON data: anything but null, a boolean, a finite number, a
// string, or a list or object of the plain prototype, not a proxy, whose every property is an own,
// enumerable value. So no getter, symbol, proxy, other prototype (a literal `__proto__` key sets one)
// or hidden property passes.
function plainFindings(value: unknown, at: string): string[] {
  if (value === null || typeof value === "boolean" || typeof value === "string") return [];
  if (typeof value === "number") return Number.isFinite(value) ? [] : [`${at} is not a finite number`];
  if (typeof value !== "object") return [`${at} is ${typeof value}, not JSON`];
  // A proxy can show this walk one value and JSON another.
  if (types.isProxy(value)) return [`${at} is a proxy`];
  const list = Array.isArray(value);
  if (Object.getPrototypeOf(value) !== (list ? Array.prototype : Object.prototype)) return [`${at} is not a plain ${list ? "list" : "object"}`];
  const found: string[] = [];
  for (const key of Reflect.ownKeys(value)) {
    if (list && key === "length") continue;
    const property = Object.getOwnPropertyDescriptor(value, key);
    if (typeof key === "symbol" || property === undefined || !("value" in property) || !property.enumerable) found.push(`${at}.${String(key)} is not a plain field`);
    else found.push(...plainFindings(property.value, `${at}.${key}`));
  }
  return found;
}

/** The name of a type of rule or of a field: snake case from a letter, so no `__proto__`. */
const NAME = /^[a-z][a-z0-9_]*$/;

// Why a value is not a pattern of exactly one kind; a `fields` must name a field.
function patternShape(pattern: unknown, at: string): string[] {
  if (!isRecord(pattern)) return [`${at} is not a pattern`];
  const kind = keysOf(pattern);
  if (kind === "equals") return [];
  if (kind === "fields") return fieldsShape(pattern["fields"], `${at}.fields`);
  if (kind === "someElement") return patternShape(pattern["someElement"], `${at}.someElement`);
  return [`${at} holds ${kind || "nothing"}, not exactly one of equals, fields and someElement`];
}

function fieldsShape(fields: unknown, at: string): string[] {
  if (!isRecord(fields) || Object.keys(fields).length === 0) return [`${at} names no field`];
  return Object.entries(fields).flatMap(([key, pattern]) => [...(NAME.test(key) ? [] : [`${at}.${key} is not the name of a field`]), ...patternShape(pattern, `${at}.${key}`)]);
}

// Why a value is not a condition: a presence, with or without a `where` that names a field, or, in a
// setting of main alone, the absence of a type of ABSENT.
function conditionShape(condition: unknown, main: boolean, at: string): string[] {
  if (!isRecord(condition)) return [`${at} is not a condition`];
  const keys = keysOf(condition);
  if (Object.hasOwn(condition, "absent")) {
    if (!main) return [`${at} is an absence, which only a setting of main holds`];
    if (keys !== "absent") return [`${at} holds ${keys}, not exactly absent`];
    return (ABSENT as readonly unknown[]).includes(condition["absent"]) ? [] : [`${at} is the absence of a type outside ABSENT`];
  }
  if (keys !== "present" && keys !== "present, where") return [`${at} holds ${keys || "nothing"}, not present with or without where`];
  const present = condition["present"];
  const found = typeof present === "string" && NAME.test(present) ? [] : [`${at}.present is not the type of a rule`];
  return keys === "present" ? found : [...found, ...fieldsShape(condition["where"], `${at}.where`)];
}

// Why a value is not a setting: exactly its keys, what it says, its ruleset, its conditions, one at
// least, and for a setting of main what else its call cannot show.
function settingShape(setting: unknown, at: string): string[] {
  if (!isRecord(setting)) return [`${at} is not a setting`];
  const ruleset = setting["ruleset"];
  if (typeof ruleset !== "string" || !Object.hasOwn(FORGE_RULESETS, ruleset)) return [`${at} rests on no ruleset of FORGE_RULESETS`];
  const main = ruleset === "main";
  const keys = main ? "alsoUnseen, conditions, ruleset, says" : "conditions, ruleset, says";
  const found: string[] = [];
  if (keysOf(setting) !== keys) found.push(`${at} holds ${keysOf(setting)}, not exactly ${keys}`);
  const says = setting["says"];
  if (typeof says !== "string" || says.trim() === "") found.push(`${at} says nothing`);
  const also = setting["alsoUnseen"];
  if (main && also !== undefined && !(Array.isArray(also) && also.every((part) => typeof part === "string" && part.trim() !== ""))) found.push(`${at}.alsoUnseen is not a list of parts`);
  const conditions = setting["conditions"];
  if (!Array.isArray(conditions) || conditions.length === 0) return [...found, `${at} has no conditions`];
  return [...found, ...conditions.flatMap((condition, i) => conditionShape(condition, main, `${at}.conditions.${i}`))];
}

// Why the JSON copy of plain data is not the data as written: every object and list of the copy must
// hold exactly the own keys of the one written, each with the same value, so nothing written is
// dropped, such as an extra property of a list or a hole in it, and nothing is changed.
function copyFindings(written: unknown, copy: unknown, at: string): string[] {
  if (typeof written !== "object" || written === null) return written === copy ? [] : [`${at} is not kept by JSON`];
  if (typeof copy !== "object" || copy === null || Array.isArray(copy) !== Array.isArray(written)) return [`${at} is not kept by JSON`];
  const keys = Reflect.ownKeys(written).map(String).sort();
  if (JSON.stringify(keys) !== JSON.stringify(Reflect.ownKeys(copy).map(String).sort())) return [`${at} holds own keys that JSON does not keep`];
  return keys.flatMap((key) => copyFindings(Object.getOwnPropertyDescriptor(written, key)?.value, (copy as Readonly<Record<string, unknown>>)[key], `${at}.${key}`));
}

/**
 * The forge settings as lacksOf reads them, or why they cannot be: the settings as written must be
 * plain data; they are then copied through JSON, the copy must hold exactly what was written, and the
 * copy, which alone is read afterwards, must hold only the forms lacksOf reads.
 */
export function readForge(written: unknown): Got<ReadonlyMap<string, ForgeSetting>> {
  const plain = plainFindings(written, "FORGE");
  if (plain.length > 0) return { ok: false, why: plain.join("; ") };
  const copy: unknown = JSON.parse(JSON.stringify(written));
  const kept = copyFindings(written, copy, "FORGE");
  if (kept.length > 0) return { ok: false, why: kept.join("; ") };
  if (!isRecord(copy)) return { ok: false, why: "FORGE is not an object of settings by name" };
  const shape = Object.entries(copy).flatMap(([name, setting]) => [...(/^[a-z][a-z0-9-]*$/.test(name) ? [] : [`FORGE.${name} is not the name of a setting`]), ...settingShape(setting, `FORGE.${name}`)]);
  return shape.length > 0 ? { ok: false, why: shape.join("; ") } : { ok: true, value: new Map(Object.entries(copy as Readonly<Record<string, ForgeSetting>>)) };
}

const READ_FORGE = readForge(FORGE_WRITTEN);
if (!READ_FORGE.ok) throw new Error(`FORGE is not data of the forms lacksOf reads: ${READ_FORGE.why}`);

/** The forge settings, by name, as a JSON copy that readForge checked when this module loaded. */
export const FORGE: ReadonlyMap<string, ForgeSetting> = READ_FORGE.value;

// ---------------------------------------------------------------------------------------------
// YAML: the subset the workflows use.

export type Yaml = string | readonly Yaml[] | YamlMap;
export type YamlMap = ReadonlyMap<string, Yaml>;

// The escapes of a double-quoted value that the workflows may use.
const ESCAPES: ReadonlyMap<string, string> = new Map([
  ["\\", "\\"],
  ['"', '"'],
  ["/", "/"],
  ["n", "\n"],
  ["t", "\t"],
]);

const isMap = (y: Yaml | undefined): y is YamlMap => y instanceof Map;
const isList = (y: Yaml | undefined): y is readonly Yaml[] => Array.isArray(y);

/**
 * Reads block mappings and sequences, literal block scalars (`|`, `|-`, `|+`), plain and quoted
 * scalars on one line, flow sequences of scalars, and comments. Anything else, such as a flow
 * mapping, a folded scalar, an anchor, an alias, a tag or a key given twice, throws a ReadError.
 */
export function readYaml(source: string): Yaml {
  const lines = source.split("\n").map((line) => (line.endsWith("\r") ? line.slice(0, -1) : line));
  let at = 0;
  const error = (index: number, reason: string): ReadError => new ReadError(reason, index + 1);
  const spaces = (line: string): number => line.length - line.replace(/^ +/, "").length;
  const isItem = (text: string): boolean => text === "-" || text.startsWith("- ");
  const KEY = /^([A-Za-z0-9_][A-Za-z0-9_.-]*):(?: +(.*))?$/;

  // The index of the next line that holds a node, past blank lines and comments.
  const next = (): number | undefined => {
    while (at < lines.length) {
      const line = lines[at] ?? "";
      if (/^[ \t]*(?:#.*)?$/.test(line)) {
        at++;
        continue;
      }
      if (/^ *\t/.test(line)) throw error(at, "a tab in indentation");
      return at;
    }
    return undefined;
  };

  const node = (min: number): Yaml => {
    const index = next();
    if (index === undefined) return "";
    const line = lines[index] ?? "";
    const indent = spaces(line);
    if (indent < min) return "";
    return isItem(line.slice(indent)) ? sequence(indent) : mapping(indent);
  };

  const mapping = (indent: number): YamlMap => {
    const map = new Map<string, Yaml>();
    for (;;) {
      const index = next();
      if (index === undefined) break;
      const line = lines[index] ?? "";
      const own = spaces(line);
      if (own < indent) break;
      if (own > indent) throw error(index, "a line indented deeper than its mapping");
      const text = line.slice(own);
      if (isItem(text)) throw error(index, "a sequence item where a key belongs");
      const match = KEY.exec(text);
      if (match === null) throw error(index, "a line this reader cannot read as `key: value`");
      const key = match[1] ?? "";
      if (map.has(key)) throw error(index, `the key ${key} given twice`);
      at = index + 1;
      map.set(key, value(index, own, match[2] ?? ""));
    }
    return map;
  };

  // The value after `key:` on line index, the key standing at indent.
  const value = (index: number, indent: number, rest: string): Yaml => {
    const header = /^\|([+-]?) *(?:#.*)?$/.exec(rest);
    if (header !== null) return block(indent, header[1] ?? "");
    if (rest === "" || rest.startsWith("#")) {
      const following = next();
      if (following === undefined) return "";
      const line = lines[following] ?? "";
      const own = spaces(line);
      if (own > indent) return node(indent + 1);
      if (own === indent && isItem(line.slice(own))) return sequence(indent);
      return "";
    }
    return scalar(index, rest);
  };

  const block = (indent: number, chomp: string): string => {
    const body: string[] = [];
    let width: number | undefined;
    while (at < lines.length) {
      const line = lines[at] ?? "";
      if (/^[ \t]*$/.test(line)) {
        body.push("");
        at++;
        continue;
      }
      const own = spaces(line);
      if (own <= indent || (width !== undefined && own < width)) break;
      width ??= own;
      body.push(line.slice(width));
      at++;
    }
    let end = body.length;
    while (end > 0 && body[end - 1] === "") end--;
    const content = body.slice(0, end).join("\n");
    if (chomp === "-") return content;
    if (chomp === "+") return `${body.join("\n")}\n`;
    return content === "" ? "" : `${content}\n`;
  };

  const sequence = (indent: number): Yaml[] => {
    const items: Yaml[] = [];
    for (;;) {
      const index = next();
      if (index === undefined) break;
      const line = lines[index] ?? "";
      const own = spaces(line);
      if (own < indent) break;
      if (own > indent) throw error(index, "a line indented deeper than its sequence");
      const text = line.slice(own);
      if (!isItem(text)) break;
      const rest = text.slice(1).replace(/^ +/, "");
      const column = own + text.length - rest.length;
      if (rest === "" || rest.startsWith("#")) {
        at = index + 1;
        const following = next();
        items.push(following !== undefined && spaces(lines[following] ?? "") > indent ? node(indent + 1) : "");
      } else if (KEY.test(rest) || isItem(rest)) {
        // The item's first line, read again as if the dash were a space.
        lines[index] = " ".repeat(column) + rest;
        items.push(isItem(rest) ? sequence(column) : mapping(column));
      } else {
        at = index + 1;
        items.push(scalar(index, rest));
      }
    }
    return items;
  };

  // A quoted scalar starting at text[start]: its value and the index after its closing quote.
  const quoted = (index: number, text: string, start: number): [string, number] => {
    const quote = text.charAt(start);
    let out = "";
    for (let i = start + 1; i < text.length; i++) {
      const c = text.charAt(i);
      if (quote === "'") {
        if (c !== "'") out += c;
        else if (text.charAt(i + 1) !== "'") return [out, i + 1];
        else {
          out += "'";
          i++;
        }
      } else if (c === "\\") {
        const escaped = ESCAPES.get(text.charAt(i + 1));
        if (escaped === undefined) throw error(index, "an escape this reader does not read");
        out += escaped;
        i++;
      } else if (c === '"') return [out, i + 1];
      else out += c;
    }
    throw error(index, "a quoted value that goes past its line");
  };

  const trailing = (index: number, rest: string): void => {
    if (!/^[ \t]*(?:#.*)?$/.test(rest)) throw error(index, "text after a quoted value or a flow sequence");
  };

  const scalar = (index: number, raw: string): Yaml => {
    const text = raw.trimEnd();
    const first = text.charAt(0);
    if (first === "") return "";
    if (first === '"' || first === "'") {
      const [result, end] = quoted(index, text, 0);
      trailing(index, text.slice(end));
      return result;
    }
    if (first === "[") return flow(index, text);
    if ("{&*!%@`|>".includes(first)) throw error(index, `a value that starts with ${first}`);
    const cut = text.search(/[ \t]#/);
    const plain = (cut < 0 ? text : text.slice(0, cut)).trimEnd();
    if (/:(?:[ \t]|$)/.test(plain) || isItem(plain)) throw error(index, "a plain value this reader cannot tell from a key or an item");
    return plain;
  };

  const flow = (index: number, text: string): Yaml[] => {
    const items: Yaml[] = [];
    let i = 1;
    const skip = (): void => {
      while (text.charAt(i) === " ") i++;
    };
    skip();
    if (text.charAt(i) === "]") {
      trailing(index, text.slice(i + 1));
      return items;
    }
    for (;;) {
      skip();
      const c = text.charAt(i);
      if (c === '"' || c === "'") {
        const [item, end] = quoted(index, text, i);
        items.push(item);
        i = end;
      } else {
        const match = /^[^,\][{}#"']+/.exec(text.slice(i));
        const item = match === null ? "" : match[0].trim();
        if (item === "" || /:(?:[ \t]|$)/.test(item)) throw error(index, "a flow sequence item this reader does not read");
        items.push(item);
        i += match?.[0].length ?? 0;
      }
      skip();
      const separator = text.charAt(i++);
      if (separator === "]") break;
      if (separator !== ",") throw error(index, "a flow sequence this reader does not read");
    }
    trailing(index, text.slice(i));
    return items;
  };

  const root = node(0);
  const left = next();
  if (left !== undefined) throw error(left, "a line this reader cannot place");
  return root;
}

// ---------------------------------------------------------------------------------------------
// Workflows.

export interface Step {
  readonly run: string | undefined;
  /** The step's working-directory, from the root; "" for the root. */
  readonly cwd: string;
  /** False when a failure of the step need not fail the job: it has continue-on-error. */
  readonly counts: boolean;
}

export interface Job {
  readonly uses: string | undefined;
  readonly steps: readonly Step[];
  /** False when a failure of the job need not fail the run, or its steps need not run as bash: it has continue-on-error, or runs on no `ubuntu-` runner. */
  readonly counts: boolean;
}

export interface Workflow {
  /** Whether a pull request, a push or the schedule runs it, with no filter that leaves a run out. */
  readonly runs: boolean;
  /** Whether another workflow may call it. */
  readonly callable: boolean;
  readonly jobs: ReadonlyMap<string, Job>;
}

const text = (y: Yaml | undefined, what: string): string | undefined => {
  if (y === undefined || typeof y === "string") return y;
  throw new ReadError(`${what} that is not text`);
};

// Whether a continue-on-error lets a failure pass: any value but none or `false`.
const continues = (y: Yaml | undefined): boolean => y !== undefined && y !== "false";

// The activity types on which GitHub starts a pull_request that lists none.
const DEFAULT_TYPES = ["opened", "synchronize", "reopened"] as const;

// Every activity type of pull_request, as GitHub's page "Events that trigger workflows" lists them
// under pull_request (read 2026-12-27). A type that GitHub adds later is refused until it stands here.
// https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request
const PULL_REQUEST_TYPES: ReadonlySet<Yaml> = new Set<Yaml>([
  ...["assigned", "unassigned", "labeled", "unlabeled", "opened", "edited", "closed", "reopened", "synchronize"],
  ...["converted_to_draft", "locked", "unlocked", "enqueued", "dequeued", "milestoned", "demilestoned"],
  ...["ready_for_review", "review_requested", "review_request_removed", "auto_merge_enabled", "auto_merge_disabled"],
]);

// Whether a pull_request with these settings starts wherever one with no filter does: it has none, or
// only a list of types, each one of GitHub's, that holds every default. Any other setting, beside the
// list or alone, is a filter.
const unfiltered = (settings: Yaml): boolean => {
  if (settings === "") return true;
  if (!isMap(settings) || settings.size !== 1) return false;
  const listed = settings.get("types");
  return isList(listed) && DEFAULT_TYPES.every((type) => listed.includes(type)) && listed.every((type) => PULL_REQUEST_TYPES.has(type));
};

/** A workflow's triggers and jobs. `defaults:` and a step's `shell:`, which change how a step runs, throw. */
export function readWorkflow(source: string): Workflow {
  const top = readYaml(source);
  if (!isMap(top)) throw new ReadError("a workflow that is not a mapping");
  if (top.has("defaults")) throw new ReadError("defaults:, which changes how a step runs; this check does not read it");
  const on = top.get("on");
  // Each event with its settings: "" for none.
  const events: (readonly [string, Yaml])[] = isMap(on)
    ? [...on]
    : isList(on)
      ? on.map((each) => [text(each, "an event") ?? "", ""] as const)
      : [[text(on, "on:") ?? "", ""]];
  const runs = events.some(
    ([event, settings]) => (event === "pull_request" && unfiltered(settings)) || (event === "push" && settings === "") || (event === "schedule" && isList(settings) && settings.length > 0),
  );
  const jobs = new Map<string, Job>();
  const all = top.get("jobs");
  if (all !== undefined && !isMap(all)) throw new ReadError("jobs: that is not a mapping");
  for (const [id, job] of all ?? []) {
    if (!isMap(job)) throw new ReadError(`the job ${id}, which is not a mapping`);
    if (job.has("defaults")) throw new ReadError(`defaults: in the job ${id}, which changes how a step runs; this check does not read it`);
    const steps: Step[] = [];
    const listed = job.get("steps");
    if (listed !== undefined && !isList(listed)) throw new ReadError(`the steps of the job ${id}, which are not a sequence`);
    for (const step of listed ?? []) {
      if (!isMap(step)) throw new ReadError(`a step of the job ${id} that is not a mapping`);
      if (step.has("shell")) throw new ReadError(`shell: in a step of the job ${id}; this check reads run blocks as bash only`);
      steps.push({ run: text(step.get("run"), "a run:"), cwd: text(step.get("working-directory"), "a working-directory:") ?? "", counts: !continues(step.get("continue-on-error")) });
    }
    const uses = text(job.get("uses"), "a uses:");
    const runner = job.get("runs-on");
    const bash = uses !== undefined || (typeof runner === "string" && runner.startsWith("ubuntu-"));
    jobs.set(id, { uses, steps, counts: bash && !continues(job.get("continue-on-error")) });
  }
  return { runs, callable: events.some(([event]) => event === "workflow_call"), jobs };
}

// ---------------------------------------------------------------------------------------------
// Commands: bash, as a run block or an npm script holds it, parsed to the structure that decides
// whether a command's exit status fails the block.

/** A word of a command: its text once quotes are removed, where its first quote or expansion stands, and the command substitutions in it. */
interface Word {
  readonly text: string;
  /** The index in text where quoted or expanded text starts; text.length + 1 when there is none. */
  readonly literalUpTo: number;
  readonly dynamic: boolean;
  readonly subs: readonly Sequence[];
}

type Sequence = readonly List[];
interface List {
  readonly pipelines: readonly Pipeline[];
  /** The operators between the pipelines. */
  readonly ops: readonly string[];
  readonly background: boolean;
}
interface Pipeline {
  readonly negated: boolean;
  readonly commands: readonly Command[];
}
interface Simple {
  readonly kind: "simple";
  readonly assignments: readonly Word[];
  readonly words: readonly Word[];
  /** Whether a command before it, such as a cd, changes how it runs. */
  readonly stopped: boolean;
}
/** A compound command, with the bodies whose status may be its own; its conditions are left out. */
interface Compound {
  readonly kind: "compound";
  readonly bodies: readonly Sequence[];
  /** Whether it is a subshell, `( … )`, whose failure is a failure of the shell that runs it. */
  readonly subshell: boolean;
}
type Command = Simple | Compound;

type Token = { readonly kind: "word"; readonly word: Word } | { readonly kind: "op"; readonly op: string } | { readonly kind: "end" };

const ASSIGNMENT = /^[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=/;
const RESERVED = new Set(["if", "then", "elif", "else", "fi", "while", "until", "do", "done", "for", "select", "case", "esac", "{", "}", "!", "function", "time"]);
// Builtins after which the block's commands may run elsewhere or otherwise.
const STOPS = new Set(["cd", "pushd", "popd", "source", ".", "eval", "exec", "shopt", "alias", "enable", "builtin", "command", "hash", "trap"]);
const SET_OPTIONS = /^(?:-[euxo]+|pipefail|errexit|nounset|xtrace)$/;

const literal = (w: Word): boolean => w.literalUpTo > w.text.length;

class Shell {
  private readonly src: string;
  private i = 0;
  private ahead: Token | undefined;
  private depth = 0;
  private stopped = false;

  constructor(src: string) {
    this.src = src;
  }

  script(): Sequence {
    const body = this.sequence(new Set());
    if (this.peek().kind !== "end") throw new ReadError(`an unexpected ${this.describe(this.peek())}`);
    return body;
  }

  private describe(t: Token): string {
    return t.kind === "word" ? `word ${t.word.text}` : t.kind === "op" ? `operator ${JSON.stringify(t.op)}` : "end";
  }

  private peek(): Token {
    this.ahead ??= this.token();
    return this.ahead;
  }

  private next(): Token {
    const t = this.peek();
    this.ahead = undefined;
    return t;
  }

  private isWord(t: Token, ...texts: string[]): boolean {
    return t.kind === "word" && literal(t.word) && texts.includes(t.word.text);
  }

  private isOp(t: Token, ...ops: string[]): boolean {
    return t.kind === "op" && ops.includes(t.op);
  }

  private expect(text: string): void {
    const t = this.next();
    if (!this.isWord(t, text) && !this.isOp(t, text)) throw new ReadError(`${this.describe(t)} where ${text} belongs`);
  }

  private newlines(): void {
    while (this.isOp(this.peek(), "\n")) this.next();
  }

  private terminates(t: Token, terms: ReadonlySet<string>): boolean {
    return (t.kind === "word" && literal(t.word) && terms.has(t.word.text)) || (t.kind === "op" && terms.has(t.op));
  }

  private sequence(terms: ReadonlySet<string>): List[] {
    const lists: List[] = [];
    for (;;) {
      this.newlines();
      const t = this.peek();
      if (t.kind === "end" || this.terminates(t, terms)) break;
      const { pipelines, ops } = this.andOr();
      const separator = this.peek();
      const background = this.isOp(separator, "&");
      if (this.isOp(separator, ";", "\n", "&")) this.next();
      else if (separator.kind !== "end" && !this.terminates(separator, terms)) throw new ReadError(`an unexpected ${this.describe(separator)}`);
      lists.push({ pipelines, ops, background });
      // A top-level exit or return ends what the block runs.
      const only = pipelines.length === 1 ? pipelines[0]?.commands : undefined;
      const command = only?.length === 1 ? only[0] : undefined;
      if (this.depth === 0 && command?.kind === "simple" && command.words.length > 0 && ["exit", "return"].includes(command.words[0]?.text ?? "")) this.stopped = true;
    }
    return lists;
  }

  private nested(terms: ReadonlySet<string>): Sequence {
    this.depth++;
    const body = this.sequence(terms);
    this.depth--;
    return body;
  }

  private andOr(): { pipelines: Pipeline[]; ops: string[] } {
    const pipelines = [this.pipeline()];
    const ops: string[] = [];
    while (this.isOp(this.peek(), "&&", "||")) {
      const t = this.next();
      ops.push(t.kind === "op" ? t.op : "");
      this.newlines();
      pipelines.push(this.pipeline());
    }
    return { pipelines, ops };
  }

  private pipeline(): Pipeline {
    let negated = false;
    while (this.isWord(this.peek(), "!", "time")) {
      const t = this.next();
      negated ||= this.isWord(t, "!");
    }
    const commands = [this.command()];
    while (this.isOp(this.peek(), "|", "|&")) {
      this.next();
      this.newlines();
      commands.push(this.command());
    }
    return { negated, commands };
  }

  private command(): Command {
    const t = this.peek();
    if (this.isOp(t, "(")) {
      this.next();
      const body = this.nested(new Set([")"]));
      this.expect(")");
      return { kind: "compound", bodies: [body], subshell: true };
    }
    if (t.kind === "word" && literal(t.word) && RESERVED.has(t.word.text)) {
      this.next();
      const bodies: Sequence[] = [];
      switch (t.word.text) {
        case "if": {
          let more = true;
          while (more) {
            this.nested(new Set(["then"]));
            this.expect("then");
            bodies.push(this.nested(new Set(["elif", "else", "fi"])));
            const after = this.next();
            if (this.isWord(after, "else")) {
              bodies.push(this.nested(new Set(["fi"])));
              this.expect("fi");
              more = false;
            } else if (!this.isWord(after, "elif")) {
              if (!this.isWord(after, "fi")) throw new ReadError(`${this.describe(after)} where fi belongs`);
              more = false;
            }
          }
          return { kind: "compound", bodies, subshell: false };
        }
        case "while":
        case "until":
          this.nested(new Set(["do"]));
          this.expect("do");
          bodies.push(this.nested(new Set(["done"])));
          this.expect("done");
          return { kind: "compound", bodies, subshell: false };
        case "for":
        case "select":
          while (this.peek().kind === "word" && !this.isWord(this.peek(), "do")) this.next();
          if (this.isOp(this.peek(), ";", "\n")) this.next();
          this.newlines();
          this.expect("do");
          bodies.push(this.nested(new Set(["done"])));
          this.expect("done");
          return { kind: "compound", bodies, subshell: false };
        case "case": {
          if (this.next().kind !== "word") throw new ReadError("a case with no word");
          this.newlines();
          this.expect("in");
          for (;;) {
            this.newlines();
            if (this.isWord(this.peek(), "esac")) {
              this.next();
              return { kind: "compound", bodies, subshell: false };
            }
            if (this.isOp(this.peek(), "(")) this.next();
            for (;;) {
              const pattern = this.next();
              if (this.isOp(pattern, ")")) break;
              if (pattern.kind !== "word" && !this.isOp(pattern, "|")) throw new ReadError(`${this.describe(pattern)} in a case pattern`);
            }
            bodies.push(this.nested(new Set([";;", ";&", ";;&", "esac"])));
            if (this.isOp(this.peek(), ";;", ";&", ";;&")) this.next();
          }
        }
        case "{": {
          const body = this.nested(new Set(["}"]));
          this.expect("}");
          return { kind: "compound", bodies: [body], subshell: false };
        }
        case "function":
          throw new ReadError("a shell function, whose commands run only where it is called");
        default:
          throw new ReadError(`an unexpected word ${t.word.text}`);
      }
    }
    const words: Word[] = [];
    while (this.peek().kind === "word") {
      const w = this.next();
      if (w.kind === "word") words.push(w.word);
    }
    if (words.length === 0) throw new ReadError(`an unexpected ${this.describe(this.peek())}`);
    if (this.isOp(this.peek(), "(")) throw new ReadError("a shell function, whose commands run only where it is called");
    let k = 0;
    while (k < words.length && (ASSIGNMENT.exec((words[k] as Word).text)?.[0].length ?? Infinity) <= (words[k] as Word).literalUpTo) k++;
    const command: Simple = { kind: "simple", assignments: words.slice(0, k), words: words.slice(k), stopped: this.stopped };
    const [name, ...args] = command.words;
    if (name !== undefined && (STOPS.has(name.text) || (name.text === "set" && args.some((a) => !SET_OPTIONS.test(a.text))))) this.stopped = true;
    return command;
  }

  // ---- lexing

  private token(): Token {
    for (;;) {
      const src = this.src;
      while (this.i < src.length) {
        const c = src.charAt(this.i);
        if (c === " " || c === "\t") this.i++;
        else if (c === "\\" && src.charAt(this.i + 1) === "\n") this.i += 2;
        else if (c === "#") {
          while (this.i < src.length && src.charAt(this.i) !== "\n") this.i++;
        } else break;
      }
      if (this.i >= src.length) return { kind: "end" };
      const c = src.charAt(this.i);
      const two = src.slice(this.i, this.i + 2);
      if (c === "\n") {
        this.i++;
        return { kind: "op", op: "\n" };
      }
      if (c === "<" || c === ">" || two === "&>") {
        this.redirect();
        continue;
      }
      if (two === "((") {
        // An arithmetic command, which runs nothing.
        this.i = this.closing(this.i);
        return { kind: "word", word: { text: "((", literalUpTo: 0, dynamic: true, subs: [] } };
      }
      const op = /^(?:;;&|;;|;&|;|&&|&|\|\||\|&|\||\(|\))/.exec(src.slice(this.i))?.[0];
      if (op !== undefined) {
        this.i += op.length;
        return { kind: "op", op };
      }
      const word = this.word();
      if (literal(word) && /^[0-9]+$/.test(word.text) && /[<>]/.test(src.charAt(this.i))) {
        // A file descriptor before a redirection.
        this.redirect();
        continue;
      }
      return { kind: "word", word };
    }
  }

  // The index after the parenthesis that closes the one at src[from].
  private closing(from: number): number {
    let level = 0;
    for (let j = from; j < this.src.length; j++) {
      const c = this.src.charAt(j);
      if (c === "\\") j++;
      else if (c === "(") level++;
      else if (c === ")" && --level === 0) return j + 1;
    }
    throw new ReadError("an unclosed (");
  }

  // A redirection, whose target is dropped: it runs nothing this check counts.
  private redirect(): void {
    const src = this.src;
    const op = /^(?:&>>|&>|<<<|<<-|<<|<>|<&|>>|>&|>\||<|>)/.exec(src.slice(this.i))?.[0] ?? "";
    if (op === "<<" || op === "<<-") throw new ReadError("a here-document");
    this.i += op.length;
    if (src.charAt(this.i) === "(") throw new ReadError("a process substitution");
    if (op === "<&" || op === ">&") {
      const fd = /^(?:[0-9]+|-)(?=[\s;&|()<>]|$)/.exec(src.slice(this.i));
      if (fd !== null) {
        this.i += fd[0].length;
        return;
      }
    }
    while (src.charAt(this.i) === " " || src.charAt(this.i) === "\t") this.i++;
    if (this.i >= src.length || /[\n;&|()<>]/.test(src.charAt(this.i))) throw new ReadError("a redirection with no target");
    this.word();
  }

  private word(): Word {
    const src = this.src;
    let text = "";
    let literalUpTo = Infinity;
    let dynamic = false;
    const subs: Sequence[] = [];
    const mark = (): void => {
      literalUpTo = Math.min(literalUpTo, text.length);
    };
    const dollar = (quotedText: boolean): void => {
      const d = src.charAt(this.i + 1);
      if (src.startsWith("$((", this.i)) {
        this.i = this.closing(this.i + 1);
      } else if (d === "(") {
        this.i += 2;
        subs.push(this.nested(new Set([")"])));
        this.expect(")");
      } else if (d === "{") {
        let level = 0;
        let j = this.i + 1;
        for (; j < src.length; j++) {
          const c = src.charAt(j);
          if (c === "\\") j++;
          else if (c === "{") level++;
          else if (c === "}" && --level === 0) break;
        }
        if (j >= src.length) throw new ReadError("an unclosed ${");
        this.i = j + 1;
      } else if (/[A-Za-z_]/.test(d)) {
        this.i += 1 + (/^[A-Za-z0-9_]+/.exec(src.slice(this.i + 1))?.[0].length ?? 0);
      } else if (/[0-9@*#?$!-]/.test(d)) {
        this.i += 2;
      } else if (!quotedText && (d === "'" || d === '"')) {
        throw new ReadError("a $'…' or $\"…\" string");
      } else {
        text += "$";
        this.i++;
        return;
      }
      mark();
      dynamic = true;
    };
    while (this.i < src.length) {
      const c = src.charAt(this.i);
      if (c === "(" && literalUpTo > text.length && /^[A-Za-z_][A-Za-z0-9_]*\+?=$/.test(text)) {
        // An array assignment, name=(…), which runs nothing.
        this.i = this.closing(this.i);
        mark();
        dynamic = true;
      } else if (/[ \t\n;&|()<>]/.test(c)) {
        break;
      } else if (c === "\\") {
        if (src.charAt(this.i + 1) !== "\n") {
          mark();
          text += src.charAt(this.i + 1);
        }
        this.i += 2;
      } else if (c === "'") {
        const end = src.indexOf("'", this.i + 1);
        if (end < 0) throw new ReadError("an unclosed single quote");
        mark();
        text += src.slice(this.i + 1, end);
        this.i = end + 1;
      } else if (c === '"') {
        mark();
        this.i++;
        for (;;) {
          if (this.i >= src.length) throw new ReadError("an unclosed double quote");
          const q = src.charAt(this.i);
          if (q === '"') break;
          if (q === "`") throw new ReadError("a backtick substitution");
          if (q === "$") dollar(true);
          else if (q === "\\" && src.charAt(this.i + 1) === "\n") this.i += 2;
          else if (q === "\\" && '$`"\\'.includes(src.charAt(this.i + 1))) {
            text += src.charAt(this.i + 1);
            this.i += 2;
          } else {
            text += q;
            this.i++;
          }
        }
        this.i++;
      } else if (c === "`") {
        throw new ReadError("a backtick substitution");
      } else if (c === "$") {
        dollar(false);
      } else {
        text += c;
        this.i++;
      }
    }
    return { text, literalUpTo: Math.min(literalUpTo, text.length + 1), dynamic, subs };
  }
}

// The simple commands of seq whose exit status fails the block: ends says whether seq's last status is
// the status the block ends with, and exits whether a failure in seq makes the shell exit, as -e does
// where bash does not ignore it.
function counted(seq: Sequence, ends: boolean, exits: boolean, out: Simple[]): void {
  seq.forEach((list, k) => {
    list.pipelines.forEach((pipeline, i) => {
      const masked = list.background || pipeline.negated || list.ops.slice(i).includes("||");
      // -e acts on the last pipeline of an && list alone, and the list's status is that of the pipeline that fails.
      const exit = exits && !masked && i === list.pipelines.length - 1;
      const end = ends && !masked && k === seq.length - 1;
      // Without pipefail, a pipeline's status is its last command's.
      const command = pipeline.commands[pipeline.commands.length - 1];
      if (command?.kind === "compound") {
        // Under -e, a failure in another compound's body has made the shell exit already; a subshell's
        // status is a failure of the shell that runs it, even from a command where -e is ignored.
        for (const body of command.bodies) counted(body, end || (command.subshell && exit), exit, out);
      } else if (command !== undefined && (exit || end) && !command.stopped) {
        if (command.words.length > 0) out.push(command);
        else {
          // An assignment alone: its status is its last command substitution's, which runs without -e.
          const subs = command.assignments.flatMap((w) => w.subs);
          const sub = subs[subs.length - 1];
          if (sub !== undefined) counted(sub, true, false, out);
        }
      }
    });
  });
}

/** One call of an npm script: its name, and the words after `--`, which npm appends to its command. */
export interface Invocation {
  readonly script: string;
  readonly args: readonly string[];
}

/** What a command list runs that this check counts: npm scripts, and files from the root. */
export interface Reaches {
  readonly scripts: readonly Invocation[];
  readonly files: readonly string[];
}

// The options of node that take a value, as `--name value` or `--name=value`, and change neither the
// files nor the tests that run.
const NODE_VALUE_OPTIONS = new Set("--test-reporter --test-reporter-destination --test-concurrency --test-timeout --test-isolation".split(" "));
// The options of node that take no value and change neither the files nor the tests that run.
const NODE_FLAGS = new Set(
  "--test --test-force-exit --experimental-test-coverage --experimental-strip-types --no-warnings --enable-source-maps --expose-gc --trace-warnings --trace-uncaught --trace-deprecation --throw-deprecation --no-deprecation --pending-deprecation --abort-on-uncaught-exception".split(
    " ",
  ),
);

// A path from cwd, from the root; undefined when it leaves the root.
function fromRoot(cwd: string, p: string): string | undefined {
  if (p.startsWith("/") || p.includes("\\")) return undefined;
  const joined = path.posix.normalize(cwd === "" ? p : `${cwd}/${p}`);
  if (joined === ".." || joined.startsWith("../") || joined === ".") return undefined;
  return joined.replace(/^\.\//, "");
}

// The files a pattern of `node --test` names: one file, or the files whose names match `*` in its last segment.
function matches(tree: Tree, pattern: string): string[] {
  if (!/[*?[{]/.test(pattern)) return tree.file(pattern) === undefined ? [] : [pattern];
  const slash = pattern.lastIndexOf("/");
  const dir = slash < 0 ? "" : pattern.slice(0, slash);
  const last = pattern.slice(slash + 1);
  if (/[*?[{]/.test(dir) || /[?[{]|\*\*/.test(last)) return [];
  const regex = new RegExp(`^${last.split("*").map((part) => part.replace(/[.+^$()|\\\]]/g, "\\$&")).join("[^/]*")}$`);
  return (tree.dir(dir) ?? [])
    .filter((entry) => entry.kind === "file" && regex.test(entry.name) && (!entry.name.startsWith(".") || last.startsWith(".")))
    .map((entry) => (dir === "" ? entry.name : `${dir}/${entry.name}`));
}

// The files node runs with these arguments: none when a word is one this check cannot classify.
function nodeReaches(args: readonly Word[], cwd: string, tree: Tree): string[] {
  let test = false;
  let k = 0;
  for (; k < args.length; k++) {
    const w = args[k] as Word;
    if (w.dynamic) return [];
    if (w.text === "--") {
      k++;
      break;
    }
    if (!w.text.startsWith("-") || w.text === "-") break;
    const equals = w.text.indexOf("=");
    const name = equals < 0 ? w.text : w.text.slice(0, equals);
    if (NODE_VALUE_OPTIONS.has(name)) {
      if (equals < 0) k++;
      if (k >= args.length || (args[k] as Word).dynamic) return [];
    } else if (!NODE_FLAGS.has(name) || equals >= 0) return [];
    if (name === "--test") test = true;
  }
  const rest = args.slice(k);
  if (!test) {
    const script = rest[0];
    if (script === undefined || script.dynamic || script.text === "-" || /[*?[{]/.test(script.text)) return [];
    const file = fromRoot(cwd, script.text);
    if (file === undefined || tree.file(file) === undefined) return [];
    // The runner judges the tree with these arguments alone; `--pull-request`, as declaration.yml
    // gives it, judges one description, and no check of the tree.
    if (file === RUNNER && rest.length > 1 && !(rest.length === 2 && rest[1]?.dynamic === false && rest[1].text === "--scheduled")) return [];
    return [file];
  }
  // Every word after the options is a pattern: anything else is a form this check does not read.
  if (rest.length === 0 || rest.some((w) => w.dynamic || w.text.startsWith("-"))) return [];
  return rest.flatMap((w) => {
    const pattern = fromRoot(cwd, w.text);
    return pattern === undefined ? [] : matches(tree, pattern);
  });
}

// The script an npm command runs, with the words npm appends to it; undefined for any other form.
function npmReaches(args: readonly Word[]): Invocation | undefined {
  const [verb, ...rest] = args;
  if (verb === undefined || verb.dynamic) return undefined;
  let script: string;
  let after: readonly Word[];
  if (verb.text === "test" || verb.text === "t") {
    script = "test";
    after = rest;
  } else if (verb.text === "run" || verb.text === "run-script") {
    const [name, ...more] = rest;
    if (name === undefined || name.dynamic || name.text.startsWith("-")) return undefined;
    script = name.text;
    after = more;
  } else return undefined;
  if (after.length === 0) return { script, args: [] };
  const [dashes, ...appended] = after;
  if (dashes?.text !== "--" || appended.some((w) => w.dynamic)) return undefined;
  return { script, args: appended.map((w) => w.text) };
}

const GITHUB_EXPRESSION = /\$\{\{[\s\S]*?\}\}/g;

/**
 * What a command list run from cwd runs that this check counts: the npm scripts that `npm test` and
 * `npm run` call, and the files that node runs, which exist in tree, each from a command whose exit
 * status fails the list, run with `-e` when errexit is set. A GitHub expression `${{ … }}` is read as
 * an expansion. A form of bash this check does not read throws a ReadError.
 */
export function commandReaches(source: string, cwd: string, tree: Tree, errexit = true): Reaches {
  const commands: Simple[] = [];
  counted(new Shell(source.replace(GITHUB_EXPRESSION, "$GITHUB_EXPRESSION")).script(), true, errexit, commands);
  const scripts: Invocation[] = [];
  const files: string[] = [];
  for (const command of commands) {
    // An environment set for the command alone may change what it runs.
    if (command.assignments.length > 0) continue;
    const [name, ...args] = command.words;
    if (name === undefined || name.dynamic) continue;
    if (name.text === "npm") {
      const invocation = npmReaches(args);
      if (invocation !== undefined) scripts.push(invocation);
    } else if (name.text === "node") files.push(...nodeReaches(args, cwd, tree));
  }
  return { scripts, files };
}

// ---------------------------------------------------------------------------------------------
// What CI runs.

const WORKFLOWS = ".github/workflows";

export interface Reach {
  /** The workflows CI runs, by file name, with their jobs. */
  readonly workflows: ReadonlyMap<string, Workflow>;
  readonly scripts: ReadonlySet<string>;
  readonly files: ReadonlySet<string>;
  /** The files this check could not read, each a finding. */
  readonly findings: readonly string[];
}

const quote = (s: string): string => `'${s.replace(/'/g, "'\\''")}'`;

/** The workflows, npm scripts and files that CI runs, read from the tree. */
export function ciReach(tree: Tree): Reach {
  const findings: string[] = [];
  const all = new Map<string, Workflow>();
  let entries: readonly Entry[] = [];
  try {
    entries = tree.dir(WORKFLOWS) ?? [];
  } catch (e) {
    findings.push(located(WORKFLOWS, e));
  }
  for (const entry of entries) {
    if (entry.kind !== "file" || !/\.ya?ml$/.test(entry.name)) continue;
    const file = `${WORKFLOWS}/${entry.name}`;
    try {
      all.set(entry.name, readWorkflow(tree.file(file) ?? ""));
    } catch (e) {
      findings.push(located(file, e));
    }
  }
  const workflows = new Map<string, Workflow>();
  const queue = [...all].filter(([, w]) => w.runs).map(([name]) => name);
  while (queue.length > 0) {
    const name = queue.shift() as string;
    const workflow = all.get(name);
    if (workflow === undefined || workflows.has(name)) continue;
    workflows.set(name, workflow);
    for (const job of workflow.jobs.values()) {
      const callee = /^\.\/\.github\/workflows\/([A-Za-z0-9._-]+\.ya?ml)$/.exec(job.uses ?? "")?.[1];
      if (job.counts && callee !== undefined && all.get(callee)?.callable === true) queue.push(callee);
    }
  }
  const defined = new Map<string, string>();
  try {
    const parsed: unknown = JSON.parse(tree.file("package.json") ?? "{}");
    const listed = (parsed as { scripts?: unknown }).scripts;
    if (typeof listed === "object" && listed !== null) {
      for (const [key, command] of Object.entries(listed)) if (typeof command === "string") defined.set(key, command);
    }
  } catch (e) {
    findings.push(located("package.json", e));
  }
  const scripts = new Set<string>();
  const files = new Set<string>();
  const pending: Invocation[] = [];
  const add = (reaches: Reaches): void => {
    pending.push(...reaches.scripts);
    for (const file of reaches.files) files.add(file);
  };
  for (const [name, workflow] of workflows) {
    for (const [id, job] of workflow.jobs) {
      if (!job.counts) continue;
      for (const step of job.steps) {
        if (step.run === undefined || !step.counts) continue;
        // A working-directory that leaves the root runs nothing this check counts.
        const cwd = step.cwd === "" ? "" : fromRoot("", step.cwd);
        if (cwd === undefined) continue;
        try {
          add(commandReaches(step.run, cwd, tree));
        } catch (e) {
          findings.push(`${WORKFLOWS}/${name}: a run block of the job ${id}: ${why(e)}`);
        }
      }
    }
  }
  const seen = new Set<string>();
  while (pending.length > 0) {
    const { script, args } = pending.shift() as Invocation;
    const command = defined.get(script);
    const key = [script, ...args].join("\0");
    if (command === undefined || seen.has(key)) continue;
    seen.add(key);
    // Called with arguments, the script runs another command, so only that command's reaches count.
    if (args.length === 0) scripts.add(script);
    for (const around of [`pre${script}`, `post${script}`]) if (defined.has(around)) pending.push({ script: around, args: [] });
    try {
      add(commandReaches(args.length === 0 ? command : `${command} ${args.map(quote).join(" ")}`, "", tree, false));
    } catch (e) {
      findings.push(`package.json: the script ${script}: ${why(e)}`);
    }
  }
  return { workflows, scripts, files, findings };
}

// ---------------------------------------------------------------------------------------------
// Check lines.

export type Holder =
  | { readonly kind: "npm"; readonly script: string }
  | { readonly kind: "file"; readonly path: string }
  | { readonly kind: "job"; readonly job: string; readonly workflow: string }
  | { readonly kind: "method"; readonly check: string }
  | { readonly kind: "forge"; readonly setting: string };

const SEGMENT = "(?!\\.\\.?(?:/|`))[A-Za-z0-9_.][A-Za-z0-9_.-]*";
const REFS: readonly (readonly [RegExp, (m: RegExpExecArray) => Holder])[] = [
  [/job `([A-Za-z_][A-Za-z0-9_-]*)` of `\.github\/workflows\/([A-Za-z0-9._-]+\.yml)`/y, (m) => ({ kind: "job", job: m[1] ?? "", workflow: m[2] ?? "" })],
  [/dev-method `([a-z][a-z0-9-]*)`/y, (m) => ({ kind: "method", check: m[1] ?? "" })],
  [/forge `([a-z][a-z0-9-]*)`/y, (m) => ({ kind: "forge", setting: m[1] ?? "" })],
  [/`npm run ([A-Za-z0-9:._-]+)`/y, (m) => ({ kind: "npm", script: m[1] ?? "" })],
  [new RegExp(`\`((?:${SEGMENT}/)*${SEGMENT})\``, "y"), (m) => ({ kind: "file", path: m[1] ?? "" })],
];

/** A Check line's value read by the grammar above: its holders, the text after `unchecked:`, and why it is out of the grammar, if it is. */
export function readCheckValue(value: string): { readonly holders: readonly Holder[]; readonly unchecked: string | undefined; readonly why: string | undefined } {
  const holders: Holder[] = [];
  let i = 0;
  for (;;) {
    if (value.startsWith("unchecked: ", i)) {
      const unchecked = value.slice(i + "unchecked: ".length);
      return { holders, unchecked, why: /\S/.test(unchecked) ? undefined : "`unchecked:` is followed by what a reviewer looks at" };
    }
    let holder: Holder | undefined;
    for (const [regex, make] of REFS) {
      regex.lastIndex = i;
      const match = regex.exec(value);
      if (match !== null) {
        holder = make(match);
        i = regex.lastIndex;
        break;
      }
    }
    if (holder === undefined) {
      return {
        holders,
        unchecked: undefined,
        why: `the Check line cannot be read from \`${value.slice(i)}\`: it names \`npm run <script>\`, \`<file>\`, job \`<id>\` of \`.github/workflows/<name>.yml\`, dev-method \`<check>\` or forge \`<setting>\`, separated by "; ", each with an optional note in parentheses, or ends with "unchecked: <what a reviewer looks at>"`,
      };
    }
    holders.push(holder);
    const note = /( \([^();]+\))?/y;
    note.lastIndex = i;
    i += note.exec(value)?.[0].length ?? 0;
    if (i === value.length) return { holders, unchecked: undefined, why: undefined };
    if (!value.startsWith("; ", i)) {
      return { holders, unchecked: undefined, why: `the Check line cannot be read from \`${value.slice(i)}\`: holders are separated by "; ", and a note in parentheses holds no "(", ")" or ";"` };
    }
    i += 2;
  }
}

const METHOD_VERSION = "1.11.0";
const RUNNER = `.dev-method/${METHOD_VERSION}/checks/run.mjs`;

// Why a check of dev-method does not run, as run.mjs of 1.11.0 decides it in its step 5; undefined when it runs.
function methodWhy(tree: Tree, reach: Reach, check: string): string | undefined {
  let config: { version?: unknown; modules?: unknown; exceptions?: unknown };
  try {
    config = JSON.parse(tree.file("dev-method.json") ?? "") as typeof config;
  } catch {
    return "dev-method.json cannot be read";
  }
  if (config.version !== METHOD_VERSION) {
    return `dev-method.json pins ${String(config.version)}, and this check mirrors the runner of ${METHOD_VERSION} only: read the runner again and update the check with the upgrade`;
  }
  // The frontmatter as the runner's checkDocs reads it, byte for byte.
  const doc = tree.file(`.dev-method/${METHOD_VERSION}/checks/${check}.md`) ?? "";
  const front = /^---\n([\s\S]*?)\n---\n/.exec(doc);
  const fields = new Map<string, string>();
  for (const line of front?.[1]?.split("\n") ?? []) {
    const field = /^([a-z]+):\s*(\S+)\s*$/.exec(line);
    if (field !== null) fields.set(field[1] ?? "", field[2] ?? "");
  }
  const module = fields.get("module");
  if (module === undefined) return `dev-method ${METHOD_VERSION} has no check ${check}`;
  const modules = Array.isArray(config.modules) ? config.modules : [];
  if (module !== "core" && !modules.includes(module)) return `the check ${check} belongs to the module ${module}, which dev-method.json does not list`;
  const principle = fields.get("principle");
  const exceptions: unknown[] = Array.isArray(config.exceptions) ? config.exceptions : [];
  const off = exceptions.some((each) => {
    if (typeof each !== "object" || each === null) return false;
    const keys = Object.keys(each);
    return keys.length === 3 && ["rule", "why", "until"].every((key) => keys.includes(key)) && (each as { rule?: unknown }).rule === principle;
  });
  if (principle !== undefined && off) return `the check ${check} is switched off: dev-method.json excepts ${principle} as a whole`;
  const when = fields.get("when");
  if (when !== undefined && tree.file(when) === undefined && tree.dir(when) === undefined) return `the check ${check} runs only when ${when} exists, and it does not`;
  if (!reach.files.has(RUNNER)) return `CI does not run ${RUNNER}`;
  return undefined;
}

const NOT_RUN = "no workflow that a pull request, a push or the schedule starts runs it where its failure fails the run";

// Why a holder does not resolve; undefined when it does.
function holderWhy(tree: Tree, reach: Reach, holder: Holder): string | undefined {
  switch (holder.kind) {
    case "npm":
      return reach.scripts.has(holder.script) ? undefined : `\`npm run ${holder.script}\` is not run by CI: it is not a script of package.json, or ${NOT_RUN}`;
    case "file":
      if (tree.file(holder.path) === undefined) return `\`${holder.path}\` is not a file`;
      return reach.files.has(holder.path) ? undefined : `\`${holder.path}\` is not run by CI: ${NOT_RUN}, by node or node --test`;
    case "job": {
      const workflow = reach.workflows.get(holder.workflow);
      if (workflow === undefined) return `.github/workflows/${holder.workflow} is not run by CI: it does not exist, or ${NOT_RUN}`;
      const job = workflow.jobs.get(holder.job);
      if (job === undefined) return `.github/workflows/${holder.workflow} has no job ${holder.job}`;
      return job.counts ? undefined : `the job ${holder.job} of .github/workflows/${holder.workflow} need not pass: it has continue-on-error, or runs on no ubuntu- runner`;
    }
    case "method":
      return methodWhy(tree, reach, holder.check);
    case "forge": {
      if (!FORGE.has(holder.setting)) return `forge \`${holder.setting}\` is not a setting of FORGE in scripts/check-lines.ts, each of which says the call whose pinned answer shows it`;
      const job = holderWhy(tree, reach, FORGE_JOB);
      return job === undefined ? undefined : `forge \`${holder.setting}\` is compared with GitHub by the job ${FORGE_JOB.job} of .github/workflows/${FORGE_JOB.workflow}, and ${job}`;
    }
  }
}

// ---------------------------------------------------------------------------------------------
// Topic documents.

const RULES = "docs/rules";
const TOPIC_NAME = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[a-z0-9]+)+$/;
const RULE_SLUG = /^(?=[a-z0-9-]{3,40}$)[a-z][a-z0-9]*(?:-[0-9]*[a-z][a-z0-9]*)+$/;
const MARKER = /\*\*(?:Check|Status|Depends on):\*\*/;
const TITLE = /^\*\*(?![^*]*:\*\*$)[^*]+\*\*$/;
const STATUS = /^\*\*Status:\*\* (active|pending)$/;
const CHECK = /^\*\*Check:\*\* (.*)$/;
const DEPENDS = /^\*\*Depends on:\*\* /;
const HEADING = /^##(?:[ \t]|$)/;
const TODO_LINK = /\]\(\.\.\/todo\.md#([a-z0-9-]+)\)/g;
const FENCE = /^ {0,3}(`{3,}|~{3,})(.*)$/;
const ITEM = /^([-*+]|[0-9]{1,9}[.)]) (?=\S)/;
// A character a reader may not see: a control or format character other than a line end's, a line
// or paragraph separator, and the replacement character of a byte that is not UTF-8.
export const HIDDEN = /(?!\r)[\p{Cc}\p{Cf}\p{Zl}\p{Zp}\uFFFD]/u;

interface Located {
  readonly at: string;
  readonly holder: Holder;
}

// The line with its code spans and backslash escapes blanked out: what is left is read as Markdown.
function outsideCode(line: string): string {
  let out = "";
  let i = 0;
  while (i < line.length) {
    const c = line.charAt(i);
    if (c === "\\" && i + 1 < line.length) {
      out += "  ";
      i += 2;
    } else if (c === "`") {
      const run = /^`+/.exec(line.slice(i))?.[0] ?? "`";
      let close = -1;
      for (let j = line.indexOf("`", i + run.length); j >= 0; j = line.indexOf("`", j + 1)) {
        const other = /^`+/.exec(line.slice(j))?.[0] ?? "";
        if (other.length === run.length) {
          close = j;
          break;
        }
        j += other.length - 1;
      }
      if (close < 0) {
        out += run;
        i += run.length;
      } else {
        out += " ".repeat(close + run.length - i);
        i = close + run.length;
      }
    } else {
      out += c;
      i++;
    }
  }
  return out;
}

// Why the content of a line, after its indent and any list marker, opens a block docs/rules does not
// hold; undefined for a paragraph's line.
function blockWhy(content: string): string | undefined {
  if (/^#{1,6}(?: |$)/.test(content)) return "a heading in a list item: a heading stands at the start of its line";
  if (content.startsWith(">")) return "a block quote: docs/rules holds headings, paragraphs, lists, tables and fenced code only";
  const fence = /^(`{3,}|~{3,})(.*)$/.exec(content);
  if (fence !== null && !((fence[1] ?? "").startsWith("`") && (fence[2] ?? "").includes("`"))) return "fenced code in a list item: fenced code stands at the start of its line";
  if (/^(?:([-*_])(?: *\1){2,}|=+|-+) *$/.test(content)) return "a thematic break or a setext heading's underline: a rule's heading is `## <slug>`, and docs/rules holds no thematic break";
  if (/^\[[^\]]*\]:/.test(content)) return "a link reference definition, which renders as nothing: write the link inline";
  if (/^(?:[-*+]|[0-9]{1,9}[.)])(?: |$)/.test(content)) return "a list item that opens with another list marker, or holds nothing";
  return undefined;
}

function readTopic(file: string, source: string, todos: ReadonlySet<string>, holders: Located[], pins: Readonly<Record<ForgeCall, Got<ForgePin>>> | undefined): string[] {
  const findings: string[] = [];
  const say = (index: number, reason: string): void => {
    findings.push(`${file}:${index + 1}: ${reason}`);
  };
  const lines = source.split("\n").map((each) => (each.endsWith("\r") ? each.slice(0, -1) : each));
  const line = (index: number): string => lines[index] ?? "";

  // The characters, and the blocks: fenced code, whose lines the next passes read apart, and the
  // allowlist of every other line.
  const fenced: boolean[] = [];
  let fence: { readonly char: string; readonly length: number } | undefined;
  // The content offsets of the open list items, outermost first.
  let offsets: number[] = [];
  lines.forEach((each, index) => {
    if (each.includes("\r")) say(index, "a carriage return that does not end its line");
    const hidden = HIDDEN.exec(each);
    if (hidden !== null) say(index, `the character U+${(hidden[0].codePointAt(0) ?? 0).toString(16).toUpperCase().padStart(4, "0")}, which a reader may not see: docs/rules holds printing characters, spaces and line ends only`);
    const mark = FENCE.exec(each);
    const run = mark?.[1] ?? "";
    if (fence !== undefined) {
      fenced.push(true);
      if (each.includes("<!--")) say(index, "an HTML comment: nothing in docs/rules is hidden from a reader");
      if (mark !== null && run.charAt(0) === fence.char && run.length >= fence.length && (mark[2] ?? "").trim() === "") fence = undefined;
      return;
    }
    if (mark !== null && !(run.startsWith("`") && (mark[2] ?? "").includes("`"))) {
      fenced.push(true);
      if (!each.startsWith(run)) say(index, "an indented fence: fenced code stands at the start of its line");
      fence = { char: run.charAt(0), length: run.length };
      offsets = [];
      return;
    }
    fenced.push(false);
    if (each.trim() === "") return;
    const indent = each.length - each.replace(/^ +/, "").length;
    let content = each.slice(indent);
    if (indent === 0) {
      offsets = [];
      if (/^#{1,6}(?: |$)/.test(content) || content.startsWith("|")) content = "";
    } else {
      const level = offsets.indexOf(indent);
      if (level < 0) return say(index, "an indented line that continues no list item, which Markdown may read as code or as part of another block");
      offsets = offsets.slice(0, level + 1);
    }
    const item = ITEM.exec(content);
    if (item !== null) {
      offsets.push(indent + item[0].length);
      content = content.slice(item[0].length);
    }
    const block = blockWhy(content);
    if (block !== undefined) say(index, block);
    else if (/<[A-Za-z/!?]/.test(outsideCode(each))) say(index, "raw HTML, which may hide text from a reader: docs/rules holds Markdown only, and `<…>` stands in a code span");
  });

  const headings: number[] = [];
  lines.forEach((each, index) => {
    if (!HEADING.test(each)) return;
    headings.push(index);
    if (fenced[index] === true) say(index, "a rule heading in fenced code, which dev-method's runner reads as a rule");
    else if (!(each.startsWith("## ") && RULE_SLUG.test(each.slice(3)))) {
      say(index, "a rule heading is `## <slug>` and nothing else: two or more words of lowercase letters and digits joined by single hyphens, starting with a letter, 3 to 40 characters, no word only digits");
    }
  });

  const accepted = new Set<number>();
  headings.forEach((start, h) => {
    if (fenced[start] === true) return;
    const end = headings[h + 1] ?? lines.length;
    let i = start + 1;
    const blank = (): void => {
      while (i < end && line(i).trim() === "") i++;
    };
    const visible = (pattern: RegExp): RegExpExecArray | null => (i < end && fenced[i] !== true ? pattern.exec(line(i)) : null);
    blank();
    if (visible(TITLE) === null) return say(Math.min(i, end - 1), "a rule's title, one line in bold such as **Every image is pinned by digest.**, comes first below its heading");
    i++;
    blank();
    const status = visible(STATUS);
    if (status === null) return say(Math.min(i, end - 1), "`**Status:** active` or `**Status:** pending` comes below the rule's title");
    const statusLine = i;
    accepted.add(i++);
    const check = visible(CHECK);
    if (check === null) return say(Math.min(i, end - 1), "`**Check:**` stands on the line right after `**Status:**`");
    accepted.add(i);
    const value = readCheckValue(check[1] ?? "");
    if (value.why !== undefined) say(i, value.why);
    for (const holder of value.holders) holders.push({ at: `${file}:${i + 1}`, holder });
    // Each part a named forge setting cannot show stands after `unchecked:`, word for word.
    const unseen = new Map<string, Set<string>>();
    for (const holder of value.holders) {
      if (holder.kind !== "forge") continue;
      const setting = FORGE.get(holder.setting);
      for (const part of setting === undefined ? [] : unseenOf(setting, pins)) {
        if (!(value.unchecked ?? "").includes(part)) unseen.set(part, (unseen.get(part) ?? new Set<string>()).add(holder.setting));
      }
    }
    for (const [part, settings] of unseen) {
      say(i, `forge ${[...settings].map((setting) => `\`${setting}\``).join(", ")} cannot show ${part}, so the Check line names it after \`unchecked:\`, word for word`);
    }
    i++;
    while (visible(DEPENDS) !== null) accepted.add(i++);
    if (i < end && line(i).trim() !== "") return say(i, "a blank line follows the rule's Status, Check and Depends on lines, and then its text");
    blank();
    if (i >= end) say(start, "a rule with no text below its Status and Check lines");
    if (status[1] === "pending") {
      const linked = lines.slice(start, end).some((each, k) => fenced[start + k] !== true && [...each.matchAll(TODO_LINK)].some((m) => todos.has(m[1] ?? "")));
      if (!linked) say(statusLine, "a pending rule links its todo, `../todo.md#<slug>`, which docs/todo.md has, so that the todo's trigger is the rule's clock");
    }
  });

  const first = headings[0] ?? lines.length;
  lines.forEach((each, index) => {
    if (!MARKER.test(each) || accepted.has(index)) return;
    if (fenced[index] === true) say(index, "a Status, Check or Depends on line in fenced code, where it holds nothing and a reader may take it for a rule's");
    else if (index < first) say(index, "a Status, Check or Depends on line above the first rule, where it belongs to no rule");
    else say(index, "a Status, Check or Depends on line out of its place, or quoted in a rule's text: they stand together right below the rule's title, and nowhere else");
  });
  return findings;
}

/**
 * Every finding of the check over tree, as `<path>:<line>: <why>` or `<path>: <why>`. A tree with no
 * docs/rules has none; one whose docs or docs/rules cannot be read has that as its finding.
 */
export function checkLines(tree: Tree): string[] {
  let rules: Entry | undefined;
  try {
    rules = tree.dir("docs")?.find((entry) => entry.name === "rules");
  } catch (e) {
    return [located("docs", e)];
  }
  if (rules === undefined) return [];
  if (rules.kind !== "dir") return [`${RULES}: not a directory; topic documents stand in the directory docs/rules`];
  let entries: readonly Entry[] | undefined;
  try {
    entries = tree.dir(RULES);
  } catch (e) {
    return [located(RULES, e)];
  }
  if (entries === undefined) return [`${RULES}: cannot be listed`];
  const findings: string[] = [];
  const todos = new Set<string>();
  try {
    for (const each of (tree.file("docs/todo.md") ?? "").split("\n")) {
      const entry = /^## (\S+)\s*$/.exec(each);
      if (entry !== null) todos.add(entry[1] ?? "");
    }
  } catch (e) {
    findings.push(located("docs/todo.md", e));
  }
  // The pin, read once: its text, undefined when it is missing, or why it cannot be read.
  let pinText: Got<string | undefined>;
  try {
    pinText = { ok: true, value: tree.file(PIN_FILE) };
  } catch (e) {
    pinText = { ok: false, why: located(PIN_FILE, e) };
  }
  const pins = pinText.ok && pinText.value !== undefined ? readPins(pinText.value) : undefined;
  const holders: Located[] = [];
  for (const entry of entries) {
    const file = `${RULES}/${entry.name}`;
    try {
      const source = entry.kind === "file" ? tree.file(file) : undefined;
      if (entry.kind === "dir") findings.push(`${file}: a subdirectory; docs/rules holds topic documents only, each a regular file <slug>.md at its top level`);
      else if (source === undefined) findings.push(`${file}: not a regular file; docs/rules holds topic documents only, each a regular file <slug>.md at its top level`);
      else if (!entry.name.endsWith(".md") || !TOPIC_NAME.test(entry.name.slice(0, -3))) {
        findings.push(`${file}: not the name of a topic document, <slug>.md: two or more words of lowercase letters and digits joined by single hyphens, starting with a letter, 3 to 40 characters`);
      } else findings.push(...readTopic(file, source, todos, holders, pins));
    } catch (e) {
      findings.push(located(file, e));
    }
  }
  if (holders.length === 0) return findings;
  if (holders.some(({ holder }) => holder.kind === "forge")) findings.push(...(pinText.ok ? pinFindings(pinText.value) : [pinText.why]));
  const reach = ciReach(tree);
  findings.push(...reach.findings);
  for (const { at, holder } of holders) {
    try {
      const reason = holderWhy(tree, reach, holder);
      if (reason !== undefined) findings.push(`${at}: ${reason}`);
    } catch (e) {
      findings.push(`${at}: ${why(e)}`);
    }
  }
  return findings;
}
