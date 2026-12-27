// The declaration of a pull request, the list of shared classes and the
// workflow that judges it, each read one way: by the runner (checks/run.mjs),
// by the rename tool and by any script that counts declarations. Nothing here
// reads a file, a forge or a clock.
//
// The grammar is closed. The heading is the first line that is not blank, so
// nothing before it can hide it. Under it every line that is not blank is one
// label, a colon, one space and a text, in one of the orders of SHAPES. A text
// holds only what a forge shows as it was written. Everything else is a
// problem, so a spelling nobody thought of is refused, never passed over.

export const HEADING = '## Declaration';
const LAST = 'Caught before merge';
export const SHAPES = [
  ['Not a fix', LAST],
  ['Class', 'Root cause', 'Removed at the root', 'Siblings', LAST],
  ['Class', 'Root cause', 'Not removable at the root', 'Guard', 'Siblings', LAST],
];
const LABELS = [...new Set(SHAPES.flat())];
const GUARDS = ['check', 'question', 'rule', 'todo'];
const OTHERS = /(?<![\p{L}\p{N}])other projects(?![\p{L}\p{N}])/u;
const MOST = 65536;
const MOST_LINES = 20;

// Markdown and HTML are written in ASCII, so outside a code span a text holds
// letters, digits, their marks, the space, the ASCII marks named here, and any
// other punctuation or mathematical sign. A `>` opens a quotation only at the
// start of a line, where a label stands. A colon ends a word: `:x:` is a
// picture. An underscore stands inside a word, where it is no emphasis. A code
// span is one pair of single backticks with something in it, and between it and
// the space, the start or the code span before it stands no letter or digit: a
// bare www. address runs on through a backtick. What Unicode says is not shown
// is let in nowhere.
const SHOWN = '(?!\\p{Default_Ignorable_Code_Point})';
const PLAIN = `${SHOWN}[\\p{L}\\p{M}\\p{N}]|(?!\\p{ASCII})[\\p{P}\\p{Sm}]|[ .,;!?'"()\\-/+=%#>]|:(?= |$)|(?<=[\\p{L}\\p{N}])_(?=[\\p{L}\\p{N}])`;
const SPAN = `(?<=(?:^|[ \`])[^\\p{L}\\p{N}\` ]*)\`(?:(?!\`)${SHOWN}[\\p{L}\\p{M}\\p{N}\\p{P}\\p{S} ])+\`(?!\`)`;
const TEXT = new RegExp(`(?:${PLAIN}|${SPAN})*`, 'uy');
// The heading that ends a Declaration shows a letter or a digit. Any mark may
// stand before it but what could hide it or show as nothing: a tag, an entity,
// an escape, a link with no text, and what Unicode says is not shown.
const ENDS = /^## [^\p{L}\p{N}\p{Default_Ignorable_Code_Point}<&\\\]]*(?!\p{Default_Ignorable_Code_Point})[\p{L}\p{N}]/u;
const says = (text) => /[\p{L}\p{N}]/u.test(text);
const linesOf = (text) => text.split(/\r\n|\n/u);
const firstOf = (lines) => lines.findIndex((line) => line.trim() !== '');

// The shared classes: the third-level headings of problem-classes.md's text.
export const classesIn = (text) => linesOf(text).flatMap((line) => /^### (\S+)$/u.exec(line)?.[1] ?? []);

// Whether a description starts with a Declaration, well formed or not.
export function declares(body) {
  if (typeof body !== 'string') return false;
  const lines = linesOf(body);
  return lines[firstOf(lines)] === HEADING;
}

// body: the description as the forge gives it. names: { classes, rules, todos },
// each a Set of slugs. Returns { problems: [{ line, says }], declaration }, and
// a declaration only when there is no problem. A problem never prints the
// description, but the code point of a character it refuses.
export function readDeclaration(body, names) {
  const problems = [];
  const bad = (line, what) => problems.push({ line, says: what });
  const only = (line, what) => ({ problems: [{ line, says: what }] });
  if (typeof body !== 'string' || !/\S/u.test(body)) return only(0, 'the description is empty');
  if (body.length > MOST) return only(0, `the description is longer than ${MOST} characters`);
  if (body.startsWith('\ufeff')) return only(1, 'the description starts with a byte order mark, U+FEFF, which nobody sees; save it without one');
  const lines = linesOf(body);
  const head = firstOf(lines);
  if (lines[head] !== HEADING) return only(head + 1, `the description does not start with the line "${HEADING}"`);
  const read = [];
  let at = head + 1;
  for (; at < lines.length && !ENDS.test(lines[at]); at += 1) {
    if (lines[at].trim() === '') continue;
    if (lines[at].startsWith('## ')) {
      bad(at + 1, 'starts with "## " and does not end the Declaration: it shows no letter or digit, or "<", "&", "\\", "]" or a character nobody sees stands before the first; start the heading with a word');
      continue;
    }
    const label = LABELS.find((name) => lines[at].startsWith(`${name}: `));
    if (label === undefined) {
      bad(at + 1, `starts with none of the labels ${LABELS.map((name) => `"${name}: "`).join(', ')}`);
      continue;
    }
    const text = lines[at].slice(label.length + 2).replace(/^ +|(?<! ) +$/gu, '');
    TEXT.lastIndex = 0;
    TEXT.test(text);
    if (TEXT.lastIndex < text.length) {
      const code = text.codePointAt(TEXT.lastIndex).toString(16).toUpperCase().padStart(4, '0');
      bad(at + 1, `"${label}:" holds U+${code}, which may not show as it is written; put names and code in backticks, one pair to each`);
    } else if (!says(text)) bad(at + 1, `"${label}:" says nothing`);
    else read.push({ label, text, line: at + 1 });
  }
  if (problems.length > MOST_LINES) bad(0, `more wrong lines, not listed: ${problems.splice(MOST_LINES).length}`);
  const second = lines.findIndex((line, index) => index >= at && line.startsWith('#') && line.replace(/[^\p{L}]/gu, '').toLowerCase() === 'declaration');
  if (second !== -1) bad(second + 1, 'a second Declaration; a description has one');
  if (problems.length > 0) return { problems };
  const order = read.map((entry) => entry.label).join(', ');
  if (!SHAPES.some((shape) => shape.join(', ') === order)) return only(head + 1, `the labels are ${order || 'none'}, which is none of the orders`);
  const by = Object.fromEntries(read.map((entry) => [entry.label, entry]));
  const known = (name) => name === 'unlisted' || names.classes.has(name);
  const declaration = { fix: by['Not a fix'] === undefined };
  if (by.Class !== undefined) {
    const classes = by.Class.text.split(', ');
    if (!classes.every(known) || classes.length > 2 || new Set(classes).size < classes.length || (classes.length === 2 && classes.includes('unlisted'))) {
      bad(by.Class.line, '"Class:" is not one class of the lists, two joined by ", ", or unlisted');
    }
    declaration.classes = classes;
    declaration.guard = 'root';
  }
  if (by.Guard !== undefined) {
    const [, kind, what] = /^(\S+) (.+)$/u.exec(by.Guard.text) ?? [];
    if (!GUARDS.includes(kind)) bad(by.Guard.line, `"Guard:" starts with none of ${GUARDS.join(', ')}`);
    else if (kind === 'check' && !halves(what, '; seen red: ')) bad(by.Guard.line, 'a check says "; seen red: " and how');
    else if (kind === 'rule' && !names.rules.has(what)) bad(by.Guard.line, 'names no rule of the tree');
    else if (kind === 'todo' && !names.todos.has(what)) bad(by.Guard.line, 'names no todo of the tree with a **Class:** line');
    declaration.guard = kind;
  }
  if (by.Siblings !== undefined) {
    const { text, line } = by.Siblings;
    declaration.searched = text !== 'not due';
    if (declaration.searched && (/^not due\b/iu.test(text) || !halves(text, '; not covered: ') || !OTHERS.test(text.split('; not covered: ')[1]))) {
      bad(line, '"Siblings:" is not "not due", or "<where, and what was found>; not covered: <where>" with the words "other projects" in its second part');
    }
  }
  declaration.caught = by[LAST].text === 'none' ? [] : by[LAST].text.split(', ');
  if (!declaration.caught.every(known)) bad(by[LAST].line, `"${LAST}:" is not none, or classes of the lists joined by ", "`);
  return problems.length > 0 ? { problems } : { problems, declaration };
}

// Whether text is two parts joined once by mark, each with a word in it.
function halves(text, mark) {
  const parts = text.split(mark);
  return parts.length === 2 && parts.every(says);
}

// The marks of a vendored workflow, and what may stand in place of each.
const MARKS = {
  runner: '[A-Za-z0-9][A-Za-z0-9._-]*',
  commit: '[0-9a-f]{40}',
  tag: 'v[0-9]+(?:\\.[0-9]+)*',
  image: '[a-z0-9.-]+(?::[0-9]+)?(?:/[a-z0-9._-]+)+@sha256:[0-9a-f]{64}',
};

// The first line, counted from 1, at which a project's workflow is not the
// vendored one, or 0 when it is that one: line for line, whatever ends a line,
// each mark of the vendored file replaced by a value of its form.
export function workflowDiffers(vendored, own) {
  const form = linesOf(vendored);
  const text = linesOf(own);
  const line = (each) => new RegExp(`^${each.split(/<([a-z]+)>/u).map((part, index) => (index % 2 === 1 ? MARKS[part] : part.replace(/[\\^$.*+?()[\]{}|]/gu, '\\$&'))).join('')}$`, 'u');
  for (let index = 0; index < Math.max(form.length, text.length); index += 1) {
    if (form[index] === undefined || text[index] === undefined || !line(form[index]).test(text[index])) return index + 1;
  }
  return 0;
}
