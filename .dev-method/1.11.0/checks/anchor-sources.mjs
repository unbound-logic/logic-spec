// What the runner (checks/run.mjs) and the rename tool (tools/rename-slug.mjs)
// both read, so the two cannot read it apart: the version, the gate under
// which the runner applies any declaration of dev-method.json, the one tree
// the checks read, and the anchors a project declares in its anchorSources.
// The tool rewrites exactly the definitions slugs-resolve reads, and only
// where the runner applies them.
//
// An anchor source names Markdown files, written out from the root, and one of
// two forms. { files, heading, why }: every heading of that level, such as
// "###", in those files is an anchor, and its text is one slug. { files,
// firstColumn, why }: every row of a table whose first column is headed
// exactly so is an anchor, and its first cell is an explicit anchor followed by
// the slug in backticks, the id equal to the slug:
//
//   | <a id="governance-pr-flow"></a>`governance-pr-flow` | ... |
//
// Nothing else in those files, and nothing in any other file but the method's
// own registers, defines a slug.
//
// A declared file is plain Markdown the checks can read: markdownRefusals()
// reports every line whose block the reader does not model, or that holds a <
// its allowlist does not allow, and the reader reads what is left as
// CommonMark and GFM do. Within that subset a heading it
// reads is one a forge renders, and a row it reads is a table row whose
// explicit anchor a forge renders; what it misses only makes a citation fail.

import { spawnSync } from 'node:child_process';
import { existsSync, readdirSync } from 'node:fs';
import { delimiter, dirname, join, relative, resolve, sep } from 'node:path';

// The method's version: the runner's, and the rename tool's beside it.
export const VERSION = '1.11.0';

// A value from dev-method.json, printed on one line by the runner and the
// tool: each control character, a line break among them, and each line or
// paragraph separator, written as
// \u and its four hex digits.
export function oneLine(text) {
  return String(text).replace(/[\p{Cc}\p{Zl}\p{Zp}]/gu, (character) => `\\u${character.charCodeAt(0).toString(16).padStart(4, '0')}`);
}

// An anchor slug: two or more words of lowercase letters and digits, joined by
// single hyphens, starting with a letter, with no word only digits; 3 to 40
// characters.
const ANCHOR = /^[a-z][a-z0-9]*(?:-[a-z0-9]*[a-z][a-z0-9]*)+$/;
export const isAnchorSlug = (slug) => typeof slug === 'string' && ANCHOR.test(slug) && slug.length >= 3 && slug.length <= 40;

// The keys of dev-method.json, in the order the dev-method-json check requires,
// and those it may not leave out.
export const KEYS = ['$schema', 'method', 'version', 'sha256', 'modules', 'exceptions', 'externalIds', 'labels', 'productIds', 'registers', 'ignoreFamilies', 'anchorSources', 'linkAnchors', 'problemClasses', 'automatedAuthors'];
export const REQUIRED_KEYS = ['method', 'version', 'sha256', 'modules', 'exceptions'];

// A path a declaration names: from the root, with forward slashes, no . or ..
// segment, no empty segment, and no glob character, backslash, quote or
// control character, so it names one file or directory, written out.
export const DECLARED_PATH = /^(?!\.\.?(?:\/|$))[^"\\/*?[\]{}\u0000-\u001f]+(?:\/(?!\.\.?(?:\/|$))[^"\\/*?[\]{}\u0000-\u001f]+)*$/u;
const NOT_BLANK = /\S/u;
// The heading levels an anchor source may name, written as the file writes them.
export const HEADINGS = ['##', '###', '####', '#####', '######'];
// A first column's header: not blank, no white space at either end, no pipe and
// no control character.
const FIRST_COLUMN = /^(?!\s)(?![\s\S]*\s$)[^|\u0000-\u001f\u007f-\u009f]+$/u;
// The method's own registers, whose second-level headings are anchors already.
const isMethodRegister = (path) => path === 'docs/todo.md' || path === 'docs/quantities.md' || path.startsWith('docs/rules/');

// Where dev-method.json writes a key so that the dev-method-json check, which
// reads the text, and JSON, which reads the value, read it apart: a key written
// twice, of which JSON keeps only the last, or a key written with a JSON
// escape, which the check does not read as that key. undefined when it writes
// none so. The text is JSON, which JSON.parse has read.
export function keyWriting(text) {
  const frames = [];
  for (let at = 0; at < text.length; at += 1) {
    const sign = text[at];
    if (sign === '"') {
      let end = at + 1;
      while (text[end] !== '"') end += text[end] === '\\' ? 2 : 1;
      const frame = frames.at(-1);
      if (frame !== undefined && frame.object && frame.awaitsKey) {
        const written = text.slice(at, end + 1);
        const key = JSON.parse(written);
        const where = frame.path === '' ? 'the top-level object' : frame.path;
        if (written.includes('\\')) return `writes the key ${written} in ${where} with a JSON escape, which the dev-method-json check does not read as ${JSON.stringify(key)}`;
        if (frame.keys.has(key)) return `writes the key ${written} twice in ${where}, and JSON keeps only the last`;
        frame.keys.add(key);
        frame.key = key;
        frame.awaitsKey = false;
      }
      at = end;
    } else if (sign === '{' || sign === '[') {
      const parent = frames.at(-1);
      let path = '';
      if (parent !== undefined) path = parent.object ? `${parent.path === '' ? '' : `${parent.path}.`}${parent.key}` : `${parent.path}[${parent.index}]`;
      frames.push({ object: sign === '{', awaitsKey: sign === '{', keys: new Set(), key: undefined, index: 0, path });
    } else if (sign === '}' || sign === ']') {
      frames.pop();
    } else if (sign === ',') {
      const frame = frames.at(-1);
      if (frame.object) frame.awaitsKey = true;
      else frame.index += 1;
    }
  }
  return undefined;
}

// Whether dev-method.json's keys are the ones the dev-method-json check
// requires, in its order, and no other.
export function keysInOrder(value) {
  let next = 0;
  for (const key of Object.keys(value)) {
    const at = KEYS.indexOf(key, next);
    if (at === -1) return false;
    next = at + 1;
  }
  return REQUIRED_KEYS.every((key) => Object.hasOwn(value, key));
}

// What the runner reads of dev-method.json must be there, with its type. A
// label, a product ID declaration, a register, an anchor source, a problem
// class and an automated author need only be objects in a list: accepts()
// judges the rest, and the dev-method-json check reports with it. linkAnchors, where it is written, is a string, which
// the runner applies only as "rendered". Where this fails, the runner applies
// nothing.
export function hasShape(value) {
  const isString = (each) => typeof each === 'string';
  const isEntry = (each) => each !== null && typeof each === 'object' && !Array.isArray(each);
  const optionalList = (list) => list === undefined || (Array.isArray(list) && list.every(isEntry));
  return (
    value !== null &&
    typeof value === 'object' &&
    !Array.isArray(value) &&
    isString(value.version) &&
    isString(value.sha256) &&
    Array.isArray(value.modules) &&
    value.modules.every(isString) &&
    Array.isArray(value.exceptions) &&
    value.exceptions.every(
      (each) =>
        each !== null &&
        typeof each === 'object' &&
        isString(each.rule) &&
        isString(each.why) &&
        isString(each.until) &&
        (each.part === undefined || isString(each.part)),
    ) &&
    (value.externalIds === undefined ||
      (Array.isArray(value.externalIds) &&
        value.externalIds.every((each) => each !== null && typeof each === 'object' && isString(each.pattern) && isString(each.why)))) &&
    optionalList(value.labels) &&
    optionalList(value.productIds) &&
    optionalList(value.registers) &&
    (value.ignoreFamilies === undefined ||
      (Array.isArray(value.ignoreFamilies) &&
        value.ignoreFamilies.every((each) => each !== null && typeof each === 'object' && isString(each.family) && isString(each.why)))) &&
    optionalList(value.anchorSources) &&
    (value.linkAnchors === undefined || isString(value.linkAnchors)) &&
    optionalList(value.problemClasses) &&
    optionalList(value.automatedAuthors)
  );
}

// What no walk here enters, at any depth: version control and dependencies,
// which are spec-guard's --default-skips, as another git work tree below the
// root is; and the vendored method, which every check that reads the whole
// tree leaves out.
export const DEFAULT_SKIPS = new Set(['.git', '.hg', '.svn', 'node_modules']);
export const VENDORED_METHOD = '.dev-method';
// Build output and caches, the directories spec-graph's walk skips: what is
// not the project's source, told by name where git cannot tell it.
export const BUILD_OUTPUT = new Set([
  '.cache',
  '.next',
  '.nuxt',
  '.turbo',
  '.venv',
  'bower_components',
  'vendor',
  'dist',
  'build',
  'out',
  'target',
  'coverage',
  '__pycache__',
]);

// The one tree the checks read, from a root, as git says it: { unknown } where
// git fails in a work tree, so the tree cannot be told, and otherwise
// { why, outermost, skips }. why says why build output is told by name, and is
// undefined in a git work tree, where outermost lists the outermost paths git
// ignores. skips(path, name) says whether a walk leaves out an absolute path.
//
// In a git work tree, git says what it ignores, and a file it tracks or that
// is not yet added is read wherever it is, so a change is checked before it is
// added; a path below one git lists goes with it. The fixed list of build
// output is used only where git says this is no work tree, where git cannot be
// run and no .git is at the root or above it, or where git ignores the root
// itself. Any other answer from git leaves the tree unknown.
export function readGitTree(root) {
  const git = spawnSync('git', ['-C', root, 'ls-files', '-z', '--others', '--ignored', '--exclude-standard', '--directory'], {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    // git's own words, whatever language the host speaks.
    env: { ...process.env, LC_ALL: 'C' },
  });
  const posix = (path) => path.split(sep).join('/');
  let why;
  let listed = [];
  if (git.error !== undefined) {
    const above = dotGitAbove(root);
    if (above !== undefined) {
      return { unknown: `git cannot be run (${git.error.code ?? git.error.message}), and ${posix(join(above, '.git'))} is there, so which files git ignores cannot be told` };
    }
    why = 'git cannot be run and no .git is at the root or above it';
  } else if (git.status !== 0) {
    if (!/not a git repository \(or any of the parent directories\)/.test(git.stderr)) {
      return { unknown: `git ls-files failed, so which files git ignores cannot be told: ${git.stderr.trim().split(/\r?\n/)[0] || `exit ${git.status}`}` };
    }
    why = 'this is not a git work tree';
  } else {
    listed = git.stdout
      .split('\0')
      .filter((each) => each !== '')
      .map((each) => each.replace(/\/+$/, ''));
    // git writes the root as ./ when it ignores the root itself.
    if (listed.some((each) => each === '.' || each === '')) why = 'git ignores the root itself';
  }
  if (why !== undefined) return { why, outermost: [], skips: (path, name) => BUILD_OUTPUT.has(name) };
  const ignored = new Set(listed);
  const outermost = listed.filter((path) => !ancestors(path).some((above) => ignored.has(above)));
  const skipped = new Set(outermost);
  return { why: undefined, outermost, skips: (path) => skipped.has(posix(relative(root, path))) };
}

// The files of the one tree below a directory, as absolute paths, where skips
// is readGitTree's.
export function walkTree(directory, skips) {
  const files = [];
  for (const entry of readdirSync(directory, { withFileTypes: true })) {
    if (DEFAULT_SKIPS.has(entry.name) || entry.name === VENDORED_METHOD) continue;
    const path = join(directory, entry.name);
    if (skips(path, entry.name)) continue;
    if (entry.isDirectory()) {
      if (existsSync(join(path, '.git'))) continue;
      files.push(...walkTree(path, skips));
    } else if (entry.isFile()) {
      files.push(path);
    }
  }
  return files;
}

// The directory at or above the root that holds a .git, as git looks for one:
// never in a directory GIT_CEILING_DIRECTORIES names, or above it.
function dotGitAbove(start) {
  const ceilings = (process.env.GIT_CEILING_DIRECTORIES ?? '').split(delimiter).filter((each) => each !== '');
  let directory = resolve(start);
  for (;;) {
    if (existsSync(join(directory, '.git'))) return directory;
    const parent = dirname(directory);
    if (parent === directory || ceilings.some((ceiling) => relative(resolve(ceiling), parent) === '')) return undefined;
    directory = parent;
  }
}

// The directories a root-relative path is below: a/b/c is below a and a/b.
export function ancestors(path) {
  const segments = path.split('/');
  return segments.slice(1).map((_, index) => segments.slice(0, index + 1).join('/'));
}

// The one test of an anchor source, by which the runner applies it, the
// dev-method-json check reports it, and the tool reads it: undefined when it
// has one of the two forms, or else what is wrong with it. It reads the value
// as JSON reads it, as schema/dev-method.schema.json does.
export function acceptsAnchorSource(entry) {
  const keys = Object.keys(entry);
  const form = keys.includes('heading') ? 'heading' : 'firstColumn';
  const wanted = ['files', form, 'why'];
  if (keys.length !== 3 || !wanted.every((each) => keys.includes(each))) {
    return `its keys are ${keys.join(', ') || 'none'}, and it has exactly files, heading, why or files, firstColumn, why, in any order`;
  }
  if (!Array.isArray(entry.files) || entry.files.length === 0) return 'its files are not a list of one or more';
  const path = entry.files.find((each) => typeof each !== 'string' || !DECLARED_PATH.test(each));
  if (path !== undefined) {
    return `its file ${JSON.stringify(path)} is not written out from the root, with forward slashes, no . or .. segment, no empty segment, and no glob character, backslash or quote`;
  }
  const notMarkdown = entry.files.find((each) => !each.endsWith('.md'));
  if (notMarkdown !== undefined) return `its file ${JSON.stringify(notMarkdown)} is not a Markdown file, ending .md`;
  const register = entry.files.find(isMethodRegister);
  if (register !== undefined) return `its file ${JSON.stringify(register)} is one of the method's own registers, whose headings are anchors already`;
  if (new Set(entry.files).size !== entry.files.length) return 'it names one file twice';
  if (form === 'heading' && !HEADINGS.includes(entry.heading)) return `its heading is not one of ${HEADINGS.join(', ')}`;
  if (form === 'firstColumn' && (typeof entry.firstColumn !== 'string' || !FIRST_COLUMN.test(entry.firstColumn))) {
    return 'its firstColumn is not a header as written: not blank, no white space at either end, no pipe and no control character';
  }
  if (typeof entry.why !== 'string' || !NOT_BLANK.test(entry.why)) return 'its why is blank';
  return undefined;
}

// What a source reads, in words: headings "###", or the rows of tables whose
// first column is headed "Key".
export function describeSource(source) {
  return source.heading !== undefined
    ? `headings ${JSON.stringify(source.heading)}`
    : `rows of tables whose first column is headed ${JSON.stringify(source.firstColumn)}`;
}

// Plain Markdown the checks can read. The reader models code fences that open
// and close at the first column, and HTML comment blocks that open at the
// first column; there its state is exactly CommonMark's, since such a fence or
// comment always closes a list item, a block quote or an indented code block
// and interrupts a paragraph. Every other line that could change which block
// a later line is in, or what an HTML parser shows of the lines after it, is
// refused, never guessed at.
//
// A forge passes on raw HTML only from a < in the source, so outside a code
// fence every < is allowed or refused by an allowlist, each on its own:
//   A. On a comment block's line, the one that opens it at the first column,
//      the one that ends it, or one that does both, the text from the opening
//      <!-- and up to the first --> is comment and is not judged; the rest is
//      raw HTML, where once the comments that close on the line are taken out
//      no < stands.
//   B. Everywhere, comments included, --!>, <!--> and <!---> are refused: an
//      HTML parser ends a comment there, and a forge's Markdown may not.
//   C. On every other line, each < wherever it stands, in a code span, after
//      a backslash, in a link, in a comment's text or in an attribute's value,
//      is allowed only as an autolink, as a <!-- with a --> after it on the
//      line, or as a tag complete on the line, by cmark-gfm's grammar, of one
//      of the phrasing elements below. Where that grammar fails at a character
//      of the line, the < is text; where the line ends while a tag could go
//      on, it is refused, and so is <! or <? that starts no comment. No
//      verdict depends on how a forge splits a line into code spans, links,
//      math or autolinks.
const ALLOWED_TAGS = ['a', 'abbr', 'b', 'br', 'cite', 'code', 'del', 'dfn', 'em', 'i', 'img', 'ins', 'kbd', 'mark', 'q', 's', 'samp', 'small', 'span', 'strong', 'sub', 'sup', 'u', 'var', 'wbr'];
const REFUSED = {
  carriageReturn: 'a carriage return stands alone in this line; CommonMark ends a line there and the checks do not, so a declared file ends each line with a line feed',
  control: (character) =>
    `a control character U+${character.charCodeAt(0).toString(16).toUpperCase().padStart(4, '0')} stands in this line, which a forge may read otherwise than the checks, as cmark reads NUL as U+FFFD and a tag's white space takes a vertical tab or a form feed; a declared file holds no control character but tab, and line feed or carriage return and line feed at a line's end`,
  frontMatter: (detail) =>
    `the file starts with ---, and ${detail}; a forge may render front matter, hiding the headings in it, so a declared file has none but a closed block, from a first line --- to the next line --- alone, of key: value lines holding no <`,
  fence: 'a code fence that does not start at the first column, or stands in a block quote or a list item; the checks read a fence only at the first column, so a declared file has its fences there',
  fenceInfo: 'a backtick fence whose info string holds a backtick opens no code block, so the checks cannot tell where code starts; write the info string without one',
  html: 'a line that starts with an HTML tag, which may start an HTML block whose lines a forge shows as raw HTML; the checks read no HTML block, so in a declared file no line starts with a tag but an HTML comment at the first column',
  comment: 'an HTML comment opened on this line and not closed on it, which opens no comment block the checks read, and may hide every line after it up to a -->; in a declared file a comment that runs over lines opens with <!-- at the first column of a line that holds no -->, and every other <!-- is closed by a --> after it on its line',
  commentEnd: 'an HTML parser ends a comment at --!>, <!--> or <!--->, where a forge\'s Markdown may not, so what a forge hides is not what the checks read; a declared file holds none of them',
  commentLine: 'a < outside the comments of a comment block\'s line, which a forge passes on as raw HTML; on the line that opens or ends a comment block, every < stands in a comment that closes on that line',
  tag: (name) =>
    `a tag ${name}, which is not one of the phrasing elements a declared file may hold, since another may hide the headings and rows after it: ${ALLOWED_TAGS.join(', ')}; a placeholder in backticks is a tag too, so write {${name}} or put the example in a code fence`,
  tagOpen: 'a tag the line ends inside, which a forge may close on the next line; in a declared file a tag is written on one line',
  declaration: 'a <! or <? that starts no comment, which an HTML parser reads as a declaration, a processing instruction or a bogus comment up to the next >, hiding what stands between; a declared file holds none',
};
// What stands before a line's block in a container: indentation, block quote
// markers and list item markers.
const CONTAINER = /^(?:[ \t]|>|(?:[-*+]|[0-9]{1,9}[.)])(?=[ \t]))*/;
// A byte order mark, which may start a file before its first line.
const BYTE_ORDER_MARK = String.fromCodePoint(0xfeff);
// The control characters a declared file may not hold: every C0 control but
// tab, line feed and carriage return, which a line holds only alone and is
// refused on its own, and U+007F. Forges read them otherwise than the checks:
// cmark reads NUL as U+FFFD, and its tag grammar takes a vertical tab or a
// form feed as white space.
const CONTROL = /[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]/;
// Where an HTML parser and a forge's Markdown may end a comment apart.
const COMMENT_ENDS_APART = /--!>|<!--->|<!-->/;

// Whether a <!-- is left open in this text: each <!-- pairs, left to right,
// with the next --> that starts two or more characters after it, as an HTML
// parser closes a comment, and a <!-- with none is left open.
function leavesCommentOpen(text) {
  let at = 0;
  for (;;) {
    const open = text.indexOf('<!--', at);
    if (open === -1) return false;
    const close = text.indexOf('-->', open + 2);
    if (close === -1) return true;
    at = close + 3;
  }
}

// The text with the comments that close in it taken out.
function outsideComments(text) {
  let kept = '';
  let at = 0;
  for (;;) {
    const open = text.indexOf('<!--', at);
    const close = open === -1 ? -1 : text.indexOf('-->', open + 2);
    if (close === -1) return kept + text.slice(at);
    kept += text.slice(at, open);
    at = close + 3;
  }
}

// cmark-gfm's autolinks: an absolute URI, or an email address, in < and >.
const AUTOLINK_URI = /^<[A-Za-z][A-Za-z0-9.+-]{1,31}:[^\x00-\x20<>]*>/;
const AUTOLINK_EMAIL = /^<[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*>/;
// cmark-gfm's tag grammar (src/scanners.re): its white space, which takes the
// line feed that ends a line too, an attribute name's first character and the
// rest, and an unquoted value's characters.
const TAG_SPACE = /[ \t\n\v\f\r]/;
const NAME_START = /[A-Za-z_:]/;
const NAME_PART = /[A-Za-z0-9_.:-]/;
const UNQUOTED = /[^ \t\n\v\f\r"'=<>`\x00]/;

// The tag a < followed by a letter or / starts on this line, by cmark-gfm's
// grammar: { name } for a tag complete on the line, 'text' where the grammar
// fails at a character of the line, so no forge reads a tag there, and 'open'
// where the line ends while a tag could go on.
function scanTag(line, at) {
  let index = at + 1;
  const closing = line[index] === '/';
  if (closing) index += 1;
  const name = /^[A-Za-z][A-Za-z0-9-]*/.exec(line.slice(index));
  if (name === null) return 'text';
  index += name[0].length;
  // after: past the name, a quoted value or an unquoted one ended by white
  // space; space: white space after any of those; attribute: in a name;
  // named: white space after a name, where = may come; equals: before a
  // value; quoted: in a value quoted by quote; unquoted: in an unquoted value;
  // slash: before the > of />.
  let state = closing ? 'closing' : 'after';
  let quote;
  for (; index < line.length; index += 1) {
    const character = line[index];
    const space = TAG_SPACE.test(character);
    if (state === 'closing') {
      if (character === '>') return { name: name[0] };
      if (!space) return 'text';
    } else if (state === 'quoted') {
      if (character === quote) state = 'after';
      else if (character === '\x00') return 'text';
    } else if (state === 'unquoted') {
      if (character === '>') return { name: name[0] };
      if (space) state = 'space';
      else if (!UNQUOTED.test(character)) return 'text';
    } else if (state === 'slash') {
      return character === '>' ? { name: name[0] } : 'text';
    } else if (state === 'equals') {
      if (character === '"' || character === "'") {
        state = 'quoted';
        quote = character;
      } else if (UNQUOTED.test(character)) state = 'unquoted';
      else if (!space) return 'text';
    } else if (state === 'attribute' && NAME_PART.test(character)) {
      // still in the attribute's name
    } else if (character === '>') return { name: name[0] };
    else if (character === '/') state = 'slash';
    else if (space) state = state === 'attribute' || state === 'named' ? 'named' : 'space';
    else if (character === '=' && (state === 'attribute' || state === 'named')) state = 'equals';
    else if (NAME_START.test(character) && state !== 'after') state = 'attribute';
    else return 'text';
  }
  // The line feed that ends the line: white space wherever white space may
  // come, and in a quoted value its content.
  return state === 'slash' ? 'text' : 'open';
}

// Rule C over a line: undefined where every < on it is allowed, or else why not.
function judgeAngles(line) {
  for (let at = line.indexOf('<'); at !== -1; at = line.indexOf('<', at + 1)) {
    const rest = line.slice(at);
    if (AUTOLINK_URI.test(rest) || AUTOLINK_EMAIL.test(rest)) continue;
    if (rest.startsWith('<!--')) {
      if (!line.includes('-->', at + 4)) return REFUSED.comment;
    } else if (rest.startsWith('<!') || rest.startsWith('<?')) return REFUSED.declaration;
    else if (/^<[A-Za-z/]/.test(rest)) {
      const tag = scanTag(line, at);
      if (tag === 'open') return REFUSED.tagOpen;
      if (tag !== 'text' && !ALLOWED_TAGS.includes(tag.name.toLowerCase())) return REFUSED.tag(tag.name.toLowerCase());
    }
  }
  return undefined;
}

// Rule A over what follows the --> that ends a comment block on its line.
function judgeCommentTail(tail) {
  if (leavesCommentOpen(tail)) return REFUSED.comment;
  return outsideComments(tail).includes('<') ? REFUSED.commentLine : undefined;
}

// The front matter a declared file may have: line 1 exactly ---, a later line
// exactly ---, and every line between a key: value line holding no <. A forge
// that renders front matter shows such a block as a table; one that does not
// shows a thematic break, a paragraph and a heading underlined, whose id R2
// counts. Neither hides a heading. Returns { end }, the closing line's index,
// or { why } where a file that starts with --- has no such block, or
// undefined where it does not start with ---.
const FRONT_MATTER_LINE = /^[A-Za-z0-9_-]+:( .*)?$/;
function frontMatter(rows) {
  if (!/^---[ \t]*$/.test(rows[0].startsWith(BYTE_ORDER_MARK) ? rows[0].slice(1) : rows[0])) return undefined;
  if (rows[0] !== '---') return { why: REFUSED.frontMatter('its first line is not --- alone') };
  const end = rows.indexOf('---', 1);
  if (end === -1) return { why: REFUSED.frontMatter('no later line is --- alone, so the block does not close') };
  const bad = rows.slice(1, end).findIndex((row) => !FRONT_MATTER_LINE.test(row) || row.includes('<'));
  if (bad !== -1) return { why: REFUSED.frontMatter(`its line ${bad + 2} is not a key: value line holding no <`) };
  return { end };
}

// A line of spaces, then one or more comments each closed on it, with nothing
// but spaces between and after. At any indent it is harmless: an HTML block
// that ends on the line, a closed inline comment, or indented code; nothing
// follows its last -->. Rule C still judges the comments' text.
function commentsOnly(line) {
  let at = /^ +/.exec(line)?.[0].length;
  if (at === undefined) return false;
  while (line.startsWith('<!--', at)) {
    const close = line.indexOf('-->', at + 4);
    if (close === -1) return false;
    at = close + 3;
    while (line[at] === ' ') at += 1;
    if (at === line.length) return true;
  }
  return false;
}

// A declared file's lines, each with whether the reader shows it, outside
// front matter, a code fence and an HTML comment, and the lines it refuses:
// { lines: [{ number, text, shown }], refused: [{ line, text, block, opener }] },
// one refusal a line at most. Nothing is stripped from a shown line. A
// refusal's block says whether it is of a block that may hide a heading at the
// first column: a line's own structure, front matter, or a fence or a line
// that starts with a tag at the top level, indented by white space only, the
// last two its openers. A tag or a comment within a line is none, and neither
// is a fence or a tag behind > or a list item's marker: CommonMark settles
// which lines are headings before it reads inline HTML, and a line at the
// first column that continues no paragraph closes a block quote or a list
// item, with all it holds.
export function classify(text) {
  const lines = [];
  const refused = [];
  let comment = false;
  let fence;
  const rows = text.split(/\r?\n/);
  const front = frontMatter(rows);
  rows.forEach((line, index) => {
    const number = index + 1;
    // A control character anywhere, front matter and code included.
    const control = CONTROL.exec(line);
    if (front?.end !== undefined && index <= front.end) {
      // The front matter: no anchor is read in it, and rule B applies.
      if (control !== null) refused.push({ line: number, text: REFUSED.control(control[0]), block: true, opener: false });
      else if (COMMENT_ENDS_APART.test(line)) refused.push({ line: number, text: REFUSED.commentEnd, block: false, opener: false });
      lines.push({ number, text: line, shown: false });
      return;
    }
    let shown = false;
    let why;
    let block = false;
    let opener = false;
    const refuse = (text, ofBlock, opens = false) => {
      if (why !== undefined) return;
      why = text;
      block = ofBlock;
      opener = opens;
    };
    if (line.includes('\r')) refuse(REFUSED.carriageReturn, true);
    else if (control !== null) refuse(REFUSED.control(control[0]), true);
    else if (index === 0 && front?.why !== undefined) refuse(front.why, true);
    // Whether this line is a modelled code fence's, its opener, content or
    // closer, which no forge reads as HTML.
    let fenced = fence !== undefined;
    // The rest of the line, for rule A, or the whole line, for rule C.
    let judge;
    if (comment) {
      // A comment block ends on the first line that holds -->.
      const end = line.indexOf('-->');
      if (end !== -1) {
        comment = false;
        judge = () => judgeCommentTail(line.slice(end + 3));
      }
    } else if (fence !== undefined) {
      // A fence closes on a line of its character, at least as long, and
      // nothing but white space after; indented by up to three spaces, it
      // closes the fence for a forge too, and is refused.
      const closer = /^( {0,3})(`{3,}|~{3,})[ \t]*$/.exec(line);
      if (closer !== null && closer[2][0] === fence.character && closer[2].length >= fence.length) {
        if (closer[1] !== '') refuse(REFUSED.fence, true);
        fence = undefined;
      }
    } else {
      const prefix = CONTAINER.exec(line)[0];
      const rest = line.slice(prefix.length);
      // A line at the top level, before its block only white space, and not
      // in a block quote or a list item.
      const topLevel = /^[ \t]*$/.test(prefix);
      const opens = /^(`{3,}|~{3,})(.*)$/.exec(rest);
      if (opens !== null) {
        // A fence the reader does not model is refused, and its line is
        // shown: the reader hides a line only in a block it models.
        if (prefix !== '') {
          refuse(REFUSED.fence, topLevel, topLevel);
          shown = true;
        } else if (opens[1][0] === '`' && opens[2].includes('`')) {
          refuse(REFUSED.fenceInfo, true);
          shown = true;
        } else {
          fence = { character: opens[1][0], length: opens[1].length };
          fenced = true;
        }
      } else if (line.startsWith('<!--')) {
        // A comment block, which ends on the first line from here that holds
        // -->, this one included.
        const end = line.indexOf('-->');
        if (end === -1) comment = true;
        else judge = () => judgeCommentTail(line.slice(end + 3));
      } else {
        shown = true;
        if (/^<[A-Za-z/?!]/.test(rest) && !commentsOnly(line)) refuse(REFUSED.html, topLevel, topLevel);
        judge = () => judgeAngles(line);
      }
    }
    if (!fenced && COMMENT_ENDS_APART.test(line)) refuse(REFUSED.commentEnd, false);
    if (judge !== undefined && why === undefined) {
      const judged = judge();
      if (judged !== undefined) refuse(judged, false);
    }
    if (why !== undefined) refused.push({ line: number, text: why, block, opener });
    lines.push({ number, text: line, shown });
  });
  return { lines, refused };
}

// What a forge may render as an anchor on the lines a reader shows, lifted
// out of every block: rows are a file's lines, shown says which the reader
// shows. Returns { headings, marks, references }. headings are ATX headings, one a line,
// in the order of the rows: each line that is an ATX heading once the
// container markers before it are taken away, and, above each line that is a
// setext underline once they are, the lines of the paragraph it may end, each
// run of them up to the underline, joined by a space and joined by nothing.
// A heading's text that holds <!-- is lifted twice, its comments taken away
// and its <!-- written as text, so no lifted heading opens a comment. marks
// are the ids, names and footnote labels written on a shown line, in lower
// case: [{ line, anchor }], a footnote's as fn- and fnref- before its label.
// More is lifted than a forge renders, never less: a line the reader shows is
// lifted whatever block a forge reads it in, and a lifted document numbers
// its headings as a forge does, so a heading more only adds anchors.
//
// references are the lines, in order, on which an anchor a forge may render
// is written with a character reference, which the forge decodes and the
// checks do not: a heading's text, ATX or a line of a setext heading's
// paragraph, that holds & and # or a letter up to ;, the shape CommonMark
// decodes; or an id, a name or a footnote's label that holds & and # or a
// letter, with or without the ;, since an HTML parser decodes a reference in
// an attribute without one too. Nothing is decoded: the line is refused.
const LIFT_UNDERLINE = /^(?:=+|-+)[ \t]*$/;
const ATX_OPENING = /^#{1,6}(?=[ \t]|$)/;
const MARKED = /(?:^|[\s<"'/])(?:id|name)[ \t]*=[ \t]*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/giu;
const FOOTNOTE = /\[\^([^\]]+)\]/gu;
const TEXT_REFERENCE = /&(?:#[0-9A-Za-z]*|[A-Za-z][0-9A-Za-z]*);/;
const MARK_REFERENCE = /&[#A-Za-z]/;
export function lift(rows, shown) {
  const headings = [];
  const marks = [];
  const references = new Set();
  const add = (text) => {
    if (!text.includes('<!--')) headings.push(text);
    else {
      headings.push(text.replace(/<!--.*?-->/g, '').replace(/<!--.*$/, ''));
      headings.push(text.replaceAll('<!--', '&#60;!--'));
    }
  };
  const inner = rows.map((row) => row.slice(CONTAINER.exec(row)[0].length));
  rows.forEach((row, index) => {
    if (!shown[index]) return;
    const rest = inner[index];
    const atx = ATX_OPENING.exec(rest);
    if (atx !== null) {
      add(`##${rest.slice(atx[0].length)}`);
      if (TEXT_REFERENCE.test(rest)) references.add(index + 1);
    }
    if (LIFT_UNDERLINE.test(rest)) {
      // A closing # after a space keeps a text's own last # from being read
      // as a closing sequence.
      const texts = [];
      for (let above = index - 1; above >= 0 && shown[above] && inner[above].trim() !== ''; above -= 1) {
        texts.unshift(inner[above].trim());
        add(`## ${texts.join(' ')} #`);
        if (texts.length > 1) add(`## ${texts.join('')} #`);
        if (TEXT_REFERENCE.test(inner[above])) references.add(above + 1);
      }
    }
    for (const [, double, single, bare] of row.matchAll(MARKED)) {
      const value = double ?? single ?? bare;
      marks.push({ line: index + 1, anchor: value.toLowerCase() });
      if (MARK_REFERENCE.test(value)) references.add(index + 1);
    }
    for (const [, label] of row.matchAll(FOOTNOTE)) {
      marks.push({ line: index + 1, anchor: `fn-${label.toLowerCase()}` }, { line: index + 1, anchor: `fnref-${label.toLowerCase()}` });
      if (MARK_REFERENCE.test(label)) references.add(index + 1);
    }
  });
  return { headings, marks, references: [...references].sort((a, b) => a - b) };
}

// The lines of a declared file the checks cannot read, each a slugs-resolve
// finding: [{ line, text, block, opener }].
export function markdownRefusals(text) {
  return classify(text).refused;
}

// A table row's cells as GFM counts them: after an optional leading pipe, split
// at each pipe no backslash escapes, with a trailing pipe ending the row.
function cells(line) {
  const body = line.replace(/^[ \t]*\|?/, '').replace(/[ \t]+$/, '');
  const parts = body.split(/(?<!\\)\|/);
  if (parts.length > 1 && parts.at(-1) === '') parts.pop();
  return parts;
}
const TABLE_ROW = /^ {0,3}\|/;
// A delimiter row as the reader reads it, with a leading pipe, and as GFM may
// read one, with or without.
const DELIMITER_ROW = /^ {0,3}\|[ \t]*:?-+:?[ \t]*(?:\|[ \t]*:?-+:?[ \t]*)*\|?[ \t]*$/;
const DELIMITER_LIKE = /^ {0,3}\|?[ \t]*:?-+:?[ \t]*(?:\|[ \t]*:?-+:?[ \t]*)*\|?[ \t]*$/;
const BLANK = /^[ \t]*$/;
// An ATX heading at the first column, which ends its block on its line.
const ATX_LINE = /^#{1,6}(?:[ \t]|$)/;
const ROW_ANCHOR = /^<a id="([^"]*)"><\/a>`([^`]*)`$/;

// The anchors one source defines in one file's text: { anchors, problems }.
// anchors: [{ slug, line, row }], where row is the anchor cell as written.
// problems: [{ line, text }], each a heading of the declared level, or a row of
// a table the source reads, that is not an anchor, or a table headed so that
// the reader cannot read; there is no third outcome. Lines markdownRefusals
// reports are its own findings.
export function anchorsIn(text, source) {
  const anchors = [];
  const problems = [];
  const { lines } = classify(text);
  if (source.heading !== undefined) {
    const level = source.heading.length;
    const heading = new RegExp(`^ {0,3}#{${level}}(?:[ \\t]+|$)(.*)$`);
    for (const { number, text: line, shown } of lines) {
      if (!shown) continue;
      const match = heading.exec(line);
      if (match === null) continue;
      const words = match[1].trim();
      if (isAnchorSlug(words)) anchors.push({ slug: words, line: number });
      else {
        problems.push({
          line: number,
          text: `a heading ${source.heading} in a file whose ${source.heading} headings are anchors is not one slug: ${JSON.stringify(words)}; its text is a slug of two or more words, 3 to 40 lowercase letters, digits and single hyphens, no word only digits`,
        });
      }
    }
    return { anchors, problems };
  }
  const headed = `a table whose first column is headed ${JSON.stringify(source.firstColumn)}`;
  for (let index = 0; index + 1 < lines.length; index += 1) {
    const head = lines[index];
    if (!head.shown || !TABLE_ROW.test(head.text)) continue;
    if (cells(head.text)[0].trim() !== source.firstColumn) continue;
    const delimiter = lines[index + 1];
    if (!delimiter.shown || !DELIMITER_LIKE.test(delimiter.text)) continue;
    // GFM makes these lines a table only so: after a blank line or a heading
    // at the first column, so no paragraph runs into it, and with as many
    // cells in the header as in the delimiter row. A pair headed so that is
    // not read is a finding.
    const unread = [];
    const before = lines[index - 1];
    if (index > 0 && !(before.shown && (BLANK.test(before.text) || ATX_LINE.test(before.text)))) unread.push('it does not follow a blank line or a heading at the first column');
    if (!DELIMITER_ROW.test(delimiter.text)) unread.push('its delimiter row does not start with a pipe');
    const columns = cells(head.text).length;
    const marks = cells(delimiter.text).length;
    if (columns !== marks) unread.push(`its header has ${columns} ${columns === 1 ? 'cell' : 'cells'} and its delimiter row ${marks}`);
    if (unread.length > 0) {
      problems.push({ line: head.number, text: `${headed} is not one the checks read: ${unread.join(', and ')}; a declared table follows a blank line or a heading at the first column, and its delimiter row starts with a pipe and has as many cells as its header` });
      index += 1;
      continue;
    }
    let row = index + 2;
    if (row >= lines.length || !lines[row].shown || !TABLE_ROW.test(lines[row].text)) {
      problems.push({ line: head.number, text: `${headed} has no row, so it defines no anchor` });
    }
    for (; row < lines.length && lines[row].shown && TABLE_ROW.test(lines[row].text); row += 1) {
      const cell = cells(lines[row].text)[0].trim();
      const match = ROW_ANCHOR.exec(cell);
      if (match !== null && match[1] === match[2] && isAnchorSlug(match[1])) {
        anchors.push({ slug: match[1], line: lines[row].number, row: cell });
      } else {
        problems.push({
          line: lines[row].number,
          text: `a row of a table whose first column is headed ${JSON.stringify(source.firstColumn)} is not an anchor: its first cell is ${JSON.stringify(cell)}, and it is <a id="slug"></a>\`slug\` and nothing else, the id equal to the slug, a slug of two or more words, 3 to 40 lowercase letters, digits and single hyphens, no word only digits`,
        });
      }
    }
    index = row - 1;
  }
  return { anchors, problems };
}

// The ids GitHub and Forgejo give a heading, computed on the side that finds
// more. An anchor slug is ASCII letters, digits and single hyphens, so a
// forge's id can equal one only where every character it keeps is one of
// those; dropping every other character here can only make more ids equal a
// slug. Lower case is taken as Forgejo takes it, one character at a time, so
// U+0130 is i.
const DOTTED_CAPITAL_I = new RegExp(String.fromCodePoint(0x130), 'g');
const lower = (text) => text.replace(DOTTED_CAPITAL_I, 'i').toLowerCase();
// GitHub's: in lower case, every character but a letter, a digit, a space and
// a hyphen dropped, and each space a hyphen.
const githubId = (text) => lower(text).replace(/[^a-z0-9 -]/g, '').replace(/ /g, '-');
// Forgejo's: in lower case, letters and digits kept, and each run of anything
// else between them one hyphen.
const forgejoId = (text) =>
  lower(text)
    .split(/[^a-z0-9]+/)
    .filter((each) => each !== '')
    .join('-');
// Where a heading holds markup, a forge's text is what the markup leaves: a
// link its text, a tag nothing, a code span its content, an escape or a
// reference its character, emphasis its words, an emoji code a picture. Each
// only drops characters of the source, or decodes a reference, so where a
// forge's id equals a slug, the slug's letters and digits are, in order, among
// those of the source with its numeric references decoded. That test is used
// for such a heading: it finds more, never fewer. No named reference stands for
// a letter, a digit or a hyphen, so the letters of one may stay.
const MARKUP = /[[<&`\\*~$]|:[A-Za-z0-9_+-]+:/;
const REPLACEMENT = String.fromCodePoint(0xfffd);
function numericDecoded(text) {
  return text.replace(/&#(?:[xX]([0-9A-Fa-f]+)|([0-9]+));?/g, (whole, hex, decimal) => {
    const point = hex !== undefined ? Number.parseInt(hex, 16) : Number(decimal);
    return point > 0 && point <= 0x10ffff && (point < 0xd800 || point > 0xdfff) ? String.fromCodePoint(point) : REPLACEMENT;
  });
}
function isSubsequence(needle, haystack) {
  let at = 0;
  for (const character of haystack) if (at < needle.length && character === needle[at]) at += 1;
  return at === needle.length;
}
// The slugs among the anchors whose id a heading with one of these texts may get.
function headingIds(texts, anchors) {
  const found = new Set();
  for (const text of texts) {
    if (MARKUP.test(text)) {
      const letters = lower(numericDecoded(text)).replace(/[^a-z0-9]/g, '');
      for (const slug of anchors.keys()) if (isSubsequence(slug.replaceAll('-', ''), letters)) found.add(slug);
    } else {
      for (const id of [githubId(text), forgejoId(text)]) if (anchors.has(id)) found.add(id);
    }
  }
  return found;
}

// A heading, wherever it may stand: after block quote markers and list item
// markers too, and at any indent. That may find more headings than a forge
// renders, never fewer. An ATX heading's closing hashes are not its text.
const ANY_HEADING = /^[ \t>]*(?:(?:[-*+]|[0-9]{1,9}[.)])[ \t]+[ \t>]*)*#{1,6}(?:[ \t]+|$)(.*)$/;
const CLOSING_HASHES = /(?:^|[ \t]+)#+[ \t]*$/;
const SETEXT_UNDERLINE = /^[ \t>]*(?:=+|-+)[ \t]*$/;
const MARKERS = /^[ \t>]*(?:(?:[-*+]|[0-9]{1,9}[.)])[ \t]+[ \t>]*)*/;
// An explicit id: an id or name attribute, its value read as HTML reads it,
// with white space, a line break too, around its =; and a #id or an id= in an
// attribute block {...}, as goldmark reads one.
const ATTRIBUTE = /(?<![\w:.-])(id|name)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/gi;
const ATTRIBUTE_BLOCK = /\{([^{}]*)\}/g;
const BLOCK_ID = /#([^\s#.{}]+)|(?<![\w:.-])id\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'{}]+))/gi;

// In one file, each declared anchor's id is the only one of its kind on the
// rendered page: no other heading, of any level, may render the same id, and
// no other explicit id or name may give it, compared in any case. A forge adds
// -1 to a repeated heading id, and the first of two equal explicit ids wins,
// so either would send a link to the anchor somewhere else, while every check
// passes. Every line is read, in code fences and comments too: this may find
// more than a forge renders, never fewer. anchors: Map(slug -> { line, row }).
// Returns [{ line, text }].
export function renderedIdProblems(text, anchors) {
  const problems = [];
  const lines = text.split(/\r?\n/);
  // One finding a line for each slug, however many ways the line gives it.
  const told = new Set();
  const clash = (line, what, slug) => {
    if (told.has(`${line} ${slug}`)) return;
    told.add(`${line} ${slug}`);
    problems.push({
      line,
      text: `${what} may give the id ${slug}, which the anchor at line ${anchors.get(slug).line} has; a link could reach either, so each anchor's id is the only one in its file`,
    });
  };
  lines.forEach((line, index) => {
    const number = index + 1;
    const atx = ANY_HEADING.exec(line);
    if (atx !== null) {
      for (const slug of headingIds([atx[1].replace(CLOSING_HASHES, '').trim()], anchors)) {
        const anchor = anchors.get(slug);
        if (!(anchor.row === undefined && anchor.line === number)) clash(number, 'a heading', slug);
      }
    } else if (SETEXT_UNDERLINE.test(line)) {
      // The paragraph above: whole, and each shorter run of its lines that ends
      // above the underline and could still be as short as a slug, with
      // container markers and without, joined either way.
      const paragraph = [];
      for (let above = index - 1; above >= 0 && !/^[ \t>]*$/.test(lines[above]); above -= 1) paragraph.unshift(lines[above]);
      const texts = [];
      for (const strip of [false, true]) {
        const parts = paragraph.map((each) => (strip ? each.replace(MARKERS, '') : each).trim());
        texts.push(parts.join(' '), parts.join(''));
        for (let length = 1; length < parts.length; length += 1) {
          const run = parts.slice(-length);
          if (run.join('').replace(/[^A-Za-z0-9]/g, '').length > 40) break;
          texts.push(run.join(' '), run.join(''));
        }
      }
      for (const slug of headingIds(texts, anchors)) clash(number, 'a heading underlined', slug);
    }
  });
  const lineAt = (offset) => text.slice(0, offset).split('\n').length;
  const own = new Set();
  for (const match of text.matchAll(ATTRIBUTE)) {
    const slug = lower(numericDecoded(match[2] ?? match[3] ?? match[4]));
    const anchor = anchors.get(slug);
    if (anchor === undefined) continue;
    const number = lineAt(match.index);
    // A row anchor's own id, once, on its own line, as the row writes it.
    if (anchor.row !== undefined && anchor.line === number && !own.has(slug) && match[1].toLowerCase() === 'id' && match[2] === slug) {
      own.add(slug);
      continue;
    }
    clash(number, 'an id or name attribute', slug);
  }
  for (const block of text.matchAll(ATTRIBUTE_BLOCK)) {
    for (const match of block[1].matchAll(BLOCK_ID)) {
      const slug = lower(numericDecoded(match[1] ?? match[2] ?? match[3] ?? match[4]));
      if (anchors.has(slug)) clash(lineAt(block.index + 1 + match.index), 'an attribute block', slug);
    }
  }
  return problems.sort((a, b) => a.line - b.line);
}

// The text with one anchor's definition renamed: the heading of that level, or
// the row's id and its slug, on the line anchorsIn reads it. undefined when the
// source defines no such anchor in the text.
export function renameDefinition(text, source, oldSlug, newSlug) {
  const anchor = anchorsIn(text, source).anchors.find((each) => each.slug === oldSlug);
  if (anchor === undefined) return undefined;
  const lines = text.split('\n');
  const line = lines[anchor.line - 1];
  lines[anchor.line - 1] =
    anchor.row === undefined
      ? line.replace(new RegExp(`^( {0,3}#{${source.heading.length}}[ \\t]+)${oldSlug}`), (whole, before) => `${before}${newSlug}`)
      : line.replace(anchor.row, `<a id="${newSlug}"></a>\`${newSlug}\``);
  return lines.join('\n');
}
