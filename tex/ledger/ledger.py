#!/usr/bin/env python3
r"""The results ledger of a paper.

The ledger lists every numbered environment of a paper (theorems, lemmas,
definitions, examples, remarks and the rest): its permanent id, number,
title, label, place in the sources, statement, proofs, status comment, the
Lean declarations that the status comment or the statement names, the
results it cites and the results that cite it.

Usage, from the root of the repository:

  python3 -I tex/ledger/ledger.py build PAPER
      Write PAPER/ledger/results.json and PAPER/ledger/results.md, after
      giving an id in PAPER/ledger/keys.toml to every labelled numbered
      environment that has none.
  python3 -I tex/ledger/ledger.py check PAPER
      Fail when the generated files are not those that build would write,
      or when one of the checks of the README fails.
  python3 -I tex/ledger/ledger.py rests-on PAPER LABEL_OR_ID...
      List the results that cite one of the given results, directly or
      through other results.

PAPER is the folder of the paper, such as tex/structure; it holds main.tex.
The README next to this script explains the ledger, its checks and the
format of keys.toml.
"""
import hashlib
import json
import os
import re
import sys
import tomllib

NORMALISER = 1          # version of fingerprint(); raise it when it changes
RESULT_KINDS = {'theorem', 'proposition', 'lemma', 'corollary', 'fact',
                'law', 'claim', 'conjecture'}
LEAN_TREES = [(os.path.join('transcendental-syntax', 'TranscendentalSyntax'), 'TranscendentalSyntax.'),
              (os.path.join('transcendental-syntax-mathlib', 'TranscendentalSyntaxMathlib'),
               'TranscendentalSyntax.')]


class Problem(Exception):
    pass


# --------------------------------------------------------------------------
# Reading TeX

def strip_comments(text):
    """The text with every comment removed; lines and their numbers kept."""
    out = []
    for line in text.split('\n'):
        i, cut = 0, len(line)
        while i < len(line):
            c = line[i]
            if c == '\\':
                i += 2
                continue
            if c == '%':
                cut = i
                break
            i += 1
        out.append(line[:cut])
    return '\n'.join(out)


def group_end(text, i, open_ch, close_ch):
    """Given text[i] == open_ch, the index just after its matching close_ch.

    Braces nest; open_ch '[' closes at the first ']' outside braces, as in
    LaTeX's optional arguments."""
    depth = 0
    j = i + 1
    while j < len(text):
        c = text[j]
        if c == '\\':
            j += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            if depth == 0 and close_ch == '}':
                return j + 1
            depth -= 1
        elif c == close_ch and depth == 0:
            return j + 1
        j += 1
    raise Problem(f'unclosed {open_ch}')


def optional_arg(text, i):
    """An optional argument starting at text[i] (spaces and one newline
    skipped): (content, index after it), or (None, i)."""
    j = i
    newlines = 0
    while j < len(text) and text[j] in ' \t\n':
        newlines += text[j] == '\n'
        j += 1
    if newlines > 1 or j >= len(text) or text[j] != '[':
        return None, i
    k = group_end(text, j, '[', ']')
    return text[j + 1:k - 1], k


def mandatory_arg(text, i):
    j = i
    while j < len(text) and text[j] in ' \t\n':
        j += 1
    if j >= len(text) or text[j] != '{':
        return None, i
    k = group_end(text, j, '{', '}')
    return text[j + 1:k - 1], k


REF_RE = re.compile(r'\\(?:[cC]ref|ref|eqref|autoref|nameref|pageref|vref)'
                    r'\*?\s*\{([^}]*)\}')
LEANREF_RE = re.compile(r'\\leanref\s*\{([^}]*)\}')
LEAN_MACRO_RE = re.compile(r'\\lean\s*\{([^}]*)\}')
LABEL_RE = re.compile(r'\\label\s*\{([^}]*)\}')
LABEL_MACRO_DEF_RE = re.compile(
    r'\\(?:(?:re)?newcommand|providecommand|DeclareRobustCommand)\*?\s*'
    r'(?:\{\s*\\([A-Za-z@]+)\s*\}|\\([A-Za-z@]+))\s*\[1\]')
PROOF_TITLE_RE = re.compile(r'Proof(?:[\s~]+(?:of|that|for)\b|\s*[.:(]|\s*$)')
REF_START_RE = re.compile(r'(?:[A-Z][A-Za-z]*(?:~|\s+))?\\(?:[cC]ref|ref)\s*\{')
NEWTHEOREM_RE = re.compile(r'\\newtheorem(\*?)\s*\{([^}]*)\}\s*'
                           r'(?:\[([^\]]*)\]\s*)?\{([^}]*)\}\s*(?:\[([^\]]*)\])?')


def label_pattern(macros=()):
    return '|'.join(['label'] + [re.escape(m) for m in macros])


def event_re(macros=()):
    return re.compile(r'''\\(?:
    (?P<input>input|include)(?![A-Za-z])\s*\{(?P<inarg>[^}]*)\}
  | (?P<sec>section|subsection)(?![A-Za-z])(?P<star>\*?)
  | (?P<para>paragraph)(?![A-Za-z])\*?
  | (?P<subsub>subsubsection)(?![A-Za-z])\*?
  | (?P<appendix>appendix)(?![A-Za-z])
  | (?P<begin>begin)\s*\{(?P<benv>[^}]*)\}
  | (?P<end>end)\s*\{(?P<eenv>[^}]*)\}
  | (?P<label>''' + label_pattern(macros) + r''')(?![A-Za-z@])\s*\{(?P<larg>[^}]*)\}
)''', re.X)


def label_re(macros=()):
    return re.compile(r'\\(?:' + label_pattern(macros) + r')(?![A-Za-z@])\s*\{([^}]*)\}')


EVENT_RE = event_re()


def refs_in(text):
    found = []
    for m in REF_RE.finditer(text):
        found.extend(x.strip() for x in m.group(1).split(',') if x.strip())
    for m in LEANREF_RE.finditer(text):
        found.append('lean:' + m.group(1).strip())
    return found


def lean_macro_names(text):
    names = []
    for m in LEAN_MACRO_RE.finditer(text):
        n = m.group(1).replace('\\_', '_')
        n = re.sub(r'\$_(\d)\$', lambda k: chr(0x2080 + int(k.group(1))), n)
        names.append(n)
    return names


def label_macros(paths):
    r"""Commands of one argument whose definition sets \label{#1}."""
    found = []
    for path in paths:
        text = strip_comments(open(path, encoding='utf-8').read())
        for m in LABEL_MACRO_DEF_RE.finditer(text):
            body, _ = mandatory_arg(text, m.end())
            name = m.group(1) or m.group(2)
            if body and re.search(r'\\label\s*\{\s*#1\s*\}', body) and name not in found:
                found.append(name)
    return found


def normalised(body, labels=LABEL_RE):
    """A statement without its comments and labels, with single spaces."""
    return ' '.join(labels.sub('', strip_comments(body)).split())


def fingerprint(body, labels=LABEL_RE):
    """A hash of a statement that ignores comments, labels and spacing."""
    return hashlib.sha256(normalised(body, labels).encode()).hexdigest()[:16]


def letters(n):
    s = ''
    while n > 0:
        n, r = divmod(n - 1, 26)
        s = chr(ord('A') + r) + s
    return s


class Paper:
    """The numbered environments, sections, labels and proofs of a paper."""

    def __init__(self, root, paper_dir):
        self.root = root                      # root of the repository
        self.dir = paper_dir                  # e.g. tex/structure
        self.files = []
        self.raw = {}
        self.kinds = {}       # environment -> (counter, within or None, numbered, name)
        self.envs = []        # numbered environments, in order
        self.proofs = []
        self.sections = []
        self.labels = {}      # label -> ('env', env) | ('proof', proof) | ('section', sec) | ('other', None)
        self.duplicates = []
        self.status_lines = {}   # (file, line) of every '% status:' line
        tex = []
        for d, _, names in os.walk(os.path.join(root, paper_dir)):
            tex.extend(os.path.join(d, n) for n in names if n.endswith('.tex'))
        self.label_macros = label_macros(sorted(tex))
        self.event_re = event_re(self.label_macros)
        self.label_re = label_re(self.label_macros)
        self.proofs_in_prose = []
        # file -> [(line, number of headings read by then)], in document order: the
        # file's start, each of its headings and the end of each file it inputs
        self.timeline = {}
        self._read()

    # paths -------------------------------------------------------------
    def rel(self, path):
        return os.path.relpath(path, os.path.join(self.root, self.dir)).replace(os.sep, '/')

    def _tex_path(self, name):
        p = os.path.join(self.root, self.dir, name)
        if not p.endswith('.tex'):
            p += '.tex'
        return p

    # pass ----------------------------------------------------------------
    def _read(self):
        main = self._tex_path('main')
        if not os.path.isfile(main):
            raise Problem(f'no main.tex in {self.dir}')
        self.state = {'in_document': False, 'appendix': False, 'section': 0,
                      'subsection': 0, 'counters': {}, 'stack': [],
                      'sec_obj': None}
        self._file(main)
        if self.state['stack']:
            env = self.state['stack'][-1]
            raise Problem(f'environment {env[0]} never ends')

    def _file(self, path):
        if path in self.raw:
            raise Problem(f'{self.rel(path)} is input twice')
        raw = open(path, encoding='utf-8').read()
        self.files.append(path)
        self.timeline[path] = [(0, len(self.sections))]
        self.raw[path] = raw.split('\n')
        for no, line in enumerate(self.raw[path], 1):
            if re.match(r'\s*%\s*status:', line):
                self.status_lines[(path, no)] = line
        text = strip_comments(raw)
        line_starts = [0]
        for m in re.finditer('\n', text):
            line_starts.append(m.end())

        def line_of(pos):
            lo, hi = 0, len(line_starts) - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if line_starts[mid] <= pos:
                    lo = mid
                else:
                    hi = mid - 1
            return lo + 1

        st = self.state
        st['para_proof'] = None
        st['sub_proof'] = None
        if not st['in_document']:
            for m in NEWTHEOREM_RE.finditer(text):
                star, env, shared, name, within = m.groups()
                if star:
                    self.kinds[env] = (None, None, False, name)
                elif shared:
                    if shared not in self.kinds:
                        raise Problem(f'{env} shares the counter of unknown {shared}')
                    counter, w, _, _ = self.kinds[shared]
                    self.kinds[env] = (counter, w, True, name)
                else:
                    self.kinds[env] = (env, within or None, True, name)
        for m in self.event_re.finditer(text):
            pos = m.start()
            if m.group('input'):
                self._close_sub_proof(text, pos, line_of)
                self._file(self._tex_path(m.group('inarg').strip()))
                self.timeline[path].append((line_of(pos), len(self.sections)))
                continue
            if m.group('begin') and m.group('benv') == 'document':
                st['in_document'] = True
                continue
            if not st['in_document']:
                continue
            if m.group('appendix'):
                st['appendix'] = True
                st['section'] = 0
                continue
            if m.group('sec') or m.group('subsub'):
                self._close_sub_proof(text, pos, line_of)
            if m.group('sec') or m.group('para') or m.group('subsub') or \
                    (m.group('begin') and m.group('benv').strip() == 'proof'):
                self._close_para_proof(text, pos, line_of, bool(m.group('begin')))
            if m.group('subsub'):
                # a subsubsection titled "Proof ..." is a proof that runs to the
                # next subsubsection or section; its paragraphs, lemmas and proof
                # environments are part of it
                _, k = optional_arg(text, m.end())
                title, after = mandatory_arg(text, k)
                if title and PROOF_TITLE_RE.match(title.strip()):
                    st['sub_proof'] = {'kind': 'proof', 'title': title, 'file': path,
                                       'line': line_of(pos), 'body_start': after,
                                       'text': text, 'target': None, 'labels': [],
                                       'heading': 'proof', 'by_title': None}
                    self.proofs.append(st['sub_proof'])
                continue
            if m.group('para'):
                title, after = mandatory_arg(text, m.end())
                heading, by_title = self._proof_heading(title)
                if heading:
                    st['para_proof'] = {'kind': 'proof', 'title': title, 'file': path,
                                        'line': line_of(pos), 'body_start': after,
                                        'text': text, 'target': None, 'labels': [],
                                        'heading': heading, 'by_title': by_title}
                    self.proofs.append(st['para_proof'])
                continue
            if m.group('sec'):
                self._section(m, text, path, line_of(pos))
                continue
            if m.group('begin'):
                self._begin(m, text, path, line_of, pos)
                continue
            if m.group('end'):
                self._end(m, path, line_of(pos), text)
                continue
            if m.group('label'):
                self._label(m.group('larg').strip(), path, line_of(pos))
        self._close_para_proof(text, len(text.rstrip()), line_of)
        self._close_sub_proof(text, len(text.rstrip()), line_of)

    def _proof_heading(self, title):
        # Whether a \paragraph heading starts a proof, and the result it names by
        # its title: "Proof", "Proof of ...", a heading that starts with a
        # reference to a numbered environment, or, in an appendix, a heading
        # equal to the title of exactly one result.
        if not title:
            return None, None
        t = title.strip()
        if PROOF_TITLE_RE.match(t):
            return 'proof', None
        if REF_START_RE.match(t) and any(self.labels.get(r, ('other', None))[0] == 'env'
                                         for r in refs_in(t)):
            return 'reference', None
        if self.state['appendix']:
            same = [e for e in self.envs if e['kind'] in RESULT_KINDS and e['title']
                    and plain_title(e['title']) == plain_title(t)]
            if len(same) == 1:
                return 'title', same[0]
        return None, None

    def _close_sub_proof(self, text, pos, line_of):
        p = self.state.get('sub_proof')
        if p is None:
            return
        p['body'] = text[p['body_start']:pos]
        p['end_line'] = line_of(len(text[:pos].rstrip()))
        del p['text']
        self.state['sub_proof'] = None

    def _close_para_proof(self, text, pos, line_of, by_proof=False):
        p = self.state['para_proof']
        if p is None:
            return
        p['body'] = text[p['body_start']:pos]
        p['end_line'] = line_of(len(text[:pos].rstrip()))
        del p['text']
        self.state['para_proof'] = None
        if by_proof and p['heading'] != 'proof':
            # a heading that leads into a proof environment is not a proof itself
            self.proofs.remove(p)
            for label in p['labels']:
                owner = p['fallbacks'][label]
                if owner[0] == 'section':
                    owner[1]['labels'].append(label)
                self.labels[label] = owner

    def _section(self, m, text, path, line):
        st = self.state
        short, k = optional_arg(text, m.end())
        title, _ = mandatory_arg(text, k)
        starred = m.group('star') == '*'
        level = m.group('sec')
        if not starred:
            if level == 'section':
                st['section'] += 1
                st['subsection'] = 0
                for c in list(st['counters']):
                    if self._within(c) in ('section', 'subsection'):
                        st['counters'][c] = 0
            else:
                st['subsection'] += 1
                for c in list(st['counters']):
                    if self._within(c) == 'subsection':
                        st['counters'][c] = 0
        sec = {'level': level, 'number': None if starred else self._section_number(level),
               'title': ' '.join((title or '').split()), 'file': path, 'line': line,
               'labels': []}
        self.sections.append(sec)
        self.timeline[path].append((line, len(self.sections)))
        st['sec_obj'] = sec

    def _within(self, counter):
        for c, w, _, _ in self.kinds.values():
            if c == counter:
                return w
        return None

    def _section_number(self, level='section'):
        st = self.state
        s = letters(st['section']) if st['appendix'] else str(st['section'])
        return s if level == 'section' else f"{s}.{st['subsection']}"

    def _begin(self, m, text, path, line_of, pos):
        st = self.state
        env = m.group('benv').strip()
        title, after = None, m.end()
        if env in self.kinds or env == 'proof':
            title, after = optional_arg(text, m.end())
        obj = None
        if env in self.kinds:
            counter, within, numbered, name = self.kinds[env]
            number = None
            if numbered:
                st['counters'][counter] = st['counters'].get(counter, 0) + 1
                n = st['counters'][counter]
                if within == 'section':
                    number = f"{self._section_number()}.{n}"
                elif within == 'subsection':
                    number = f"{self._section_number('subsection')}.{n}"
                else:
                    number = str(n)
            sec = st['sec_obj']
            obj = {'kind': env, 'name': name, 'number': number,
                   'title': ' '.join(title.split()) if title else None,
                   'label': None, 'file': path, 'line': line_of(pos),
                   'body_start': after, 'text': text,
                   'section': sec['number'] if sec else None,
                   'section_title': sec['title'] if sec else None,
                   'proofs': []}
            if number is not None:
                self.envs.append(obj)
        elif env == 'proof':
            obj = {'kind': 'proof', 'title': title, 'file': path,
                   'line': line_of(pos), 'body_start': after, 'text': text,
                   'target': None, 'labels': []}
            self.proofs.append(obj)
        st['stack'].append((env, obj))

    def _end(self, m, path, line, text):
        st = self.state
        env = m.group('eenv').strip()
        if env == 'document':
            st['in_document'] = False
            return
        if not st['stack']:
            raise Problem(f'{self.rel(path)}:{line}: \\end{{{env}}} without \\begin')
        top, obj = st['stack'].pop()
        if top != env:
            raise Problem(f'{self.rel(path)}:{line}: \\end{{{env}}} closes \\begin{{{top}}}')
        if obj is not None:
            obj['end_line'] = line
            obj['body'] = text[obj['body_start']:m.start()]
            del obj['text']
            if obj['kind'] != 'proof':
                obj['status'], obj['status_lines'] = self._status_after(path, line)

    def _status_after(self, path, line):
        lines = self.raw[path]
        if line >= len(lines) or not re.match(r'\s*%\s*status:', lines[line]):
            return None, []
        taken = [line + 1]
        parts = [re.sub(r'^\s*%\s*status:\s*', '', lines[line])]
        k = line + 1
        while k < len(lines) and re.match(r'\s*%', lines[k]) \
                and not re.match(r'\s*%\s*status:', lines[k]) \
                and lines[k].strip() != '%':
            parts.append(re.sub(r'^\s*%\s?', '', lines[k]))
            taken.append(k + 1)
            k += 1
        return ' '.join(' '.join(parts).split()), taken

    def paragraph_before(self, path, no):
        """The paragraph that ends just above the status comment at line no.

        An environment that ends inside the paragraph, such as a display or a
        list, belongs to it whole, with the lines that lead into it: the scan
        steps over the environment, from its end back to its begin, and goes on
        above. The paragraph starts after a blank line, a comment, the begin of
        an environment around it, or the end of a numbered environment, of a
        proof or of the document. Each line counts by its unmatched tags, with
        comments removed: an environment that begins and ends on one line is
        stepped over, and an end after text leads back to its begin. The end of
        a numbered environment, of a proof or of the document is looked for
        first, before the tags cancel, so that a proof on one line still ends
        the paragraph."""
        lines = self.raw[path]
        k = no - 1                      # 0-based index of the status line
        if k < 1 or not lines[k - 1].strip() or lines[k - 1].lstrip().startswith('%'):
            return None
        start = k
        while start > 0:
            above = lines[start - 1]
            if not above.strip() or above.lstrip().startswith('%'):
                break
            tags = [(t.group(1), t.group(2).strip()) for t in
                    re.finditer(r'\\(begin|end)\s*\{([^}]*)\}', strip_comments(above))]
            # the end of a numbered environment, of a proof or of the document ends
            # the paragraph, even when the environment begins on the same line
            if any(tag == 'end' and (e in self.kinds or e in ('proof', 'document'))
                   for tag, e in tags):
                break
            # otherwise the line counts by its unmatched tags, with comments removed
            opened, closed = [], []
            for tag, e in tags:
                if tag == 'begin':
                    opened.append(e)
                elif opened:
                    opened.pop()
                else:
                    closed.append(e)
            if opened:
                break
            if not closed:
                start -= 1
                continue
            opening = self._opening_line(lines, start - 1)
            if opening is None:
                break
            start = opening
        status, taken = self._status_after(path, k)
        # the last heading before the claim in document order, which may be in
        # the file that inputs this one, or in a file input above the claim
        read = 0
        for line, n in self.timeline[path]:
            if line <= no:
                read = n
        sec = self.sections[read - 1] if read else None
        text = '\n'.join(lines[start:k])
        return {'file': path, 'line': start + 1, 'end_line': k,
                'section': sec['number'] if sec else None,
                'section_title': sec['title'] if sec else None,
                'status': status, 'status_lines': taken, 'body': text}

    def _opening_line(self, lines, j):
        """The nearest line i at or above line j such that lines i to j begin as
        many environments as they end, or more: the line that begins the
        environment that ends on line j. None when there is none."""
        depth = 0
        for i in range(j, -1, -1):
            for m in re.finditer(r'\\(begin|end)\s*\{', strip_comments(lines[i])):
                depth += 1 if m.group(1) == 'end' else -1
            if depth <= 0:
                return i
        return None

    def _label(self, label, path, line):
        st = self.state
        if label in self.labels:
            self.duplicates.append(label)
            return
        owner = ('other', None)
        for env, obj in reversed(st['stack']):
            if obj is not None and env in self.kinds and obj['number'] is not None:
                owner = ('env', obj)
                break
            if obj is not None and env == 'proof':
                owner = ('proof', obj)
                obj['labels'].append(label)
                break
        else:
            if st['sec_obj'] is not None and not st['stack']:
                fallback = ('section', st['sec_obj'])
            else:
                fallback = ('other', None)
            if st.get('para_proof') is not None:
                owner = ('proof', st['para_proof'])
                st['para_proof']['labels'].append(label)
                st['para_proof'].setdefault('fallbacks', {})[label] = fallback
            else:
                owner = fallback
                if owner[0] == 'section':
                    owner[1]['labels'].append(label)
        if owner[0] == 'env' and owner[1]['label'] is None and st['stack'] \
                and st['stack'][-1][1] is owner[1]:
            owner[1]['label'] = label
        self.labels[label] = owner


# --------------------------------------------------------------------------
# Lean declarations

DECL_RE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?'
                     r'(?:private\s+|protected\s+|noncomputable\s+|partial\s+|nonrec\s+|unsafe\s+)*'
                     r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)'
                     r'\s+([^\s:({\[]+)')
CTOR_RE = re.compile(r'^\s*\|\s*([A-Za-z_][A-Za-z0-9_\'\u2080-\u2089]*)')
FIELD_RE = re.compile(r'^\s{2}([a-z][A-Za-z0-9_\'\u2080-\u2089]*)\s*:')
NS_RE = re.compile(r'^\s*namespace\s+(\S+)')
END_RE = re.compile(r'^\s*end\s+(\S+)')
NAME_RE = re.compile(r"(?<![\w.])([A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_'\u2080-\u2089]*)+)")


def depth_after(line, depth):
    i = 0
    while i < len(line):
        if depth == 0 and line.startswith('--', i):
            break
        if line.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth > 0 and line.startswith('-/', i):
            depth, i = depth - 1, i + 2
        else:
            i += 1
    return depth


def lean_index(root):
    """Map each declaration name, as the papers write it, to (path, line)."""
    where = {}
    for tree, prefix in LEAN_TREES:
        base = os.path.join(root, tree)
        if not os.path.isdir(base):
            continue
        for top, dirs, files in os.walk(base):
            dirs.sort()
            for fn in sorted(files):
                if not fn.endswith('.lean'):
                    continue
                p = os.path.join(top, fn)
                rel = os.path.relpath(p, root).replace(os.sep, '/')
                stack, last, depth = [], None, 0
                for no, line in enumerate(open(p, encoding='utf-8'), 1):
                    start, depth = depth, depth_after(line, depth)
                    if start > 0:
                        continue
                    m = NS_RE.match(line)
                    if m:
                        stack.extend(m.group(1).split('.'))
                        continue
                    m = END_RE.match(line)
                    if m:
                        parts = m.group(1).split('.')
                        if stack[-len(parts):] == parts:
                            del stack[-len(parts):]
                        continue
                    m = DECL_RE.match(line)
                    if m:
                        n = m.group(1)
                        # a name that starts with _root_ ignores the namespaces around it
                        n = n[len('_root_.'):] if n.startswith('_root_.') else '.'.join(stack + [n])
                        if prefix and n.startswith(prefix):
                            n = n[len(prefix):]
                        where.setdefault(n, (rel, no))
                        last = n
                        continue
                    m = CTOR_RE.match(line) or FIELD_RE.match(line)
                    if m and last:
                        where.setdefault(last + '.' + m.group(1), (rel, no))
    return where


# --------------------------------------------------------------------------
# Keys

def read_keys(path):
    if not os.path.isfile(path):
        return {'prefix': None, 'ids': {}}
    with open(path, 'rb') as fh:
        data = tomllib.load(fh)
    prefix = data.get('prefix')
    ids = {k: v for k, v in data.items() if isinstance(v, dict)}
    return {'prefix': prefix, 'ids': ids}


def append_keys(path, prefix, new):
    """Append an entry for each (id, label) of new to keys.toml."""
    with open(path, 'a', encoding='utf-8') as fh:
        for i, label in new:
            fh.write(f'\n[{i}]\nlabel = {json.dumps(label)}\n')


STATUS_CLASSES = [('partly Lean', 'partly Lean'), ('Lean', 'Lean'),
                  ('by hand', 'by hand'), ('cited', 'cited'), ('open', 'open')]


def status_class(text):
    if text is None:
        return 'none'
    for start, cls in STATUS_CLASSES:
        if text.startswith(start):
            return cls
    return 'other'


# --------------------------------------------------------------------------
# The ledger

def resolve(names, lean):
    """The declarations of names that the library has, and the names it lacks."""
    found, missing = [], []
    for n in names:
        key = n[len('TranscendentalSyntax.'):] if n.startswith('TranscendentalSyntax.') else n
        if key in lean:
            if key not in [x['name'] for x in found]:
                path, line = lean[key]
                found.append({'name': key, 'path': path, 'line': line})
        elif n not in missing:
            missing.append(n)
    return found, missing


def ledger(root, paper_dir, keys, lean):
    """The entries of the ledger and the list of problems found."""
    paper = Paper(root, paper_dir)
    problems = []
    for label in paper.duplicates:
        problems.append(f'label {label} is defined twice')
    by_label = {}
    for e in paper.envs:
        if e['label'] is None:
            problems.append(f'{paper.rel(e["file"])}:{e["line"]}: '
                            f'{e["name"]} {e["number"]} has no label')
        else:
            by_label[e['label']] = e
    # proofs and their targets
    for p in paper.proofs:
        targets = [p['by_title']] if p.get('by_title') is not None else []
        if p['title'] and not targets:
            for r in refs_in(p['title']):
                kind, obj = paper.labels.get(r, ('other', None))
                if kind == 'env' and obj not in targets:
                    targets.append(obj)
        if not targets:
            before = [e for e in paper.envs if e['file'] == p['file']
                      and e.get('end_line', 0) <= p['line']]
            if before:
                targets = [max(before, key=lambda e: e['end_line'])]
        p['target'] = targets[0] if targets else None
        for t in targets:
            t['proofs'].append(p)
        if not targets:
            if described(p['title']):
                paper.proofs_in_prose.append({
                    'title': ' '.join(p['title'].split()), 'file': paper.rel(p['file']),
                    'line': p['line'], 'end_line': p.get('end_line'),
                    'cites': sorted(set(refs_in(p['title']) + refs_in(p['body'])))})
            else:
                problems.append(f'{paper.rel(p["file"])}:{p["line"]}: proof of nothing')
    # status lines that belong to no environment
    taken = set()
    for e in paper.envs:
        for no in e['status_lines']:
            taken.add((e['file'], no))
    prose = []
    for (f, no), line in sorted(paper.status_lines.items(),
                                key=lambda x: (paper.files.index(x[0][0]), x[0][1])):
        if (f, no) in taken:
            continue
        claim = paper.paragraph_before(f, no)
        if claim is None:
            problems.append(f'{paper.rel(f)}:{no}: status comment that follows '
                            f'neither a numbered environment nor a paragraph')
            continue
        if claim['line'] > claim['end_line']:
            problems.append(f'{paper.rel(f)}:{no}: status comment just after the begin or '
                            f'the end of an environment, with no claim in prose above it')
            continue
        if not normalised(claim['body'], paper.label_re):
            problems.append(f'{paper.rel(f)}:{no}: status comment whose claim in prose '
                            f'is empty')
            continue
        for k in claim['status_lines']:
            taken.add((f, k))
        prose.append(claim)

    # ids
    label_to_id = {}
    for i, entry in keys['ids'].items():
        if entry.get('retired'):
            continue
        lab = entry.get('label')
        if lab in label_to_id:
            problems.append(f'keys.toml: {i} and {label_to_id[lab]} share label {lab}')
        label_to_id[lab] = i
        if lab not in by_label:
            problems.append(f'keys.toml: {i} names label {lab}, which no numbered '
                            f'environment has; point it at the new label, or '
                            f'give it retired = "<why>"')

    def owner_env(label):
        kind, obj = paper.labels.get(label, ('other', None))
        if kind == 'env':
            return obj
        if kind == 'proof' and obj['target'] is not None:
            return obj['target']
        return None

    entries = []
    for e in paper.envs:
        own = []
        for r in refs_in(e['body']) + [r for p in e['proofs'] for r in refs_in(p['body'])]:
            if r not in own:
                own.append(r)
        cites, sections, unknown = [], [], []
        for r in own:
            o = owner_env(r)
            if o is e:
                continue
            if o is not None:
                if o['label'] and o['label'] not in cites:
                    cites.append(o['label'])
            elif paper.labels.get(r, ('other',))[0] == 'section':
                sections.append(r)
            elif r not in paper.labels and not r.startswith('lean:'):
                unknown.append(r)
        names = []
        if e['status']:
            names += [n for n in NAME_RE.findall(e['status'])]
        names += lean_macro_names(e['body'])
        for p in e['proofs']:
            names += lean_macro_names(p['body'])
        lean_found, lean_missing = resolve(names, lean)
        for n in lean_missing:
            problems.append(f'{paper.rel(e["file"])}:{e["end_line"]}: {e["name"]} '
                            f'{e["number"]}: Lean name {n} is not declared')
        for r in unknown:
            problems.append(f'{paper.rel(e["file"])}:{e["line"]}: {e["name"]} '
                            f'{e["number"]} cites unknown label {r}')
        entry = {
            'id': label_to_id.get(e['label']),
            'kind': e['kind'],
            'name': e['name'],
            'number': e['number'],
            'title': e['title'],
            'label': e['label'],
            'file': paper.rel(e['file']),
            'line': e['line'],
            'end_line': e['end_line'],
            'section': e['section'],
            'section_title': e['section_title'],
            'status_class': status_class(e['status']),
            'status': e['status'],
            'lean': lean_found,
            'proofs': [{'file': paper.rel(p['file']), 'line': p['line'],
                        'end_line': p['end_line']} for p in e['proofs']],
            'cites': cites,
            'cites_sections': sections,
            'cited_by': [],
            'fingerprint': fingerprint(e['body'], paper.label_re),
            'proof_fingerprint': fingerprint('\n'.join(p['body'] for p in e['proofs']),
                                             paper.label_re)
            if e['proofs'] else None,
            'statement': dedent(e['body'], paper.label_re),
        }
        if e['kind'] in RESULT_KINDS and e['status'] is None:
            problems.append(f'{paper.rel(e["file"])}:{e["end_line"]}: {e["name"]} '
                            f'{e["number"]} has no status comment')
        entries.append(entry)
    index = {x['label']: x for x in entries if x['label']}
    for x in entries:
        for c in x['cites']:
            if x['label'] and x['label'] not in index[c]['cited_by']:
                index[c]['cited_by'].append(x['label'])
    # checks from keys.toml
    for x in entries:
        if x['id'] is None:
            continue
        k = keys['ids'][x['id']]
        x['checks'] = []
        for c in k.get('checks', []):
            same = c.get('fingerprint') == x['fingerprint'] and \
                c.get('proof_fingerprint') == x['proof_fingerprint']
            x['checks'].append({**c, 'standing': 'no known change' if same
                                else 'needs reassessment'})
        if k.get('notes'):
            x['notes'] = k['notes']
    claims = []
    for c in prose:
        found, missing = resolve(NAME_RE.findall(c['status'] or ''), lean)
        for n in missing:
            problems.append(f'{paper.rel(c["file"])}:{c["end_line"] + 1}: '
                            f'Lean name {n} is not declared')
        claims.append({'file': paper.rel(c['file']), 'line': c['line'],
                       'end_line': c['end_line'], 'section': c['section'],
                       'section_title': c['section_title'],
                       'status_class': status_class(c['status']),
                       'status': c['status'], 'lean': found,
                       'fingerprint': fingerprint(c['body'], paper.label_re),
                       'statement': dedent(c['body'], paper.label_re)})
    return paper, entries, claims, problems


def plain_title(title):
    # a title without commands, braces, a leading article or final punctuation
    t = re.sub(r'\\[A-Za-z]+\*?', ' ', title)
    t = re.sub(r'[${}~]', ' ', t).lower().strip().rstrip('.:;,').strip()
    t = re.sub(r'^(?:the|a|an)\s+', '', t)
    return ' '.join(t.split())


def described(title):
    # whether a proof's title says what it proves, beyond the word Proof
    if not title:
        return False
    rest = re.sub(r'^\s*Proof\b', '', title)
    return bool(re.sub(r'[\s.:~,;()]', '', rest))


def dedent(body, labels=LABEL_RE):
    lines = labels.sub('', strip_comments(body)).split('\n')
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    out = []
    for line in lines:
        if line.strip() or (out and out[-1].strip()):
            out.append(line.rstrip())
    return '\n'.join(out)


# --------------------------------------------------------------------------
# Output

def to_json(paper_dir, entries, claims, prose_proofs=()):
    return json.dumps({'paper': paper_dir.replace(os.sep, '/'),
                       'normaliser': NORMALISER,
                       'results': entries,
                       'claims_in_prose': claims,
                       'proofs_in_prose': list(prose_proofs)},
                      ensure_ascii=False, indent=1) + '\n'


def md_text(s):
    if s is None:
        return ''
    s = s.replace('|', '\\|')
    return f'`{s}`' if ('$' in s or '\\' in s) else s


def to_md(paper_dir, entries, claims, prose_proofs=()):
    """The ledger as Markdown; links are relative to PAPER/ledger/."""
    depth = len(paper_dir.replace(os.sep, '/').strip('/').split('/')) + 1
    up = '../' * depth
    title = {x['label']: x for x in entries}

    def ref(label, long=True):
        x = title[label]
        anchor = (x['id'] or label).lower()
        text = f"{x['name']} {x['number']}" if long else (x['id'] or label)
        return f"[{text}](#{anchor})"

    def where(f, a, b=None):
        span = f'{a}' if b is None or b == a else f'{a}–{b}'
        return f'[{f}:{span}](../{f}#L{a})'

    counts = {}
    classes = {}
    for x in entries:
        counts[x['name']] = counts.get(x['name'], 0) + 1
        if x['kind'] in RESULT_KINDS:
            classes[x['status_class']] = classes.get(x['status_class'], 0) + 1
    out = [f'# Results ledger of {paper_dir.replace(os.sep, "/")}', '',
           'Generated by `tex/ledger/ledger.py build` from the TeX sources: do not',
           'edit it by hand. Ids, check records and notes are kept in',
           '[keys.toml](keys.toml); `tex/ledger/README.md` explains the ledger.', '',
           f'{len(entries)} numbered environments: ' +
           ', '.join(f'{n} {k}' for k, n in sorted(counts.items())) + '.', '',
           'Status of the results (theorems, propositions, lemmas, corollaries, '
           'facts, laws, claims, conjectures): ' +
           ', '.join(f'{n} {k}' for k, n in sorted(classes.items())) + '.', '',
           'Results whose proof is not marked as a proof environment or a '
           '`\\paragraph{Proof of ...}`: ' +
           (', '.join(ref(x['label']) for x in entries
                      if x['kind'] in RESULT_KINDS and not x['proofs']) or 'none') + '.', '',
           '## Index', '',
           '| Id | Number | Title | Status | Lean | Place |',
           '|---|---|---|---|---|---|']
    for x in entries:
        name = f"{x['name']} {x['number']}"
        lean = str(len(x['lean'])) if x['lean'] else ''
        st = x['status_class'] if x['status_class'] != 'none' else ''
        out.append(f"| {ref(x['label'], False) if x['label'] else ''} | {name} | "
                   f"{md_text(x['title'])} | {st} | {lean} | "
                   f"{where(x['file'], x['line'])} |")
    out += ['', '## Entries', '']
    for x in entries:
        head = f"{x['id'] or 'no id'}: {x['name']} {x['number']}"
        if x['title']:
            head += f" ({x['title']})"
        out.append(f"### {head}")
        out.append('')
        anchor = x['id'] or x['label']
        if anchor:
            out.append(f'<a id="{anchor.lower()}"></a>')
            out.append('')
        sec = f"Section {x['section']}" + (f" ({x['section_title']})" if x['section_title'] else '')
        out.append(f"- Label `{x['label']}`; {where(x['file'], x['line'], x['end_line'])}; {sec}.")
        if x['proofs']:
            out.append('- Proofs: ' + ', '.join(where(p['file'], p['line'], p['end_line'])
                                               for p in x['proofs']) + '.')
        if x['status']:
            out.append(f"- Status: {x['status']}")
        if x['lean']:
            out.append('- Lean: ' + ', '.join(f"[`{d['name']}`]({up}{d['path']}#L{d['line']})"
                                             for d in x['lean']) + '.')
        if x['cites']:
            out.append('- Cites: ' + ', '.join(ref(c) for c in x['cites']) + '.')
        if x['cites_sections']:
            out.append('- Cites sections: ' + ', '.join(f'`{s}`' for s in x['cites_sections']) + '.')
        if x['cited_by']:
            out.append('- Cited by: ' + ', '.join(ref(c) for c in x['cited_by']) + '.')
        for c in x.get('checks', []):
            out.append(f"- Check: {c.get('record', '')} at {c.get('commit', '')}, "
                       f"{c.get('verdict', '')}; {c['standing']}.")
        if x.get('notes'):
            out.append(f"- Notes: {x['notes']}")
        fp = f"- Fingerprint `{x['fingerprint']}`"
        if x['proof_fingerprint']:
            fp += f", proofs `{x['proof_fingerprint']}`"
        out.append(fp + '.')
        out.append('')
        out.append('```latex')
        out.append(x['statement'].replace('```', '` ` `'))
        out.append('```')
        out.append('')
    if claims:
        out += ['## Claims in prose', '',
                'Paragraphs that carry a status comment but are not numbered. '
                'They have no id; their place is the paragraph above the comment.', '']
        for c in claims:
            sec = f"Section {c['section']}" + (f" ({c['section_title']})" if c['section_title'] else '')
            out.append(f"### {c['file']}:{c['line']}")
            out.append('')
            out.append(f"- {where(c['file'], c['line'], c['end_line'])}; {sec}.")
            out.append(f"- Status: {c['status']}")
            if c['lean']:
                out.append('- Lean: ' + ', '.join(f"[`{d['name']}`]({up}{d['path']}#L{d['line']})"
                                                 for d in c['lean']) + '.')
            out.append(f"- Fingerprint `{c['fingerprint']}`.")
            out.append('')
            out.append('```latex')
            out.append(c['statement'].replace('```', '` ` `'))
            out.append('```')
            out.append('')
    if prose_proofs:
        out += ['## Proofs of claims in prose', '',
                'Proofs whose title says what they prove, of a claim that is not a '
                'numbered environment.', '']
        for p in prose_proofs:
            cites = ', '.join(f'`{c}`' for c in p['cites'])
            out.append(f"- {md_text(p['title'])}: {where(p['file'], p['line'], p['end_line'])}"
                       + (f'; cites {cites}' if cites else '') + '.')
        out.append('')
    return '\n'.join(out)


def generate(root, paper_dir):
    keys_path = os.path.join(root, paper_dir, 'ledger', 'keys.toml')
    keys = read_keys(keys_path)
    lean = lean_index(root)
    paper, entries, claims, problems = ledger(root, paper_dir, keys, lean)
    return keys_path, keys, paper, entries, claims, problems, lean


def build(root, paper_dir):
    keys_path, keys, paper, entries, claims, problems, lean = generate(root, paper_dir)
    if keys['prefix'] is None:
        raise Problem(f'{keys_path} needs a line prefix = "..." for its ids')
    taken = [int(i.rsplit('-', 1)[1]) for i in keys['ids'] if i.startswith(keys['prefix'] + '-')]
    nxt = max(taken, default=0) + 1
    new = []
    for x in entries:
        if x['label'] and x['id'] is None:
            new.append((f"{keys['prefix']}-{nxt:03d}", x['label']))
            nxt += 1
    if new:
        append_keys(keys_path, keys['prefix'], new)
        keys_path, keys, paper, entries, claims, problems, lean = generate(root, paper_dir)
    out_dir = os.path.join(root, paper_dir, 'ledger')
    with open(os.path.join(out_dir, 'results.json'), 'w', encoding='utf-8') as fh:
        fh.write(to_json(paper_dir, entries, claims, paper.proofs_in_prose))
    with open(os.path.join(out_dir, 'results.md'), 'w', encoding='utf-8') as fh:
        fh.write(to_md(paper_dir, entries, claims, paper.proofs_in_prose))
    print(f'{len(entries)} entries, {len(claims)} claims in prose; '
          f'{len(new)} new ids; {len(problems)} problems')
    for p in problems:
        print('PROBLEM', p)
    return 1 if problems else 0


def check(root, paper_dir):
    keys_path, keys, paper, entries, claims, problems, lean = generate(root, paper_dir)
    out_dir = os.path.join(root, paper_dir, 'ledger')
    for x in entries:
        if x['label'] and x['id'] is None:
            problems.append(f"{x['name']} {x['number']} ({x['label']}) has no id: run build")
    for name, text in (('results.json', to_json(paper_dir, entries, claims, paper.proofs_in_prose)),
                       ('results.md', to_md(paper_dir, entries, claims, paper.proofs_in_prose))):
        p = os.path.join(out_dir, name)
        if not os.path.isfile(p) or open(p, encoding='utf-8').read() != text:
            problems.append(f'{paper_dir}/ledger/{name} is not what build writes: run build')
    print(f'{len(entries)} entries, {len(claims)} claims in prose; '
          f'{len(problems)} problems')
    for p in problems:
        print('PROBLEM', p)
    return 1 if problems else 0


def rests_on(root, paper_dir, wanted):
    keys_path, keys, paper, entries, claims, problems, lean = generate(root, paper_dir)
    by_label = {x['label']: x for x in entries if x['label']}
    by_id = {x['id']: x for x in entries if x['id']}
    start = []
    for w in wanted:
        x = by_id.get(w) or by_label.get(w)
        if x is None:
            print(f'unknown label or id {w}')
            return 1
        start.append(x['label'])
    seen = {s: None for s in start}
    queue = list(start)
    while queue:
        cur = queue.pop(0)
        for c in by_label[cur]['cited_by']:
            if c not in seen:
                seen[c] = cur
                queue.append(c)
    for lab, via in seen.items():
        if via is None:
            continue
        x = by_label[lab]
        print(f"{x['id']}\t{x['name']} {x['number']}\t{lab}\tvia {via}")
    return 0


def main(argv):
    if len(argv) < 2 or argv[0] not in ('build', 'check', 'rests-on'):
        print(__doc__)
        return 2
    root = os.getcwd()
    paper_dir = argv[1].rstrip('/')
    try:
        if argv[0] == 'build':
            return build(root, paper_dir)
        if argv[0] == 'check':
            return check(root, paper_dir)
        return rests_on(root, paper_dir, argv[2:])
    except Problem as e:
        print(f'ledger.py: {e}')
        return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
