#!/usr/bin/env python3
"""Tests of ledger.py on a small paper written into a temporary folder.

Run from anywhere: python3 -I tex/ledger/test_ledger.py
"""
import contextlib
import importlib.util
import io
import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('ledger', os.path.join(HERE, 'ledger.py'))
ledger = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ledger)

MAIN = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{definition}[theorem]{Definition}
\newtheorem*{note}{Note}
\newenvironment{wrapper}{\begin{center}}{\end{center}}
\begin{document}
\section*{Introduction}
\section{One}\label{sec:one}
\begin{definition}[Thing]\label{def:thing}
A thing, for 50\% of cases. % a comment that cites \ref{nothing}
\end{definition}

\begin{lemma}[A {nested [bracket]} title]\label{lem:a}
See Definition~\ref{def:thing}.
\begin{enumerate}
\item first\label{item:a1}
\end{enumerate}
\end{lemma}
% status: Lean Foo.bar, with words
% and Foo.baz, at main 0000000

\begin{proof}
Uses \ref{def:thing} and Section~\ref{sec:one}.
\end{proof}

A claim in prose about every thing.
% status: by hand, proof in the paper

\input{part}
\appendix
\section{Proofs}
\paragraph{Proof of Theorem~\ref{thm:b}.}
By Lemma~\ref{lem:a}(\ref{item:a1}).
\begin{lemma}\label{lem:c}
An appendix lemma, by \lean{Foo.bar}.
\end{lemma}
% status: Lean
\end{document}
"""

PART = r"""\begin{theorem}\label{thm:b}
Rests on the lemma.
\end{theorem}
% status: by hand, proof in the paper
\begin{note}Not numbered.\end{note}
"""

# label macros, proof headings and proofs of claims in prose
MAIN_Q = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newcommand{\itemlabel}[1]{%
  \label{#1}}
\begin{document}
\section{Two}
\begin{lemma}\label{lem:items}
\begin{enumerate}
\item \itemlabel{item:x}First.
\end{enumerate}
\end{lemma}
% status: by hand, proof in the paper
\begin{theorem}\label{thm:uses}
By Lemma~\ref{item:x}.
\end{theorem}
% status: by hand, proof in the paper
\paragraph{Proofs by hand.} Words.
\paragraph{Proof nets are uniform.} More words.
\begin{lemma}[Second step]\label{lem:second}
Another lemma.
\end{lemma}
% status: by hand, proof in the paper
\begin{lemma}[Third step]\label{lem:third}
A third lemma.
\end{lemma}
% status: by hand, proof in the paper
\appendix
\section{Proofs}
\paragraph{Theorem~\ref{thm:uses} in full.} The proof by reference.
\paragraph{The second step.} The proof by title.
\paragraph{Third step.}\label{app:third}
\begin{proof}[Proof of Lemma~\ref{lem:third}]
The proof environment.
\end{proof}
\input{app}
\end{document}
"""

APP_Q = r"""\begin{proof}[The axioms]
They hold by Lemma~\ref{lem:items}.
\end{proof}
"""

# a subsubsection titled Proof is a proof that runs to the next subsubsection
MAIN_S = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\begin{document}
\section{Three}
\begin{lemma}\label{lem:base}
A base lemma.
\end{lemma}
% status: by hand, proof in the paper
\begin{theorem}\label{thm:main}
The main theorem.
\end{theorem}
% status: by hand, proof in the paper
\begin{theorem}\label{thm:other}
Another theorem.
\end{theorem}
% status: by hand, proof in the paper
\appendix
\section{Proofs}
\subsubsection{Proof of Theorem~\ref{thm:main}}\label{app:main}
\paragraph{First step.} By Lemma~\ref{lem:base}.
\begin{lemma}\label{lem:inner}
An inner lemma.
\end{lemma}
% status: by hand, proof in the paper
\begin{proof}
Short.
\end{proof}
\paragraph{Second step.} By Lemma~\ref{lem:inner}.
\subsubsection{Proofs by hand}
Words.
\paragraph{Proof of Theorem~\ref{thm:other}.} By Theorem~\ref{thm:main}.
\subsubsection{Remarks}
A remark that cites Lemma~\ref{lem:inner}.
\end{document}
"""

# a declaration of the second package in the namespace of the core, and one outside it
PACKAGE_LEAN = """namespace TranscendentalSyntax.Graphs
theorem qux : True := trivial
end TranscendentalSyntax.Graphs

namespace Contraction
theorem quux : True := trivial
theorem _root_.TranscendentalSyntax.Graphs.Multigraph.corge : True := trivial
end Contraction
"""

MAIN_G = r"""\documentclass{article}
\newtheorem{lemma}{Lemma}[section]
\begin{document}
\section{Four}
\begin{lemma}\label{lem:g}
A lemma of the second package.
\end{lemma}
% status: Lean TranscendentalSyntax.Graphs.qux and Graphs.qux, and Contraction.quux, and
% TranscendentalSyntax.Graphs.Multigraph.corge
\end{document}
"""

# the section of a claim in prose is the last heading before it in document order,
# also when the heading is in the file that inputs the claim's file, or in a file
# input above the claim, and when the main file has a heading after its inputs;
# a claim at the very top of a file has the section of the heading above its input
MAIN_R = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\begin{document}
\section{Body}
\input{top}
\input{body}

After the input, a claim in the main file.
% status: by hand, proof in the paper

\appendix
\section{Proofs}

A claim in the appendix of the main file.
% status: by hand, proof in the paper

\input{atop}
\input{app}
\end{document}
"""

BODY_R = r"""\subsection{Part}

A claim in a file of the body.
% status: by hand, proof in the paper
"""

TOP_R = r"""A claim at the very top of a file of the body.
% status: by hand, proof in the paper
"""

ATOP_R = r"""A claim at the very top of a file of the appendix.
% status: by hand, proof in the paper
"""

APP_R = r"""\section{More}

A claim in a file of the appendix.
% status: by hand, proof in the paper
"""

# a claim in prose takes the list or the display that ends it, with the lines that
# lead into it, as in Paper II (a paragraph with a list that holds a display) and
# Paper IV (a lead-in and a display); the end of a proof ends the paragraph above
MAIN_D = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\newenvironment{leftdisplay}{\[}{\]}
\begin{document}
\section{Five}

\paragraph{Counts and weights.}\label{prop:counts}
Let $\eta$ keep the identity classes. Then:
\begin{enumerate}
\item $\eta$ is an algebra homomorphism.
\item For a programme $X$,
  \begin{leftdisplay}
  \eta Z(X) - \mu(X) = \sum_j c_j.
  \end{leftdisplay}

\item If moreover $X$ has weights $1$, the difference has
  nonnegative coefficients.
\end{enumerate}
% status: by hand, proof in the paper
So the cycle index carries the counts.

When are finitely many tests enough? Take a sequent with $n$ atoms. So
\begin{leftdisplay}
t \le 3n + 9.
\end{leftdisplay}
% status: cited, [III] Corollary "Finite tests"
This does not contradict the theorem.
\begin{theorem}\label{thm:d}
A theorem.
\end{theorem}
% status: by hand, proof in the paper
\begin{proof}
A proof.
\end{proof}
After the proof, a claim.
% status: by hand, proof in the paper
\end{document}
"""

# a line counts by its unmatched tags: a display that begins and ends on one line
# inside the paragraph, a list that ends after text on its line, and a one-line
# display just above the status comment all belong to the claim, with the lead-in
MAIN_E = r"""\documentclass{article}
\newenvironment{leftdisplay}{\[}{\]}
\begin{document}
\section{Six}

A lead-in line before a display,
\begin{leftdisplay} x = y \end{leftdisplay}
and the last line of the claim.
% status: by hand, proof in the paper

Then:
\begin{enumerate}
\item first.
\item last.\end{enumerate}
% status: by hand, proof in the paper

A lead-in for a display that ends the claim:
\begin{leftdisplay} a = b \end{leftdisplay}
% status: by hand, proof in the paper
\end{document}
"""

# a proof on one line still ends the paragraph above a status comment: its begin
# and end cancel on the line, but the end of a proof ends the paragraph first
MAIN_F = r"""\documentclass{article}
\newtheorem{theorem}{Theorem}[section]
\begin{document}
\section{Seven}

\begin{theorem}\label{thm:f}
A theorem.
\end{theorem}
% status: by hand, proof in the paper
\begin{proof}A proof.\end{proof}
After the one-line proof, a claim.
% status: by hand, proof in the paper
\end{document}
"""

LEAN = """namespace TranscendentalSyntax
namespace Foo
theorem bar : True := trivial
/- theorem hidden : True := trivial -/
def baz := 1
end Foo
end TranscendentalSyntax
"""


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as fh:
        fh.write(text)


def run(*argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = ledger.main(list(argv))
    return code, out.getvalue()


def main():
    failures = []

    def expect(cond, what):
        if not cond:
            failures.append(what)

    old = os.getcwd()
    with tempfile.TemporaryDirectory() as root:
        os.chdir(root)
        try:
            write('tex/p/main.tex', MAIN)
            write('tex/p/part.tex', PART)
            write('tex/p/ledger/keys.toml', 'prefix = "T"\n')
            write('transcendental-syntax/TranscendentalSyntax/Foo.lean', LEAN)
            code, out = run('build', 'tex/p')
            expect(code == 0, f'build fails: {out}')
            data = json.load(open('tex/p/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect([x['label'] for x in data['results']] ==
                   ['def:thing', 'lem:a', 'thm:b', 'lem:c'], 'order or labels')
            expect([res[k]['number'] for k in ('def:thing', 'lem:a', 'thm:b', 'lem:c')] ==
                   ['1.1', '1.2', '1.3', 'A.1'], 'numbers')
            expect([res[k]['id'] for k in ('def:thing', 'lem:a', 'thm:b', 'lem:c')] ==
                   ['T-001', 'T-002', 'T-003', 'T-004'], 'ids')
            expect(res['lem:a']['title'] == 'A {nested [bracket]} title', 'title')
            expect(res['lem:a']['status_class'] == 'Lean', 'status class')
            expect([d['name'] for d in res['lem:a']['lean']] == ['Foo.bar', 'Foo.baz'],
                   'Lean names from the status comment')
            expect([d['name'] for d in res['lem:c']['lean']] == ['Foo.bar'],
                   'Lean names from \\lean')
            expect(res['lem:a']['cites'] == ['def:thing'], 'cites of the lemma')
            expect(res['lem:a']['cites_sections'] == ['sec:one'], 'cited sections')
            expect(res['thm:b']['cites'] == ['lem:a'], 'cites through an item label')
            expect(res['thm:b']['proofs'] and res['thm:b']['proofs'][0]['line'] == 33,
                   'paragraph proof')
            expect(res['def:thing']['cited_by'] == ['lem:a'], 'cited by')
            expect(res['def:thing']['statement'] == 'A thing, for 50\\% of cases.',
                   'statement without comment')
            expect(len(data['claims_in_prose']) == 1 and
                   data['claims_in_prose'][0]['status_class'] == 'by hand', 'prose claim')
            code, out = run('check', 'tex/p')
            expect(code == 0, f'check fails after build: {out}')
            code, out = run('rests-on', 'tex/p', 'def:thing')
            expect(code == 0 and 'lem:a' in out and 'thm:b' in out, f'rests-on: {out}')

            # a changed statement makes the generated files stale
            write('tex/p/part.tex', PART.replace('Rests on', 'Still rests on'))
            code, out = run('check', 'tex/p')
            expect(code == 1 and 'run build' in out, 'stale files pass')
            code, out = run('build', 'tex/p')
            expect(code == 0, 'rebuild')

            # a check record keeps its standing while nothing changes
            fp = res['def:thing']['fingerprint']
            keys = open('tex/p/ledger/keys.toml', encoding='utf-8').read()
            keys = keys.replace('[T-001]\nlabel = "def:thing"\n',
                                '[T-001]\nlabel = "def:thing"\nchecks = [{record = "r1", '
                                f'commit = "c1", fingerprint = "{fp}", verdict = "correct"}}]\n')
            write('tex/p/ledger/keys.toml', keys)
            run('build', 'tex/p')
            data = json.load(open('tex/p/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect(res['def:thing']['checks'][0]['standing'] == 'no known change', 'standing')
            write('tex/p/main.tex', MAIN.replace('A thing,', 'A thing that differs,'))
            run('build', 'tex/p')
            data = json.load(open('tex/p/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect(res['def:thing']['checks'][0]['standing'] == 'needs reassessment',
                   'standing after a change')

            # a renamed label must be followed in keys.toml
            write('tex/p/main.tex', MAIN.replace('lem:a', 'lem:renamed'))
            code, out = run('check', 'tex/p')
            expect(code == 1 and 'T-002 names label lem:a' in out, 'renamed label passes')

            # an undeclared Lean name fails
            write('tex/p/main.tex', MAIN.replace('Foo.baz', 'Foo.missing'))
            code, out = run('build', 'tex/p')
            expect(code == 1 and 'Foo.missing' in out, 'undeclared Lean name passes')

            # a label macro defines labels; headings that start with Proof are not
            # proofs; a titled proof of a claim in prose is listed
            write('tex/q/main.tex', MAIN_Q)
            write('tex/q/app.tex', APP_Q)
            write('tex/q/ledger/keys.toml', 'prefix = "Q"\n')
            code, out = run('build', 'tex/q')
            expect(code == 0, f'build of the second paper fails: {out}')
            data = json.load(open('tex/q/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect(res['thm:uses']['cites'] == ['lem:items'], 'cites through a label macro')
            expect('itemlabel' not in res['lem:items']['statement'], 'label macro in the statement')
            expect([q['line'] for q in res['thm:uses']['proofs']] == [30],
                   'a heading that starts with Proof, or a heading by reference')
            expect([q['line'] for q in res['lem:second']['proofs']] == [31], 'a heading by title')
            expect([q['line'] for q in res['lem:third']['proofs']] == [33],
                   'a heading that leads into a proof environment')
            expect([(x['title'], x['file'], x['cites']) for x in data['proofs_in_prose']] ==
                   [('The axioms', 'app.tex', ['lem:items'])], 'proof of a claim in prose')
            write('tex/q/app.tex', APP_Q + '\\begin{proof}\nNo title.\n\\end{proof}\n')
            code, out = run('build', 'tex/q')
            expect(code == 1 and 'app.tex:4: proof of nothing' in out, f'untitled proof: {out}')

            # a subsubsection titled Proof is a proof up to the next subsubsection,
            # with its paragraphs, lemmas and proof environments; it ends a
            # paragraph proof before it; a heading that only starts with Proof
            # is not a proof
            write('tex/s/main.tex', MAIN_S)
            write('tex/s/ledger/keys.toml', 'prefix = "S"\n')
            code, out = run('build', 'tex/s')
            expect(code == 0, f'build with subsubsection proofs fails: {out}')
            data = json.load(open('tex/s/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect([(q['line'], q['end_line']) for q in res['thm:main']['proofs']] ==
                   [(20, 29)], 'subsubsection proof')
            expect(sorted(res['thm:main']['cites']) == ['lem:base', 'lem:inner'],
                   'cites from a subsubsection proof')
            expect([(q['line'], q['end_line']) for q in res['lem:inner']['proofs']] ==
                   [(26, 28)], 'proof environment inside a subsubsection proof')
            expect([(q['line'], q['end_line']) for q in res['thm:other']['proofs']] ==
                   [(32, 32)], 'a subsubsection ends a paragraph proof')
            expect(res['thm:other']['cites'] == ['thm:main'],
                   'no cites from after the paragraph proof')
            expect(not data['proofs_in_prose'], 'a heading that starts with Proofs')

            # in the second package too, a name in the namespace TranscendentalSyntax is found
            # with or without the prefix, and listed without it; a name declared with _root_ is
            # read outside the namespaces around it
            write('transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Graphs/Qux.lean',
                  PACKAGE_LEAN)
            write('tex/g/main.tex', MAIN_G)
            write('tex/g/ledger/keys.toml', 'prefix = "G"\n')
            code, out = run('build', 'tex/g')
            expect(code == 0, f'build with names of the second package fails: {out}')
            data = json.load(open('tex/g/ledger/results.json', encoding='utf-8'))
            res = {x['label']: x for x in data['results']}
            expect([(d['name'], d['path']) for d in res['lem:g']['lean']] ==
                   [('Graphs.qux', 'transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/'
                     'Graphs/Qux.lean'),
                    ('Contraction.quux', 'transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/'
                     'Graphs/Qux.lean'),
                    ('Graphs.Multigraph.corge', 'transcendental-syntax-mathlib/'
                     'TranscendentalSyntaxMathlib/Graphs/Qux.lean')],
                   f'names of the second package: {res["lem:g"]["lean"]}')

            # the section of a claim in prose follows document order
            write('tex/r/main.tex', MAIN_R)
            write('tex/r/top.tex', TOP_R)
            write('tex/r/body.tex', BODY_R)
            write('tex/r/atop.tex', ATOP_R)
            write('tex/r/app.tex', APP_R)
            write('tex/r/ledger/keys.toml', 'prefix = "R"\n')
            code, out = run('build', 'tex/r')
            expect(code == 0, f'build with claims in prose in input files fails: {out}')
            data = json.load(open('tex/r/ledger/results.json', encoding='utf-8'))
            expect(sorted((c['file'], c['section']) for c in data['claims_in_prose']) ==
                   [('app.tex', 'B'), ('atop.tex', 'A'), ('body.tex', '1.1'),
                    ('main.tex', '1.1'), ('main.tex', 'A'), ('top.tex', '1')],
                   f'sections of claims in prose: {data["claims_in_prose"]}')

            # a claim in prose takes the list or the display that ends it, with its
            # lead-in, so that a change to the list or the display makes the
            # generated files stale
            write('tex/d/main.tex', MAIN_D)
            write('tex/d/ledger/keys.toml', 'prefix = "D"\n')
            code, out = run('build', 'tex/d')
            expect(code == 0, f'build with lists and displays in claims fails: {out}')
            data = json.load(open('tex/d/ledger/results.json', encoding='utf-8'))
            claims = data['claims_in_prose']
            expect([(c['line'], c['end_line']) for c in claims] == [(7, 18), (22, 25), (35, 35)],
                   f'extent of claims in prose: {claims}')
            expect(len(claims) == 3 and 'Then:' in claims[0]['statement']
                   and 'nonnegative coefficients' in claims[0]['statement'],
                   'a list with its lead-in')
            expect(len(claims) == 3 and 'finitely many tests' in claims[1]['statement']
                   and '3n + 9' in claims[1]['statement'], 'a display with its lead-in')
            expect(len(claims) == 3 and claims[2]['statement'] == 'After the proof, a claim.',
                   'the end of a proof ends the paragraph')
            for was, now in (('nonnegative', 'nonpositive'), ('3n + 9', '3n + 8')):
                write('tex/d/main.tex', MAIN_D.replace(was, now))
                code, out = run('check', 'tex/d')
                expect(code == 1 and 'run build' in out, f'a change of {was} to {now} passes')
            write('tex/d/main.tex', MAIN_D)
            code, out = run('check', 'tex/d')
            expect(code == 0, f'check fails once the changes are undone: {out}')

            # a status comment just after the end of a proof has no claim above it: the
            # interval of its claim would end before it starts, and the build fails
            write('tex/d/main.tex', MAIN_D.replace('After the proof, a claim.\n', ''))
            code, out = run('build', 'tex/d')
            expect(code == 1 and 'main.tex:35: status comment just after the begin or the end '
                   'of an environment, with no claim in prose above it' in out,
                   f'a status comment with a reversed interval passes: {out}')

            # a claim in prose that holds only a label has an empty statement, and fails
            write('tex/d/main.tex', MAIN_D.replace('After the proof, a claim.\n',
                                                   '\\label{rem:empty}\n'))
            code, out = run('build', 'tex/d')
            expect(code == 1 and 'main.tex:36: status comment whose claim in prose is empty'
                   in out, f'a claim with an empty statement passes: {out}')

            # a line counts by its unmatched tags, so that a one-line display, an end after
            # text and a one-line display just above the status comment stay in the claim
            write('tex/e/main.tex', MAIN_E)
            write('tex/e/ledger/keys.toml', 'prefix = "E"\n')
            code, out = run('build', 'tex/e')
            expect(code == 0, f'build with environments on one line fails: {out}')
            data = json.load(open('tex/e/ledger/results.json', encoding='utf-8'))
            claims = data['claims_in_prose']
            expect([(c['line'], c['end_line']) for c in claims] == [(6, 8), (11, 14), (17, 18)],
                   f'extent of claims with environments on one line: {claims}')
            expect(len(claims) == 3 and 'lead-in line' in claims[0]['statement']
                   and 'x = y' in claims[0]['statement'], 'a one-line display inside the claim')
            expect(len(claims) == 3 and 'Then:' in claims[1]['statement']
                   and 'last.' in claims[1]['statement'], 'a list that ends after text')
            expect(len(claims) == 3 and 'A lead-in for a display' in claims[2]['statement']
                   and 'a = b' in claims[2]['statement'], 'a one-line display above the status')
            for was, now in (('x = y', 'x = z'), ('Then:', 'Thus:'), ('a = b', 'a = c')):
                write('tex/e/main.tex', MAIN_E.replace(was, now))
                code, out = run('check', 'tex/e')
                expect(code == 1 and 'run build' in out, f'a change of {was} to {now} passes')

            # a proof on one line ends the paragraph: a claim just after it holds only its
            # own line, and a status comment just after it has no claim above it
            write('tex/f/main.tex', MAIN_F)
            write('tex/f/ledger/keys.toml', 'prefix = "F"\n')
            code, out = run('build', 'tex/f')
            expect(code == 0, f'build with a proof on one line fails: {out}')
            data = json.load(open('tex/f/ledger/results.json', encoding='utf-8'))
            claims = data['claims_in_prose']
            expect([(c['line'], c['end_line']) for c in claims] == [(11, 11)],
                   f'extent of a claim just after a proof on one line: {claims}')
            expect(len(claims) == 1
                   and claims[0]['statement'] == 'After the one-line proof, a claim.',
                   f'a claim just after a proof on one line takes in the proof: {claims}')
            write('tex/f/main.tex', MAIN_F.replace('After the one-line proof, a claim.\n', ''))
            code, out = run('build', 'tex/f')
            expect(code == 1 and 'main.tex:11: status comment just after the begin or the end '
                   'of an environment, with no claim in prose above it' in out,
                   f'a status comment just after a proof on one line passes: {out}')

            # a result without a status comment fails
            write('tex/p/main.tex', MAIN)
            write('tex/p/part.tex', PART.replace('% status: by hand, proof in the paper\n', ''))
            code, out = run('build', 'tex/p')
            expect(code == 1 and 'has no status comment' in out, 'missing status passes')
        finally:
            os.chdir(old)
    for f in failures:
        print('FAIL', f)
    print(f'{len(failures)} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
