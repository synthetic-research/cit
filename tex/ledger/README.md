# Results ledger

Each paper keeps a ledger of its numbered environments, so that nobody has
to scan the paper to find a result, its proof, its status or the Lean
declarations behind it. The ledger of the paper in `tex/<paper>/` is the
folder `tex/<paper>/ledger/`:

- `keys.toml`, kept by hand: the permanent id of each result, with the
  records of the checks it has had and any notes;
- `results.json` and `results.md`, generated from the TeX sources by
  `ledger.py`: never edit them by hand.

## Commands

From the root of the repository:

```sh
python3 -I tex/ledger/ledger.py build tex/structure
python3 -I tex/ledger/ledger.py check tex/structure
python3 -I tex/ledger/ledger.py rests-on tex/structure thm:full-weights STR-118
python3 -I tex/ledger/test_ledger.py
```

`build` gives an id to every labelled numbered environment that has none,
appends it to `keys.toml`, and writes the two generated files. `check`
writes nothing; it fails when a check below fails or when the generated
files differ from what `build` would write. `rests-on` lists the results
that cite the given results (by label or id), directly or through other
results, each with the result it cites on the way. Run `build` after every
change to the paper and commit its output with the change; continuous
integration runs `check` on every paper that has a `ledger/keys.toml`.

## What an entry holds

For every numbered environment (theorem, proposition, lemma, corollary,
fact, law, claim, conjecture, definition, example, question, remark, and
any other kind that the preamble declares with `\newtheorem`):

- `id`, from `keys.toml`;
- `kind`, `name`, `number` (computed as LaTeX numbers it, appendix letters
  included), `title` (the optional argument) and `label`;
- `file`, `line` and `end_line`, relative to the paper's folder, and the
  `section` with its title;
- `statement`: the body, with comments and labels removed;
- `status` and `status_class`: the status comment, below;
- `lean`: the Lean declarations that the status comment names, or that the
  statement or a proof names with `\lean{...}`, each with its file and line
  in this checkout;
- `proofs`: every `proof` environment and every paragraph proof whose title
  cites the result, or, for a proof without such a title, the numbered
  environment just above it in the same file. A paragraph proof is a
  `\paragraph` whose title
  - is "Proof", or starts with "Proof of", "Proof that" or "Proof for";
  - starts with a reference to a numbered environment, as in
    "Lemma~\ref{flows:overlay} (Overlay).";
  - or, in an appendix, equals the title of exactly one result, up to a
    leading article and final punctuation: "The flow order." proves the
    theorem titled "The flow order".

  A heading of the last two kinds that leads straight into a `proof`
  environment is not a proof itself; the environment is. Other headings,
  such as "Proofs by hand.", are prose;
- `cites`: the results whose labels (or labels inside them, such as items)
  the statement or a proof cites with `\ref`, `\eqref`, `\cref` and the like.
  Labels are set by `\label`, or by a command of one argument that the
  paper defines with `\label{#1}` in its body, such as an item label;
  `cites_sections`, the sections cited; `cited_by`, the converse of `cites`;
- `fingerprint` and `proof_fingerprint`: hashes of the statement and of its
  proofs, with comments, labels and spacing removed (normaliser version 1);
- `checks` and `notes`, from `keys.toml`.

Paragraphs that carry a status comment without being numbered are listed
apart, as claims in prose, with no id. A claim in prose is the paragraph
just above its status comment. An environment that ends inside the
paragraph, such as a display or a list, belongs to it whole, with the lines
that lead into it, so that the fingerprint changes with the display or the
list. The paragraph starts after a blank line, a comment, the `\begin` of an
environment around it, or the `\end` of a numbered environment, of a proof
or of the document. Each line counts by its unmatched tags, with comments
removed, so that an environment on one line belongs to the paragraph too;
but the `\end` of a numbered environment, of a proof or of the document is
looked for first, so that a proof on one line still ends the paragraph.
The section of a claim in prose is that of the last heading before it in
document order, following `\input`: the heading may be in the file that
inputs the claim's file, or in a file input above the claim, so that a claim
at the very top of a file has the section of the heading above the `\input`
of that file. Proofs that belong to no numbered environment, but whose title
says what they prove (such as "Proof that the functor is faithful"), are
listed as proofs of claims in prose, with their place and citations.

## Status comments

The line just after `\end{<environment>}`, or just after a paragraph, may
start a status comment, which runs on over the comment lines that follow:

```latex
\end{theorem}
% status: partly Lean: (1) Staging.sameResolvents_preExecution, at main
% 8438f77d; (2) by hand, proof in the paper
```

Its first words give `status_class`: `Lean`, `partly Lean`, `by hand`,
`cited`, `open`, or `other`; `none` when there is no comment. Every theorem,
proposition, lemma, corollary, fact, law, claim and conjecture needs one.
Any dotted name that starts with a capital letter, such as
`Staging.sameResolvents_preExecution`, is read as a Lean declaration and
must exist in `transcendental-syntax/TranscendentalSyntax/` or in
`transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/`. In both, a name in the namespace
`TranscendentalSyntax` may be written without the prefix `TranscendentalSyntax.`, and the ledger
lists it without it. A declaration whose name starts with `_root_.` is read with the rest of that
name, outside the namespaces around it.

A status comment therefore gives the current names of its declarations, as `check`
requires. The commit after "at main" records where the result was proved: a later
rename changes the name in the comment and keeps the commit, so at that commit the
declaration may have an older name.

## Ids and check records

Ids are the paper's prefix and a number, such as `STR-120`. They are never
renumbered or reused, and a result keeps its id when it moves or changes
number. `keys.toml` starts with the prefix and has a table per id:

```toml
prefix = "STR"

[STR-120]
label = "thm:full-weights"
checks = [
  { record = "<issue and comment of the check>", commit = "<commit checked>", verdict = "correct", fingerprint = "<statement's fingerprint then>", proof_fingerprint = "<proofs' fingerprint then>" },
]
notes = "Free text."
```

- When a label changes, change it here too: `check` fails until the id
  names a label of the paper again.
- When a result is removed, keep its table and add `retired = "<why>"`.
- A check record names where the check is written (`record`), the commit
  checked, the verdict, and the two fingerprints at that commit. The ledger
  marks the record `no known change` while both fingerprints are unchanged,
  and `needs reassessment` once either differs. Equal fingerprints do not
  show that the check still holds: a result can change through what it
  cites, so look at `cites` too.

## Checks

`build` and `check` fail when:

- a numbered environment has no label, or a label is defined twice;
- a result of the kinds above has no status comment;
- a status comment follows neither a numbered environment nor a paragraph;
- a status comment just after the `\begin` or the `\end` of an environment
  has no claim in prose above it;
- a claim in prose is empty: its paragraph holds only labels and comments;
- a Lean name in a status comment or in `\lean{...}` is not declared;
- a numbered environment cites a label that the paper does not define;
- a proof follows no numbered environment in its file, and its title neither
  cites one nor says what it proves;
- an id of `keys.toml` names a label that no numbered environment has, or
  two ids name one label;

and `check` also fails when a labelled environment has no id, or when the
generated files are stale.

## What the ledger does not see

- Proofs written as plain paragraphs after a result, without a `proof`
  environment or a `\paragraph{Proof of ...}`; `results.md` lists the
  results with no proof found, so that these can be marked.
- Citations written in words, such as a result of a companion paper, and
  dependencies that no `\ref` records.
- Whether a cited result is used in an essential way: `cites` records every
  reference in a statement or proof.
