# Papers

The four papers of *A Theory of Compositional Interaction*, Paper I's two companion documents, and the results ledger.

| Folder | Document |
| --- | --- |
| `structure/` | *A Theory of Compositional Interaction I: Structure* |
| `algebra/` | *A Theory of Compositional Interaction II: Algebra* |
| `logic/` | *A Theory of Compositional Interaction III: Logic* |
| `resources/` | *A Theory of Compositional Interaction IV: Resources* |
| `maximality-supplement/` | *Composition under Structural Maximality*, a supplement to Paper I |
| `sources-note/` | *Where the Sources' Statements Fail*, a companion note to Papers I and III |
| `ledger/` | the results ledger tool (`ledger/README.md`) |

## Building

Use TeX Live with LuaLaTeX, BibTeX, the LaTeX and TikZ packages, and TeX Gyre Pagella (including Pagella Math), Heros and Latin Modern fonts. From the repository root, build every manuscript in a clean temporary copy:

```sh
bash tex/build-papers.sh
```

The PDFs, commit and tool-version record, and checksums are in `tex/build/pdf/`; logs are in `tex/build/logs/`. The [Papers workflow](https://github.com/synthetic-research/transcendental-syntax/actions/workflows/papers.yaml) runs the same script on Ubuntu 24.04, records installed package versions and uploads the output as a temporary artifact. This records the build environment; it is not yet a bit-for-bit pinned TeX distribution.

Each document can also be built on its own, from its folder:

```sh
lualatex main
bibtex main
lualatex main
lualatex main
```

Building one document needs no other folder. The continuous build repeats LuaLaTeX until references and citations stabilize, up to eight passes after BibTeX; it fails on compilation errors or unresolved references or citations. It does not check the mathematical correctness of the papers.

## Computational checks

Each principal paper has its own checks and instructions: [Structure](structure/checks/README.md), [Algebra](algebra/checks/README.md), [Logic](logic/checks/README.md), [Resources](resources/checks/README.md). These experiments are separate evidence from Lean verification and informal proofs; consult their scope in the paper and check README. Their comprehensive release-oriented automation remains a follow-up.

## The ledger

Each paper's `ledger/` lists its numbered results with stable ids and the Lean declarations behind them. CI runs `python3 -I tex/ledger/ledger.py check tex/<paper>` for every paper with a ledger, and the ledger's own tests (`.github/workflows/ledger.yaml`). `ledger/README.md` explains the rest.

## History

Until December 2026 each paper lived on its own branch: `paper/structure`, `paper/algebra`, `paper/logic` and `paper/resources`. Those branches are kept, with their history, including the earlier manuscripts that are not on main. The tags `papers-before-main/structure`, `papers-before-main/algebra`, `papers-before-main/logic` and `papers-before-main/resources` mark the commits these folders were copied from.
