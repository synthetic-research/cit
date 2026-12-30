# Papers

The four working manuscripts of *A Theory of Compositional Interaction* and their four companion manuscripts. See the [research overview](../README.md) for the mathematical questions and the [citation instructions](../README.md#citation).

| Manuscript | Source |
| --- | --- |
| *A Theory of Compositional Interaction I: Structure* | [structure/](structure/) |
| *A Theory of Compositional Interaction II: Algebra* | [algebra/](algebra/) |
| *A Theory of Compositional Interaction III: Logic* | [logic/](logic/) |
| *A Theory of Compositional Interaction IV: Resources* | [resources/](resources/) |
| *Structure: The Record* | [structure-record/](structure-record/) |
| *Composition under Structural Maximality* | [maximality-supplement/](maximality-supplement/) |
| *Counts Summed over Degrees* | [summed-counts-supplement/](summed-counts-supplement/) |
| *Where Eng and Seiller's Statements Fail* | [sources-note/](sources-note/) |

Approved versioned PDFs will be available in [Releases](https://github.com/synthetic-research/transcendental-syntax/releases). No approved research release is available yet.

## Building

Use TeX Live with LuaLaTeX, BibTeX, the LaTeX and TikZ packages, and TeX Gyre Pagella (including Pagella Math), Heros and Latin Modern fonts. On Ubuntu 26.04, install the dependencies with:

```sh
sudo apt update
sudo apt install --no-install-recommends texlive-luatex texlive-latex-extra texlive-pictures texlive-fonts-recommended tex-gyre fonts-texgyre fonts-texgyre-math lmodern
```

From the repository root, build every manuscript in a clean temporary copy:

```sh
bash tex/build-papers.sh
```

The PDFs, commit and tool-version record, and checksums are in `tex/build/pdf/`; logs are in `tex/build/logs/`. The [Papers workflow](https://github.com/synthetic-research/transcendental-syntax/actions/workflows/papers.yaml) runs the same script on Ubuntu 26.04, records installed package versions and uploads temporary CI previews. These artifacts may require GitHub sign-in and expire after 30 days; use versioned releases for scholarly citations. This records the build environment; it is not yet a bit-for-bit pinned TeX distribution.

Each document can also be built on its own, from its folder:

```sh
lualatex -no-shell-escape main
bibtex main
lualatex -no-shell-escape main
lualatex -no-shell-escape main
```

Repeat LuaLaTeX as needed until the references and citations stabilise. The continuous build repeats LuaLaTeX up to eight times after BibTeX and fails on compilation errors or unresolved references or citations. It does not check the mathematical correctness of the papers.

## Computational checks

Each principal paper has its own checks and instructions: [Structure](structure/checks/README.md), [Algebra](algebra/checks/README.md), [Logic](logic/checks/README.md), [Resources](resources/checks/README.md). These experiments are separate evidence from Lean verification and informal proofs; consult their scope in the paper and check README. Their comprehensive release-oriented automation remains a follow-up.
