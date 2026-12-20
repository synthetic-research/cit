# Licensing and rights

**Owner decision (18 December 2026):** license original research code under [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0) and original papers and exposition under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

**Rights-holder confirmation (18 December 2026):** the owner confirmed that Synthetic LLC holds the rights to the project's original code and exposition and authorised the licences for those materials only, explicitly excluding third-party material. The [repository licence notice](../../LICENSE.md) defines the effective scope. The separate review of third-party excerpts remains a research-release gate.

## Licence scope

| Artifact | Intended licence |
| --- | --- |
| Original Lean code, Python checks, build and CI tooling | Apache-2.0 |
| Original mathematical manuscript text, diagrams, exposition and accompanying documentation | CC BY 4.0 |
| PDFs and generated results ledgers | Original content under the same terms as their manuscript sources; other material retains its applicable rights |
| Quoted or adapted third-party material | Not relicensed by the project; its own terms and applicable rights or exceptions apply |
| Third-party software dependencies and any contributed or copied code | Retain their own applicable terms; confirm compatibility and attribution before redistribution |

Treat citations independently of copyright: cite the paper or software actually used. The repository citation names Rin Arakaki as author, with the repository hosted by Synthetic Research; individual research manuscripts retain their verified human authorship. Citation attribution is not a statement about legal copyright ownership.

## Initial provenance inventory

The repository contains two Lean packages; the core uses Lean alone, and the second package depends on Mathlib via its Lake configuration. The tree inspected before release preparation does not contain a separate vendored dependency directory. That does not prove every source file is original, or resolve redistribution terms for dependencies or adapted snippets.

Known areas requiring particular attention include:

- The primary-source readings in `docs/`, which discuss and sometimes quote Girard, Eng, Seiller and other authors.
- Paper I's `tex/structure/sections/s8-sources.tex` and the companion `tex/sources-note/`, whose sources intentionally include quotations from existing papers and theses.
- Adaptations of prior mathematical constructions (for example, `tex/resources/sections/s5-automaton.tex`); distinguish the project's original expression and formalisation from any reproduced material.
- The TeX bibliographies, source-audit notes, mathematical figures, external references and any copied or adapted code in all packages and checks.
- Contributions, including work predating the company's incorporation or made by another rights holder.

An initial repository tree and indexed-text search found these areas, not an exhaustive clearance of every quotation or source file. Do not take the absence of copyright headers as proof of ownership.

## Before the first scholarly release

1. Record the confirmed legal copyright holder and scope of the original material. Reassess any contributions or work whose ownership is unclear rather than assuming they are covered.
2. Identify third-party excerpts, figures, code and other material in the release snapshot. Preserve attribution, notices and applicable licences; obtain permission where needed, or omit/rewrite material not cleared for the intended distribution.
3. Preserve the exact scope in the repository licence notice, include the licence texts, and explicitly exclude third-party material outside that scope. Use clear SPDX identifiers and artifact-specific notices where needed.
4. Verify the licence notices and author attribution in the selected release, including its manuscript PDFs. Check journal and archive requirements before submission.
5. Record the approved scope and review evidence at the released commit in the [research-release record](research-release.md).

The licence notice applies to the original material in the snapshot bearing it. It does not retrospectively relicense all Git history or confer rights to material owned by others.
