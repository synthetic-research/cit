# Transcendental Syntax

A research programme by Rin Arakaki, hosted by Synthetic Research, on the structure, algebra, logic and resources of compositional interaction. It develops the tradition of Jean-Yves Girard's transcendental syntax and the stellar resolution calculus of Eng and Seiller.

## The mathematical question

What must execution retain in order to compose, and what can a context observe about the result?

In stellar resolution, a programme is a family of clauses. Interactions link complementary literals and solve the equations of these links. Execution collects the accepted interactions. Executing a programme in stages and retaining only its residual clauses can lose information about obligations, eligibility and symmetries.

Our approach is to identify the information that makes execution compositional, derive its weighted algebra, and use contextual observation to study logical types, proofs and the cost of testing. Stellar resolution is the running example of a more general framework of contraction systems.

## A Theory of Compositional Interaction

The four manuscripts develop the theory from execution to logic and resources:

| Paper | Mathematical content |
| --- | --- |
| [I. Structure](tex/structure/) | Information loss under plain staging; structural conditions for enriched staging; what contexts can distinguish through residuals, weights and counts. |
| [II. Algebra](tex/algebra/) | A weighted execution formula using an exponential of a contraction operator, projection and logarithm; its axiom-dependent composition laws and relation to Wick's theorem and geometry of interaction. |
| [III. Logic](tex/logic/) | Types defined by points and tests; conditions under which uniform points correspond to multiplicative linear logic proof nets; exponential structure and its limitations. |
| [IV. Resources](tex/resources/) | Observational rank, decision complexity of restricted balanced programmes, and the number of tests needed to define types. |

Companion manuscripts address [composition under structural maximality](tex/maximality-supplement/) and [the scope of particular statements in the stellar resolution literature](tex/sources-note/). See also [readings of the primary sources](docs/README.md#readings-of-the-sources).

**Status:** these are working manuscripts, not announced research releases or independently refereed publications. The subjects above describe the results studied in the drafts; their precise statements, hypotheses and proof status are in the papers.

A versioned research release is not yet available. Approved editions will be made available as PDFs in [Releases](https://github.com/synthetic-research/transcendental-syntax/releases). For the current working manuscripts, see the [TeX sources and build instructions](tex/README.md).

## Formalisation and reproducibility

The mathematical library is written in Lean 4. Its two Lake packages are separated by software dependencies; the modules are organised by mathematical objects and dependencies.

| Library | Scope |
| --- | --- |
| [Core Lean library](transcendental-syntax/README.md) | Terms, interactions and unification, execution and staging, concrete models and source correspondence; no external mathematical package. |
| [Mathlib-dependent library](transcendental-syntax-mathlib/README.md) | Contraction systems, weighted execution, observation, types, algebra and concrete models. |

The package READMEs describe what is formalised, the scope of the formal statements and how to reproduce the builds using the specified Lean toolchains. See also the [paper-specific computational checks](tex/README.md#computational-checks).

A Lean theorem establishes its own formal statement under its stated assumptions; correspondence with an informal theorem in a paper must be checked. Computational experiments provide separate, scoped evidence. Not every result in the manuscripts is formalised.

## Contributing and licensing

Mathematical critiques, corrections, counterexamples and related literature are welcome. See [Contributing](CONTRIBUTING.md).

Original research software is licensed under Apache-2.0 and original papers and exposition under CC BY 4.0. Copyright © 2026 Synthetic LLC. Third-party material is excluded; see the [licence notice](LICENSE.md) for the exact scope and terms.

[Maintainer documentation](docs/maintainers/README.md).

## Citation

**Mathematical results.** Cite the relevant paper under the authors and full title given in that manuscript. Prefer its published article or versioned preprint, if available. To cite a working draft, identify the exact version (commit SHA or release tag), year, and permalink to the manuscript. Refer to a theorem, section or page in that version when relevant.

For example, a working-draft citation template:

```bibtex
@unpublished{arakaki-compositional-interaction-i,
  author = {Arakaki, Rin},
  title = {A Theory of Compositional Interaction I: Structure},
  note = {Working draft, commit <full SHA>},
  year = {<year of snapshot>},
  url = {<permalink to the exact manuscript>}
}
```

**Research software.** Cite *Transcendental Syntax*, Rin Arakaki, hosted by Synthetic Research, with the exact version or commit SHA and a permalink (or version-specific DOI once assigned). See [CITATION.cff](CITATION.cff) for citation metadata. When citing a formal result, include its fully qualified Lean declaration name at that version and cite the paper separately if relying on its mathematics.

Credit the antecedent literature for results and ideas originating there. No release identifier or DOI is asserted until it has actually been assigned.
