# Transcendental Syntax

A research programme on compositional interaction, execution, observation, logic and resources, developed in the tradition of Jean-Yves Girard's transcendental syntax and stellar resolution (Eng and Seiller).

**Research in progress.** This repository contains working manuscripts, Lean formalisation, computational checks and a record of the development of the theory. A passing build or a result in a draft is not a claim of independent peer review. The publication units and headline results are still being assessed.

## The question

What must execution retain in order to compose, and what can a context observe about its result?

A programme consists of clauses. Interactions link complementary literals and unify their arguments; execution collects the outcomes of accepted interactions. When execution is performed in stages, retaining only the residual clauses can lose information about obligations, eligibility and symmetries. The research develops structural and algebraic descriptions of that information, then studies how it affects logical types, proofs and the resources needed to observe them.

Stellar resolution is a reference calculus, not the boundary of the proposed theory. The [source readings](docs/README.md#readings-of-the-sources) record the relationship to the existing literature.

## A Theory of Compositional Interaction

The four current manuscripts explore the following questions. Their sources and results ledgers are available here; the manuscripts are drafts, not publication notices.

| Paper | Subject | Sources | Results |
| --- | --- | --- | --- |
| I. Structure | What execution must remember; staging, symmetry, and contextual observation | [TeX](tex/structure/) | [Ledger](tex/structure/ledger/results.md) |
| II. Algebra | Contraction systems, weighted execution, its algebraic formula and exact conditions | [TeX](tex/algebra/) | [Ledger](tex/algebra/ledger/results.md) |
| III. Logic | Types, tests, uniform points and the interpretation of proofs | [TeX](tex/logic/) | [Ledger](tex/logic/ledger/results.md) |
| IV. Resources | Observational rank, complexity and the number of tests needed | [TeX](tex/resources/) | [Ledger](tex/resources/ledger/results.md) |

Companion manuscripts: [Composition under Structural Maximality](tex/maximality-supplement/) and [Where the Sources' Statements Fail](tex/sources-note/).

**Read the PDFs:** the [Papers workflow](https://github.com/synthetic-research/transcendental-syntax/actions/workflows/papers.yaml) builds the drafts on main and pull requests and stores the PDFs as Actions artifacts (GitHub sign-in may be needed; these artifacts expire). See [build instructions](tex/README.md) to reproduce them locally. Public, permanent release assets will be linked from [Releases](https://github.com/synthetic-research/transcendental-syntax/releases) after approval of a versioned research release.

## Explore the mathematics

- [Theory map](docs/theory-map.md): the mathematical dependency graph, relationships, result families and foundational questions.
- [Vocabulary](docs/essential-vocabulary.md): the current terminology.
- [Reconstruction](docs/reconstruction.md): the core calculus, rationale and earlier formalisation.
- [Source readings and audits](docs/README.md): comparisons with the primary literature and their recorded scope.
- [Research tracker](https://github.com/synthetic-research/transcendental-syntax/issues/675): remaining mathematical questions, verification and publication decisions.

## Formalisation and reproducibility

| Component | Purpose |
| --- | --- |
| [Core Lean library](transcendental-syntax/README.md) | Terms, interactions, execution, staging, their concrete models and source correspondence; no external mathematical package |
| [Mathlib-dependent Lean library](transcendental-syntax-mathlib/README.md) | Abstract contraction systems, execution rules, types, algebra and concrete models |
| [Results ledgers](tex/ledger/README.md) | Stable result IDs, statements, proof locations, references to formal declarations and recorded checking status |
| [Computational checks](tex/README.md) | Paper-specific experiments and their scope |

The Lean workflows build both packages using their pinned toolchains, enforce import boundaries, check for unused imports and audit the axioms of declarations. The ledger workflow checks the structure and consistency of the results ledgers, not the mathematical validity of every informal proof.

```sh
(cd transcendental-syntax && lake build --wfail)
(cd transcendental-syntax-mathlib && lake build --wfail)
bash tex/build-papers.sh
```

See the package and paper READMEs for dependencies and detailed instructions.

## Cite, contribute, and release

- [Citation guide](docs/citation.md): cite a specific paper, library snapshot or stable result ID, not an unversioned claim.
- [Research-release policy](docs/research-release.md): what distinguishes a working draft from a citable, reviewed release.
- [Contribution guide](CONTRIBUTING.md): how to report errors, compare statements, and propose changes.
- [Repository releases](https://github.com/synthetic-research/transcendental-syntax/releases).

Original research software is licensed under Apache-2.0 and original papers and exposition under CC BY 4.0, within the scope of the [repository licence](LICENSE.md). Third-party material is excluded. See the [licensing guide](docs/licensing.md) for rights, attribution and the remaining provenance review.
