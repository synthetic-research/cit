# Contributing

Critical examination and corrections are welcome. This is an evolving mathematics research repository, not a claim that its entire contents have been independently refereed.

## Report a mathematical issue

Open a GitHub issue identifying the paper, exact commit or release, result ID (or theorem number), and the relevant statement or proof. Explain the missing hypothesis, suspected gap, counterexample or related prior work. Where possible, include a reproducible example and distinguish a mathematical error from a notation or presentation issue.

For a claim about a primary source, provide the precise edition, page or statement and scope. Treat competing interpretations fairly.

## Propose changes

- Keep edits to mathematical statements, proofs, names and file movements distinguishable.
- Follow the [theory map](docs/theory-map.md), [placement plan](docs/placement-plan.md) and [vocabulary](docs/essential-vocabulary.md); do not duplicate a concept merely to fit an existing paper.
- Keep result IDs stable, and regenerate the affected [results ledger](tex/ledger/README.md) when changing the paper.
- If a formal theorem is offered as evidence for a paper result, compare the actual statements and assumptions, not just their names.
- Run the relevant Lean, ledger and PDF builds; for computational work, describe the scope of the computation and provide reproducible commands.
- Disclose material AI assistance and identify sources and contributions accurately.

The repository's licensing direction is described in the [licensing guide](docs/licensing.md); the grant is pending rights review. Please discuss substantial code or manuscript contributions with the maintainer before submitting them so that rights and intended use are clear.

## Build

See [Core Lean](transcendental-syntax/README.md), [Mathlib library](transcendental-syntax-mathlib/README.md), and [Papers](tex/README.md). See the [release policy](docs/research-release.md) for the separate scholarly-release process.
