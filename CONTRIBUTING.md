# Contributing

Critical examination and corrections are welcome. This is an evolving mathematics research repository, not a claim that its entire contents have been independently refereed.

## Report a mathematical issue

Open a GitHub issue identifying the paper, exact commit or release, theorem number or section, and the relevant statement or proof. Explain the missing hypothesis, suspected gap, counterexample or related prior work. Where possible, include a reproducible example and distinguish a mathematical error from a notation or presentation issue.

For a claim about a primary source, provide the precise edition, page or statement and scope. Treat competing interpretations fairly.

## Propose changes

- Keep edits to mathematical statements, proofs, names and file movements distinguishable.
- Follow the [theory map](docs/theory-map.md), [placement plan](docs/placement-plan.md) and [vocabulary](docs/essential-vocabulary.md); do not duplicate a concept merely to fit an existing paper.
- When changing a paper, follow the [maintainer verification instructions](docs/maintainers/README.md#verification-operations).
- If a formal theorem is offered as evidence for a paper result, compare the actual statements and assumptions, not just their names.
- Run the relevant Lean, ledger and PDF builds; for computational work, describe the scope of the computation and provide reproducible commands.
- Disclose material AI assistance and identify sources and contributions accurately.

Read the [repository licence](LICENSE.md). Before submitting substantial contributions, confirm that you have the rights to make them available under the applicable licence, identify third-party sources and notices, and discuss unclear cases with the maintainer. A contribution does not by itself transfer copyright.

## Build

See [Core Lean](transcendental-syntax/README.md), [Mathlib library](transcendental-syntax-mathlib/README.md), and [Papers](tex/README.md). The separate scholarly-release process and other maintainer procedures are in [maintainer documentation](docs/maintainers/README.md).
