# Maintainer documentation

These are research operations and working verification records. They support the development and auditing of the mathematics, but are not publication units and are not required for reading or citing the research. They remain publicly inspectable; this directory is not an access-control boundary. Records that require confidentiality must not be stored in this public repository.

For the mathematics itself, start at the [research overview](../../README.md), [papers](../../tex/README.md) or the two Lean package READMEs. See the [reader-facing documentation](../README.md) for readings of the literature and supporting mathematical correspondence.

## Research and mathematical design

- [Research tracker #675](https://github.com/synthetic-research/transcendental-syntax/issues/675): remaining mathematical questions and publication decisions.
- [Theory map](../theory-map.md): working dependency map, result families and open questions.
- [Essential vocabulary](../essential-vocabulary.md) and [vocabulary inventory](../vocabulary.md): proposed terminology, decisions and historical usage.
- [Reconstruction](../reconstruction.md), [placement plan](../placement-plan.md) and [placement table](../placement-table.md): design history and mathematical dependencies in the library.

## Verification operations

- [Results ledger](../../tex/ledger/README.md): stable result IDs, generation, fingerprints, check records and CI. The per-paper records remain beside their sources; they are optional cross-references, not academic citation requirements.
- [Paper computational checks](../../tex/README.md#computational-checks) and [Lean build instructions](../../README.md#formalisation-and-reproducibility).
- [Contribution guide](../../CONTRIBUTING.md).

## Release and rights

- [Research release procedure](research-release.md): review, versioning, evidence and approval.
- [Licensing and provenance review](licensing.md): rights inventory and clearance procedure.
- [Results ledger workflow](../../.github/workflows/ledger.yaml), [Papers workflow](../../.github/workflows/papers.yaml) and [Lean workflow](../../.github/workflows/lean.yaml).

## Historical records

The documentation for the pre-reconstruction library (its ledgers, plans, studies and phase reports) remains at the archive tag [pre-reconstruction](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction/docs), with the corresponding code. Older paper branches and tags are described in [paper history](#paper-history).

### Paper history

Until December 2026 each paper lived on its own branch: `paper/structure`, `paper/algebra`, `paper/logic` and `paper/resources`. Those branches are kept, with their history, including the earlier manuscripts that are not on main. The tags `papers-before-main/structure`, `papers-before-main/algebra`, `papers-before-main/logic` and `papers-before-main/resources` mark the commits these folders were copied from.
