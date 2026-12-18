# Maintainer documentation

These are research operations and working verification records. They support the development and auditing of the mathematics, but are not publication units and are not required for reading or citing the research. They remain publicly inspectable; this directory is not an access-control boundary. Records that require confidentiality must not be stored in this public repository.

For the mathematics itself, start at the [research overview](../../README.md), [papers](../../tex/README.md) or the two Lean package READMEs.

## Research and mathematical design

- [Research tracker #675](https://github.com/synthetic-research/transcendental-syntax/issues/675): remaining mathematical questions and publication decisions.
- [Theory map](../theory-map.md): working dependency map, result families and open questions.
- [Essential vocabulary](../essential-vocabulary.md) and [vocabulary inventory](../vocabulary.md): proposed terminology, decisions and historical usage.
- [Reconstruction](../reconstruction.md), [placement plan](../placement-plan.md) and [placement table](../placement-table.md): design history and mathematical dependencies in the library.
- [Results map](../results-map.md) and [scope audit](../scope-audit.md): historical statement correspondence and coverage, tied to the specific paper and library versions they describe.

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

## Readings of the sources

Historical working readings of the primary sources, and comparisons between them. They are research records, not peer-reviewed publications or current endorsements of every conclusion. They are about the sources, not about the library. Each note keeps its date, and the issues it names (#17, #30, #58, #99) are those of the research programme at that date. Lean declarations, notes and scripts that they cite are at the archive tag, and their links to them point there.

| Date | Note | Sources read |
| --- | --- | --- |
| 20 October 2026 | [Eng–Seiller (2020): stellar resolution, proof-net correctness and execution semantics](../eng-seiller-2020-primary-source-audit.md) | Eng and Seiller, *Stellar resolution: multiplicatives*, arXiv:2007.16077v1 |
| 20 October 2026 | [Eng–Seiller 2022: stellar execution, operational proof dependencies and MLL completeness](../eng-seiller-2022-primary-source-audit.md) | Eng and Seiller, *Multiplicative linear logic from a resolution-based tile system*, arXiv:2207.08465v1 (ES2022) |
| 20 October 2026 | [Eng's thesis: a primary-source audit of the execution contracts and their logical limits](../eng-thesis-hal-v2-primary-source-audit.md) | Eng, *An exegesis of transcendental syntax*, HAL tel-04179276v2 |
| 20 October 2026 | [Cross-source execution and observational separation](../cross-source-execution-observation-separation.md) | Girard I, Eng–Seiller 2020, ES2022 and Eng's thesis, compared |
| 20 October 2026 | [Girard, *Transcendental Syntax I*: source-first mathematical audit](../girard-i-2016-primary-source-audit.md) | Girard, *Transcendental syntax I: deterministic case* |
| 20 October 2026 | [Girard, *Transcendental Syntax II*: coherence, mosaics, and composition](../girard-ii-2016-primary-source-audit.md) | Girard, *Transcendental syntax II: non-deterministic case* |
| 20 October 2026 | [Girard, *Transcendental Syntax III: Equality*: primary-source audit](../girard-iii-2018-primary-source-audit.md) | Girard, *Transcendental syntax III: equality* |
| 20 October 2026 | [Girard IV: behaviour, visibility and the limits of system-free logical adequation](../girard-iv-2022-primary-source-audit.md) | Girard, *Transcendental syntax IV: logic without systems* |
| 19 October 2026 | [A four-rule semantic audit of polarised unification](../polarised-unification-four-rule-audit.md) | Eng's thesis, Appendix B and §48.2, and ES2022's Definitions 2.11 and 2.21–2.23: which notion of solution makes the thesis's unification rules sound for polarised symbols |

