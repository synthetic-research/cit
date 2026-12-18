# Documents

The design of the library, the map of where its results are proved, and readings of its sources. The other documents that were here describe the old library: its ledgers, plans, study notes and phase reports. They are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction/docs), with the code they describe.

## Current research

- [Theory map](theory-map.md): mathematical dependencies, result families and open questions.
- [Essential vocabulary](essential-vocabulary.md): current naming baseline.
- [Placement plan](placement-plan.md): the Lean library's mathematical and software organization.
- [Papers and ledgers](../tex/README.md): the four current manuscripts and companion notes.
- [Citation guide](citation.md), [licensing guide](licensing.md) and [research-release policy](research-release.md).

## The library

| Document | Contents |
| --- | --- |
| [Reconstruction](reconstruction.md) | The design approved on 9 December 2026: rebuild the library in plain mathematical language before the paper is rewritten. It covers the objects (terms, literals, clauses, interactions, completion, execution, composition, observations), the vocabulary, what is rebuilt, how the change happens, the decisions it records and the final layout. Its §4.1 places the paper's results F1–F50 by group and directory, its §4.2 lists the closure results, and its §4.5 says what is proved beyond the paper's appendix and what is not proved. |
| [Results map](results-map.md) | Where each result is proved: one row for each item F1–F50 of the paper's appendix on Lean declarations and for each closure result of the design's §4.2, with the paper's statement, the modules that prove it and their main declarations. |
| [Scope audit](scope-audit.md) | Each result the library proves for the paper, items F1–F50 and the closure results C1–C6, compared with the paper's own statement: the declarations, hypotheses, completion, observation and evidence, a verdict, and a recommendation for the paper's rewrite. The findings list what the audit corrected in the library's documents and what is out of date in the paper. |

## Readings of the sources

Dated readings of the primary sources, and comparisons between them. They are about the sources, not about the library. Each note keeps its date, and the issues it names (#17, #30, #58, #99) are those of the research programme at that date. Lean declarations, notes and scripts that they cite are at the archive tag, and their links to them point there.

| Date | Note | Sources read |
| --- | --- | --- |
| 20 October 2026 | [Eng–Seiller (2020): stellar resolution, proof-net correctness and execution semantics](eng-seiller-2020-primary-source-audit.md) | Eng and Seiller, *Stellar resolution: multiplicatives*, arXiv:2007.16077v1 |
| 20 October 2026 | [Eng–Seiller 2022: stellar execution, operational proof dependencies and MLL completeness](eng-seiller-2022-primary-source-audit.md) | Eng and Seiller, *Multiplicative linear logic from a resolution-based tile system*, arXiv:2207.08465v1 (ES2022) |
| 20 October 2026 | [Eng's thesis: a primary-source audit of the execution contracts and their logical limits](eng-thesis-hal-v2-primary-source-audit.md) | Eng, *An exegesis of transcendental syntax*, HAL tel-04179276v2 |
| 20 October 2026 | [Cross-source execution and observational separation](cross-source-execution-observation-separation.md) | Girard I, Eng–Seiller 2020, ES2022 and Eng's thesis, compared |
| 20 October 2026 | [Girard, *Transcendental Syntax I*: source-first mathematical audit](girard-i-2016-primary-source-audit.md) | Girard, *Transcendental syntax I: deterministic case* |
| 20 October 2026 | [Girard, *Transcendental Syntax II*: coherence, mosaics, and composition](girard-ii-2016-primary-source-audit.md) | Girard, *Transcendental syntax II: non-deterministic case* |
| 20 October 2026 | [Girard, *Transcendental Syntax III: Equality*: primary-source audit](girard-iii-2018-primary-source-audit.md) | Girard, *Transcendental syntax III: equality* |
| 20 October 2026 | [Girard IV: behaviour, visibility and the limits of system-free logical adequation](girard-iv-2022-primary-source-audit.md) | Girard, *Transcendental syntax IV: logic without systems* |
| 19 October 2026 | [A four-rule semantic audit of polarised unification](polarised-unification-four-rule-audit.md) | Eng's thesis, Appendix B and §48.2, and ES2022's Definitions 2.11 and 2.21–2.23: which notion of solution makes the thesis's unification rules sound for polarised symbols |
