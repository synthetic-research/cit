# Theory map

**Status: first draft, first pass in progress.** Nothing here is adopted until the owner approves it. Entries marked *to settle* are open; the dossiers now being written will settle them.

The map describes the mathematics of the series *A Theory of Compositional Interaction* and of its Lean library:
- the notions and how they depend on one another;
- which constructions coincide and which differ;
- which laws are general and which are instances;
- which structures are abstract theory and which are models;
- what each result family is for;
- after all that, names and placement.

It is not organised by paper. The papers expound the theory for readers, and the Lean library organises its formal dependencies. The map organises the theory itself, and the other two are judged against it.

**How to read it.**
- Results are cited by paper, number and permanent ledger id, for example II Def 3.1 (ALG-013). The ids are those of the papers' results ledgers (`tex/<paper>/ledger/` on the paper branches). Numbers can change; ids do not.
- Labels:
  - [paper] proved in a paper;
  - [Lean] proved in Lean;
  - [hand] argued here, not yet in a paper;
  - [hypothesis] plausible, with the missing statement named;
  - [analogy] a resemblance only;
  - *to settle* not yet examined.

## 1. Principles

1. **Identities first, names second, placement last.**
2. **The unit of judgement is the result family,** not the paper section or the pull request. The main test is whether it reduces the number of independent ideas. Other questions:
   - what does it say, and what does it explain?
   - are its notions forced?
   - is it stated at the right generality?
   - what is its role: foundation, structural law, characterisation, representation, model, obstruction, infrastructure, or research record?
3. **Five situations** for every candidate identity or distinction:

   | Situation | Treatment |
   | --- | --- |
   | two names for the same object | unify |
   | one name for different objects | distinguish |
   | one construction in several models | keep a common name |
   | one law at several levels | keep a common name, with qualifiers for the level |
   | a construction that is an instance of a more general one | name the general notion; the instance is subordinate |

4. **An identity is a precise map with a proof; a distinction is a witness.** Being related to a law is not being an instance of it, and a bridge theorem that makes a correspondence exact is itself a result to keep.
5. **Names** are judged by their fit to the identity found; no name is kept for having been chosen. Plain words come first. A new name wins over a literature name when the notions agree, and the literature's name is given once. Established vocabulary is used where the identity with the established notion holds exactly.

## 2. Concept hierarchy

A first backbone, from the papers' definitions. Each layer uses the ones above it. The exact dependencies, and whether some layers need less than everything above them, are among the things to settle.

1. **Syntax.**
   - Symbols, terms, and literals with a sign.
   - Configurations: finite collections of literals at positions, with or without labels.
   - Unifiers.
   - Definitions: I Def 2.1 (STR-005), I Def 2.2 (STR-006), I Def 3.1 (STR-018); II Defs 2.1 and 2.2 (ALG-002, ALG-003); IV Def 2.2 (RES-003).
2. **Contraction.**
   - Complementary literals, pairs and matchings, and contraction along a matching: I Defs 2.5 and 2.7 (STR-009, STR-011), II Def 2.3 (ALG-004).
   - **Abstractly:**
     - contraction systems, I Def 4.2 (STR-045), with realisation, I Def 4.4 (STR-047);
     - linear contraction systems, II Def 3.1 (ALG-013), with the optional axioms of unitarity (U) and realisation (R);
     - the contraction operator and the fusion bracket, II Defs 3.3 and 3.5 (ALG-015, ALG-017).
3. **Programmes and interactions.**
   - Plain programmes, I Def 2.9 (STR-013). Interactions, residuals and completeness, I Defs 2.10 to 2.13 (STR-014 to STR-017). Requirement, I Def 3.2 (STR-019).
   - Programmes and presentations, I Defs 3.4 and 3.5 (STR-021, STR-022).
   - Programmes in II Def 4.4 (ALG-030) and in III Def 2.2 (LOG-002).
4. **Execution.**
   - The interaction groupoid and execution, I Defs 3.12 and 3.15 (STR-029, STR-032). Selections and multiplicities, I Defs 4.7 and 4.8 (STR-050, STR-051).
   - The polynomial of execution, I Def 5.10, and I Thm 5.11 (STR-095).
   - Expectation and execution, II Defs 4.1 and 4.5 (ALG-027, ALG-031).
   - Execution of graded series and series at 1, III Defs 2.4 and 2.5 (LOG-004, LOG-005).
   - The rules of execution, III Lemma 2.6 (LOG-006).
5. **Laws of execution.**
   - Staging.
   - Independent parts and locality.
   - The identity law.
   - Exactness and idempotence: I Thms 4.37 and 4.39; II Thm 5.12 (ALG-053).
   - Valuation, II Lemma 4.6 (ALG-032), and the correspondence, II Thm 4.7 (ALG-033).
   - The contraction flow, II Thm 4.12 (ALG-038).
   - The determinant form, II Thm 7.4 (ALG-099).
6. **Composition.**
   - Modules and contexts, and contextual equivalence: I Defs 4.20 and 4.30 (STR-063, STR-073).
   - Privacy: I Thm 7.14 (STR-148), II Def 5.21 (ALG-062).
   - Interfaces and Prog, and the trace: III Def 2.7, Thm 2.8, Prop 2.11 (LOG-007, LOG-008, LOG-011).
7. **Observation.**
   - **Paper I:**
     - observations and tests, I Defs 6.2 and 6.11 (STR-102, STR-111);
     - masking, I Thm 6.15 (STR-115);
     - full abstraction for weights and for counts, I Thms 6.20 and 6.33 (STR-120, STR-133).
   - **Paper III:**
     - outcomes and foci, III Def 3.2 (LOG-015);
     - scalars, III Lemma 2.13 and Defs 3.7 and 3.8 (LOG-013, LOG-020, LOG-021);
     - observational equivalence of scalars, III Prop 3.13.
8. **Types and proofs.**
   - Compatible, interval and tight types, III Def 4.1 (LOG-028), and the interval representation, III Thm 4.3 (LOG-030).
   - Tensors, III Def 4.9.
   - Uniform points, III Def 5.1 (LOG-046).
   - The closed wire, III Thm 5.21.
   - Exponentials, III Section 7.
9. **Resources.**
   - Flows and rank, and the principal product, IV Defs 2.3 and 2.4 (RES-004, RES-005).
   - Normal forms, IV Defs 4.7 and 4.11 (RES-025, RES-029).
   - The flow order and rank at a focus, IV Defs 4.14 and 4.22.
   - Rules and words, IV Def 5.1 (RES-044).
   - Decision problems, IV Section 6, and test bases, IV Section 8.

## 3. Identity map

| | Candidate | Situation | Status |
| --- | --- | --- | --- |
| I1 | Contraction systems: I Def 4.2 (STR-045) and II Def 3.1 (ALG-013) | general notion and instance: Paper I's systems are the unitary linear ones, with zero for "undefined" | [paper] by II Def 3.1 itself; whether this is exact axiom by axiom, *to settle*. Open: does non-unitary contraction have a structural level (Q1)? |
| I2 | Programme: I Def 3.4, II Def 4.4, III Def 2.2 (STR-021, ALG-030, LOG-002) | *to settle*: one notion at several levels, or several notions | *to settle* |
| I3 | Execution as groupoid, polynomial functor, operator on series, value, and rules | one construction at several levels (proposed) | Bridges in the papers: II Thm 4.7 (ALG-033), I Cor 5.12 (STR-096). The missing bridges are *to settle*. |
| I4 | Staging: I Thms 4.13, 4.18, 4.23, 4.33, 5.15; II Thms 5.6, 5.22; III rule (X2) | one law at several levels (proposed) | I Thm 4.33 (STR-076) and II Thm 5.6 (ALG-047), both titled "Staging adds multiplicities", were checked to be one law at two levels. Paper I's level is finer (coherent equivalences); Paper II's is more general (non-unitary systems, field parameters). The rest is *to settle*. |
| I5 | #674's "augmented execution = projected -log det(1 - A)" against valuation, II Lemma 4.6 (ALG-032), and the determinant form, II Thm 7.4 (ALG-099) | instance (proposed) | [hypothesis]; the bridge theorem is to be stated and proved |
| I6 | #674's Schur factorisation det(1 - M) = det(1 - D) det(1 - Eff) against the staging theorem, I Thm 4.23 (STR-066) | instance (proposed) | [hypothesis]; the bridge must account for the factor det(1 - D) of the hidden symbols alone |
| I7 | Full abstraction: I Thms 6.20 and 6.33, III Prop 3.13, #674's boundary theorem | instances of one statement (proposed) | [hypothesis] |
| I8 | Composition: I's contexts, I Thm 7.14, II's privacy, III's Prog | *to settle* | *to settle* |
| I9 | The trace of Prog and execution | the trace is a merge of symbols followed by execution | [paper] III Prop 2.11 (LOG-011), corrected in III at b4852e2b |
| I10 | Normal form: I Def 6.14 (STR-114), IV Defs 4.7 and 4.11 (RES-025, RES-029) | *to settle* | *to settle* |
| I11 | Rank: IV Def 2.3, Def 4.22, Prop 7.4, Cor 4.24 | *to settle* | *to settle* |
| I12 | Counter rules and cyclic words: #673, #674, main's cyclic-word classification, IV Def 5.1 (RES-044) | *to settle* | *to settle* |
| I13 | Observation and valuation | *to settle* | *to settle* |

## 4. Law hierarchy

**Staging.** The instances so far are listed in I4. Which statement is the most general, and which follow from it, is *to settle*.

**Composition from execution.** Composition in Prog executes the shared interface, and its associativity is staging. This is III Thm 2.8 (LOG-008) [paper]. #678 proves it in Lean for every model of the rules of execution:
- support;
- staging;
- independent parts;
- relabelling;
- the identity law;
- restriction.

So the compact closed structure needs nothing from unification [Lean].

## 5. Model map

- **Linear contraction systems** (II Def 3.1) are the abstract notion. The unitary ones are Paper I's contraction systems (I Def 4.2).
- **Stellar resolution**, labelled and unlabelled, satisfies (C1) to (C4), (U) and (R): I Lemma 4.5 (STR-048) and II Prop 3.11 (ALG-023) [paper]. Whether these two proofs duplicate each other is *to settle*.
- **A system with no terms**, II Section 3.3 [paper].
- **Models of the rules of execution**, #678. The one-point model, where every series is zero, satisfies all the rules. So the rules alone do not make any scalar nonzero [Lean].
- **The counter programmes** of #673 and #674: *to settle* which abstract notion they are a model of.

## 6. Result families and adoption

*To fill.* The first batch:
- the result families of #673 and #674;
- #677, which formalises Paper II Section 5;
- #678, which formalises Paper III Theorem 2.8;
- #679 and #680, in progress;
- the families that landed with #669 and #670.

## 7. Naming registry

No proposals yet; they follow the identity map. Problems already visible:
- **Twelve result titles are shared by different results across the papers,** for example "Staging adds multiplicities" (I Thm 4.33, II Thm 5.6), "Programmes" (I Def 3.4, II Def 4.4) and "Transport" (I Lemma 3.13, IV Thm 4.12). Some are one law at two levels (I4); the others are *to settle*.
- **Words used at several levels or in several senses:** execution (I3), programme (I2), normal form (I10), rank (I11).
- **Lean names behind the papers.** Execution replaced hiding in the papers, but Lean folders and declarations still say hiding: for example `Contraction/SymmetricHiding`, `Contraction/WeightedHiding` and `Contraction.Family.hide_programme`.

## 8. Formalisation priorities

*To fill.* They follow from the backbone, not from ease of porting.

## 9. Open questions

- **Q1.** Does non-unitary contraction have a structural level, whose valuation is the linear system? If not, what is the obstruction?
- **Q2.** The bridge theorem for #674: is the counter fragment a model of execution with the determinant as its valuation, so that the Schur factorisation and the log-determinant formula are instances of staging and valuation?
- **Q3.** Is there one full-abstraction statement, roughly "two programmes agree in all closing contexts iff their executions over the hidden symbols agree modulo closed observation", with I Thms 6.20 and 6.33, III Prop 3.13 and #674's theorem as instances?
- **Q4.** Is staging, in general, the associativity of composition?
- **Q5.** Over which categories do compatible and interval types make sense?
