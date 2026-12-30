# Theory map

**Status: the current map, second pass.** The first pass integrated six dossiers, each checked before it was integrated:
- contraction;
- execution;
- composition and observation;
- types and resources;
- the counter programmes of #673 and #674;
- the Lean library.

Four reviews of the first pass were checked against the sources. This pass applies the corrections they agreed on:
- a dependency graph replaces the layers (Section 2);
- every relationship states its kind, its status, its evidence and its consequence (Section 3);
- every result family separates its role, its significance, and what to do with its mathematics, its Lean code and its place in the papers (Section 6);
- errors of the first pass are corrected in I5, I6, I7, I10, I18, I25 and I26, and I1, I3 and I28 are made precise.

The map raised eight foundational questions, F1 to F8 (Section 9.1). They are being researched, and their answers enter the map once they are checked.

**Revised after the review of the second pass:**
- the graph follows mathematical necessity. Full abstraction no longer depends on Paper IV's normal forms, the category with a focus is Prog with a chosen focus, and linear and nonlinear masking are separate starting points;
- I5, I10 and I18 are tightened;
- Section 6 assesses the principal results of Papers III and IV;
- no word in the naming registry is kept for fitting its definition;
- F8 is split into F8a and F8b, and F3 is answered.

**Approved as the provisional baseline (the owner, 2026-12-16; approval point 1):**
- Sections 2 and 3: the dependency graph and the identities;
- Section 6: the roles and significance of the result families.

Still proposals:
- what to do with each result: Section 6's columns for the mathematics, the Lean code and the papers;
- names: Section 7. The core vocabulary in `docs/essential-vocabulary.md` was adopted provisionally for future writing by the owner on 2026-12-16, and settles the names it covers; `docs/vocabulary.md` is the inventory of current usage;
- placement.

Nothing has been renamed or moved.

**Answers entered since the approval** (each checked; the records are on #681):
- every foundational question is answered (Section 9.1); F2 is answered in part, depending on the weights;
- the four dashed edges of the graph are resolved. Three are now proved edges: the square from polynomials to series, models of the rules from contraction systems, and Prog as the weighted cardinality of programmes with groups. The fourth, masking at a focus, holds pointwise only (F7);
- the entries these answers bear on point to them: I1, I3, I5, I7, I10, I12, I13, I19, I20, I22, I26, I27, I30, 2.3, 4.2, 4.9, 4.10, 5.1, 5.2, 5.3, 5.4, the mathematics and Lean columns of Section 6, and Section 9;
- with F6 answered, the kind and status of I7 change, in Section 3's table and in I7 itself.

The roles and significance in Section 6 are unchanged.

**The requirement a programme carries (2026-12-22).** Papers I to III were restated so that a programme carries a requirement in place of obligations, as the owner decided on 2026-12-16 (`docs/essential-vocabulary.md`, Section 7, item 3). Sections 2.6 to 2.8, I3, I14, Section 6's family "execution and completions", Section 8's item 4 and Q10 follow the restatement, and Section 2.8 adds the requirement of a context.

The map describes the mathematics of the series *A Theory of Compositional Interaction* and of its Lean library:
- the notions and how they depend on one another;
- which constructions coincide and which differ;
- which laws are general and which are instances;
- which structures are abstract theory and which are models;
- what each result family is for;
- after all that, names and placement.

It is not organised by paper. The papers expound the theory for readers, and the Lean library organises its formal dependencies. The map organises the theory itself, and the other two are judged against it. It is a current map. Its starting points are where the theory starts now, and its entries change as the questions of Section 9 are answered.

**How to read it.**
- **Citations.** Results are cited by paper, number and permanent ledger id, for example II Def 3.1 (ALG-013). The ids are those of the papers' results ledgers (`tex/<paper>/ledger/` on the paper branches). Numbers can change; ids do not.
  - Results that the rewrite of Paper I moved out keep their ids and are cited in their new documents: "Record" is *Structure: The Record*, the maximality supplement is *Composition under Structural Maximality*, and the sources note is *Where Eng and Seiller's Statements Fail*.
- **Evidence labels in the text:**
  - [paper]: proved in a paper;
  - [Lean]: proved in Lean, with the pull request or main named;
  - [hand]: argued in a dossier and not yet in a paper, the dossier having been checked as a whole;
  - [hand, checked]: the argument itself was also checked independently;
  - [computation]: checked by computation, with the script named in the record;
  - [literature]: from a cited source, marked "not re-read" when it was not read again for this map;
  - [hypothesis]: plausible, with the missing statement named;
  - [analogy]: a resemblance only.
- **Relationships.** The entries of Section 3 keep the ids I1, I2, … of the first pass. Each opens with four labels.
  - **Kind:**
    - identity: one object under two descriptions;
    - equivalence: maps both ways, inverse up to isomorphism;
    - specialisation: a special case or a subclass;
    - representation: a map that keeps the structure and may lose information;
    - quotient: a representation whose kernel is characterised;
    - derivation: one result follows from another;
    - distinction: a witness that two things differ;
    - analogy: a resemblance with no map.
  - **Status:** proved, conjectured, open or refuted.
  - **Evidence:** as above, with "hand (checked)" for [hand, checked].
  - **Consequence:** unify, derive, keep the bridge, or keep distinct.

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
6. **Starting points are current, not final.** A root of the graph is where the theory starts now. A later result may derive it from another root, or from something weaker.

## 2. Dependency graph

The notions form a graph, not a stack of layers. Each notion is placed under the weakest hypotheses known to give it. The edges say how two notions relate:
- **depends on:** uses the other's definitions;
- **instance of:** is a model or a special case of it;
- **represented by:** is carried to it by a map that keeps the structure and may lose information;
- **derived from:** follows from it as a result.

Dashed edges are open links, each tied to a question of Section 9.

### 2.1 Five starting points

1. **Contraction systems.**
   - **Structural** (I Def 3.2, STR-045): configurations with sorts, a product, and contraction along matchings, which may be undefined. The axioms are (C1) sorts are kept, (C2) naturality, (C3) locality and (C4) staging, with optionally (R) realisation.
   - **Linear** (II Def 3.1, ALG-013): contraction is a linear combination of configurations over a field of characteristic 0, with optionally (U) unitarity.
   - The structural systems are the unitary linear ones (I1).
   - The structural form is primary for groupoids. It needs no field, since Paper I's weights are in [0, ∞], and groupoid execution needs individual outcomes. The linear form is the generalisation, and Paper II's operators live there.
2. **The rules of execution:** III Lemma 2.6 (LOG-006) read as axioms, which is the class `ExecutionRules` of #678. They are:
   - relabelling along injections;
   - literals and wires;
   - execution, with support;
   - (X2);
   - relabelling commuting with execution;
   - the wires law.
3. **Linear masking:** a commutative monoid and a finite order (I Def 5.7, STR-116; Record Thm 2.18, STR-115).
4. **Nonlinear masking:** derivation systems with values in [0, ∞] and 0·∞ = 0, for locally finite functions (I Def 5.7, STR-116; I Thm 5.8, STR-118).
   - It needs more structure than linear masking: a product as well as a sum.
   - Linear masking with values in [0, ∞] is a case of it (Paper I, after Def 5.7). Linear masking in other monoids is not.
5. **Categories with a focus** (C, I, K, q), with q a predicate on the maps I → K (#680). Paper III's types are the case of Prog with a chosen focus.

These are where the theory starts now. Three questions ask whether some of them are one structure or follow from another:
- F3: what known structure a contraction system is (answered in Section 9.1);
- F5: which contraction systems give models of the rules (answered in Section 9.1);
- F7: whether masking is closure at a one-point focus, which would join the two masking starting points to the fifth (answered in Section 9.1: pointwise it is, but globally the structures compose, so the starting points stay separate).

### 2.2 The graph

```mermaid
flowchart TD
  CS["Contraction systems<br/>structural I Def 3.2; linear II Def 3.1"]
  RU["Rules of execution<br/>III Lemma 2.6; #678"]
  OML["Linear masking<br/>Record Thm 2.18"]
  OMN["Nonlinear masking<br/>I Thm 5.8"]
  CF["Categories with a focus<br/>#680"]
  UNI["Unification systems<br/>labelled, plain, ground"]
  STG["Staging<br/>I Thms A.17, 3.9; II Thm 5.7"]
  OPS["Operators and the bracket<br/>II Defs 3.7, 3.9, 4.1"]
  EXE["Execution on groupoids<br/>I Defs 2.9, 3.5, 3.7"]
  POL["Polynomial functors<br/>I Thm 4.7"]
  SER["Series, weighted cardinality<br/>II Lemma 4.8, Thm 4.9"]
  AT1["Series at 1<br/>III Def 2.5"]
  PROG["Prog, compact closed<br/>III Thm 2.8"]
  PFOC["Prog with a chosen focus<br/>III Def 3.2"]
  TYP["Types: concepts and intervals<br/>III Def 4.1"]
  MSK["Normal forms at foci<br/>IV Defs 4.7, 4.11"]
  FA["Full abstraction<br/>I Thms 5.10, 5.14; IV Thms 4.8, 4.12"]
  RES["Width and rank at a focus<br/>IV Defs 2.3, 4.52"]

  UNI -->|instance of| CS
  STG -->|derived from| CS
  OPS -->|depends on| CS
  EXE -->|depends on| CS
  EXE -->|represented by| POL
  EXE -->|represented by| SER
  SER -->|represented by| AT1
  AT1 -->|instance of| RU
  PROG -->|derived from| RU
  PFOC -->|depends on| PROG
  PFOC -->|instance of| CF
  TYP -->|depends on| CF
  OML -->|"instance of, in [0, ∞]"| OMN
  MSK -->|instance of| OML
  FA -->|"derived from: I Thm 5.10"| OMN
  FA -->|"depends on: IV Thms 4.8, 4.12"| MSK
  RES -->|depends on| UNI
  RES -->|depends on| PFOC
  RES -->|"derived from: IV Thm 4.53"| MSK
  POL -->|"represented by: the square, F4"| SER
  CS -->|"gives a model at 1, given a unit series: F5"| RU
  OML -->|"pointwise: absorption at a one-point focus, F7"| CF
  EXE -->|"represented by, at 1: F4"| PROG
```

The edges show mathematical necessity, not closeness of subject:
- I Thm 5.10 is derived from nonlinear masking;
- I Thm 5.14 uses a triangular inversion of its own, so it has no edge to masking;
- IV Thms 4.8 and 4.12 depend on Paper IV's normal forms.

The edges into models are in Section 5, and the ladder of levels is drawn in I3.

The edges marked F4, F5 and F7 were dashed until those answers were checked (Section 9.1); their proofs are by hand. The F7 edge holds pointwise only: globally, masking and foci compose rather than form one structure.

### 2.3 What each notion needs

Each table is ordered by weakest hypotheses.

**From contraction systems** [paper: II's table of axioms, refined from #677's statements; Record Prop 2.8 (STR-084) shows what each hypothesis is for]:

| Notion or law | Needs | Source |
| --- | --- | --- |
| staging one configuration | (C1), (C2) and (C4) | I Thm A.17 (STR-056); II Thm 5.7 (ALG-047) |
| families: an execution of a family is a union of executions | (C2) to (C4) | I Thm A.18 (STR-057) |
| staging executions: two stages are one marked stage | (C1) to (C4); without (C3) it fails, Record Prop 2.8(2) (STR-084) | I Thm 3.9 (STR-061) |
| selections act: E_{σ′}E_σ = E_{σ·σ′} | a linear system with (C1) and (C4) | I4 [hand]; #677 |
| the module law | (C3) | II's table of axioms |
| the correspondence | (C1) to (C3); (C4) for global contractions; (U) to read it through groupoids | II Thm 3.15 (ALG-022) |
| groupoid execution Int_σ | a structural system, for individual outcomes | I Def 3.7 (STR-053) |
| necessity of the exact conditions | (R), or (R) relative to a set of sorts | II Thm 5.14 (ALG-053) |

**From the rules of execution:**

| Notion or law | Needs | Source |
| --- | --- | --- |
| Prog is compact closed | any model of the rules | III Thm 2.8 (LOG-008); Lean #678 |
| (X3) | (X2), σ_∅ = σ and support | Lean #678 `independent_of_rules` |
| the trace | any model of the rules, as the trace of a compact closed category; Paper III's form also needs relabelling along maps that merge symbols [hand; F5] | III Prop 2.12 (LOG-011) |
| a model of the rules from a contraction system | symbols and signs on the sorts, (C1)–(C4) and coefficients at least 0 give every rule but the wires law; the wires law holds exactly when the system without symbols has a unit series [hand; F5] | III Lemma 2.6; II Cor 5.28 (ALG-067) |

**From categories with a focus** [Lean: #680; hand]:

| Notion | Needs | Source |
| --- | --- | --- |
| the kinds of type, maps, adjoints, intervals and closing | nothing more | #680; III Section 4 |
| duals | the opposite category, which exchanges points and tests; inside C, dual objects, or a closed structure with K as the dualising object | III Def 4.1(4) (LOG-028), in Prog; I18 |
| the tensor | a monoidal structure with unit I | |
| the par, in its Lean form | K = I | #680 |
| currying | a closed structure | |

**From the two kinds of masking** [paper]:

| Notion or law | Needs | Source |
| --- | --- | --- |
| the normal form N keeps sums over up-sets and is idempotent | a commutative monoid and a finite order | Record Thm 2.18(1) |
| N represents the kernel of the transform | cancellative up to absorption, which is necessary | Record Thm 2.18(2) and (3) |
| N is least in its fibre | cancellative up to absorption | Record Thm 2.18(4) |
| masking over derivation systems | [0, ∞] with 0·∞ = 0, and locally finite functions | I Thm 5.8 (STR-118) |
| normal forms at foci | [0, ∞], the Booleans, or the monoid of the regime | IV Thm 4.8 (RES-026); IV Thm 4.12 (RES-030); IV Prop 4.5(3) |

### 2.4 Contraction and its derived notions

- **The primitive** [paper: II Lemma 3.2 (ALG-014), I Section 3.1, the prose after the contraction axioms (STR-049); hand]:
  - configurations with sorts;
  - a product;
  - contraction of single pairs, where contractions of different pairs commute.

  Contraction along a matching is generated by these.
- **Derived notions,** each with its own domain (I25):
  - the residual of an interaction;
  - ES2022's actualisation;
  - the core's `resolvent`;
  - fusion, along one cross pair;
  - the fusion bracket, a sum over the cross pairs;
  - Paper IV's principal product, along the chain matching of a sequence of flows.
- **The operator and the bracket.** The contraction operator D_B and the fusion bracket: II Defs 3.7 and 3.9 (ALG-015, ALG-017).
- **Selections** (I Def 3.5, STR-050) are a weight on each edge together with a set of required sorts. They form a monoid that is commutative exactly when no sort is complementary to any sort, including itself, so not in stellar resolution (I Lemma A.13(2), STR-052). Sets of symbols, multiplicities (I Def 3.6, STR-051), Paper II's pairs (τ, B) (II Def 5.4, ALG-045) and #677's edge weights all map into it (I4).

### 2.5 Syntax: the unification model

- Symbols, terms and literals with a sign, substitutions and lists: I Def 2.1 (STR-005).
- Complementary literals, I Def 2.3 (STR-009); unifiers and principal unifiers, I Def 2.2 (STR-006), unique up to renaming by I Lemma A.1 (STR-007). Unification is staged: I Fact A.2 (STR-008) is the source of the staging axiom (C4).
- Labelled expressions (value | label), where the value is an instance of the label: I Def 2.6 (STR-018), II Def 2.2 (ALG-003).
- Term geometry (size, height, address): IV Def 2.2 (RES-003) and Record Section 1, under different names (Section 7).
- The unification systems, labelled, plain and ground, are contraction systems (Section 5.1). Forgetting labels joins the first two (I26).

### 2.6 Programmes, presentations and series

- **A programme** is a groupoid over labelled lists, with weights and degrees. It carries a requirement Req(X), a set of literals closed under renaming that contains what its labels require, Req(labels) ⊆ Req(X): the representation invariant (I Defs 2.8 and 2.9, STR-020, STR-021).
- **Presentations** are families:
  - plain programmes (I Def 2.5, STR-013);
  - II's weighted plain programmes, which are III's programmes (III Def 2.2, LOG-002);
  - skeletal presentations.
- **A series is the value of a programme.** It is its weighted cardinality μ (II Def 4.6, ALG-030; II Lemma 4.8, ALG-032), which is the groupoid cardinality of Baez and Dolan, weighted and graded. At 1 this is III Def 2.5 (LOG-005).
- Every series is μ of a programme with trivial groups, but the two maps are not inverse (I2).

### 2.7 Interactions and execution

- **Interactions, links, residuals and isomorphisms:** I Defs 2.12 to 2.16. Free action: Record Lemma 5.5 = III Lemma 2.3 (I16).
- **Requirement and completions.** A programme carries its requirement. A set of expressions presents the requirement of the literals complementary to one of its literals, and is then a set of obligations for it (I Def 2.7, STR-019). A requirement is presented by a set of expressions exactly when it is ground (Record Thm 1.7(4), STR-228), and the ground requirements are exactly those that stubs encode (Record Thm 3.1, STR-149). The two completions are two requirements: that of the programme, and the set of all literals (I Def 2.14, STR-026). "No requirement" is a selection, not a completion (I14).
- **Execution.**
  - Execution X_A = Int_A(X) is the groupoid of interactions accepted on A relative to Req(X) (I Def 2.17, STR-032). It is closed: X_A is again a programme, with the same requirement, Req(X_A) = Req(X) (I Prop 2.18, STR-033).
  - Acceptance reads the labels only through the requirement, and values require only what their labels require; under completeness the values decide (I Lemma 6.3, STR-142) [paper]. So acceptance survives a change of labels and requirement that keeps the groupoid, the values and the action on positions and makes no unlinked occurrence required, with the same plain residual; it transfers both ways, with the residual, when requiredness is unchanged and the labels change only at required occurrences (I Lemma A.33, STR-278) [paper].
  - For a selection σ, the groupoid Int_σ(X) (I Def 3.7, STR-053).
- **The laws of execution:**
  - staging;
  - the module law;
  - support;
  - presentation invariance;
  - the wires law, which covers the identity laws;
  - exactness and idempotence;
  - the correspondence;
  - the flow;
  - the determinant formula.

  Section 4 orders them.

### 2.8 Composition

- **The one law.** Take the sum, then execute the shared symbols (I8).
- **Modules and contexts:** I Def 3.10 (STR-063). A context for H is a programme free of H: its requirement has no literal on H (I Def 2.11, STR-023).
- **Privacy:** I Section 3.4, defined before Thm 3.11 (STR-066), with its witnesses in Record Prop 2.1 (STR-067); and II Def 5.23 (ALG-062).
- **Separation:** I Thm 3.11 (STR-066), its separation part [paper]. W is separated from X on A when no label of X that lies in Req(X) and has its symbol in A is complementary to a label of W. For A ⊆ B it makes expansion an equivalence, (X_A + W)_B ≃ (X + W)_B; on plain programmes it is the condition "separated" of I Def 6.2 (STR-138) under structural maximality, and under completeness the premise of Maestracci's staging law by parts, that no literal of X on A has a partner in W.
- **The requirement of a context.** Beyond what its labels require, a context's requirement acts only as a filter. With W° the context W with the requirement that its labels present, the classes of (X + W)_Sym are those of (X + W°)_Sym whose residual has no label in Req(W). So the relations of I Def 3.13(1) (STR-073) do not change when the contexts are restricted to those whose requirement is presented by their labels, or is ground (I Section 3.4, paragraph "The requirement of a context"). A programme's own requirement is another matter: the programme with no clause and the requirement of the renamings of f⁻(x), which is not ground, is told apart from every plain programme by one of the contexts [f⁻(y)] and [f⁻(s₀)], with s₀ ground (Record, after Prop 3.4, STR-201).
- **Prog and its trace:** III Def 2.7, Thm 2.8 and Prop 2.12 (LOG-007, LOG-008, LOG-011).

### 2.9 Observation

- **Observation = reading ∘ outcome (I13).**
  - The outcome is the series obtained by closing with a context and executing the shared symbols (III Def 3.2, LOG-015).
  - The reading is what is kept: Paper I's readings (I Def 5.2, STR-102), a focus, or IV's erasure.
- **Observational equivalence** is the syntactic congruence of the reading (I7). It appears as I Def 3.13 (STR-073) and before III Prop 3.18 (LOG-026).
- **Valuations:** μ, the cycle index Z, the character χ, and ground weights.
- **Masking normal forms** (I Def 5.7, Record Thm 2.18) and full abstraction (I7, I10).
- **Scalars and foci.** The scalars are III Lemma 2.14 (LOG-013); on the unit they form a phase space (I19). The foci are III Def 3.2 and Prop 3.17.

### 2.10 Types

- **A category with a focus** is (C, I, K, q), with q a predicate on the maps I → K. What each construction needs is in Section 2.3.
- **The three kinds of type** on one interface (III Def 4.1, LOG-028):
  - slack types are the preconcepts of the formal context "point passes test";
  - interval types are intervals of its concept lattice;
  - tight types are its concepts.

  Maps are double-gluing maps (I18).
- **Prog-specific notions:** uniform points, the closed wire and exponentials (III Sections 5 and 7).

### 2.11 Resources

- **Flows** (IV Def 2.3, RES-004).
  - The width of a flow is its number of distinct variables. The width of a series is the supremum of the widths of its flows of nonzero weight. Paper IV calls both "rank".
  - The rank at a focus of a closed predicate is the least width of a finite flat point that presents it (IV Def 4.52, RES-040).
  - Cycle rank is a different notion (I11).
  - The principal product is composition in Prog (I21).
- **Normal forms at a focus and regimes:** IV Defs 4.7 and 4.11 (RES-025, RES-029).
- **Two families of costs:**
  - presentation costs of a closed predicate: the rank at a focus, the number of generators, and the test number;
  - costs of witnesses and decisions: support sizes, height bounds, address automata, and the cycle rank of failures.
- **Rules, words and zeta functions:** IV Section 5. Counter rules are an instance (I12).

## 3. Identity map

**At a glance.** Each entry below repeats its four labels.

| Entry | Kind | Status | Evidence | Consequence |
| --- | --- | --- | --- | --- |
| I1 structural and unitary linear systems | equivalence; specialisation | proved | paper, hand | unify |
| I2 programme: groupoid, presentation, value | representation; distinction | proved | paper | keep distinct |
| I3 the execution ladder | representation | proved | paper, Lean | keep the bridges |
| I4 staging is one law | derivation | proved | paper, hand, Lean | derive |
| I5 the counter formulas and II Thm 7.6 | representation; derivation | proved | Lean, hand (checked), computation | keep the bridge |
| I6 Schur's identity from staging | derivation | proved | hand (checked) | derive |
| I7 full abstraction | derivation: one theorem, with rerouting and inversion shared | proved (F6) | paper, hand (checked) | keep the results; whether to present them as instances is for the owner |
| I8 composition | derivation | proved | paper, hand, Lean | derive |
| I9 the trace and the wires law | derivation | proved | paper, Lean | derive |
| I10 masking: two theorems and their instances | specialisation | proved; nonlinear masking holds over semirings under two conditions, and the Boolean rows are its instances (F7) | paper, Lean, hand | keep the two theorems; derive the instances |
| I11 width and cycle rank | distinction | proved | paper | keep distinct |
| I12 the covering law and the zeta formula | identity; specialisation | proved | paper, hand (checked), Lean | unify; derive |
| I13 observation and valuation | representation | proved | paper, hand | keep the bridge |
| I14 completions and "no requirement" | identity; distinction | proved | paper, Lean, hand (checked) | unify; keep distinct |
| I15 collapse is not contraction | distinction | proved | Lean | keep distinct |
| I16 free action | identity | proved | paper, Lean | unify |
| I17 duplicates in the Lean library | equivalence | proved; one question open (Q17) | Lean | unify |
| I18 types: concepts and double gluing | equivalence | proved; the preconcept name provisional | Lean; literature, not re-read | use established names only where checked |
| I19 phase space on the unit | identity | proved | hand (checked) | unify |
| I20 grounding and execution | representation; distinction on weights | proved | paper, hand (checked) | keep the bridge |
| I21 the principal product | identity; derivation | proved | hand | derive |
| I22 the regime as an observational class | identity | conjectured | unchecked | keep provisional |
| I23 finite presentation | equivalence; derivation | proved | paper, hand (checked) | derive |
| I24 foci factor through retractions | identity | proved | paper | unify |
| I25 contraction along a matching | specialisation; derivation | proved | paper, Lean, hand | derive |
| I26 labelled and plain unification | distinction; representation | proved | paper, hand (checked) | keep distinct; keep the bridge |
| I27 relational and ground contraction | representation, not injective | proved | hand | keep the bridge |
| I28 positions | equivalence | proved | hand, Lean | unify |
| I29 the Lean contextual equivalences | distinction | proved | hand (checked) | keep distinct |
| I30 counts and weights | distinction | proved | paper, hand | keep distinct |

**I1. Structural and unitary linear contraction systems.**
*Equivalence and specialisation · proved · paper, hand · unify the definitions, with the structural form primary for groupoids.*
- **Equivalence.** Paper I's contraction systems (I Def 3.2, STR-045) are Paper II's unitary linear contraction systems (II Def 3.1, ALG-013), with 0 for "undefined". Paper II states this after Def 3.1 [paper]. The axiom-by-axiom check is [hand].
- **Specialisation.** The unitary systems are a proper subclass. The parity system satisfies (C1) to (C4) and (R) and is not unitary [hand, checked]. In it the support of contraction does not compose as a relation: C/{P_a} and C/{Q_b} are nonzero, but C/{P_a, Q_b} = 0.
- **Why the structural form is primary for groupoids.** It needs no field, since Paper I's weights are in [0, ∞]. And groupoid execution (I Def 3.7) needs individual outcomes, which a linear contraction does not provide.
- **Other systems that are not unitary.** Commutative unification fails (C4) on ranked lists, whose terms give each symbol a fixed number of arguments [paper: II Prop 3.20, ALG-026], and so does every contraction of ranked lists that agrees with unification, up to weights, on three kinds of pair [paper: II Rem 3.21, ALG-124]. On term graphs, witnessed contraction keeps (C1) to (C4) and (R) for every permutation theory; it satisfies (U) only if λ_f = 0 for every symbol with a nontrivial group, and it does when moreover λ_f = 1 for the other symbols and ν_f = 1 [paper: II Prop 3.23, ALG-126]. In the free theory, ranked lists are exactly the term graphs whose shared nodes are variable nodes, with the same contraction [paper: II Prop 3.24(2), ALG-127]; lists of pairs that are not ranked, such as those with an argument (u, v), are outside the comparison [paper: II Rem 3.25, ALG-131]. Paper II's field parameters are weighted marks on unitary systems [hand].
- **Missing bridge statements:**
  - Paper II's reading of (C4) when (C1) fails;
  - (R) relative to a set of sorts, (R_L), which suffices for II Thm 5.14's necessity.
- **Which linear systems lift coherently to individual weighted outcomes (F2)** [hand, checked].
  - **What a lift is:** each configuration and set of pairs gets a finite set of outcomes, each with a residual and a weight, together with an action of renamings, a bijection for composing in two stages and one for products, and weighted sum of residuals C/N. Given a lift with weights in any commutative semiring, Paper I's groupoid staging theorems hold with the same proofs, and the weighted cardinality is Paper II's linear execution.
  - **The answer depends on the weights.** A system with coefficients in ℕ, the square system (5.1), has no lift with weights in a subring of a field of characteristic other than 2 unless 1/2 is in it; it lifts with weights 1/2 and 1. So there is no lift in general over ℕ or ℤ.
  - **Systems that lift:** monomial systems, in which every contraction is 0 or a multiple of one configuration; free atomic systems, which include the parity system, with signed weights; products of systems that lift. Over fields of characteristic 0 the general question is open.
  - The parity system cannot lift with nonnegative weights, since C/{P_a} = [k] − [k+1] has a negative coefficient, and expanding each contraction in the basis is not coherent: four pairs of outcomes must match C/{P_a, Q_b} = 0.

**I2. Programme: groupoid, presentation, value.**
*Representation and distinction · proved · paper · keep the three notions distinct; unify the names of II's weighted plain programmes and III's programmes.*
- **The map.** A Paper III programme is Paper II's weighted plain programme. Each presents the series at 1 of μ of its programme with labels forgotten [paper: II Thm 4.9, II Cor 4.3, III (X1)]. III's executed programme, with one index per class and weight w/|Aut|, is the flattening of I Thm 5.5(1) [paper: II Rem 4.12, ALG-036].
- **Witnesses that the notions differ:**
  - one object with ℤ/2 acting trivially and weight 1, against one object with the trivial group and weight ½: the series agree, but the programmes are not equivalent [paper: II Section 4.5];
  - on counts, I Ex 3.12 and II Ex 5.33 (ALG-070);
  - forgetting the groups breaks staging (Record Prop 2.8(7), STR-084).
- **Verdict.** "Programme" names the groupoid (I Def 2.9); a family is a presentation; a series is a value. Execution closes on groupoids, with counts and groups, and on series, with weights. On families it closes only through their series.

**I3. The execution ladder.**
*Representation · proved · paper, Lean · keep the bridges.*

```mermaid
flowchart LR
  CS["linear contraction systems<br/>II Def 3.1; Lean #677"]
  UNI["unification systems<br/>II Prop 3.17"]
  POL["polynomial functors<br/>I Def 4.6"]
  GRP["groupoids<br/>I Defs 2.9, 3.7"]
  SER["series<br/>II Def 4.6"]
  OPS["operators<br/>II Def 4.1"]
  PLN["series, labels forgotten<br/>II Cor 4.3"]
  AT1["series at 1<br/>III Def 2.5"]
  RUL["rules of execution<br/>III Lemma 2.6; Lean #678"]

  UNI -->|"instance of: II Prop 3.17; Lean"| CS
  POL <-->|"I Thm 4.7"| GRP
  GRP -->|"μ: II Lemma 4.8, Thm 4.9"| SER
  SER -->|"II Thm 4.18(3)"| OPS
  SER -->|"II Cor 4.3"| PLN
  PLN -->|"III (X1); II Cor 5.28; Lean"| AT1
  AT1 -->|"instance of: III Lemma 2.6; Lean"| RUL
  POL -->|"the square: F4"| SER
```

- **The rungs:**
  - polynomial ⇄ groupoid: I Thm 4.7 (STR-095) [paper];
  - groupoid → series: II Lemma 4.8 and Thm 4.9 (ALG-032, ALG-033) [paper];
  - series → operators: II Thm 4.18(3), log E_{B,R}[e^S] = cp_{B,R} Flow_{1_B}(S) [paper];
  - labels forgotten: II Cor 4.3 (ALG-029) [paper];
  - graded series → series at 1: III (X1) and II Cor 5.28 (ALG-067) [paper]; `Series.valueAtOne_hide`, for graded series with nonnegative coefficients [Lean];
  - series at 1 → rules: III Lemma 2.6 (LOG-006) [paper]; the instance `SortedSeries.executionRules` of #678's rules, and #679 at 1, directly in [0, ∞] [Lean];
  - programmes with groups → Prog: weighted cardinality, full and not faithful [hand, checked; F4].
- **What each rung loses.** The groups go at μ (I2, I30), labels at II Cor 4.3, and degree at 1. In plain unification the loss of degree is forced: in a compact closed category with degrees, the dimension's classes lie in one degree with total coefficient Σ 1/d = ∞ [hand, checked; F4]. The argument needs a closed loop to have a nonzero value, and a system in which no cycle of wires contracts has dimension 0 [hand, checked; F5].
- **What kind of map each rung is** [hand, checked; F1]. Forgetting labels is a morphism of contraction systems, and II Cor 4.3 is the local form of F1's theorem, whose hypothesis is necessary. Weighted cardinality is a map between levels, not a morphism.
- **Execution at 1 is Paper I's execution with every literal required,** under completeness, flattened and read at 1 [Lean: #679 `executionEquiv`, on classes].
- **The square from polynomials to series,** μ(Pol_{m,R}(X)) = log E_{m,R}[e^{μX}] for a requirement R, is not stated in the papers, but it is a chain of their results: I Thm 4.7 (STR-095), I Lemma A.14 (STR-055), II Lemma 4.8(3) (ALG-032) and II Prop 5.11 (ALG-050) [hand, checked; F4]. It carries I Thm 4.9 (STR-099) onto II Cor 5.8(1) (ALG-048), a third derivation of staging.
- **The links once missing in Lean are now there:**
  - #678's rules for series at 1: `SortedSeries.executionRules` (`Lists/AtOne/Prog/Rules.lean`);
  - the graded half of (X1): `Series.valueAtOne_hide` (`Lists/AtOne/Graded/Values.lean`);
  - unification instances of #677's linear contraction systems, both with (C1)–(C4), (U) and (R) (`Lists/ConfigurationAlgebra/`): `listSystem`, plain unification (II Prop 3.17(2), ALG-023), and `labelledSystem`, stellar resolution (II Prop 3.17(1)).

**I4. Staging is one law.**
*Derivation · proved · paper, hand, Lean · derive every level from two proofs.*
- **The groupoid form** is I Thm 3.9 (STR-061), with coherence I Prop A.23 (STR-069) [paper].
- **The operator form** is "selections act": E_{σ′}E_σ = E_{σ·σ′} in any linear system with (C1) and (C4) [hand, checked in outline]. It is the computation of #677's `mul_locExp_mul_mul_locExp`.
- **The pairs across Papers I and II:**
  - one configuration: I Thm A.17 (STR-056) and II Thm 5.7 (ALG-047), both under (C1), (C2) and (C4);
  - execution: I Thm 3.15 (STR-076) and II Cor 5.8 (ALG-048).

  Paper II states both pairings, after Thm 5.7 and after Cor 5.8 [paper].
- **Paper II's parameter pairs are selections** [hand, checked for whole-number τ]: s(τ, B) := (τ_f on free edges, [f ∈ B] on forced edges; required sorts R ∩ T_B) is a monoid map. Along it, II Thm 5.7 is the weighted cardinality of I Thm A.17 for unitary systems. Field parameters follow by polynomiality in characteristic 0 [hand].
- **The instances** are in Section 4.1.

**I5. #674's formulas are II Thm 7.6 transferred to counters, through a representation that loses information.**
*Representation and derivation · proved · Lean, hand (checked), computation · keep the bridge: the transfer is a result.*
- **Paper II already states both matrix formulas of #674** for its series of edges (II Thm 7.6, ALG-099) [paper]:
  - S_A = −log det(1 − Ω_AA)·[ ] + Σ Ω^∂ [λ⁻, λ′⁺];
  - Ω^∂ = Ω_∂∂ + Ω_∂A(1 − Ω_AA)⁻¹Ω_A∂.
- **The transfer.** Send a counter rule to the edge between its control states, with coefficient w·x^charge·z^degree, over K(x₁, …, x_d). This gives a series of edges in the sense of II Def 7.5, since II asks only for a field of characteristic 0.
- **Three levels:**

  | Level | Object | Keeps | Loses |
  | --- | --- | --- | --- |
  | counter execution | full patterns | everything, the minimum counter height included | — |
  | the edge model | the boundary matrix Ω^∂: power series in the degree z whose coefficients are Laurent polynomials in x | charges and weights | the minimum counter height |
  | the closed measurement | the constant term in x of the edge model's closed scalar, class by class | the closed scalar | everything open |

- **Closed part.** The closed execution of the counter programme is the constant term in x of II Thm 7.6's scalar [Lean: #674 `augmented_eq_projected_negLogDet`, proved class by class; the reading through II Thm 7.6 is hand, checked numerically].
- **Open part.** Executing the private states turns the counter programme into one on the boundary, whose matrix is II's boundary part Ω^∂ [hand; numerical checks in the dossier]. #674 never forms this execution. The matrix forgets the minimum counter height [hand, checked]. Witness: a rule from b to h that pops 1 and a rule from h to b that pushes 1, executed on h, give a rule from b to b of charge 0 and degree 2 that needs a counter of at least 1. A direct rule from b to b of charge 0 and degree 2 needs none, and both have the boundary matrix z², for equal weights.
- **The constant term is a trace, not a valuation** [hand, checked].
  - It is linear and not multiplicative: CT(x)·CT(x⁻¹) = 0, while CT(x·x⁻¹) = 1.
  - What it transfers is the closed scalar, class by class (the closed part above). It does not commute with execution in general:
    - not with the expectation of an exponential. Witness: an increment and a decrement on one control state. The counter expectation has the Catalan numbers as coefficients, while the edge expectation followed by the constant term has the central binomial coefficients;
    - and on open parts the boundary matrix forgets the minimum counter height.
  - So #674's formula is not an instance of II Lemma 4.8.
- **What is specific to counters.** Only #673's fact: a cycle is solvable exactly when its charge is 0. F8a's criterion is its general form (I12).
- **The kind of map** [hand, checked; F1]. A relabelling by the charge, which is a morphism that reflects complementarity, then the constant term, which is a reading of closed values, then a rescaling. The open part follows from F1's theorem and the closed part from its theorem on closed readings. No morphism into the edge model is nonzero on a charged arc.

**I6. Schur's identity follows from staging in the edge model.**
*Derivation · proved · hand (checked twice) · derive: a corollary of II Thm 7.6 and staging.*
- **The derivation,** for a finite series of edges, a set of symbols A and ∂ the other symbols:
  - executing A and then ∂ is executing everything. This is II Cor 5.18 under completeness, which is II Section 7's setting; for disjoint stages, II Cor 5.16(1) holds in every regime;
  - the scalar passes through by II Cor 5.17;
  - II Thm 7.6, applied twice, gives det(1 − Ω) = det(1 − Ω_AA)·det(1 − Ω^∂), where 1 − Ω^∂ is the Schur complement.
- **It is not circular:** II's proof of Thm 7.6 has no Schur step.
- **Further consequences.** The open part of staging gives Haynsworth's quotient formula.
- **In the counter model,** staging gives only the constant term of the logarithm of Schur's identity (#674 `measurement_add_context`). There the private factor is seen as exp CT log det(1 − D) and not as CT det(1 − D). Witness: D = z(x + 1/x), where the first is (1 + √(1 − 4z²))/2 and the second is 1.

**I7. Full abstraction: a shared pattern, with one shared theorem.**
*Derivation: one theorem with four hypotheses · proved by hand (F6) · paper, hand (checked) · keep the results; whether to present them as instances is for the owner.*
- **One relation.** Observational equivalence is the syntactic congruence of the reading: the largest equivalence that contexts preserve and that the reading respects [hand, checked; Myhill–Nerode]. III Prop 3.18(2) is the case on the unit.
- **A pattern in three steps:**
  1. adequacy, through a valuation that composes with execution;
  2. separation, through probes that read a triangular transform of the valuation;
  3. canonical classification, through inversion.

  Only the inversion is one theorem: masking, Record Thm 2.18, and I Thm 5.8 for derivation systems [paper]. The other two steps are proved separately in each instance (F6 corrects this sentence; see below):
  - I Thm 5.10 (STR-120), for weights;
  - I Thm 5.14 (STR-133), for counts, the cancellative case, with its own triangular inversion;
  - IV Thms 4.8 and 4.12 (RES-026, RES-030), at foci, whose proofs apply Record Thm 2.18;
  - the Lean normal forms at three foci, proved separately;
  - #674's boundary full abstraction for counters.
- **The equivalence depends on the class of contexts.** Counter contexts do not see a counter programme's minimum counter height, and contexts with ground arguments do [hand, checked] (I5).
- **For modules: the general half.** By staging, two modules agree in every context free of H exactly when their executions on H do [hand].
- **The normal forms depend on the model,** and none is an instance of another:
  - series of edges: the execution itself, Seiller's project (wager, graph) [Lean: #674 at d = 0, read through II Thm 7.6];
  - counter programmes: the boundary part and the closed part [Lean: #674], coarser than the execution;
  - weights: N(u) [paper];
  - counts: characters [paper].
- **One theorem (F6)** [hand, checked].
  - **Hypotheses:** adequacy, the outcome is a function of a valuation; rerouting, that function does not change when the normal form replaces the valuation; separation, probes determine the transform on the supports; inversion, equal transforms on the supports give equal normal forms.
  - **Conclusion:** equivalence in all contexts, equality of normal forms and equivalence under the probes coincide, and so does every class of contexts in between.
  - **Shared:** rerouting (I Lemma A.32, extended to semirings) and inversion (linear masking, nonlinear masking, or exact triangular inversion). Specific to each model: adequacy and separation.
  - **Instances:** all five results above. In each, the reading factors through a map of the kinds found for F1: forgetting labels, weighted cardinality, the character of the groups, the regime quotient, or the charge relabelling.
  - Above the class of contexts where adequacy holds, the relation can get finer, as with counter contexts and ground contexts.

**I8. Composition: take the sum, then execute the shared symbols.**
*Derivation · proved · paper, hand, Lean · derive: associativity is staging.*
- **The levels** [paper]:
  - groupoids: I Thm 3.11 (STR-066) and Cor 3.14 (STR-068), with the laws of sums before it;
  - series: II Cors 5.15 and 5.16, Thm 5.24, Cors 5.28 and 5.31;
  - Prog: III Lemma 2.6 and Thm 2.8.
- **Associativity in Prog is I Cor 3.14(6) at 1** [hand]. Associativity is an instance of staging, and composition is a special case of staging, not its source.
- **Privacy is one condition.**
  - II Def 5.23 states Paper I's (P1) and (P2) [paper].
  - (P1) is Prog's typing condition and (X2)'s side condition, which is exact [Lean: #679 `Series.staging_iff`].
  - (P2) holds automatically under completeness and can be localised to A ∖ B [paper: I Thm 3.11 (STR-066), II Cor 5.26].
  - For A ⊆ B, (P1) relaxes to separation from X on A (I Thm 3.11, its separation part, STR-066) [paper]: whenever separation fails, staging fails for programmes with the same requirements (Record Prop 2.2), as Record Prop 2.1(2) (STR-067) shows for (P2).
- **One obstruction:** I Thm 6.6 (STR-160), III Ex 2.13 (LOG-012) and II Ex 5.27(2) (ALG-066). II Cor 5.22 (ALG-061) explains it: structural maximality is completeness after a freezing computed from the whole programme [paper; the unification is hand].

**I9. The trace and the wires law.**
*Derivation · proved · paper, Lean · derive the identity laws and the merge step from the wires law.*
- **The trace** of Prog is a merge of symbols followed by execution [paper: III Prop 2.12, corrected at b4852e2b].
- **The wires law:** (σ + wires_S along ρ)_S = ρ_*σ, for ρ with ρ(S) ∩ S = ∅ that fixes σ's other head symbols [Lean: #679 `Series.execution_add_wires`]. It contains both identity laws and the merge step of the trace.

**I10. Masking: two theorems and their instances.**
*Specialisation · proved; nonlinear masking over semirings and the Boolean rows as its instances, by hand (F7) · paper, Lean, hand · keep the two theorems and derive the instances.*
- **Two theorems.**
  - Linear masking (Record Thm 2.18) holds for any commutative monoid and a finite order, and is exact when the monoid is cancellative up to absorption.
  - Nonlinear masking (I Thm 5.8) holds for derivation systems with values in [0, ∞] only.
  - Linear masking with values in [0, ∞] is a case of nonlinear masking (Paper I, after Def 5.7).
  - **Which value systems nonlinear masking allows** [hand, checked; F7]. Over a commutative semiring, with coefficients from a set C, it holds on well-founded systems exactly when the sum is cancellative up to absorption and if b + c₂x = c₂x, then c₁b + c₃x = c₃x, for all coefficients. Off well-founded systems it also needs no zero divisors. The instances are in 5.3.
  - On well-founded orders both theorems are instances of one inversion of a triangular transform over a monoid cancellative up to absorption, given rerouting [hand, checked; F7]. Nonlinear masking off well-founded systems, which I Thm 5.10 needs, has its own argument.
- **The six places:**

  | Monoid | Order | Place |
  | --- | --- | --- |
  | any commutative monoid; exact when cancellative up to absorption | finite order | I Def 5.7, Record Thm 2.18 (STR-116, STR-115) |
  | [0, ∞], with 0·∞ = 0 | derivation systems, for locally finite functions | I Def 5.7, Thm 5.8 (STR-116, STR-118) |
  | [0, ∞] | flows by generality | IV Def 4.7, Thm 4.8 (RES-025, RES-026) |
  | Booleans | literals by generality | Record Thm 1.6 (STR-227), most general obligations |
  | Booleans | flows | IV Prop 4.5(3) (RES-023), maximal flows |
  | the monoid of the regime | flows | IV Def 4.11, Thm 4.12 (RES-029, RES-030) |

- **Status** [paper]. IV's proof of Thm 4.8 applies Paper I's masking theorem in [0, ∞], and names the Boolean case. Lean has only the [0, ∞] instance.
- **The Boolean rows are instances** [hand, checked; F7]. Put ∞ on the literals or flows and order them by generality: masking leaves the most general ones. This gives the equivalence of (b) and (c) in Record Thm 1.6(2) without fresh symbols, the antichain half of 1.6(1), 1.6(3) given (a) ⟺ (b), and the equality and rank parts of IV Prop 4.5(3). Each row keeps parts of its own: adequacy, separation through fresh symbols, and the complexity bound.
- **Masking is absorption by a one-point focus** [hand, checked]. With III Def 3.12, p is masked exactly when u(p) is absorbed by the focus {u_{>p}}. This identification is pointwise only [hand, checked; F7]: the normal form is not monotone, so it is no closure operator, and at F_fin the least element of a closure is the empty point.
- **Distinction: N and N_φ represent different equivalences** [paper; values checked]. N represents equal ground weights; N_φ represents equivalence at φ.
  - Witness: IV Ex 1.1 (RES-001), where x∘u = log 4·[ ] and x∘v = ∞·[ ].
  - Neither extends to infinitely many flows (IV Section 4.5).

**I11. Width and cycle rank.**
*Distinction · proved · paper · keep distinct, with distinct names (Section 7).*
- **The two notions:**
  - width, Paper IV's rank (IV Def 2.3, RES-004): the number of distinct variables of a flow;
  - cycle rank: links − instances + 1. The record's Section 5 calls it "rank"; III Section 6 and IV Prop 7.4 call it cycle rank.
- **Witnesses** [paper]:
  - the ground rule [a⁻(nil), a⁺(nil)] has width 0, and its cycles have cycle rank 1;
  - IV's scanner gives width 2^D from one class of accepted interactions, a path, of cycle rank 0 (IV Thm 3.3, RES-013; as a composite, IV Prop 3.8, RES-015).
- **Width at three levels:** the flow, the series (a supremum over flows of nonzero weight), and the closed predicate. The rank at a focus is the width of the normal form (IV Thm 4.53, RES-041) [paper; Lean in part].
- **Cycle rank 1 and heights:** given (H), uniform height holds exactly when the least heights of the connected matchings of cycle rank 1 are bounded (IV Prop 7.17(2), RES-120) [Lean: #842 `uniformHeight_iff_cycleRankOne`].

**I12. The covering law and the zeta formula.**
*Identity with Hall's count, and specialisation · proved · paper, hand (checked), Lean · cite Hall; derive the instances.*
- **Record Prop 5.11 (STR-218) is M. Hall's count** of the subgroups of finite index of the free group of rank r [hand, checked by the exponential formula at r = 1 and 2]:
  - Σ_n a_n(F_r) zⁿ/n = log Σ_n (n!)^{r−1} zⁿ.
- **Cycle rank 1** gives −log(1 − z), and with a step matrix −log det(1 − Ω):
  - exact for ground rules and series of edges [paper: IV Prop 5.7 (RES-050), II Thm 7.6];
  - a bound for balanced rules with variables [paper: IV Thms 5.5 and 5.6];
  - exact through exterior powers [paper: IV Thm 5.9].
- **Cycle rank at least 2** gives factorial growth [paper: III Lemma 6.8, Thm 6.9].
- **Weights refined by cycle rank** (Record Rem 5.13, STR-239) determine, for each V and r, the number of minimal interactions with V instances and cycle rank r, and so decide when the closed classes of two plain programmes, finite in each degree, are equivalent. Tag splits read them off the weights alone: the closed classes of two plain programmes, finite in each degree, are equivalent exactly when every tag split of the two has the same weights in each degree (Record Cor 5.14, STR-240). On two classes of ground plain programmes the weights decide without splitting (Record Prop 5.29, STR-241), through two analytic lemmas: exponentially small functions (Record Lemma 5.27, STR-242) and a rigid function (Record Lemma 5.28, STR-243) [paper]. Tag splitting is a concrete probe for the observability of closed classes (I7): two such programmes with equal weights are told apart, if at all, by the weights of a tag split (Record Cor 5.14).
- **Lean:**
  - the matrix law Σ tr(Ωᵏ)/k = −log det(1 − Ω) is in #674;
  - only finiteness is on main.
- **Counter rules are Paper IV's rules** (IV Def 5.1, RES-044). The counter classification is a corollary of main's classification of cyclic words [Lean: #674]. IV Thm 5.14(1), two stacks on one symbol, is the instance with two counters: 2n·a_{2n} = C(2n, n)² w^{2n} counts the closed walks on ℤ² [hand; numerical checks in two dossiers].
- **Where acceptance factors through a group** [hand, checked; F8a]:
  - exactly when, at each state of the canonical control (the two ends of each rule, identified when one rule follows another in a solvable cycle), solvable cycles are closed under inserting and deleting solvable cycles. The group is then a canonical groupoid, whose vertex groups are torsion-free;
  - rules acting equivariantly on a free G-set suffice. Counter rules give ℤ^d, through the bicyclic monoid for one counter; ground rules give the trivial group; four rules on one symbol give Thompson's group F;
  - stacks with two symbols fail: pop then push is solvable for each symbol, but not the four together. The cause is products that are empty, not E-unitarity;
  - the closed part is then a trace over the group ring, −log of a Fuglede–Kadison determinant for small weights. For ℤ^d it is the Mahler measure of det(1 − Ω), which is #674's constant-term formula;
  - staging splits as a Schur complement over any group, the group-ring form of I6.

**I13. Observation and valuation.**
*Representation · proved, with one map by hand · paper, hand · keep the bridge.*
- **The map.** Paper III's outcome is Paper I's weight observation at z = 1, with labels forgotten [hand, from II Thm 4.9, III (X1) and I Cor 3.14(3)]. Paper I's weight equivalence implies Paper III's at every focus.
- **The converse fails three ways:**
  - degree, a loss forced in plain unification, where degrees cannot be kept in a compact closed category with finite coefficients (I3; F4);
  - labels;
  - the reading.
- **The valuation law:** V(X_B) = Log E_B[Exp V(X)], for μ and for the cycle index [paper: II Thm 4.9, II Cor 6.21].
- **Readings that are not valuations:**
  - grounding [paper: II Ex 6.11];
  - the constant term of I5 [hand, checked].

**I14. Completions and "no requirement".**
*Identity and distinction · proved · paper, Lean, hand (checked) · unify the completions as requirements; keep "no requirement" distinct, as a selection.*
- **The two completions are two requirements** [paper: I Def 2.14]: the requirement of the programme, and the set of all literals. In Lean [Lean]:
  - the closed case is #679's `executionEquiv`;
  - the maximal case is main's `accepted_embed`.
- **Lean's `Completion.all` is not a completion.** It is Int_{A,∅}, the selection (A, ∅). The empty requirement is the requirement of no programme with a literal label, because a requirement contains what the labels require (the representation invariant, I Def 2.9) [hand, checked]. Witness: P = [c⁺] + [c⁻] and A = {c}, where `all` accepts the lone instance of [c⁺] and every requirement that contains what the labels require rejects it.
- **Structural maximality is not a model of the rules.** Under it, an occurrence on A whose label is not required survives execution [paper: I, after Prop 2.18], so support fails [hand].

**I15. Collapse is not contraction.**
*Distinction · proved · Lean · keep distinct, and rename the core structure.* The core's `Staging.Contraction` is Paper I's collapse (I Def 3.8(2), STR-060) [Lean docstring checked]. The witness is in the types:
- collapse sends interactions over Q + P to interactions over Q + r(P_A);
- contraction sends a configuration and a matching to a configuration.

**I16. Free action.**
*Identity · proved · paper, Lean · unify: one lemma.*
- Record Lemma 5.5 (STR-215) and III Lemma 2.3 (LOG-003) are one lemma [paper]; III says so, and its second sentence is sharper.
- Lean proves it twice [Lean: core `Interaction.Iso.toFun_eq_self_of_fixes`; package `Contraction.Interaction.Iso.eq_refl_of_apply_eq` and `autCard_le`]. Paper I's ledger still says "by hand".

**I17. Duplicates in the Lean library.**
*Equivalence · proved, with one question open · Lean · unify: retire the duplicates.*
- **Two interaction types,** joined by a four-module bridge [Lean: `ofSequence`, `residual_ofSequence`, `Contraction.executionEquiv`].
- **Four encodings of the isomorphism groupoid.**
- **Three Lean types for the programme:** `TranscendentalSyntax.Programme`, `Contraction.Family` and #679's `Programme`.
- **Open (Q17).** Do any core proofs use the values of `Interaction.Iso` outside the instance ranges?

**I18. Types are formal concept analysis together with double gluing.**
*Equivalence · proved for tight and interval types; the preconcept name provisional · Lean; literature, not re-read · use established names only where checked.*
- **The identities** [Lean: #680 `IntervalType.equivConcepts`, `TightType.equivConcepts`, `isClosed_iff_isExtent`]:
  - tight types are concepts;
  - interval types are intervals of the concept lattice;
  - closed predicates are extents and intents.
- **Slack types.** III Def 4.1(1) asks U ≤ pol(X): every point of the type passes every test of the type. This is Wille's condition for a preconcept [literature, not re-read]; the preconcept name stays provisional until that definition is checked. The name slack is Hyland and Schalk's, and III cites their Def 8.
- **The categories.** Each category of types is topological over the base [hand]. So III Thm 4.2 (LOG-029) is the standard consequence.
- **Duals live over the opposite category** [hand]. A type on R over (C, I, K, q), with its points and tests exchanged, is a type on R over (C^op, K, I, q). Inside C, duals need more:
  - dual objects, as in Prog, where III Def 4.1(4) sets A* := (R*, X, U), a test of R being a point of R*;
  - or a closed structure with K as the dualising object, as in Hyland and Schalk.

**I19. On the unit, Paper III's scalars are Girard's phase space.**
*Identity · proved · hand (checked) · unify: name the phase space once.* On the unit, x∘u = u + x. So the polar is the phase-space dual in (Sc, +), with the focus as the pole, and the closed predicates on the unit are the facts.
- **Masking in a phase space** [hand, checked; F7]. In a monoid cancellative up to absorption, masking is absorption at a one-point focus of this kind. Sc is not such a monoid, so masking runs in Paper IV's quotients of [0, ∞] instead (I22).

**I20. Grounding and execution.**
*Representation on supports, distinction on weights · proved · paper, hand (checked) · keep the bridge.*
- **On supports,** grounding commutes with execution [paper: II Cor 6.9(3) (ALG-080) = IV Prop 4.5(1); Lean `support_commutes`].
- **On weights,** it commutes only for classes without hidden parameters [paper: II Cor 6.9(1) and (2)].
  - Witness [hand, checked]: X = [a⁻(c), h⁺(y)] + [h⁻(y), b⁺(c)] on {h} gives w₁w₂·[a⁻(c), b⁺(c)]; grounding first gives ∞.
  - IV's witness for why finitely many flows are needed is an instance [hand].
- **The kind of map** [hand, checked; F1]. Over a finite universe, grounding is a morphism from the system whose contraction is rescaled by q to the number of hidden parameters; over the Herbrand universe the factor is ∞. The track on F4 found the same factor as the laxity of grounding read as composition with ground wires.

**I21. The principal product.**
*Identity and derivation · proved · hand · derive: the principal product is composition in Prog.*
- It is composition in Prog of flows read as maps {a_j} → {a_{j+1}}.
- IV Lemma 2.6 (RES-007) is associativity of this composition. It is also (C4) followed by (C3) of the plain unification system.

**I22. The regime as Paper III's observational class of the scalar.**
*Identity · conjectured · unchecked · keep provisional until it is checked.* At the five foci, the classes computed from III Prop 3.18(2) are said to be the regimes of IV's table. The argument has not been checked independently.
- **The regimes' monoids** [hand, checked; F7]: the quotients of [0, ∞] by the identity, the support map and the total map. Masking is exact in each, and agrees with masking upstairs. The identification with Paper III's classes stays unchecked.

**I23. Finite presentation.**
*Equivalence by duality, and derivation · proved · paper, hand (checked) · derive: drop the redundant clause.*
- The test number and the number of generating points are exchanged by duality [paper: IV, after Def 8.1].
- III's definition has two clauses, cl(G) = pol(T) and cl(T) = pol(G). The second follows from the first [hand, checked].

**I24. The foci factor through retractions.**
*Identity · proved · paper · unify.* III's "focus determined by the augmentation" is IV's "verdict factors through erasure" [paper: IV Lemma 4.1 (RES-019)]:
- F_fin and F₁ factor through erasure;
- F_GoI through the plain-free part;
- F_set through ground supports.

**I25. Contraction of a product along a matching: one primitive and its derived notions.**
*Specialisation and derivation · proved · paper, Lean, hand · derive the others from the primitive, each with its own domain.*
- **The primitive** is the contraction (K·K′)/M of a product along a matching (Section 2.4).
- **Derived notions,** each with its own domain:
  - the residual of an interaction: the contraction along the matching of its links [paper: I Def 2.13 and the text after it];
  - ES2022's actualisation: the same [Lean: `actualisation_variant`];
  - the core's `resolvent`: plain contraction [Lean: `LinksMatch.residualOn_eq`];
  - fusion: the contraction of a product of two configurations along one pair with an end in each;
  - the fusion bracket: the sum of the fusions over all such pairs [paper: II Def 3.9 and Prop 3.10 (ALG-017, ALG-018), under (C3)];
  - the principal product: the contraction of a sequence of flows along the chain matching that links each flow to the next [hand] (I21).
- **Two results are instances:** I Lemma A.5 (STR-012) and IV Lemma 2.6 are (C3) and (C4) of the plain unification system.

**I26. The labelled and the plain unification systems.**
*Distinction, with a representation · proved · paper, hand (checked) · keep distinct; keep the bridge, which is forgetting labels.*
- **Witness 1** [checked against II Prop 3.17]. [c⁺(a), c⁻(b)] has a pair in the plain system, whose sorts are signed symbols, with contraction 0. Labelled by itself it has none, since c⁺(a) and c⁻(b) are not complementary (I Def 2.3).
- **Witness 2** [checked against II Prop 3.17]. A requirement on c⁺(a) separates c⁺(a) from c⁺(b) only in the labelled system, whose sorts are expressions.
- **The bridge is forgetting labels** [paper]. A labelled configuration K and its plain value Forget(K) have the same solvable matchings, and Forget(K/M) = Forget(K)/M (II Lemma 2.6, ALG-007). Forgetting commutes with D_B and with the fusion bracket (II Prop 3.18, ALG-024).
- **Labelling by itself is only a section** of forgetting, and does not commute with contraction [hand, checked]. In [c⁻(x), e⁺(x)]·[c⁺(a)], along the pair on c:
  - labelling first and then contracting gives (e⁺(a) | e⁺(x));
  - contracting first and then labelling gives (e⁺(a) | e⁺(a)).
- **So plain contraction is K/M = Forget(Self(K)/M)** for M solvable, and 0 for the other matchings, such as Witness 1's.
- **The kind of map** [hand, checked; F1]. Forgetting labels is a morphism of contraction systems that does not reflect complementarity, and "0 for the other matchings" is exactly the condition such a morphism needs. The inclusion of plain into labelled is not a morphism.

**I27. Relational contraction and ground unification.**
*Representation, not injective · proved · hand · keep the bridge.*
- An algebra map from relational tensors to ground configurations intertwines D and the projection.
- It is not injective: [2] and 2·[ ] have the same image.
- **The kind of map** [hand, checked; F1]: a morphism that reflects complementarity, over ℕ, ℤ or a subfield, whose kernel is symmetrisation. Over the Booleans there is no morphism.

**I28. Positions.**
*Equivalence · proved · hand, Lean · unify, with the species form as the reference.*
- **The species form** (Paper II): a set 𝕂[S] of configurations for each finite set S, transport along bijections, and a product into 𝕂[S ⊔ S′], associative, commutative and unital up to the bijections that move the tags.
- **#677's form:** positions drawn from one type Pos. A configuration has a finite set of positions, the permutations of Pos act, and `smul_eq_self` says that a permutation fixing every position of C fixes C. The product is defined on configurations with disjoint positions.
- **When they agree.** The forms are equivalent when Pos is infinite [hand]:
  - 𝕂[S], for S a finite subset of Pos, is the set of configurations on S;
  - a bijection between finite subsets acts through any permutation that extends it, and `smul_eq_self` makes the action independent of the choice [Lean: #677's statement];
  - every finite set embeds in Pos, and any two configurations can be moved to disjoint positions, so the product is defined up to transport.

  With Pos finite, the configurations on more than |Pos| positions are missing. With ℕ, #677 fits the package.
- **Lists and families over finite types** present the species form: a list is a configuration on {1, …, n} with an order, and the symmetric group acts on it.

**I29. The Lean contextual equivalences are coarser than Paper I's.**
*Distinction · proved · hand (checked) · keep distinct.*
- **The difference.** Lean's `ContextEquivE` and `ContextEquivN` compare plain residuals. I Def 3.13 compares labelled residuals up to variants.
- **Witness:** the labelled lists (d(a) | d(x)) and (d(a) | d(a)).
- **Correction.** Paper I's status lines say so: those of Thm 4.33 and its appendix corollary from d2e32359, and now that of Cor 3.14 (STR-068), into which Thm 4.33 was merged.

**I30. Counts and weights.**
*Distinction · proved · paper, hand · keep distinct.*
- **Counts and weights see different invariants.** The programmes with one clause [ ] of degree and weight 1, and the groups ℤ/4 and ℤ/2 acting trivially, have the same cycle index, hence the same counts by degree, and the different series ¼z[ ] and ½z[ ] [paper: II Prop 6.18]. They have the same counts in every context, since execution acts on cycle indices (II Cor 6.21) [hand].
- **Counts refined by degree differ from unrefined counts** [hand]: one clause [ ] of degree 1 against degree 2. So I Cor 3.14(8) and I Thm 5.14 concern different relations.
- **Two quotients** [hand, in outline; F4]. On programmes with groups at 1, counts and weights give two compact closed quotients. Neither determines the other, and the two together are still not faithful.

## 4. Law hierarchy

### 4.1 Staging

The general forms are the groupoid form (I Thm 3.9 with I Prop A.23) and the operator form, "selections act" (I4). In the table, D means derived and S means proved separately.

| Level | Statement | Paper | D or S | Lean |
| --- | --- | --- | --- | --- |
| operators, any selection | E_{σ′}E_σ = E_{σ·σ′} | (hand) | — | #677, for a fixed requirement set |
| one configuration, groupoids | I Thm A.17 | STR-056 | S, the base of Paper I | Lean |
| one configuration, operators | II Thm 5.7 | ALG-047 | S; D for unitary systems through s(τ, B) | #677 |
| execution, selections | I Thm 3.9, Prop A.23 | STR-061, STR-069 | D: Thm 3.9 from Thms A.17 and A.18 (families, under (C2)–(C4)) and Lemma A.15; Prop A.23 from Thms 3.11 and A.17, Lemma A.15 and Cor A.24(3) | Thm 3.9 Lean; Prop A.23 partly |
| multiplicities | I Thm 3.15; II Cor 5.8 | STR-076, ALG-048 | D | I partly; II Lean (#677) |
| polynomials | I Thm 4.9 | STR-099 | D, Thm 3.15 carried along Φ | — |
| programmes and contexts | I Thm 3.11 and Cor 3.14 | STR-066, STR-068 | D; the necessity in Thm 3.11(ii) is S | partly, trivial groups: `SymmetricClass.expansionEquiv` |
| series | II Cors 5.9, 5.15(3) and 5.18, Prop 5.19 | ALG-049 to ALG-058 | D | `Contraction.hide_hide_add` |
| weights | I Thm 5.5(3); II Thm 5.24 | STR-109, ALG-063 | S (orbit–stabiliser; algebraic) | `weightedExecution_union_hide` |
| sets and counts | I Thms 3.11, 5.4 and 6.4 and Cor 3.14; Record Cor 2.4; II Cors 5.12 and 5.32 | | D | core `hide_hide_sameClauses` and companions |
| flow | II Thm 4.18(1) | ALG-038 | S; derivable, since the flow is execution with no requirement | — |
| at 1 | III Lemma 2.6 (X2); II Cor 5.28 | LOG-006, ALG-067 | S in III; D in II | #679 `Series.execution_staging` |
| rules | axiom (X2) | | — | #678, the field `ExecutionRules.execute_add_execute` |
| matrices | Schur's identity, Haynsworth's quotient formula | (hand, I6) | D | #674, proved separately |
| counters | constant term of the logarithm of Schur | (hand, I6) | D | #674 `measurement_add_context`, separately |

**Proposal for the owner.**
- **Keep two proofs:**
  - the groupoid form;
  - the operator form. It is needed separately only for systems that are not unitary, and it is the cheaper route in Lean.

  II Lemma 4.8 joins them. Derive the rest.
- **In Lean,** weighted staging follows from the groupoid equivalence together with the rule that groups enter only as weights. One fibre-sum lemma remains.

### 4.2 The rules of execution

- **The rules** of III Lemma 2.6, together with relabelling and the identity law, hold at 1 [paper; Lean #679]. They make Prog compact closed in any model [Lean: #678].
- **(X3) follows from (X2), σ_∅ = σ and support,** with no disjointness hypothesis [hand, checked; Lean: #678 `independent_of_rules`, #679 `Series.execution_independent`].
- **The module law** is (X2) with S = ∅.
- **The wires law is independent of the other rules.** Three models satisfy everything else and fail it:
  - graded series under completeness (III Rem 2.11);
  - the vacuum model, in which executing on R keeps the clauses with no literal on R [hand, checked against #678's class];
  - the labelled system at 1, which has no wire although every sort has a unit [hand, checked; F5].
- **(X2)'s side condition is exact** [Lean: #679 `Series.staging_iff`].
- **Answered (Q8, Q9 in part, F5)** [hand, checked; Section 9.1]:
  - support is independent of the other rules: sets of symbols, with execution the identity, satisfy all the others;
  - (X1) is a theorem about each model at 1, and the proof that Prog is compact closed does not use it;
  - the trace follows from the rules;
  - the wires law holds exactly when a unit series exists, and the wire is then unique.

### 4.3 Composition from execution

Composition in Prog executes the shared interface, and its associativity is staging (III Thm 2.8, LOG-008) [paper]. #678 proves compact closure in Lean for every model of its rules:
- relabelling along injections;
- literals and wires;
- execution with support;
- (X2);
- (X3), which is redundant (4.2);
- relabelling commuting with execution;
- the wires law at identities.

So the compact closed structure needs nothing from unification [Lean].

### 4.4 Exactness and idempotence

**The law.** The tower of executions is exact exactly in the covering regime. The covering regime of II Def 5.2 (ALG-043) is the covering condition of I Thm 3.11.

**Exactness at three levels** [paper]:
- I Thm 3.11, its exactness part (STR-066);
- II Cor 5.9(3) (ALG-049);
- II Cor 5.16(3) (ALG-055).

**Idempotence** [paper]: Record Thm 2.7 (STR-082) and II Thm 5.14(1) (ALG-053).

**Lean:** #677.

### 4.5 The correspondence

II Thm 3.15 (ALG-022) needs (C1) and (C3), with (C4) for global contractions and (U) to read it through groupoids.

**Instances:**
- II Lemma 4.8(3);
- II Thm 4.9;
- II Prop 4.22.

**Witness that the correspondence needs (C3).** With rigid variables, which satisfy (C1), (C2) and (C4) but not (C3), staging still holds but the correspondence fails in degree 3 [paper: II Obs 3.59(2)].

### 4.6 Presentation invariance

**Where it is stated** [paper]:
- I Lemma A.15(4) (STR-054);
- I Thm 5.5(1) and (2);
- II Cor 4.10 (ALG-034);
- III (X1).

**The merging step** (I Lemma A.31, STR-401) [paper]. Merging the indices of a programme given by a skeletal presentation with trivial groups, along a map that keeps degrees and adds their weights, keeps the groupoid weight of every set of interactions closed under isomorphism and of its preimage, beside every programme, degree by degree. It carries I Thm 5.5(2) (STR-109) and Lemma A.36 (STR-255), and Prop 8.1(1) (STR-124) and Thm 8.5(2) (STR-253) of the maximality supplement.

**Lean:**
- #679 `Programme.Presents.execution_eq`;
- main `weightedExecution_eq_of_programme_eq`.

### 4.7 Valuation and adequacy

**Valuation of an execution.** V(X_B) = Log E_B[Exp V(X)] (I13).

**Adequacy: the outcome depends on the module only through its valuation** [paper]:
- I Thm 5.5(2), for weights;
- I Cor 5.13(2), for counts;
- I Prop A.22(2), for sets.

The exception is grounding (I20).

### 4.8 Masking and minimisation

**Record Thm 2.18** [paper]:
- N keeps sums over up-sets and is idempotent;
- it represents the kernel of the transform exactly in monoids that are cancellative up to absorption, and that condition is necessary;
- N(u) is the least element of its fibre for deletion.

**I Thm 5.8** [paper] is the same for derivation systems with values in [0, ∞], for locally finite functions.

**Minimisation.** The least element minimises every measure that does not grow when values are deleted [paper: Record Thm 2.18(4), IV Thms 4.8(4) and 4.53(4); Lean `normalRank_minimal`].

### 4.9 The covering law and the zeta formula

These are I12. The formula takes the same shape at each place:

| Place | Formula |
| --- | --- |
| III Ex 6.1; IV Prop 5.2 | −log(1 − w) |
| IV Prop 4.4, reverse probes | −log(1 − λŵ) |
| IV Prop 5.7; II Thm 7.6 | −log det(1 − Ω) |
| IV Thms 5.5 and 5.6, balanced rules | bounds by tr Ωⁿ and −log det(1 − Ω) |
| IV Thm 5.9 | ζ = Π_k det(1 − zΩ_k)^{(−1)^k}, by exterior powers |
| IV Prop 5.12, one stack | ζ = 1/det(1 − Ξ); it agrees with #674's formula where both apply [hand; numerical checks in the dossier] |
| acceptance through a group Γ (F8a) | (τ ⊗ Tr)(−log(1 − Ω_Γ)), a trace over the group ring; for ℤ^d, the Mahler measure of det(1 − Ω) |
| IV Thm 5.14(1) at wz = 1/4 (F8a) | log 4 − 4G/π, where G is Catalan's constant |

The F8a rows are by hand, checked. When acceptance factors through ℤ the zeta function is algebraic, and through ℤ^d its logarithmic derivative is D-finite [hand; Lipshitz's theorem, not re-read].

### 4.10 The width law

Width at most 2 is closed under composition and execution, and width 3 is not. The same line appears at four levels [paper]:
- flows: IV Thm 3.1 and Prop 3.8;
- categories: IV Thm 3.2;
- observation: IV Cor 4.54, Prop 4.6 and Thm 4.55;
- decision: IV Thms 6.6 and 6.14.

IV claims no theorem linking the lines, and there is none (F8b, answered in Section 9.1) [hand, checked]:
- closure and tractability separate both ways. Balanced flows of width at most k and height at most h have residuals of bounded size and decisions in P, but are closed under the principal product only when k ≤ 2 or k ≥ 2^h. All balanced flows together are closed, yet their decisions are EXPSPACE-complete;
- polynomial residuals put existence in PSPACE, and at width 3 no map that commutes with the steps has polynomially bounded images;
- the lines share only their trigger: a flow with three pairwise incomparable variable addresses.

### 4.11 Observation factors through a retraction

This is I24. Observational equivalence contains the kernel of the retraction. Consequences:
- III Thm 5.5;
- IV Prop 4.13;
- the cone description at F_set (IV Thm 8.13).

## 5. Model map

### 5.1 Contraction systems

| System | Satisfies | Fails | Source |
| --- | --- | --- | --- |
| labelled unification | (C1)–(C4), (U), (R), realisation by fusion | — | I Lemma 3.4 (STR-048); II Prop 3.17(1) cites it. Lean: `labelledSystem`, with (C1)–(C4), (U) and (R) |
| plain unification | (C1)–(C4), (U), (R) | — | II Prop 3.17(2). Lean: `listSystem`, with (C1)–(C4), (U) and (R); also (C1)–(C4) on classes, in the package's `Matching.lean` |
| ground unification | all of the above; a polynomial algebra, Wick's theorem, the determinant formula | — | II Section 7 |
| relational contraction | (C1)–(C4), (U), (R) | — | II Ex 3.19 (ALG-025) |
| blocks system | unitary, (C1)–(C4), (R) | realisation by fusion | II's appendix |
| commutative unification, on ranked lists | (C1)–(C3) | (C4), (U) | II Prop 3.20 (ALG-026); no list rule that agrees with unification on (H1)–(H3) is staged, on ranked lists, II Rem 3.21 (ALG-124); lists that are not ranked are outside, II Rem 3.25 (ALG-131) |
| witnessed contraction on term graphs, any permutation theory | (C1)–(C4), (R) | (U): it holds only if λ_f = 0 for every symbol with a nontrivial group, and holds when moreover λ_f = 1 for the other symbols and ν_f = 1 | II Prop 3.23 (ALG-126); averaged, it is ordinary contraction on ranked lists, II Prop 3.24 (ALG-127) |
| depth bound | (C1)–(C3) | (C4) | II Obs 3.59(1) |
| rigid variables | (C1), (C2), (C4) | (C3) | II Obs 3.59(2) |
| the record's five systems | various | one axiom each | Record Prop 2.8 (STR-084) |
| parity system | (C1)–(C4), (R) | (U) | hand, checked |
| one-block system | (C1), (C2), (C4), (U), (R) | (C3) | hand, checked; the witness for the correction to II Section 3.5 at b27172f5 |
| square system: dots, arrows and directed squares; a diagonal of a square contracts to both orientations of the other diagonal | (C1)–(C4), (R), coefficients in ℕ | (U); a lift over ℕ or ℤ | hand, checked (F2) |

Not new systems:
- reweighted systems are selections;
- IV's flows, the counter programmes of #673 and #674, and ES2022's fragment are programmes of the unification systems.

### 5.2 Models of the rules of execution

| Model | Rules | Source |
| --- | --- | --- |
| series at 1 | all the rules, the wires law included; also [ ] ≠ 0, the absorbing scalar and the vacuum | III Lemma 2.14; Lean #679, except item (5) |
| graded series under completeness | all except the wires law | III Rem 2.11 |
| the one-point model | all; every scalar equals the identity, so [ ] ≠ 0 does not follow from the rules | Lean #678 |
| the vacuum model | all except the wires law | hand, checked; it is Record Prop 2.8(5) at 1 (F5) |
| the labelled system at 1 | all except the wires law: every sort has a unit, but there is no wire | hand, checked (F5) |
| sets of symbols, with execution the identity | all except support | hand, checked (F5) |
| plain unification with pieces: contraction only along a forest of pairs between pieces, which then merge | all; every dimension is 0, against ∞·[ ] in plain unification | hand, checked (F5) |
| structural maximality | not a model: support fails | Paper I, after Prop 2.18 |

Which contraction systems give models is F5, answered in Section 9.1.

### 5.3 Value monoids for masking

| Monoid | Kind | Normal form |
| --- | --- | --- |
| [0, ∞] | cancellative up to absorption; nonlinear masking needs finite coefficients (F7) | N deletes values absorbed by the weights above them |
| the Booleans | cancellative up to absorption | the maximal elements |
| the trivial monoid | cancellative up to absorption | everything is deleted |
| ℕ and ℝ≥0 | cancellative | N is the identity |
| cardinals | cancellative up to absorption [hand]; nonlinear masking with finite coefficients (F7) | — |
| the scalars Sc | not cancellative up to absorption [hand, witness] | masking must be done coordinate by coordinate |
| max-times on [0, ∞], with (sup C)² ≤ inf C | cancellative up to absorption, as a chain (F7) | N deletes values not above a weight above them |
| max-min on a chain, with one coefficient | cancellative up to absorption, as a chain (F7) | as for max-times |
| rings without zero divisors | cancellative; nonlinear masking on every system, and the transform is injective (F7) | N is the identity |
| ℤ/6 and the dual numbers | cancellative; nonlinear masking only on well-founded systems (F7) | N is the identity |
| pairs of Booleans | not cancellative up to absorption; part (1) of nonlinear masking holds and (2) fails (F7) | — |

The F7 rows are by hand, checked. An idempotent monoid is cancellative up to absorption exactly when it is a chain [hand, checked; F7].

### 5.4 Foci and categories with a focus

- **The foci.** Seven: F_fin, F₁, F_e, F_GoI, F_set, φ₊ and F_pow. III Prop 3.17 classifies them as bounded, absorbing or neither.
- **Categories with a focus:**
  - Prog;
  - Kar(Prog) (III Lemma 7.3);
  - the chain Prog₁ ⊆ Prog₂ ⊆ Prog_bal ⊆ Prog_flow ⊆ Prog_pf ⊆ Prog, of compact closed subcategories: balanced flows of width at most 1 and 2, balanced flows, flows, and morphisms without plain terms. Prog₁ and Prog₂ are IV Thm 3.2; the rest are [hand]. Width at most 3 is not closed under composition (IV Prop 3.8). For each height h, the balanced flows of height at most h give a compact closed subcategory Prog_{bal,h}, and inside it width at most k is closed under the principal product exactly when k ≤ 2 or k ≥ 2^h [hand, checked; F8b];
  - double gluing G(Prog) at the focus "true" (III Rem 5.46);
  - #680's arbitrary categories, and commutative monoids with a predicate.

### 5.5 Points and programmes

- **Finite flat points** (IV Def 4.2). They are the Lean flow families.
- **Programmes of rules,** whose classes have cycle rank 1 (III Thm 6.9(5)).
- **Counter programmes and the charged edge model,** a series of edges over K(x) (I5).
- **Projects** (II Section 7).
- **The periodic graph X × ℤ^d** [hand].
- **Located linear programmes** (core `Staging/Locations`), which satisfy the plain staging conditions.
- **ES2022's system** (`Sources/`), which models the sources.

## 6. Result families and roles

Each family has five labels:
- **role:** foundation, structural law, characterisation, representation, bridge, model, obstruction, infrastructure, or research record;
- **significance:** principal (a headline result of the theory), core (needed on its main line), or supporting;
- **mathematics:** what to do with the results themselves;
- **Lean:** what to do with the formal code;
- **papers:** where the results go. This column is a proposal for the owner.

The mathematics and the artefact are judged separately: a family can be core mathematics with code that should be extracted or replaced.

| Family | Role | Significance | Mathematics | Lean | Papers (proposal) |
| --- | --- | --- | --- | --- | --- |
| contraction systems (I 4.2–4.6, II 3.1–3.9) | foundation | core | one definition: structural primary for groupoids, linear the generalisation (I1) | #677: core, once it has the unification instance | state once, with Paper I's systems as the unitary case |
| systems that separate the axioms (Record Prop 2.8, II Prop 3.20, Rem 3.21, Prop 3.23, Obs 3.59; parity, one-block) | obstruction | supporting | one table of systems against axioms, with witnesses (5.1) | examples | one table |
| staging (I Section 3, II Sections 5.2–5.3, III (X2)) | structural law | principal | two proofs, the groupoid and the operator form; the rest derived (4.1) | groupoid staging core, extended to programmes with groups; weighted staging derived | one law, with the levels as corollaries |
| weighted cardinality and the correspondence (II Section 4, I Lemma A.28, I Thm 5.5) | bridge | core | keep | — | keep |
| the polynomial functor (I Section 4) | representation | core, possibly principal (F4) | the square with series is proved by hand (F4, checked); whether that makes the family principal is for the owner | missing | keep; add the square |
| programmes with groups (I Sections 2–3; #659) | foundation | core | keep; F4: at 1 they form a bicategory, whose category of 1-cells up to equivalence is compact closed and maps fully onto Prog | #659: extract and replace; it is the only Lean model of programmes with groups; F4 gives the target | — |
| plain staging (I Section 6, Record Section 3; core `Staging/`) | the limits of plain representations | supporting | the positive theorems become instances; the conditions, mechanisms and witnesses stay | supporting | compress to the conditions and witnesses |
| the rules and Prog (III Section 2; #678, #679) | structural law | principal | keep; F5: every system in the papers' form gives a model, with the wires law exactly when it has a unit series | #678: core, with an instance at 1 from #679; a model instance can follow F5's theorems | keep |
| the flow (II Section 4.4) | special case of staging, plus the flow equation | supporting | derive from staging | — | keep as a corollary |
| regimes, exact conditions and freezing (II Sections 5.1, 5.3 and 5.6) | where the operators are conditional expectations | supporting | keep | #677 | keep |
| masking and derivation systems (I Section 5.3; IV Thms 4.8 and 4.12) | the inversion method | core | two theorems: linear masking with the monoid as a parameter, and nonlinear masking over semirings under F7's conditions (I10) | linear masking for every monoid cancellative up to absorption; nonlinear masking fits a commutative semiring with a predicate for cancellation up to absorption (F7) | state them before any interaction |
| full abstraction (I Sections 5.4–5.5; IV Section 4; #674) | characterisation | principal | results to keep; F6 gives one theorem of which all five are instances | the normal forms at three foci; #674's; the triangular inversion generalises #674's induction (F6) | keep: I Thms 5.10 and 5.14 and Cor 5.15 central; the one-sided and finite parts of Thm 5.10, and Prop 8.1 of the maximality supplement, supporting; Cor 5.13(3), the example with d = 16 in Section 5.5, and Thm A.45 as obstructions |
| observation (III Section 3) | phase space on the unit, focussed orthogonality elsewhere | core | keep | — | keep |
| types, general part (III Def 4.1 to Prop 4.13; #680) | structure over a category with a focus | core | state once over any category with a focus | #680: core; apply it at Prog | state once |
| types, Prog-specific (III Thm 4.7, Props 4.16 to 4.18 and examples) | model | supporting | model and examples | — | examples |
| the closed wire (III Thm 5.56, LOG-066) | characterisation | principal | keep: when the focus accepts [ ], interval types are complete for every formula exactly when the wire is closed | — | keep |
| factorisation of proof tests (III Thm 5.115, LOG-070) | characterisation | principal | keep: when the wire is closed, tests made from the tests that the wire passes single out the proofs of a formula; at F_e finitely many suffice | — | keep |
| III Section 5's non-closure results | examples | supporting | examples under III Thm 5.56 | — | examples |
| configurations composed whole, and the additives (III Section 8; III Thm 8.3, LOG-127; III Thm 8.5, LOG-129; III Thm 8.7, LOG-132) | construction and obstruction | core | keep: configurations composed whole form a compact closed category Cfg, and the exponential is a strict symmetric monoidal functor from Prog to it; no two interfaces have a product in Cfg (III Prop 8.4, LOG-128), while Kar(Cfg) has biproducts, whose additives on types need not coincide: at a focus that rejects the empty series, A & B ≠ A ⊕ B whenever A has a point and B a test, though not for every pair (III Prop 8.73(2), LOG-130); Kar(Cfg) is a Lafont category, Cfg is not (III Prop 8.10, LOG-133), and the dimensions of Cfg force infinite weights (III Prop 8.11, LOG-134) | — | keep |
| equal series and two configurations (III Section 8.11; III Thm 8.78, LOG-651; III Lem 8.85, LOG-658; III Cor 8.86, LOG-659) | characterisation | principal | keep: without types, two cut-free proofs of intuitionistic MELL with units have equal series exactly when de Carvalho's proof structures are equivalent, and exactly when their relations with infinite sets are equal (III Thm 8.78); a structure fixes the series (III Lem 8.80, LOG-653), the series fixes the relation with N (III Lem 8.81, LOG-654), and each configuration of positive weight is a point of that relation (III Lem 8.85); so two configurations determine the series of a proof among those of its sequent (III Cor 8.86), and one does not suffice (III Rem 8.87, LOG-660); sets of one or two elements do not separate structures (III Rem 8.83, LOG-656; III Prop 8.84, LOG-657) | — | keep; the relational step is de Carvalho's Theorem 4.36, with three implicit steps supplied in III App A.7.61 |
| exponentials and their limits (III Section 7; III Thm 7.26, LOG-107; III Thm 7.37, LOG-111) | construction and obstruction | principal | keep: the exponentials; point rigidity, the points of !A are the packings of the points of A; no slack lift characterises MELL or its intuitionistic fragment | — | keep |
| width (IV Sections 2 and 3, Prop 4.6, Cor 4.54, Thm 4.55) | resource law | principal | keep; F8b: the width line and the complexity line are not one theorem, and share only their trigger | `Resource*`, reorganised by Paper IV's concepts | keep |
| covering and zeta (Record Section 5, III Section 6, IV Section 5, II Section 7) | counting law | core | keep; cite Hall (I12); add the trace over a group (F8a) | cyclic words and matrices: supporting, below the model | keep |
| complexity (IV Section 6) | decision procedures | principal | keep | — | keep, as a principal result of Paper IV |
| fragments (IV Section 7) | decision procedures | supporting | keep; uniform height holds exactly when (H) holds and the least heights of the connected matchings of cycle rank 1 are bounded (IV Prop 7.17, RES-120), and one repeated context has eventually periodic solvability with bounded heights (IV Prop 7.18, RES-121) | — | keep |
| observational order (IV Thm 4.17, RES-035; IV Prop 4.18; IV Thm 4.20, RES-037) | characterisation | core | keep: the order at each focus on finite flat points, and the chain of flow orders with witnesses that the converses fail; rectangle weights (4) do not give the order (3), since a tape test separates a pair that satisfies (4) (IV Prop 4.34, RES-124), and (3) and (4) agree in the rectangular cases (IV Cor 4.24, RES-123), through rectangular anchors (IV Thm 4.23, RES-122) | — | keep |
| finite presentations under tensor (IV Thm 8.7, RES-091) | presentation resources | core | keep: at F_set the finitely presented tight types form a \*-autonomous full subcategory, and a tensor of types with test numbers m and n needs at most mn + m + n tests, a bound that is attained; finite bases alone are not closed under duals, since a formula stands for a finitely based type under every interpretation of its atoms by finitely based tight types exactly when no atom occurs dualised in it (IV Prop 8.10, RES-119); at the other four foci a tensor of two of them can fail to be finitely based | — | keep |
| the order at F_set (IV Thm 8.13, RES-094) | characterisation | core | keep: the order is read from count cones | — | keep |
| test bases at F_set (IV Thm 8.15, RES-096) | presentation resources | core | keep: with no weight at [ ], a point's closed predicate is finitely based exactly when its rank at F_set is 0; with a positive weight there, the rank does not decide | — | keep |
| undecidable point equality (IV Thm 8.37, RES-098) | obstruction | principal | keep: point equality of maps given by finite programmes with weights 1 is undecidable, through two-counter machines | — | keep |
| the rest of IV Section 8 (test bases) | presentation resources | core | keep | — | keep |
| the counter transfer and boundary full abstraction (#673, #674) | bridge and characterisation | core | results to keep (I5, I7) | extract: the matrix modules are general and are the missing Lean half of II Thm 7.6; the counter results follow | IV Section 5.6, or I Section 5 |
| one obstruction (I Thm 6.6, III Ex 2.13, II Ex 5.27) | obstruction | supporting | one family, explained by II Cor 5.22 | — | one family |

**Lean families without a paper family** (main at 603d9447, and the open pull requests):

| Family | Role | Lean |
| --- | --- | --- |
| terms and the certified unifier | infrastructure | core; internals in a unification sub-layer |
| the unifier's fuel branch (7 modules) | infrastructure | retire to the archive tag |
| interactions | foundation | core, with isomorphisms as bijections of Fin (Q17) |
| execution and completions | foundation | core; completions as requirements, with "no requirement" as a selection (I14) |
| labelled execution (`Execution/Labelled/`, with its staging in `Staging/Labelled/`) | foundation | core; rename (Section 7) |
| tests (`Sources/Tests/`) | models of the sources | supporting; trefoil is fidelity to the sources |
| the package's algebra | structural laws on values | core |
| the translation bridge between the two interaction types | infrastructure | retire once there is one type |
| `Quantitative*` | mixed | split: what Paper IV cites becomes supporting theory in a focus layer; tomography, log series and the duplicate fibre sum are research record |
| ground relations | model | supporting |
| the sources and their audit | models of the sources | the audit is a separate target |
| examples | models and witnesses | arranged to mirror the graph |

## 7. Naming registry (provisional)

The core vocabulary (`docs/essential-vocabulary.md`), adopted provisionally for future writing by the owner on 2026-12-16, settles these problems where it covers them; its Section 7 lists the names the owner decided. `docs/vocabulary.md` is the inventory of current usage. The rest of this section lists problems and candidates only. Nothing has been renamed in the papers or in the Lean library. Each problem names its situation (Section 1).

**One name, different objects (distinguish).**
- **Programme:** the groupoid of I Def 2.9; the family of III Def 2.2; three Lean types. Candidates: "programme" for the groupoid; "weighted plain programme" for III's; one Lean `Programme`.
- **Residual:** II Def 2.3 calls K/M a residual; Paper I's residual is that of an interaction; Lean has `resolvent` and the core's labelled `residual`. Candidates: "contraction K/M" for configurations; "residual" for interactions; `resolvent` becomes `plainResidual`.
- **Contraction:** the pair operation; the core's `Staging.Contraction`, which is collapse; IV Prop 7.15 "Contraction"; III's contraction rule. Candidates:
  - keep the word for the pair operation;
  - rename the core structure `Staging.Collapse`;
  - retitle IV Prop 7.15;
  - say "the contraction rule" in III.
- **Fusion:** fusion is along one pair with an end in each factor; the fusion bracket is the sum over such pairs (I25). Decided (the owner, 2026-12-16): "fusion" is dropped for future writing; it is contraction across a product, and the bracket keeps its letter.
- **Collapse:** Paper I's collapse, and III Thm 5.10 "The collapse theorem".
- **Type:** the type of a position, and Paper III's types. Candidate: "sort" for the first.
- **Configuration:** a configuration on S and its class. Candidate: "configuration" for the class, and "on S" for the other.
- **Clause:** three senses. "Support" cannot replace it, since a support is a set and a clause is an element. No candidate yet.
- **Value and valuation:** four senses. Candidates:
  - "weighted cardinality" for μ, with Baez and Dolan named once;
  - "at 1" for evaluation.
- **Expectation:** E_{B,R} is a conditional expectation in the full regime (II Cor 5.15). Candidates: keep "expectation" where it is one; "linking operator" in general.
- **Free:** four senses. Candidate: "with no literal on B" for II Def 2.10's B-free configurations.
- **Rank:** width, rank at a focus, cycle rank and matrix rank. Candidates:
  - "width" for flows and series: width(f) := |Var(f)|, and width(σ) := the supremum of the widths of the flows of nonzero weight in σ, 0 when there is none, and possibly ∞ (IV Def 2.3, RES-004);
  - "rank at a focus" for closed predicates: rank_φ(U) := the least width of a finite flat point v with cl_φ(=v) = U, defined only when there is one (IV Def 4.52, RES-040). The least exists, since widths are whole numbers;
  - "cycle rank" and "matrix rank" for the other two.
- **Excess:** III's (b − 1)/|V|, IV Thm 3.1(3)'s excess over 2, and a word excess in IV's automaton proofs.
- **Normal form:** the masking normal forms, and the record's "observational normal form" (Record Section 3). Candidates:
  - "masking normal form", qualified by the monoid;
  - rename the second.
- **Test:** the relations of the sources note (Sources note Def 4.1), and Paper III's maps R → I. Candidates:
  - reserve "test" for III's sense;
  - call ⊥^fin and ⊥^1 "orthogonality at F_fin" and "orthogonality at F₁".
- **Further words with two senses:** probe, principal, zeta (transform or function), transport (I Lemma A.6, IV Thm 4.12, IV's transport plans), pruning (I Lemma A.9, IV Lemma 3.9), counter (three senses), and the package's `Contraction.Labelled`.
- **Hidden:** IV's "hidden symbol" and #674's "hidden scalar". Candidates: "private" and "closed part".
- **Bridge:** IV Thm 5.5's title, and the transfer of I5. Candidate: "transfer" for the latter.
- **Prog₀** against the pattern of Prog_k. Candidate: Prog_pf.
- **Principal product:** it is not a product. Decided (the owner, 2026-12-16): "the composite of a chain" of binary clauses, Paper IV's flows, for future writing. Both views give it: the contraction along the chain, and composition in Prog (I21).
- **Shared result titles.** "Staging adds multiplicities" names two levels: I Thm 3.15 is execution, and II Thm 5.7 is operators on one configuration (I4). Twelve titles are shared across the papers in all.

**Two names, one object (unify).**
- execute and hide (Lean);
- `Completion.closed` and completeness;
- effective boundary and boundary part;
- one-sided literal family, and "lies on an interface";
- contextual and observational equivalence. Candidate: "observational equivalence", qualified by the reading and the contexts;
- module law and "inert parts";
- charge and displacement;
- control compatibility and closed walk;
- gluing and sum;
- Paper I's node and Paper IV's address, both words over {1, 2};
- Paper I's depth of a term and Paper IV's height. The record's Section 1 also says "terms of height h" for its sets Tm_h, a third sense.

**Retired words still present.**
- **"Stellar resolution":** 32 times in I, 60 in II, 6 in III and 2 in IV. Candidate: "the unification system, labelled or plain", with the literature name given once.
- **In Lean:**
  - hide and hiding, in about sixty declarations;
  - colour, in 24 names;
  - harmonic. Candidate: "trace logarithm";
  - the prefixes `Resource` and `Quantitative`.
- **LaTeX labels:** for example `def:uncolouring` for freezing.
- **Docstrings** that cite research ids, papers by commit, or the old F-items.

**Words with no conflict found (not adopted).** Fitting its definition is no reason to keep a word. Several of these were on the owner's list of unclear words (2026-12-13): focus, tight, closure, and the "wire" and "points" in closed wire and uniform point.
- focus, with Hyland and Schalk's "focussed orthogonality" named once;
- compatible, interval and tight;
- polar and closure;
- flow;
- scalar, trace and outcome;
- interface;
- masking;
- module law;
- full abstraction;
- test basis;
- uniform point;
- closed wire;
- unitary, which agrees with the unification type of Baader and Snyder;
- phase space, named once.

## 8. Formalisation priorities

A proposal. The order follows the backbone, not the ease of porting.

1. **Connect the abstract theory to the model.** The three instances exist on main:
   - the series at 1 satisfy the rules of #678 (`SortedSeries.executionRules`, `Lists/AtOne/Prog/Rules.lean`), which gives III Thm 2.8 for the real model (`CalculusProg`, `Lists/AtOne/Prog/Calculus.lean`), and under the product they give `Cfg` (`Lists/AtOne/Cfg/Rules.lean`);
   - stellar resolution is a linear contraction system of #677 that satisfies (C1)–(C4) (`labelledSystem`, `labelledSystem_axioms`, `Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`), and its algebra is Λ, with D_B and cp_{B,R} as operators on it (`labelledAlgEquiv`, `Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`);
   - the types of #680 are read at Prog: polars, closures, tensors, pars and tight types at every focus on the scalars (`Lists/AtOne/Logic/ProgPolars.lean`).

   What remains of this item is to derive the package's own operator laws from #677 through `labelledAlgEquiv`.
2. **One staging proof per level** (4.1). Derive weighted staging from groupoid staging, and plain staging from the groupoid theorem. Extend groupoid staging to programmes with groups, extracting what #659 has.
3. **II Thm 7.6 for series of edges.**
   - The closed part follows from #674 at d = 0.
   - The open part needs the classification of closed interactions of flows on several symbols.
4. **One interaction type,** with isomorphisms as bijections of Fin, and execution relative to an arbitrary requirement. This absorbs `Completion`.
5. **Masking for every monoid that is cancellative up to absorption** (Record Thm 2.18). The [0, ∞] instance is then derived, and Paper I cites it.
6. **A results map generated from the ledgers,** replacing `docs/results-map.md`.

## 9. Open questions

### 9.1 Foundational questions

Building the map raised eight questions about the foundations. Each comes from a relationship or a witness above. Answers enter the map once they are checked: all eight are answered below, F2 in part.

- **F1. What is a map between two interaction theories?** Five transfers of execution are proved separately: forgetting labels (I26), weighted cardinality (I3), counters to charged edges (I5), relational to ground contraction (I27) and grounding (I20). No notion of morphism makes "execution commutes" one theorem with these as instances.
  - **Answered** for contraction systems (record on #681, checked).
    - A morphism is a map of sorts that keeps complementarity, with linear maps of configurations that keep types, renaming, products and the unit and are compatible with contraction. A pair that becomes complementary only under the map of sorts must contract to 0.
    - Execution commutes with every morphism, with the selection pulled back, and the conditions are exact. For morphisms that send configurations to configurations or 0, the execution groupoids correspond too.
    - Forgetting labels (I26) and relational to ground contraction (I27) are morphisms. Grounding is a morphism from the system whose contraction is rescaled by the hidden parameters (I20). Counters to charged edges is a morphism followed by the constant term, which is a reading of closed values (I5). Weighted cardinality is a map between levels, not a morphism (I3).
    - II Thm 3.15 (ALG-022), II Cor 5.17(2) (ALG-056), II Cor 4.3 (ALG-029) and II Prop 6.12(1) (ALG-083) are instances.
- **F2. Can every linear contraction system be lifted coherently to individual outcomes?** Coherently means compatibly with staging, products and renaming. This sharpens Q1 (I1).
  - **Answered in part** (record on #681, checked). It depends on the weights (I1). Over ℕ and ℤ: no, by the square system. With weights 1/2 and 1 that system lifts, so the obstruction is torsion. Monomial systems, free atomic systems and products lift. Over fields of characteristic 0 it is open. Given a lift, Paper I's groupoid theorems hold with the same proofs.
- **F3. What known structure is a contraction system?** The coherence conditions of a modular operad follow from (C1) to (C4) but miss locality (C3). This refines Q16.
  - **Answered** (record on #681, checked).
    - A contraction system satisfying (C1) to (C4) is a lax symmetric monoidal functor from the category of contractions to partial maps, with product and unit everywhere defined.
    - In the literature it is a non-unital circuit algebra (Raynor), or an op over Kaufmann and Ward's Feynman category of graphs that may be disconnected. It is not a modular operad, whose graphs are connected.
    - What is new: complementarity is a relation, not an involution; contraction is partial; there is a unit for the product but no identities for contraction; and linear systems carry a basis.
- **F4. Is there a Prog that keeps the groups?** It would be a symmetric monoidal bicategory of interfaces whose weighted cardinality is Prog. Q6 is the first step and Q7 the question itself.
  - **Answered at 1** (record on #681, checked).
    - The square from polynomials to series holds (Q6, I3).
    - Programmes with their groups form a bicategory, with coherence in outline: composition is execution of the sum on the middle interface, the identities are the wires, and the associators are flattening. Its category of 1-cells up to equivalence is compact closed, and by F5's argument it is equivalent to the Int construction on its one-sided part.
    - Weighted cardinality maps it fully onto Prog and is not faithful. Prog is that category divided by two moves: groups to weights, and merging equal lists. At value foci, types see no groups.
    - The obstructions: in plain unification degrees cannot be kept in a compact closed category with finite coefficients; labels make wires idempotents, not identities; under structural maximality there is no category (Q10); composition is not bilinear.
- **F5. Which contraction systems give a model of the rules of execution?** The wires law needs configurations that act as identities. The hypothesis to test is that Prog is the Joyal–Street–Verity Int construction on a traced category of one-sided programmes. Q8 and Q9 are part of it.
  - **Answered** for the systems in the papers (record on #681, checked).
    - Each of them puts symbols on the positions of a system without symbols. With (C1) to (C4) and coefficients at least 0, it gives a model at 1 of every rule but the wires law, and each hypothesis is needed.
    - When complementary sorts have opposite signs, the wires law holds exactly when the system without symbols has a unit series: two-position configurations, summed, that act as the identity on positions of either sign. The wire is then unique. Plain unification, ground lists and relational contraction with one index set have one; the labelled system has none.
    - Q8: the trace follows from the rules. Q9: support is independent of the others, (X1) is a theorem about each model, and (X3) is derived.
    - The hypothesis holds up to equivalence: Prog is equivalent, not isomorphic, to the Int construction on its one-sided part, with execution as the trace.
    - The value of a closed loop depends on the system: ∞·[ ] in plain unification, and 0 when contraction may not close a cycle (5.2).
- **F6. Can full abstraction be one theorem,** with the class of contexts and the reading as parameters (I7)?
  - **Answered: yes** (record on #681, checked). One theorem with four hypotheses: adequacy, rerouting, separation and inversion. Rerouting and inversion are shared theorems; adequacy and separation are specific to each model. I Thms 5.10 and 5.14, IV Thms 4.8 and 4.12, and #674's theorem are instances (I7).
- **F7. Are masking and foci one structure?** Masking is absorption at a one-point focus (I10), the scalars on the unit form a phase space (I19), and tight types are concepts (I18). Also: the algebraic hypotheses of nonlinear masking, and whether the Boolean rows of I10 follow from I Thm 5.8.
  - **Answered** (record on #681, checked).
    - Not one structure: they compose. Pointwise, masking is absorption at a one-point focus. A value focus reads through weighted cardinality, then a quotient of [0, ∞] in which masking is exact, then masking there. The only single structure is the polarity built from the transform, which says nothing new.
    - Nonlinear masking holds over a commutative semiring on well-founded systems exactly when the sum is cancellative up to absorption and the coefficients satisfy one absorption condition; with no zero divisors, on every system (I10, 5.3).
    - The Boolean rows follow, for their normal-form parts; fresh symbols serve only separation (I10).
- **F8a. When does acceptance reduce to a group?** For which rule monoids does acceptance factor through a group, and is the closed part then a Fuglede–Kadison determinant over it? This is Q15.
  - **Answered** (record on #681, checked).
    - Acceptance factors through a group exactly when solvable cycles are closed under inserting and deleting solvable cycles, at each state of the canonical control. There is then a canonical groupoid, with torsion-free vertex groups.
    - Rules acting on a free G-set suffice: counters give ℤ^d, and four rules on one symbol give Thompson's group F. Stacks with two symbols fail because some products are empty, not through E-unitarity.
    - The closed part is then a trace over the group ring: −log of a Fuglede–Kadison determinant for small weights, and for ℤ^d the Mahler measure of #674's formula (I12, 4.9).
- **F8b. Is the width line one phenomenon?** Width at most 2 is closed under composition and execution, and the cost of deciding changes at the same line (4.10). Is there one theorem behind both? This is Q12.
  - **Answered: no** (record on #681, checked). Closure and tractability separate both ways, and the two lines share only their trigger, a flow with three pairwise incomparable variable addresses (4.10).

F8a and F8b were one question in the first list, and were answered separately.

### 9.2 Questions of the first pass

- **Q1.** Does every linear system satisfying (C1)–(C4) admit weighted outcomes whose values are its contractions? If so, Paper I's groupoid theorems extend to weights. Sharpened as F2, and answered in part: the question needs the weights named, and the answer is no over ℕ and ℤ, yes for monomial and free atomic systems, and open over fields of characteristic 0. The conditional clause holds as a theorem.
- **Q2.** Answered by I5 and I6. What remains:
  - the open part in Lean;
  - whether the residual programme on the boundary, up to merging equal clauses, is a complete invariant for contexts with ground arguments.
- **Q3.** Answered in shape by I7. What remains:
  - two-sided contexts;
  - weights under structural maximality;
  - counts without finiteness, where F7's toy suggests a masking theorem [hypothesis];
  - the normal form of counter programmes at absorbing foci.
- **Q4.** Answered: associativity in Prog is an instance of staging (I8).
- **Q5.** Answered by I18. What remains: the monoidal and \*-autonomous structure of the categories of types over a symmetric monoidal closed category.
- **Q6.** Answered by F4: the square from polynomials to series holds (I3).
- **Q7.** Answered by F4 at 1, with its obstructions: programmes with groups form a bicategory, with coherence in outline, whose weighted cardinality is Prog.
- **Q8.** Answered by F5: yes. Paper III's form needs one more rule, for relabelling along maps that merge symbols.
- **Q9.** Answered by F5 in part: (X1) is not a rule, (X3) is derived, and support and the wires law are each independent of the other rules. The independence of the remaining rules is open.
- **Q10.** Do series with requirements, Paper II's algebraic programmes (II Def 4.1, ALG-027), form a category under structural maximality, with privacy as the condition? Do its identity laws fail in weight, or only in counts? F4: with no further condition, composites leave the interface, and the identity laws fail in weight, since III Ex 2.13 (LOG-012) has trivial groups. Privacy as the condition is not yet examined.
- **Q11.** When do full outcomes determine a point? The dossiers prove it when some symbol is unused [hand].
- **Q12.** Answered by F8b: no (4.10).
- **Q13.** Does Record Prop 5.11's equivalence extend to symbolic programmes under (H)?
- **Q14.** At F_fin, F_GoI, F₁ and F_e, are principal predicates of finite flat points finitely based only when N_φ is ground, as at F_set?
- **Q15.** Answered by F8a: exactly when solvable cycles are closed under inserting and deleting solvable cycles; E-unitarity is not the criterion (I12).
- **Q16.** Are contraction systems coloured modular operads with an involution on colours (Kaufmann and Ward)? Refined as F3, and answered there: no.
- **Q17.** Do any core proofs use the values of `Interaction.Iso` outside the instance ranges?
