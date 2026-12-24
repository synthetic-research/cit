# Essential vocabulary

**Status: provisionally adopted by the owner for future writing on 2026-12-16, with the names decided in Section 7. Revised the same day after three external reviews (Section 8). Nothing in the papers or in the Lean library was renamed then. On 2026-12-22 the decision on requirements (Section 7, item 3) was carried out in Papers I to III; the Lean names are still to come.**

**What this note does.** On 2026-12-16 the owner said "go" to the following method:
- a core of about thirty words, each defined from lists and substitution;
- the principal results of the four papers restated using only those words, with each restatement checked against the paper;
- every word beyond the core justified by four questions.

**How it was tested.**
- The 38 principal results restated in Section 3 are:
  - 9 of Paper I;
  - 8 of Paper II;
  - 9 of Paper III;
  - 12 of Paper IV.
- Each restatement was compared by hand with the statement in the paper, at these heads:
  - Paper I at d2e32359;
  - Paper II at a8191558;
  - Paper III at b4852e2b;
  - Paper IV at e2082f50.
- Since 2026-12-22 a programme carries a requirement (Section 7, item 3). The entries and restatements that this changed were compared again with Paper I at aebc8e0f (structure/requirements) and Paper II at 36e19fc8 (algebra/requirements; its later head b6d172fa changes none of the statements used here). The result numbers in this file have since been updated to those of main at e60e961b; the ledger ids identify the results at every head.
- The test changed the core. Section 6 lists what it found and what was corrected.

**Companion files.**
- `docs/vocabulary.md` is the inventory of current usage: the words that the papers and the Lean library use now, with their counts.
- `docs/theory-map.md` gives the notions and the results that this note draws on.

## 1. How the core is chosen

**Combine before naming.** A notion gets a name of its own only when all four questions have good answers:
1. **Independence.** Is it a notion of its own, not a combination of words already in the core?
2. **Explanation.** Does naming it show structure that the combination hides?
3. **Combination.** Would saying it with core words be unnatural in the statements that use it?
4. **Recognition.** Would a mathematician recognise the name, or learn it at once?

How often a word is used is no reason to name it. Thirty is not a target either: the core has as many words as the four questions keep.

**Which words.**
- **Plain mathematical words first,** in their standard senses: predicate, isomorphism, bijection, class, operator, sum, product, matching (a set of disjoint pairs, as in graph theory).
- **A word of our own** only where plain words fail.
- **When our word collides with an older one,** from the thesis, the first paper or the literature, ours wins (the owner's rule of 2026-12-11). The older word is given once, where the notion is introduced.
- **Established vocabulary** is used where the identity with the established notion holds exactly (the theory map's principle 5).
- **Lists, not sets,** at the foundations (the owner's preference of 2026-12-09).

**One sense per word.** Each word that the core defines has one sense. Standard words keep their standard senses. A qualifier is fine where it helps, as in "pair of positions" or "the contraction of an interaction".

**Free words.** The following are used without definition.
- **Standard mathematics:**
  - set, family, finite, bijection, permutation, group, groupoid, category, functor, equivalence of categories, natural isomorphism, monoid;
  - multiset, field, characteristic, formal power series, logarithm, exponential, linear map, supremum, idempotent, conditional expectation;
  - graph, connected, tree, vertex cover;
  - predicate, relation, class, order, decidable;
  - and words of the same kind.
- **Named structures of the literature that the papers cite:**
  - compact closed category, traced symmetric monoidal category, the Int construction of Joyal, Street and Verity, \*-autonomous category, Karoubi envelope, linear exponential comonad;
  - polynomial functor and cartesian morphism (Gambino and Kock), pseudo-action, permutation character;
  - multiplicative linear logic and its exponentials (MLL, MELL), the nullary mix rule, formula, sequent, proof net, switching graph;
  - comonoid, automaton, zeta function, context, full abstraction.
- **Computation:**
  - the complexity classes NL, PL, P, PosSLP, PSPACE and EXPSPACE, with logspace and polynomial-time reductions;
  - straight-line program, two-counter machine, recursively enumerable.

## 2. The core

Each entry gives four things:
- the word, with its definition;
- its role mark;
- the source in the papers;
- where the papers now use another word, that word, as "now:".

**Role marks.** Each entry is marked with the weakest setting in which its word is defined and its results hold. The settings are the theory map's starting points (its Section 2.1):
- **[L] lists and substitution,** the unification model (I Def 2.1), where every definition of this section is given;
- **[C] contraction systems,** structural (I Def 4.2) or linear (II Def 3.1);
- **[X] models of the rules of execution:** Paper III's rules read as axioms (III Lemma 2.6; Lean, #678);
- **[F] categories with a focus** (C, I, K, q), with q a predicate on the maps I → K (Lean, #680).

An entry marked [C], [X] or [F] also has an **abstract definition** in that setting, which uses no lists. Its definition from lists is then the instance in [L]. Masking, the theory map's fifth starting point, needs no core word: its words are defined in place (Section 5). The owner approved these marks on 2026-12-16 (Section 7, item 4).

### 2.1 Lists and substitution

1. **Symbol, variable.**
   - **Role:** [L]. The other settings use symbols only as the elements of a set: a contraction system gives a symbol to each label that has a partner (I Def 4.2), and an interface is a finite set of signed symbols (entry 24). Variables and nil belong to [L] alone.
   - **Definition:**
     - a set of symbols, one of them designated, nil;
     - a countably infinite set of variables.
   - Sym is the set of all symbols. Papers III and IV assume infinitely many symbols, and the results that need this say so.
   - **Source:** I Def 2.1; III Def 2.7.
2. **Term.**
   - **Role:** [L] alone.
   - **Definition:** a variable, a symbol, or (t, u) for terms t and u. A term is ground when it has no variable.
   - **Source:** I Def 2.1.
3. **Literal.**
   - **Role:** [L] alone. In a contraction system, the partner relation and the symbols of labels do the work of signs and symbols (entries 8 and 9).
   - **Definition:** f^s(t), with:
     - a symbol f;
     - a sign s, + or −, whose opposite is s̄;
     - an argument t, a term.
   - A literal is on A when its symbol lies in the set A.
   - **Source:** I Def 2.1.
4. **Expression.**
   - **Role:** [L] alone.
   - **Definition:** a term or a literal.
   - **Now:** "plain term" for an expression that is a term.
   - **Source:** I Def 2.1.
5. **List.**
   - **Role:** [L]. Its counterpart in a contraction system is an element of 𝕂[S], and the product of lists is the system's product (I Def 4.2(3)). Section 7, item 5 keeps "configuration" as the word for the counterpart (adopted provisionally, 2026-12-16).
   - **Definition:** expressions at the positions of a finite set; [e_1, …, e_n] has the positions 1, …, n.
   - The **product** K·L puts two lists side by side, with their variables renamed apart.
   - **Now:** "juxtaposition", and the product of configurations.
   - **Source:** I Def 2.1 and Section 2.1; II Def 2.1.
6. **Substitution.**
   - **Role:** [L] alone.
   - **Definition:** θ gives each variable a term. It acts on expressions, and on a list position by position; θσ applies θ, then σ.
   - e[θ] is an **instance** of e. It is a **proper instance** when e is not also an instance of e[θ].
   - A **renaming** sends variables one-to-one to variables.
   - Two lists are **variants** when a bijection of positions and one renaming carry one onto the other.
   - **Source:** I Def 2.1 and Section 2.1; IV Def 4.7.
7. **Unifier.**
   - **Role:** [L]. Its counterpart in a contraction system is the definedness of a contraction: a matching N of C is solvable when C/N is defined (I Def 4.2(4)).
   - **Definition:** a substitution that makes the two sides of each given equation t ≐ u equal. The equations are **solvable** when they have a unifier.
   - A unifier θ is **principal** when every unifier is θσ for some σ. It is unique up to renaming.
   - **Source:** I Def 2.2, Lemma 2.3.
8. **Partner.**
   - **Role:** [C]. **Abstract definition** (I Def 4.2(1); II Def 3.1): the labels of a contraction system carry a symmetric relation, being partners, and each label that has a partner has a symbol, the same for partners. Literals that are partners as below are the instance in [L] (I Lemma 4.5).
   - **Definition:** two literals are partners when they have one symbol and opposite signs, and their arguments have a common instance once their variables are renamed apart.
   - **Now:** "complementary".
   - **Source:** I Def 2.5.
9. **Label, labelled list.**
   - **Role:** [C]. **Abstract definition** (I Def 4.2(1)–(2) and Section 4.1): a contraction system has a set of labels, and each C ∈ 𝕂[S] gives each position of S a label; transport along a bijection carries the labels along it. The groupoid of the system has the pairs (S, C) as objects, and as morphisms (S, C) → (S′, C′) the bijections s with s_*C = C′. Labelled lists with the isomorphisms below are the instance in [L] (I Lemma 4.5).
   - **Definition:** in a labelled list each position has:
     - a value, an expression;
     - a label, an expression of which the value is an instance.

     The values share the variables of the list. Each label has variables of its own and is taken up to renaming on its own.
   - A list is **labelled by itself** when each label is its value.
   - An **isomorphism of labelled lists** K → K′ is a bijection s of positions such that:
     - one renaming carries the value at each position r of K to the value at s(r);
     - the label at s(r) is a renaming of the label at r.

     Two labelled lists are variants when there is one. Labelled lists with these isomorphisms form a groupoid.
   - Links read labels.
   - In a contraction system (Section 4.1) each position has a label, and contraction keeps the labels.
   - **Now:** "type" of a position, and R_c for the groupoid.
     - In Paper I's model the types are the labels up to renaming (I Lemma 4.5; II Prop 3.17).
     - For Paper II's lists without labels, a literal f^s(t) has the type f^s, its label f^s(x) up to renaming, and a term has one further type.
   - **Source:** I Defs 3.1 and 3.3; I Def 4.2.
10. **Class of a list.**
    - **Role:** [C]. **Abstract definition** (Paper II, Section 3, after Def 3.1): the isomorphism class [C] of (S, C) in the groupoid of the system. Classes multiply by [C][C′] = [CC′], with the class of the unit as unit, and they span the algebra Λ(𝕂).
    - **Definition:** [K], the list K up to variants, labelled or not.
    - Classes multiply by [K][L] = [K·L], with the unit [ ], the class of the empty list.
    - **Three levels stay distinct:**
      - a list keeps its positions;
      - its class forgets them;
      - a programme keeps more than the classes of its lists: each clause has its own group (entry 14), so two programmes with the same classes may differ.
    - **Now:** "configuration", in the sense of a labelled list up to variants (I Def 3.3). Papers I and II also use "configuration" for the objects of a contraction system, which have fixed positions (Section 4.1). This note keeps the word only in that second sense.
    - **Source:** I Section 2.1, Def 3.3; II Defs 2.1 and 2.2.

### 2.2 Contraction

11. **Pair of positions, matching.**
    - **Role:** [C]. **Abstract definition** (I Def 4.2(4); II Def 3.1): a pair of C ∈ 𝕂[S] is a two-element subset of S whose labels are partners, on B when their symbol lies in B, and a matching is a set of disjoint pairs. The two conditions below, with and without labels, are its instances in [L] (II Prop 3.17 for lists without labels).
    - **Definition:** two positions of a list that may be linked. The condition depends on the list:
      - **without labels,** the two positions hold literals with one symbol and opposite signs;
      - **with labels,** their labels are partners (entry 8). Their values then have one symbol and opposite signs, since each value is an instance of its label.

      A pair is **on B** when its symbol lies in B.
    - A **matching** is a set of disjoint pairs of positions.
    - **Three conditions stay distinct:**
      - partners: a condition on two labels, which asks for a common instance;
      - a pair of positions: the condition above, read on the values when there are no labels and on the labels when there are;
      - solvable: a condition on a whole matching, whose equations must have one unifier together (entry 12). Each pair of a matching may be solvable alone while the matching is not.
    - **Source:** I Def 2.7; II Def 2.3.
12. **Contraction.**
    - **Role:** [C], the primitive of the setting. **Abstract definition** (I Def 4.2(4); II Def 3.1): for a matching N of C ∈ 𝕂[S], the contraction C/N lies in 𝕂[S ∖ ∪N] and may be undefined. In a linear system it is a finite linear combination of such elements, possibly 0. The axioms (C1)–(C4) are in Section 4.1. The composite of a chain is defined in [L], and it is composition in [X] (Section 4.2).
    - **Definition:** let N be a matching of a list K, and suppose the equations t ≐ u of its pairs, f^s(t) against f^{s̄}(u), are solvable, with a principal unifier θ.
      - Then K/N is the list of the other positions.
      - Each value is under θ, and each label is unchanged.

      Otherwise K/N is undefined, and counts as 0 in a series.
    - It is one operation, for one pair or many, inside one list or across a product of lists.
    - **Now:**
      - "contraction" for a pair inside one clause;
      - "fusion" for a pair that joins two clauses;
      - "principal product" (Paper IV) for the contraction of a chain E₁⋯E_n of n ≥ 1 of IV's flows along its n − 1 middle pairs, which for n = 1 is E₁.
    - **Decided for future writing** (the owner, 2026-12-16; Section 7):
      - one word, contraction, and "fusion" is dropped;
      - the contraction of a chain E₁⋯E_n of n ≥ 1 binary clauses (Section 4.2) along its n − 1 middle pairs is **the composite of the chain**. It is their composite as maps (entry 25; the theory map's identity I21).
    - **Source:** I Def 2.7; II Def 2.3, Prop 3.10; IV Def 2.4.

### 2.3 Programmes and execution

13. **Clause.**
    - **Role:** [C]. **Abstract definition** (I Section 4.1): an object y of a groupoid over the groupoid of the system, which gives it an element C_y ∈ 𝕂[S_y], a weight and a degree.
    - **Definition:** an entry of a programme. It has a labelled list, a **weight** and a **degree**, a whole number at least 1.
    - Weights lie in [0, ∞] in Papers I, III and IV, and in a field 𝕜 of characteristic 0 in Paper II.
    - The clauses of a series are defined in entry 21.
    - **Source:** I Defs 2.9 and 3.4; II Def 4.6; III Def 2.2.
14. **Programme.**
    - **Role:** [C] for the first three parts; the requirement belongs to [L]. **Abstract definition** (I Section 4.1): a groupoid with finite hom-sets, a functor to the groupoid of the system, and weights and degrees equal on isomorphic objects. The abstract execution takes its required labels from a selection, not from the programme (I Def 4.7). Programmes carry a requirement in place of obligations, and a set of obligations presents a requirement (Section 7, item 3; adopted provisionally, 2026-12-16, and carried out in Papers I to III on 2026-12-22).
    - **Definition:** a programme X has four parts:
      - clauses, forming a groupoid with finitely many isomorphisms between any two clauses;
      - a functor p to the groupoid of labelled lists. Each clause x has a labelled list p(x), and each isomorphism of clauses acts on positions through p.
      - weights and degrees, equal on isomorphic clauses;
      - a **requirement** Req(X) (entry 15) that contains what the labels require: Req(labels) ⊆ Req(X).

      The action on positions need not be faithful. An isomorphism may move no position, and it still counts (I Ex 6.1; II Rem 4.11).
    - Every programme is equivalent to a **presentation with one clause per class**:
      - one clause for each class;
      - a finite group, with a homomorphism to the automorphism group of that clause's labelled list.

      The group itself is kept, not only its image. The homomorphism need not be injective (I Def 3.5, Ex 6.1), and it need not be onto: a plain programme has trivial groups even where its lists have symmetries.
    - **Plain programme:** a family of lists, read as a programme in which:
      - each list is labelled by itself;
      - the only isomorphisms are identities;
      - the requirement is the one that its expressions present.

      In Paper I every weight and degree is 1. Paper III's programmes are plain programmes indexed by any set, with weights and degrees, and executed under completeness (entry 15).
    - **Now:** Paper I calls "Req(labels) ⊆ Req(X)" the "representation invariant", and a presentation with one clause per class a "skeletal presentation". Until 2026-12-22 a programme carried obligations, a set of expressions up to renaming that contained every label.
    - **Source:** I Defs 3.4, 3.5 and 3.6; II Def 4.6; III Def 2.2.
15. **Requirement.**
    - **Role:** [C]. **Abstract definition** (I Def 4.7; II Defs 3.7 and 5.2): any set R of labels. Obligations and Req belong to [L].
    - **Definition:** a requirement R is a set of labels: literals up to renaming, or, in a contraction system, any set of labels. A position is **required on A relative to R** when its label lies in R and is on A. Every programme carries one (entry 14).
    - A set O of expressions **presents** the requirement Req(O), the literals with a partner among the literals of O, and is then a set of **obligations** for it. "Relative to O" means relative to Req(O).
    - **What obligations present.**
      - Two sets of obligations act alike in every context exactly when they present the same requirement (I Prop 3.22).
      - In the list model Req(O) is determined by the ground instances of the literals of O, symbol by symbol and sign by sign (I Thm C.6).
      - A requirement is presented by a set of expressions exactly when it is **ground**: a literal lies in it exactly when one of its ground instances does. A ground requirement is presented by the literals f^s(g) such that f^{s̄}(g) is a ground literal of it (I Def 3.2 and Thm C.6(4), STR-019 and STR-228, on structure/requirements).
      - The requirement of a programme need not be ground.
    - **Under completeness,** every literal is required. The literals f^s(x) present this requirement.
    - **Source:** I Defs 3.2 and 3.9, Prop 3.22, Thm C.6; II Def 2.10.
16. **Interaction.**
    - **Role:** [C]. **Abstract definition** (I Def 4.10): a nonempty finite family (x_v)_{v∈V} of clauses, a solvable matching N of the product of their elements C_{x_v}, connected by N, and a mark on each pair, from the marks that the selection allows. Executing on A relative to R allows one mark on each pair on A and none elsewhere, and asks every position whose label lies in R and is on A to lie in a pair.
    - **Definition:** an interaction over a programme X has two parts:
      - finitely many **copies** of clauses of X, at least one, each with its variables renamed apart;
      - **links**, a matching of the copies' positions.
    - Conditions:
      - it is **on A** when each link joins two positions whose labels are partners with their symbol in A;
      - it is **connected** when the copies and links form a connected graph;
      - it is **solvable** when the equations of its links are solvable;
      - it is **accepted on A relative to R** when it is on A, connected and solvable, and every position required on A relative to R is linked.
    - **Now:** "instance" for a copy; "instance" is kept for substitution instances. "Admissible on A" for "on A".
    - **Source:** I Defs 2.10 and 3.7.
17. **The contraction of an interaction.**
    - **Role:** [C]. **Abstract definition** (I Def 4.10(1)): the contraction C/N of the product C of the copies, on the positions outside the pairs. By (C1) it keeps the labels.
    - **Definition:** the contraction of the product of its copies along its links, with the labels kept.
    - **Now:** "residual".
      - I Section 2.4 proves that the plain residual is this contraction.
      - In a contraction system, the residual is defined as this contraction (I Def 4.10).
    - **Source:** I Defs 2.11, 3.8 and 4.10.
18. **Isomorphism of interactions, symmetry.**
    - **Role:** [C]. **Abstract definition** (I Def 4.10): a bijection φ of the copies, with an isomorphism x_v → x′_{φ(v)} of clauses at each copy, which carries N onto N′ and keeps the marks.
    - **Definition:** an isomorphism is a bijection of copies, with an isomorphism of clauses at each copy, that carries the links onto the links.
    - A **symmetry** is an isomorphism from an interaction to itself. |Aut Γ| counts the symmetries of Γ, including those that move no position.
    - **Source:** I Defs 3.11 and 3.12.
19. **Execution X_A.**
    - **Role:** [C], in a structural system, since it needs individual outcomes (the theory map, Section 2.1). **Abstract definition** (I Defs 4.7, 4.8 and 4.10): Int_σ(X) for a selection σ, which gives each two partner labels a number of marks and names a set of required labels. Executing on A relative to R is the selection (1_A, R), and a multiplicity m gives (m, R). In [L], X_A = Int_(A, Req(X))(X) (I Lemma 4.12).
    - **Definition:** the programme with these parts:
      - **clauses:** the interactions over X accepted on A relative to the requirement of X;
      - **isomorphisms:** those of the interactions;
      - **at each interaction:** its contraction, the product of its copies' weights, and the sum of their degrees;
      - **requirement:** that of X (I Prop 3.16).
    - **More generally:**
      - Executions may be relative to any requirement R.
      - They may have a **multiplicity** m, which gives each symbol f a whole number m_f.
      - A link is **forced** when one of its labels lies in R, and **free** otherwise.
      - A free link on f carries a **stage mark** among 1, …, m_f, and a forced link on f, with m_f ≥ 1, carries the mark 1.
      - Executing on A is the multiplicity 1_A, which is 1 on A and 0 elsewhere.
    - **Source:** I Prop 3.14, Defs 3.15, 4.8 and 4.10.
20. **Sum X + Y.**
    - **Role:** [C]. **Abstract definition** (I Section 4.1): the disjoint union of the two groupoids, with their functors, weights and degrees. In [L] the requirements are united.
    - **Definition:** the two programmes side by side, with the union of their requirements.
    - **Source:** I Def 3.6.

### 2.4 Series

21. **Series.**
    - **Role:** [C], in a linear system. **Abstract definition** (Paper II, Section 3, after Def 3.1): a formal power series over Λ(𝕂). A groupoid over the groupoid of the system has the series Σ w(x)/|Aut x| z^{n(x)} [C_x] over its classes, as in II Thm 3.15.
    - **Definition:** a formal power series Σ_n F_n zⁿ whose coefficients are finite linear combinations of classes of lists. In Paper II the scalars lie in 𝕜, and degree 0 is allowed.
    - Its **clauses** are the pairs (degree, class) with a nonzero coefficient.
    - **The series of a programme:** μ(X) = Σ_{[x]} w(x)/|Aut x| z^{n(x)} [p(x)], over the classes of clauses.
      - In Paper I every programme has one, with coefficients in [0, ∞].
      - Paper II asks for finitely many classes of clauses of each degree, with weights in 𝕜.
    - **A series at 1** gives each class a weight in [0, ∞], with possibly infinitely many classes of nonzero weight. Its clauses are those classes.
    - A plain programme **presents** a series in either of two ways:
      - **Graded case:** it has finitely many clauses of each degree, finite weights, and that series.
      - **At 1:** for each class, the weights of its clauses of that class add up to the class's weight.
    - **Execution of a series:**
      - In Paper III, σ_R is the series of P_R, under completeness, for any plain programme P that presents σ.
      - In Paper II, the execution of S on B relative to R is log E_{B,R}[e^S] (entry 22, II Def 4.1).
    - **Now:** Papers III and IV say "series" for a series at 1.
    - **Source:** II Defs 2.9 and 4.6; I Def 6.2; III Defs 2.4 and 2.5, Lemma 2.6.
22. **The operators D_B, π_{B,R} and E_{B,R}.**
    - **Role:** [C], in a linear system. **Abstract definition** (II Defs 3.7 and 5.2): D_B[C] := Σ_P [C/P] over the pairs P on B; π_{B,R}[C] := [C] when no label of C lies in R and is on B, and 0 otherwise; the regimes are conditions on the graph of partner labels. II Def 4.1 defines E_{B,R} := π_{B,R} e^{D_B} for lists, and the formula reads the same in any linear system.
    - **Definition:**
      - D_B[K] is the sum of [K/P] over the pairs of positions P of K on B;
      - π_{B,R}[K] is [K] if no position of K is required on B relative to R, and 0 otherwise;
      - E_{B,R} := π_{B,R} e^{D_B}. Until 2026-12-22 Paper II also wrote E_{B,O} := E_{B,Req(O)} for a set O of obligations.
    - **Regimes,** for a set L of labels:
      - **covering on B relative to R:** of every two partner labels in L on B, at least one lies in R;
      - **full:** every label in L with a partner in L on B lies in R.
    - **Properties:**
      - In the full regime, E_{B,R} is a conditional expectation (II Thm 5.14(2), Cor 5.15).
      - In the covering regime, E_{B,R} is idempotent, with the tower law (II Thm 5.14(1), Cor 5.9(3)).
      - Outside the covering regime, E_{B,R} is not idempotent. For example, let C be the class of [f⁺(x), f⁻(y)] labelled by itself, with B = {f} and R = ∅. Then E[zC] = zC + z[ ] and E(E[zC]) = zC + 2z[ ].
      - When the requirement contains what the labels require, Req(L) ⊆ R, as in every programme, the full regime holds for every B and R (II Lemma 5.3).
    - **Letters only:** E has no name. Paper II's "expectation" and the inventory's "linking operator" are not needed.
    - **Source:** II Defs 2.10, 3.7, 4.1 and 5.2, Lemma 5.3.
23. **Staging.**
    - **Role:** [C]: (C1) and (C4), with (C2) to pass to classes (I Thms 4.13 and 4.18; II Thm 5.7; the theory map, Section 2.3). The law for programmes has a general form with requirement sets (I Thm 4.24).
    - **Definition:** executing in stages.
    - Its law for programmes:
      - (X_A + W)_B ≃ (X + W)_{A∪B} when no literal of the requirement of W is on A;
      - in particular (X_A)_B ≃ X_{A∪B} and X_∅ ≃ X.
    - ≃ is **equivalence of programmes,** between programmes with the same requirement. It is an equivalence of groupoids, with a natural isomorphism of labelled lists, that keeps weights and degrees.
    - For series with one fixed requirement, the law holds exactly under the covering condition on A ∩ B (II Cor 5.16). In general, staging adds multiplicities (I Thm 4.34; II Thm 5.7).
    - **Source:** I Def 3.19, Thm 4.24, Cor 4.26; II Cor 5.16.

### 2.5 Composition and observation

24. **Interface.**
    - **Role:** [X]. In any model of the rules of execution (III Lemma 2.6 read as axioms; Lean, #678), an interface is a finite set of signed symbols.
    - **Definition:** a finite set of symbols, each with a sign. Its dual R* has the opposite signs.
    - The tensor R ⊗ S of two interfaces with no common symbol is their union. The unit is I := ∅.
    - A **copy** R′ of R has the same signs on new symbols a′. A series is identified with its copies along the renaming of symbols.
    - The **image** ρσ of a series σ under a map ρ of symbols replaces the symbol of each literal by its image.
    - **Source:** III Def 2.7.
25. **Map R → S.**
    - **Role:** [X]. **Abstract definition** (III Thm 2.8; Lean, #678): in any model of the rules of execution, the maps R → S are its elements on R* ⊗ S, with the composite, identity and tensor below. They form a compact closed category.
    - **Definition:** a series at 1 that lies on R* ⊗ S: each literal has a symbol of R or of S, with the sign that R* or S gives it. Terms are allowed.
    - **Composite and identity:**
      - the composite g ∘ f := (f + g)_S executes on the middle interface;
      - the identity of R is the sum of the **wires** [a^∓(y), a′^±(y)] of weight 1, one for each symbol a of R, where ± is the sign of a in R and a′ is its copy.
    - **Tensor:** f ⊗ g := f + g on maps.
    - **Now:** the category Prog, and "morphism" of Prog. The core keeps "map of types" (entry 29) distinct by its qualifier.
    - **Source:** III Def 2.7, Thm 2.8.
26. **Point, test, scalar.**
    - **Role:** [X] for these definitions. The words need only a monoidal category with unit I.
    - **Definition:**
      - a point of R is a map I → R;
      - a test of R is a map R → I;
      - a scalar is a map I → I, a series at 1 without literals.

      Scalars compose by addition, and the identity of I is the empty series 0.
    - **Source:** III Def 2.7, Thm 2.8, Lemma 2.14.
27. **Predicate on scalars, passing.**
    - **Role:** [F]. **Abstract definition** (Lean, #680): in a category with a focus (C, I, K, q), q is a predicate on the maps I → K, a test of R is a map R → K, and a point u passes a test x when q(x ∘ u). In Prog, K = I.
    - **Definition:** fix a predicate q on scalars. A point u passes a test x when q(x ∘ u) holds.
    - The papers' five predicates keep their symbols:
      - F_fin: the total weight is finite;
      - F_1: the total weight is 1;
      - F_[ ]: exactly the scalar [ ], the single clause [ ] with weight 1;
      - F_GoI: the weight of [ ] lies strictly between 0 and ∞;
      - F_set: λ[ ] for some λ in (0, ∞].
    - **Now:** "focus" for q, "outcome" for x ∘ u, and "orthogonal", u ⊥ x, for passing.
    - **Source:** III Def 3.2.
28. **Polar, closure, closed.**
    - **Role:** [F], with the same definitions.
    - **Definition:**
      - the polar of a predicate U on points is the predicate "passed by every point satisfying U" on tests, and dually for a predicate on tests;
      - the closure of U is the polar of its polar;
      - U is closed when it equals its closure.
    - **Source:** III Lemma 3.9, Section 3.

### 2.6 Types

29. **Type.**
    - **Role:** [F]. **Abstract definition** (Lean, #680): a type on an object R is (R, U, X), where U is a predicate on the maps I → R, X one on the maps R → K, and q(x ∘ u) holds whenever U(u) and X(x). The pairs (R, φ) are the objects of the Karoubi envelope, which every category has.
    - **Definition:** (Ψ, U, X), where:
      - Ψ is an interface R, or a pair (R, φ) of an interface and a map φ : R → R with φ ∘ φ = φ;
      - U is a predicate on the points of Ψ;
      - X is a predicate on the tests of Ψ;
      - every point satisfying U passes every test satisfying X.
    - A point of (R, φ) is a point u of R with φ ∘ u = u. A test of (R, φ) is a test x of R with x ∘ φ = x.
    - Two conditions on a type:
      - **closed sides:** U and X are closed;
      - **determined by each side:** U is the polar of X, and X the polar of U.
    - A **map of types** (Ψ, U, X) → (Ψ′, V, Y) is a map f : Ψ → Ψ′ with two properties:
      - it sends points satisfying U to points satisfying V;
      - its composites with tests satisfying Y satisfy X.

      Between interfaces, f is a map R → S. Between pairs, a map (R, φ) → (S, ψ) is a map f : R → S with ψ ∘ f = f = f ∘ φ: it respects the idempotents, not only the two predicates (III Section 7, Lemma 7.3(2)).
    - The **dual** of (R, U, X) is (R*, X, U), and the dual of a pair is (R, φ)* := (R*, φ) (III Lemma 7.3(1)).
    - **Now:** "slack type" (formerly "compatible type", renamed 2026-12-23) for a type; "interval type" for a type with closed sides; "tight type" for a type determined by each side. The pairs (R, φ) are the objects of the Karoubi envelope of Prog.
    - **Source:** III Def 4.1, Lemma 7.3.
30. **Tensors, pars and units.**
    - **Role:** [F], with more structure (the theory map, Section 2.3): the tensor needs a monoidal structure with unit I; the duals need dual objects, or a closed structure with K as the dualising object; the pars, in their Lean form, need K = I (#680).
    - **Definition:** for types A = (R, U, X) and B = (S, V, Y):
      - the **sums tensor** A ⊗⁺_s B := (R ⊗ S, U + V, maps of types A → B*). U + V holds of the sums u + v with U(u) and V(v). A test of R ⊗ S is read as a map R → S*.
      - for types with closed sides, the **closed tensor** A ⊗⁺ B is A ⊗⁺_s B with its predicate on points closed;
      - the **pars** are A ⊗⁻_s B := (A* ⊗⁺_s B*)* and A ⊗⁻ B := (A* ⊗⁺ B*)*;
      - the **units** are 1⁺_s := (I, satisfied by 0 alone, q) and 1⁺ := (I, the polar of q, q), with their duals 1⁻_s and 1⁻.
    - **Now:** "slack tensor" and "interval tensor".
    - **Source:** III Def 4.9.

## 3. The principal results in core words

**Conventions.**
- Core words have the senses of Section 2.
- A word marked † is defined in place for one result and is not added to the core. Section 5 lists these words.
- **[checked]** means that the restatement was compared with the paper's statement, at the head named at the top of this note.
- "No literal of the requirement of W is on A" is Paper I's "W is free of A" (I Def 3.6). Until 2026-12-22 Paper I's definition read "no obligation of W is a literal on A", and so did these restatements.

### 3.1 Paper I

- **I Thm 4.24 (STR-066), the staging theorem.** [checked]
  - **Setting.** Let X and W be programmes and A and B sets of symbols, with no literal of the requirement of W on A.
  - **Expansion.** *Expansion†* replaces each copy that carries an interaction δ of X_A by the copies of δ with its links, and keeps the copies that carry clauses of W. It is an equivalence of groupoids:
    - from the interactions over X_A + W accepted on B;
    - to the interactions over X + W accepted on A ∪ B.

    Both are relative to the requirement of X + W, the union of those of X and W, which is also that of X_A + W. The equivalence has a natural isomorphism between the contractions, and it keeps weights and degrees. Its quasi-inverse is *collapse†*.
  - **Consequence.** (X_A + W)_B ≃ (X + W)_{A∪B}, (X_A)_B ≃ X_{A∪B} and X_∅ ≃ X.
  - **General form.** In a contraction system (Section 4.1) with (C1)–(C4), let X be a groupoid over configurations whose labels lie in a set L. Executing X on A requiring R_1, and then on B requiring R_2, is equivalent to executing on A ∪ B requiring R_2 when two conditions hold:
    - (a) on A ∖ B, R_1 and R_2 require the same labels of L, and on A ∩ B, R_1 requires only labels of L that R_2 requires;
    - (b) of every two partner labels of L on A ∩ B, at least one lies in R_1.
  - **Neither condition can be dropped.**
    - If (a) fails and (R0_L) holds, some X with one clause and one isomorphism has no such equivalence.
    - If (b) fails and (R_L) holds, some such X of degree 1 has no equivalence that keeps degrees. It has none at all when neither of the two labels is its own partner, as for labelled lists.
- **I Cor 4.26 (STR-068), the laws.** [checked] For programmes X, Y and W and sets of symbols A and B:
  - (L1) (X_A)_B ≃ X_{A∪B} and X_∅ ≃ X.
  - (L2) (X + Y)_A ≃ X_A + Y when two conditions hold:
    - no label of Y is a literal on A;
    - every label of X on A that lies in the requirement of Y lies in the requirement of X.

    Both hold when no literal of the requirement of Y is on A.
  - (3) (X_A + W)_B ≃ (X + W)_{A∪B} when no literal of the requirement of W is on A.
  - (4) (X + Y)_{A∪B} ≃ X_A + Y_B when no literal of the requirement of X is on B, and no literal of the requirement of Y is on A.
  - (5) (X_A)_A ≃ X_A and (X_A)_B ≃ (X_B)_A.
- **I Cor 4.30 (STR-072), staging on sets.** [checked]
  - **Notation.**
    - Res(Y) is the set of the classes of the labelled lists of the clauses of Y.
    - Y^♭ is Y presented with one clause per class, with every group made trivial (I Def 3.21).
  - **Setting.** Let X and W be programmes, with no literal of the requirement of W on A, and let P and Q be plain programmes.
  1. Res(((X_A)^♭ + W)_B) = Res((X + W)_{A∪B}).
  2. Let H be a set of symbols and T a plain programme with no literal on H. Then Res(((P_H)^♭ + T)_Sym) = Res((P + T)_Sym). The same holds for any programme T with no literal of its requirement on H.
  3. Res(((P_H)^♭)_Sym) = Res(P_Sym).
  4. If no literal of P is on H′ and none of Q is on H, then (P + Q)_{H∪H′} ≃ P_H + Q_{H′}.
- **I Thm 4.34 (STR-076), staging adds multiplicities.** [checked]
  - **Setting.**
    - Fix a contraction system with (C1)–(C4), and one requirement R for every execution below.
    - Let m and m′ be multiplicities (entry 19).
    - Let X be a groupoid over configurations; the groupoid of all configurations is one.
  1. Executing X with multiplicity m, and the result with m′, is equivalent by expansion† to executing X with m + m′.
     - The equivalence keeps weights and degrees, and it is natural in X.
     - A free link on f formed at the second stage, with the stage mark c′, gets the mark m_f + c′.
  2. Sending each clause to the interaction with one copy and no link is an equivalence from X to its execution with multiplicity 0.
  3. These equivalences are coherent. So m ↦ (execution with multiplicity m) is a pseudo-action of the monoid of multiplicities.
  4. In particular, executions with one requirement commute and add up. These three are equivalent:
     - executing on A and then on B;
     - executing once with the multiplicity 1_A + 1_B;
     - executing on B and then on A.

     And n executions on A are one execution with the multiplicity n·1_A.
  - No covering condition is assumed. For labelled lists, with any requirement R, executing with m and then with m′ is equivalent to executing with m + m′.
- **I Thm 5.11 (STR-095), execution is a polynomial functor.** [checked]
  - **Setting.** Let m be a multiplicity and R a requirement.
  - **Shapes.** A *shape†* is an interaction with stage marks over the groupoid of all labelled lists, accepted for m relative to R.
  - **The polynomial.** For a groupoid X with a functor p to labelled lists, *Pol_{m,R}(X)†* has as objects the shapes with, at each copy v:
    - a clause x_v of X;
    - an isomorphism of labelled lists ω_v from the copy's list to p(x_v).
  - **The equivalence.** Moving each link along the ω_v gives a functor Φ to the execution of X with multiplicity m relative to R. Φ is:
    - an equivalence over labelled lists;
    - surjective on objects;
    - natural in X;
    - and it keeps weights and degrees.
  - **At the groupoid of all labelled lists,** Φ composed with the inclusion of the shapes is the identity.
  - **Now:** Paper I calls ω_v a "frame".
- **I Thm 5.15 (STR-099), staging composes polynomials.** [checked]
  - **Setting.** Let R be a requirement and m and m′ multiplicities.
  - **The equivalence.** Composing the polynomial of execution for m with the one for m′ gives a polynomial equivalent to the one for m + m′: Pol_{m′,R} ∘ Pol_{m,R} ≃ Pol_{m+m′,R}.
  - **Its form.** The equivalence is a cartesian morphism. Its map on shapes, the expansion of two-level shapes†, is an equivalence. At each X it is:
    - an equivalence over labelled lists;
    - natural;
    - weight- and degree-keeping;
    - and, through Φ of I Thm 5.11, it is expansion.
- **I Thm 6.20 (STR-120), full abstraction for weights.** [checked]
  - **Setting.** Let X and Y be programmes and H a set of symbols.
    - Execute X on H under completeness, and present the result with one clause per class: call it Z. Define V from Y in the same way.
    - Suppose that every value of every clause of Z and V is a literal.
  - **Definitions.**
    - *With labels forgotten†*: each list is replaced by its values, labelled by themselves, and what the values require is added to the requirement.
    - A *pattern†* is a degree n ≥ 1 with a class of lists of literals. u_Z gives each pattern the coefficient of the series of Z with labels forgotten.
    - A pattern is *masked†* when the total weight of its *derivations†* is infinite (I Defs 6.14 and 6.19). A derivation of a pattern (n, K) is a class of interactions on Sym with at least one link, connected and solvable, of degree n, whose contraction is K. They are taken over the programme with one clause for each pattern, labelled by itself, with the weight u_Z and the degree n.
    - Z is *locally finite†* when each pattern has finitely many derivations of positive weight.
  - **The theorem.** Suppose Z and V are locally finite. Then the following are equivalent:
    - for every programme W with no literal of its requirement on H, the executions on Sym of X + W and of Y + W, under completeness, have the same series;
    - u_Z and u_V agree once every masked pattern is set to 0.
  - **Plain programmes suffice.** It is enough to take as W the empty programme, and one plain programme W_K for each nonempty class K of lists of literals not on H.
- **I Thm 6.38 (STR-133), full abstraction for counts.** [checked]
  - **Setting.** Let X and Y be programmes, H a set of symbols, and X′ and Y′ their executions on H under completeness.
  - **Hypotheses.**
    - X′ and Y′ are finite in each degree: each clause has finitely many symmetries, and there are finitely many classes of each degree. This holds when X and Y are finite in each degree.
    - The values of their labelled lists are literals, with one sign for each symbol across X′ and Y′.
  - **The character.** The *character†* of such a programme Z takes a degree n, a labelled list K and an isomorphism y from K to itself (I Def 6.30). Consider the pairs (x, ψ) of a clause x of degree n and an isomorphism ψ : K → p(x), up to the isomorphisms of Z. The character counts the classes of such pairs that y fixes.
  1. The following are equivalent:
     - for every programme W with no literal of its requirement on H, X + W and Y + W, executed on Sym under completeness, have the same counts by degree: for each class and degree, the same number of classes of clauses;
     - X′ and Y′ have the same character with labels forgotten.
  2. Suppose moreover that the values are ground, and that infinitely many symbols outside H occur in none of them. Then plain programmes with no literal on H suffice as W.
- **I Cor 6.53 (STR-134), counts and weights together.** [checked] Under the hypotheses of I Thm 6.38, the following are equivalent:
  - X + W and Y + W have the same counts by degree and the same series, for every such W;
  - X′ and Y′, with labels forgotten, have the same character and the same series.

### 3.2 Paper II

- **II Thm 3.15 (ALG-022), the contraction correspondence.** [checked]
  - **Setting.**
    - A linear contraction system (Section 4.1) with (C1)–(C3).
    - A set B of symbols and a requirement R.
    - A groupoid X over configurations, with weights in 𝕜 and finitely many classes of each degree.
  - **The identity.** log π_{B,R} e^{D_B} e^{μ(X)} = Σ_{[Γ]} w(Γ)/|Aut Γ| z^{n(Γ)} val(Γ).
    - The sum runs over the classes of connected interactions of X on B that link every position required on B relative to R.
    - val(Γ)† is the average, over the orders of the links of Γ, of the class obtained by contracting one link at a time in that order.
  - **Refinements.**
    - With (C4), val(Γ) is the class of the contraction of Γ.
    - With (C4) and (U), the nonzero terms are the clauses of Paper I's execution.
- **II Thm 4.9 (ALG-033), the correspondence.** [checked]
  - **Setting.** Let X be a programme with weights in 𝕜 and finitely many classes of clauses of each degree, B a set of symbols, and R any requirement.
  - **The identity.** log E_{B,R}[e^{μ(X)}] = Σ_{[Γ]} w(Γ)/|Aut Γ| z^{n(Γ)} [the contraction of Γ]. The sum runs over the classes of interactions over X accepted on B relative to R.
  - **For the requirement of X,** this is the series of X_B.
- **II Thm 5.7 (ALG-047), staging adds multiplicities.** [checked]
  - **Setting.** A linear contraction system with (C1), (C2) and (C4), and a requirement R.
  - **Forced and free.** A pair of positions is forced when one of its labels lies in R, and free otherwise.
  - **The operators.** For a set B of symbols and a family τ of scalars indexed by the symbols:
    - D^forced_B sums the contractions along the forced pairs on B;
    - D^free_τ sums the contractions along the free pairs on each f, times τ_f;
    - E_{(τ,B),R} := π_{B,R} e^{D^forced_B + D^free_τ}.
  - **The law.** E_{(τ′,B′),R} E_{(τ,B),R} = E_{(τ+τ′,B∪B′),R}, and E_{(0,∅),R} is the identity.
  - **Multiplicities.** For a multiplicity m, E_{m,R} takes τ = m and B the symbols with m_f ≥ 1. Then E_{m′,R} E_{m,R} = E_{m+m′,R}.
- **II Cor 5.9 (ALG-049), the laws of staging.** [checked]
  - **Setting.** The setting of II Thm 5.7, on series whose labels lie in a set L.
    - F is the set of the symbols of two partner labels of L, possibly equal, that both lie outside R.
    - G is the set of the other symbols of labels of L that lie in R.
    - E_f := E_{{f},R}.
  1. E_{m,R} = E_{m′,R} when m and m′ agree on F, and are at least 1 on the same symbols of G. Under (R), only then. So under (R) these operators form a commutative monoid isomorphic to ℕ^F × {0, 1}^G.
  2. The composites of the E_f satisfy three laws:
     - E_f E_g = E_g E_f;
     - E_f E_f = E_f for f in G;
     - E_f is the identity for f in neither F nor G.

     Under (R), every identity between these composites follows from the three laws.
  3. E_{B′,R} E_{B,R} = E_{B∪B′,R} when, of every two partner labels of L on B ∩ B′, at least one lies in R. Under (R), only then.
- **II Thm 5.14 (ALG-053), exact conditions.** [checked]
  - **Setting.** A linear contraction system with (C2), a set L of labels, a set B of symbols and a requirement R. Write E_B := E_{B,R}.
  1. **Image.** No class of E_B[F] has a position required on B. Suppose the covering condition holds: of every two partner labels of L on B, at least one lies in R. Then E_B[G] = G for every series G whose classes have labels in L and no position required on B. Under (R), only then.
  2. **Module law.**
     - With (C3), E_B[FG] = E_B[F]G when no class of G has a position on B.
     - With (C1) as well, the law holds for every F with labels in L, and every G with labels in L and no position required on B, when the full condition holds: every label of L with a partner in L on B lies in R. When products are realised (Section 4.1), only then.
- **II Cor 5.15 (ALG-054), completeness is a conditional expectation.** [checked] For labelled lists under completeness, write E_A := E_{A,R} with R all literals. For sets of symbols A and B and a series F:
  1. E_A[G] = G for every series G with no position whose label is a literal on A, and no class of E_A[F] has such a position;
  2. E_A[FG] = E_A[F]G for every such G;
  3. E_B[E_A[F]] = E_{A∪B}[F].

  The same holds for lists without labels.
- **II Cor 5.16 (ALG-055), staging and the module law.** [checked]
  - **Setting.** Labelled lists and a requirement R. For a series S of positive degree, write S_B := log E_{B,R}[e^S]. Let L be a set of labels, and S and T series of positive degree with labels in L.
  1. Suppose no class of T has a position whose label is a literal on B. Then (S + T)_B = S_B + T. If moreover, of every two partner labels of L on B ∩ B′, at least one lies in R, then (S_B + T)_{B′} = (S + T)_{B∪B′}.
  2. If every label of L with a partner in L on B lies in R, the same holds for every such T with no position required on B.
  3. **The conditions are exact.**
     - (S_B)_{B′} = S_{B∪B′} holds for all such S exactly when the covering condition holds on B ∩ B′.
     - The module law holds for all such S and T exactly when every label of L with a partner in L on B lies in R.
- **II Thm 5.24 (ALG-063), weighted staging.** [checked]
  - **Setting.** Let X and Y be programmes with weights in 𝕜 and finitely many classes of clauses of each degree, and A and B sets of symbols.
  - **Hypotheses.**
    - No clause of Y has a position whose label is a literal on A.
    - Every label of X on A that lies in the requirement of Y lies in the requirement of X.
  - **Conclusion.** (X_A + Y)_B and (X + Y)_{A∪B} have the same series, and both have the union of the requirements of X and Y.

### 3.3 Paper III

Throughout, programmes are plain and executed under completeness, and series are series at 1 unless they are graded.

- **III Lemma 2.6 (LOG-006), three rules.** [checked] For series σ and τ, graded or at 1, and sets of symbols R and S:
  - **(X1)** σ_R can be computed from any plain programme P that presents σ. It is Σ_{[Γ]} w(Γ)/|Aut Γ| z^{n(Γ)} [the contraction of Γ], over the classes of interactions over P accepted on R.
    - At 1 there is no z, and the sum is taken in [0, ∞]. There, P may have any clauses, with weights in [0, ∞].
    - For series with nonnegative coefficients, setting z = 1 commutes with execution.
  - **(X2)** σ_∅ = σ, and (σ_R + τ)_S = (σ + τ)_{R∪S} when τ has no literal on R.
  - **(X3)** (σ + τ)_{R∪S} = σ_R + τ_S when R and S are disjoint, σ has no literal on S, and τ none on R.
- **III Thm 2.8 (LOG-008), a compact closed category.** [checked] Interfaces and maps form a compact closed category.
  - The tensor is R ⊗ S on interfaces and f ⊗ g := f + g on maps, the unit is I, and the duals are R*.
  - The unit and counit of the duality are both the wires of the identity of R, on R* ⊗ R.
  - The maps I → I are the scalars. They compose by addition, and the identity of I is the empty series 0.
- **III Prop 2.12 (LOG-011), execution is a trace.** [checked]
  - **Setting.** Consider the interfaces whose symbols all have the sign +.
  1. **The trace.** They form a traced symmetric monoidal category. The trace of f : R ⊗ Q → S ⊗ Q′, with Q′ a copy of Q, is (ρf)_Q: the execution on Q of the image of f under the map of symbols ρ that sends each a′ to a.
  2. **Execution as a trace.** Let σ have its literals on a finite set R, and let σ̃ : R → R′ be σ with the symbol of each positive literal moved to its copy. Then for Q ⊆ R, σ_Q is the trace on Q of σ̃, with (R ∖ Q)′ sent back to R ∖ Q.
  3. **Int.** The category of all interfaces is isomorphic to the Int construction on this one.
- **III Prop 4.10 (LOG-037), the sums tensor.** [checked] For types A = (R, U, X), B = (S, V, Y) and C = (Q, W, Z), with the sums tensor, par and unit (entry 30):
  1. A ⊗⁺_s B is a type, and A* ⊗⁻_s B = (R* ⊗ S, maps of types A → B, U + Y). So its points are the maps of types A → B.
  2. **Currying.** For a series f on R* ⊗ S* ⊗ Q, these three statements are equivalent:
     - f is a map of types A ⊗⁺_s B → C;
     - f is a map of types A → B* ⊗⁻_s C;
     - three conditions hold, whenever their premises do:
       - (u + v + f)_{R∪S} satisfies W, whenever U(u) and V(v);
       - (u + f + z)_{R∪Q} satisfies Y, whenever U(u) and Z(z);
       - (v + f + z)_{S∪Q} satisfies X, whenever V(v) and Z(z).
  3. A ⊗⁺_s 1⁺_s = A.
  4. Types and maps of types form a \*-autonomous category, with ⊗⁺_s, A ↦ A* and 1⁺_s.
     - On maps, the tensor and the par both act as f + g.
     - Forgetting the predicates preserves the structure.
     - The internal hom into 1⁻_s is A*.
- **III Thm 5.10 (LOG-054), the collapse theorem.** [checked]
  - **Setting.**
    - Let q accept some scalar other than 0.
    - Suppose that for every scalar c ≠ 0, some s satisfies q(s) but not q(s + c).
    - Use types determined by each side, with the closed tensor and par, and let D := (α ⊗⁺ α*) ⊗⁺ (β ⊗⁺ β*).
  1. Consider any interpretation (III Def 5.1) in which α or β gets a type with no point, or no test, or whose only maps to itself have no clause without literals. Then the type of D has no point or no test, and every series on the interface of D* ⊗⁻ D is a point of its type.
  2. Suppose moreover that, for every class E without literals, the weights t(E) of the scalars t with q(t) have a finite supremum. Then:
     - every type determined by each side is of one of the three sorts in (1);
     - every series on that interface is a point of its type under every interpretation.
- **III Thm 5.52 (LOG-066), the closed wire.** [checked]
  - **Setting.** Let w be the series [a_1⁻(y), a_2⁺(y)] of weight 1. It is a point of R_w := {a_1 with −, a_2 with +}, and the identity of {a_1 with +}.
  - **The equivalence.** If q accepts [ ], the following are equivalent:
    - (i) with types with closed sides, and the closed tensor and par, for every formula, a series is a point of its type under every interpretation exactly when it is the series of a proof net of the formula;
    - (ii) with types with closed sides, the series that are points of α* ⊗⁻ α under every interpretation are exactly w;
    - (iii) on the points of R_w, the predicate satisfied by w alone is closed;
    - (iv) for every formula, the predicate satisfied exactly by the series of its proof nets is closed;
    - (v) as (ii), with types determined by each side.
  - **If they hold,** 8 + ⌈log₂ k⌉ interpretations suffice for a formula with k atoms (III Cor 5.41).
  - **If q rejects [ ],** these still hold:
    - (i) implies (ii) and (iv);
    - each of (ii), (iv) and (v) implies (iii);
    - (ii) and (v) are equivalent.
  - **Now:** the wire, w, is closed.
- **III Thm 5.111 (LOG-070), factorisation of proof tests.** [checked]
  - **The tests.** For a formula F there are:
    - a set H_F of maps h out of the interface of F, built from the switching graphs of F, one-literal tests, identities and two coding maps;
    - for each h, a finite set Φ_h of maps p into R_w (III Lemma 5.49).
  1. Suppose q accepts [ ], and the predicate satisfied by w alone is closed. Then the points of F's interface that pass every test z ∘ p ∘ h, with z ranging over the tests of R_w that w passes, are exactly the series of the proof nets of F.
  2. At F_[ ], eight tests z suffice, so finitely many tests in all. At F_1, the same finitely many tests single out the proof nets among the points without terms.
- **III Thm 7.26 (LOG-107), point rigidity.** [checked]
  - **Setting.** Fix q and a *lift†* (III Def 7.24): a type !A for every type A, such that:
    - every point of !A passes every test of !A;
    - ! sends maps of types to maps of types;
    - dereliction, digging, weakening, duplication and the monoidal maps are maps of types.
  - **Conclusion.** For every type A on (R, φ) with the point predicate U, the points of !A are exactly the packings (Section 4.3) of the points of A that satisfy U.
- **III Thm 7.37 (LOG-111), no lift characterises MELL or its intuitionistic fragment.** [checked]
  1. **Every condition on types.** Fix a condition on types (none, closed sides, or determined by each side), a lift, and a q that accepts some scalar.
     - Every scalar that q accepts is a point of the type of ⊢ ?α under every interpretation, although ⊢ ?α has no proof in MELL.
     - With the nullary mix rule read as a scalar m_0, every proof of ⊢ ?α has the series m_0.
     - So MELL with that rule is characterised only if m_0 is the only accepted scalar.
  2. **Types with no condition: MELL.** Let d be the series of the proof of ⊢ ?α, ?α* by an axiom and two derelictions, and d^k its powers. Take q = F_[ ] with any lift, or any q closed under products with the lift of III Thm 7.15.
     - The d^k, for k ≥ 1, are pairwise distinct points of that sequent's type under every interpretation.
     - Every proof of the sequent in MELL has the series d, or, with the nullary mix rule, d or m_0.
     - So at F_[ ] no lift characterises MELL, with or without the rule. With (1), at none of the five predicates does a lift characterise MELL with the nullary mix rule.
  3. **Types with no condition: intuitionistic MELL.** For every q and every lift, the sequent !(α ⊗⁺ β) ⊢ α ⊗⁺ β has the pairwise distinct points dec({a_1, a_2}) + λ h·h, for λ in [0, ∞).
     - h := [b⁻(c)], with c the code of the size list (1, 1) (Section 4.3).
     - Every proof of the sequent has the series dec({a_1, a_2}).

### 3.4 Paper IV

**Notation and conventions.**
- R is the interface {a with −, b with +}.
- A **finite point of binary clauses** is a point of R with finitely many clauses, each [ ] or a binary clause (Section 4.2).
- The **least bound at q** of a predicate U on such points is the least, over the finite points of binary clauses v such that the closure at q of "= v" is U, of the largest number of variables of a binary clause of v. This is IV's "rank at a focus".
- "(∞)" marks a result that assumes infinitely many symbols.

- **IV Thm 3.1 (RES-011), composition bound.** [checked]
  - **Setting.** Let E₁ = [a⁻(t₁), b⁺(t′₁)] and E₂ = [b⁻(t₂), c⁺(t′₂)] be balanced binary clauses with no common variable, with k and l variables. Suppose t′₁ ≐ t₂ is solvable.
  - **The bound.** The composite E of the chain E₁E₂, the contraction of E₁·E₂ along the pair on b, is a balanced binary clause:
    - with no variable if k = 0 or l = 0;
    - otherwise with at most max(k, l, k + l − 2) variables.

    These bounds are reached.
  - **Chains.** The composite of a chain of n ≥ 1 balanced binary clauses, when it is defined, is a balanced binary clause. Its number of variables is at most 2 + Σ_j max(0, n_j − 2), where n_j is the number of variables of the j-th binary clause.
  - **Consequences.**
    - Balanced binary clauses with at most 1 variable, and those with at most 2, are closed under composites of chains.
    - Two binary clauses with 3 variables can give one with 4.
- **IV Thm 3.2 (RES-012), two compact closed subcategories.** [checked] (∞) Let k be 1 or 2.
  - The maps whose clauses are all [ ] or balanced binary clauses with at most k variables form a compact closed subcategory of the maps, with the same structure. Such maps may have any number of clauses, and weights in [0, ∞].
  - Its scalars are the λ[ ], for λ in [0, ∞].
- **IV Prop 4.5 (RES-023), the ground relation.** [checked]
  1. **Ground instances.**
     - The ground instances of the clauses of σ_S are the contractions of the interactions accepted on S, over the plain programme with one clause for each ground instance of a clause of σ.
     - So "the same ground instances" is kept by sums, executions and images under maps of symbols. It is a congruence on maps.
  2. **A test for it.** Two finite points of binary clauses u and v have the same ground instances exactly when two conditions hold:
     - u([ ]) = 0 exactly when v([ ]) = 0;
     - for all ground terms t and t′ and a symbol c, [c] is a clause of x ∘ u exactly when it is a clause of x ∘ v, where x is the test [a⁺(t), b⁻(t′), c].
  3. **(∞) Least bound.**
     - Every ground instance of a binary clause of u is one of a binary clause of v exactly when every binary clause of u is an instance of a binary clause of v.
     - Among the finite points of binary clauses with the ground instances of u, the least bound on the number of variables in a binary clause is the largest number of variables of a binary clause of u that is not a proper instance of another binary clause of u.
     - It is attained by these binary clauses with their weights, plus u([ ])[ ].
- **IV Prop 4.6 (RES-024), composition amplifies rank.** [checked]
  - **The maps.** For each D ≥ 1 there are maps f_D : {a with +} → S and g_D : S → {b with +} with three properties:
    - their binary clauses have at most 3 and at most 1 variables;
    - g_D ∘ f_D is one binary clause, E_fine, with 2^D variables;
    - (∞) every finite point of binary clauses whose binary clauses have the ground instances of E_fine has a binary clause with at least 2^D variables.
  - **So** the least bound for a composite is bounded by no function of the bounds for its factors.
- **IV Thm 4.8 (RES-026), normal form.** [checked]
  - **Definitions.** For a finite point of binary clauses u:
    - ĝ_u(t, t′) is the total weight of the binary clauses of u of which [a⁻(t), b⁺(t′)] is an instance, for ground terms t and t′;
    - N(u)† is made of the binary clauses of u, with their weights, that are not proper instances of a binary clause of u of weight ∞.
  - **Results.**
    1. ĝ_u = ĝ_{N(u)}.
    2. (∞) If ĝ_u = ĝ_v, then N(u) = N(v).
    3. (∞) N(u) is the only finite point of binary clauses w with ĝ_w = ĝ_u and N(w) = w.
    4. (∞) Every such w with ĝ_w = ĝ_u contains the binary clauses of N(u), with the same weights. So N(u) minimises every measure that does not increase when binary clauses are deleted, such as the largest number of variables of a binary clause, or the number of binary clauses.
- **IV Thm 4.12 (RES-030), transport.** [checked] (∞) Let u and v be finite points of binary clauses with weights in [0, ∞], and q one of the five predicates.
  - **The equivalence.** These are equivalent:
    - the closures at q of "= u" and "= v" are equal;
    - u and v pass the same tests of R: all tests, with any clauses, terms and weights;
    - N_q(u) = N_q(v)† (IV Def 4.11). That is, u([ ]) and v([ ]) lie in the same regime of q, and u and v agree on that regime's datum. The datum is nothing, or the ground instances of the binary clauses, or N.
  - **F_1 and F_[ ].** They give the same equivalence, but differ on single tests. Against every such u with u([ ]) = 0, the test [c] passes at F_1 and fails at F_[ ].
- **IV Cor 4.54 (RES-042), hidden rank two.** [checked]
  - **Setting.**
    - σ has finitely many clauses, each a balanced binary clause with at most 2 variables, with weights in (0, ∞].
    - S is a finite set of symbols other than a and b.
    - Every literal of σ is on S, or is a negative literal on a, or a positive literal on b.
  - **Conclusion.** σ_S is a finite point of binary clauses whose binary clauses have at most 2 variables. So at each of the five predicates, the least bound of the closure of "= σ_S" is at most 2.
- **IV Thm 4.55 (RES-043), the scanner at the five predicates.** [checked] (∞)
  - **The point.** Let D ≥ 1 and w, w′ ∈ (0, ∞), and let u_D := w E_broad + w′ E_fine, where:
    - E_broad is a binary clause with one variable;
    - E_fine is a proper instance of E_broad, with 2^D variables.

    It equals w E_broad + g_D ∘ f_D for suitable weights on f_D and g_D.
  - **The least bounds** of the closure of "= u_D":
    - 2^D at F_fin, F_GoI, F_1 and F_[ ];
    - 1 at F_set.
  - **For u_D + [ ],** the least bound is 1 at F_1, F_[ ] and F_set, and 2^D at F_fin and F_GoI.
  - **Ground instances.** The binary clauses of u_D have the ground instances of E_broad alone.
- **IV Thm 6.6 (RES-062), the cost of deciding.** [checked] (∞)
  - **Input.** A finite plain programme P of balanced binary clauses [a⁻(t_i), a⁺(t′_i)], each with at most k variables, where k is a whole number or ∞. The weights are nonnegative rational numbers written in binary.
  - **Its scalar.** Executed on {a} with no test, P gives the scalar m[ ], with m in [0, ∞].
  - **The problems.**
    - Exist_k: is some interaction accepted?
    - Fin_k: is m < ∞?
    - GoI_k: is 0 < m < ∞?
  - **Their complexity:**
    - at k = 0, Exist_0 is NL-complete, and Fin_0 and GoI_0 are PL-complete;
    - at k = 1, Exist_1 is P-complete, and Fin_1 and GoI_1 are PosSLP-complete;
    - at k = 2, all three are PSPACE-complete;
    - for k ≥ 3 and for k = ∞, all three are EXPSPACE-complete.
  - **Reductions.** Logspace for NL, PL and P; polynomial-time many-one otherwise.
  - **Lower bounds.** For k ≥ 2 they hold already when both of these hold:
    - no two clauses have negative literals whose arguments have a common instance after renaming apart;
    - the two arguments of each clause have the same number of nodes.
- **IV Thm 6.9 (RES-065), finiteness at one variable.** [checked] For the inputs of IV Thm 6.6 with k = 1, Fin_1 and GoI_1 are PosSLP-complete under polynomial-time many-one reductions, already for the weights 1/2 and 1.
- **IV Thm 6.14 (RES-070), deciding the rank.** [checked] (∞)
  - **Input.**
    - A finite plain programme P of balanced binary clauses with at most k variables.
    - Each binary clause has its negative literal on a or on a symbol of a finite set S, and its positive literal on b or on S; a and b are not in S.
    - Each binary clause has the weight 1/(2|P|).
    - A positive integer j, written in binary.

    Let u := P_S.
  - **The problem.** Rank_k asks whether, at q, the least bound of the closure of "= u" is at least j. The answer is the same at F_fin, F_GoI, F_1 and F_[ ].
    - At k = 0 the answer is always no.
    - At k = 1 the problem is P-complete under logspace reductions.
    - At k = 2 it is PSPACE-complete, already for j = 2 on a family whose points all have the same ground instances of binary clauses.
    - For k ≥ 3 and k = ∞ it is EXPSPACE-complete, already on a family whose points all have the same ground instances of binary clauses, with least bound 1 or 2^D, where D grows polynomially with the input.
  - At F_set, the least bound for these families is 1.
- **IV Thm 8.37 (RES-098), undecidable point equality.** [checked]
  - **Setting.**
    - Let R be {p with +, n with +} and S be {o with +}.
    - Let u := [p⁺(y), n⁺(y)] and e := [o⁺(nil)], each with weight 1.
    - A := (R, "= u", false) and B := (S, "= 0 or = e", false) are types at every q.
  - **The map.** For every deterministic two-counter machine M there is a map f_M : R → S whose clauses have weight 1 and code the machine's configurations by terms. It is a map of types A → B, with f_M ∘ u = e if M halts and 0 otherwise.
  1. So deciding whether two maps of types A → B, given by finite plain programmes with weights 1, agree on every point satisfying A's predicate is co-r.e.-hard. It is therefore undecidable, and no recursively enumerable proof system is sound and complete for it.
  2. The same holds with the polar of "= u" as A's predicate on tests and "= [ ]" as B's, at every q that accepts [ ].
  3. Each degree can be computed. In the execution of a finite programme with rational weights and positive degrees, the classes of each degree are finitely many and can be listed. With degree 1 on every clause, a halting run with k steps appears in degree 2k + 3.

## 4. Words added beyond the core

Each added word answers the four questions of Section 1.

### 4.1 Contraction system

- **Definition** (I Def 4.2; II Def 3.1):
  - **Labels.** A set of labels, with a symmetric partner relation, and a symbol for each label that has a partner, the same for partners. The labels may be elements of any set; they need not be expressions. Papers I and II call them types (I Def 4.2; II Def 3.1). In the list instance they are the expressions up to renaming (I Lemma 4.5).
  - **Configurations.** For each finite set S of positions, configurations on S, each giving every position a label, with reindexing along bijections of positions. In the list instance a configuration on S is a labelled list with the positions S, up to the variants that fix every position (I Lemma 4.5).
  - **Product.** A product of configurations on the disjoint union of their positions, with the empty configuration as unit.
  - **Contraction.** For each matching N, a set of disjoint pairs of positions with partner labels, the contraction C/N on the other positions, which may be undefined. In a **linear** system it is a finite linear combination of configurations.
- **Axioms** (I Section 4.1):
  - (C1) contraction keeps the labels;
  - (C2) contraction commutes with reindexing;
  - (C3) contracting inside one factor of a product leaves the other alone;
  - (C4) contraction in stages, C/∅ = C and C/(N ∪ N′) = (C/N)/N′.
- **Two further conditions:**
  - **(U)** every contraction is undefined or one configuration;
  - **(R0_L) and (R_L)** (I Def 4.4): every label in L is that of a one-position configuration, and every two partner labels in L are those of a two-position configuration, which (R_L) asks to have a defined contraction.

  When products are realised, two one-position configurations with partner labels have a product whose contraction is not 0.
- **The four questions:**
  - **Independence: yes.** Labelled lists are one instance. Paper II's relational tensors, commutative unification and blocks are others, and they separate the axioms.
  - **Explanation: yes.** Paper II's Table 1 assigns each theorem its axioms:
    - (C1)–(C3) for the correspondence;
    - (C1) and (C4) for staging;
    - (C3) for the module law;
    - (R) for necessity.
  - **Combination: yes.** I Thm 4.24's general form, I Thm 4.34 and four of Paper II's eight results hold in systems without lists. Core words cannot say this.
  - **Recognition: yes.** The contraction of indices in tensor calculus, Wick's theorem, and the contraction of modular operads.
- **Placement.** Entries 11, 12 and 17 are the instance for lists, and entry 9's labels are the system's labels.

### 4.2 Binary clause

The owner chose the word on 2026-12-16 (Section 7). Paper IV calls the notion a flow.
- **Definition** (IV Def 2.3; depth, IV Def 2.2):
  - A **binary clause** is the class of a list of two literals of opposite signs and no term, written [c⁻(t), d⁺(t′)]; c and d may be equal. "Binary" alone would say only that there are two entries, so this convention is stated where the word is introduced.
  - It is a binary clause **on a** when c = d = a.
  - Its **number of variables** is the number of distinct variables in it.
  - It is **balanced** when each of its variables occurs exactly once in t and exactly once in t′, at the same depth in both. The **depth** of an occurrence in a term is the number of steps from the root of the term, each step into one side of some (t, u), that lead to it.
  - The number of variables of a series is the supremum over its binary clauses of nonzero weight, and 0 if it has none.
- **The composite of a chain** (IV Def 2.4, where it is called the principal product).
  - Binary clauses E₁, …, E_n, with n ≥ 1, form a **chain** when, for each j < n, the positive literal of E_j and the negative literal of E_{j+1} have the same symbol.
  - The **composite** of the chain is the contraction of E₁⋯E_n along its n − 1 middle pairs, and E₁ when n = 1.
  - It is the composite of the E_j read as maps {a_j⁺} → {a_{j+1}⁺} (entry 25), with Paper III's copies where symbols repeat (III Def 2.7). This is the theory map's identity I21, checked again in Section 7.
- **The four questions:**
  - **Independence: no.** A binary clause is a two-literal list, and balance is a condition on its terms.
  - **Explanation: yes.**
    - Binary clauses compose along chains (IV Prop 2.8, IV Thm 3.1).
    - The number of variables of balanced binary clauses is the resource of Paper IV: Sections 2 and 3, and the complexity tables of Section 6.
  - **Combination: yes.** 11 of Paper IV's 12 restatements use the notion, often several times. Spelling it out adds about ten words each time, and "balanced" about twenty.
  - **Recognition: yes.** As syntax, [c⁻(t), d⁺(t′)] is the binary Horn clause d(t′) ← c(t) of logic programming, with unary predicates. The correspondence is syntactic only: execution, requirements and weights are structure of our own, not the semantics of logic programs. IV Section 9 compares its rules with single binary Horn clauses.
- **Why not "flow".**
  - The flows of the literature are not IV's. Aubert, Bagnol, Pistone and Seiller, whom Paper IV cites, define them differently ("Logic Programming and Logarithmic Space", arXiv 1406.2110v1, Defs 2 and 12):
    - their flow t ↼ u must have Var(t) ⊆ Var(u), while IV asks nothing of a binary clause's variables, so that [a⁻(x), b⁺(y)] is a binary clause and not one of their flows;
    - their balance asks only that all occurrences of each variable have one height, while IV's asks each variable to occur once on each side.
  - Paper II's contraction flow (II Thm 4.18) is a flow in the standard sense of a one-parameter family: Flow_0 is the identity, and Flow_τ Flow_τ′ = Flow_{τ+τ′}. The word stays with it.

### 4.3 Packing, a local word

- **Definition** (III Def 7.9):
  - **Code.** A list of terms is coded by a term, with lst() := nil and lst(t_1, …, t_m) := (t_1, lst(t_2, …, t_m)). The **code** c_n(t) of terms t_ij, for a size list n = (n_1, …, n_k), is the list of the lists of the t_ij, coded so.
  - **Packing a clause.** Let E be a clause with n_i literals on a_i, for the symbols a_1, …, a_k of R. Its **packing** pk_R(E) replaces those literals by the one literal b⁺(c_n(tξ)), averaged over the permutations ξ of the literals on each a_i.
  - **Packing a map.** A map is packed clause by clause.
  - **Decoder.** dec(R) is the sum over size lists n of [b⁻(c_n(y)), a_i^{±}(y_ij)].
- **Local, not added.** Packing serves one construction, the exponential of Paper III's Section 7:
  - the comonad behind the exponential is built from packing (III Thm 7.11);
  - the points of !A are exactly the packings of the points of A (III Thm 7.26).

  No other paper uses it. It is defined where that construction is, like the words listed at the end of Section 5, and it stays out of the core (Section 8).

### 4.4 Proper instance

A qualified term in entry 6, not a new word: e[θ] is a proper instance of e when e is not an instance of e[θ].
- **Independence: no.**
- **Explanation:** it is what IV's normal form removes (IV Thm 4.8).
- **Combination:** "an instance of which e is not an instance" is clumsy in a statement.
- **Recognition: yes.**

## 5. Current names that dissolve

These names are not needed: core words say them. Nothing is renamed until the owner decides.

| Current name | In core words | Source |
|---|---|---|
| residual | the contraction of the interaction | I Defs 2.11 and 3.8 |
| instance (in an interaction) | copy | I Def 2.10 |
| complementary | partners | I Def 2.5 |
| type (of a position) | label | I Def 4.2, Lemma 4.5 |
| configuration, for a labelled list up to variants | class of a list | I Def 3.3; II Def 2.2 |
| juxtaposition | product of lists | I Section 2.1 |
| fusion, fusion bracket | contraction across a product; the bracket {F, G}_B := D_B(FG) − D_B(F)G − F D_B(G), kept as a letter | II Def 3.9, Prop 3.10 |
| principal product | the composite of a chain of binary clauses (Section 4.2) | IV Def 2.4 |
| admissible on A | on A | I Def 2.10 |
| free of A | no literal of the requirement is on A | I Def 3.6 |
| representation invariant | the requirement contains what the labels require | I Def 3.4 |
| skeletal presentation | presentation with one clause per class | I Def 3.5 |
| residual programme | the execution, presented with one clause per class | I Def 3.15 |
| X^♭ | that presentation with trivial groups | I Def 3.21 |
| equivalence over R_c | equivalence of programmes | I Def 3.19 |
| frame | isomorphism of labelled lists | I Def 6.30 |
| privacy, (P1) and (P2) | the two conditions, spelled out | I Cor 4.26; II Def 5.23 |
| module, private symbols, context | a programme with a set H of symbols; a programme with no literal of its requirement on H | I Def 4.21 |
| requirement projection, contraction operator | π_{B,R}, D_B | II Defs 2.10 and 3.7 |
| expectation | E_{B,R} | II Def 4.1 |
| focus, outcome, orthogonal | predicate on scalars, x ∘ u, passes | III Def 3.2 |
| slack, interval and tight type | type, type with closed sides, type determined by each side | III Def 4.1 |
| uniform point | a point under every interpretation | III Def 5.1 |
| the wire is closed | the predicate satisfied by w alone is closed | III Thm 5.52 |
| absorbs; bounded; degenerate; lossless | q(s + c) whenever q(s); a finite supremum of weights; no point or no test; no clause without literals | III Defs 3.12 and 3.16, Thm 5.10 |
| finite flat point | finite point of binary clauses | IV Def 4.2 |
| ground relation, ground weight | ground instances of the binary clauses; their total weight | IV Def 4.2 |
| rank (of a flow, of a series) | number of distinct variables | IV Def 2.3 |
| rank at a focus | least bound at q | IV Def 4.52 |

**Defined in place, not added.** These are written out where a result needs them:
- Paper I: expansion, collapse, shape, Pol_{m,R}, pattern, derivation, masked, locally finite, character, labels forgotten;
- Paper II: val(Γ);
- Paper III: lift, packing (Section 4.3);
- Paper IV: N(u), N_q(u).

## 6. What the test found

**About the theory.**
1. **The residual is the contraction.** I Section 2.4 proves it for plain programmes, and a contraction system defines it so (I Def 4.10). "Residual" can go.
2. **Types are labels.** In Paper I's model the types of a contraction system are the labels up to renaming (I Lemma 4.5). For Paper II's lists without labels, they are the signed symbols f^s (II Prop 3.17).
3. **The representation invariant puts programmes in the full regime.** When every label lies in O, the full regime holds for every B and Req(O) (II Lemma 5.3).
   - This is why staging one programme, (X_A)_B ≃ X_{A∪B}, needs no condition on A and B (I Thm 4.33(iii)), while staging a series with a fixed requirement needs the covering condition (II Cor 5.16).
   - A programme W added between the stages still needs a condition: no obligation of W may be a literal on A (entry 23; I Thm 4.24).
   - Since 2026-12-22 the invariant reads Req(labels) ⊆ Req(X), II Lemma 5.3 starts from Req(L) ⊆ R, and the condition is that no literal of the requirement of W be on A.
4. **Obligations are read only through their requirement.**
   - Two sets of obligations act alike in every context exactly when they give the same requirement (I Prop 3.22). The requirement is determined by the ground instances of the literals of O (I Thm C.6).
   - Two definitions compare obligations themselves:
     - equivalence of programmes asks for equal obligations (I Def 3.19). It is used in I Thm 4.24 and I Cors 4.26 and 4.30, and it asks more than any execution or context reads;
     - the relations of I Def 4.31(2) compare obligations after inert expressions are removed. They are sufficient conditions for the contextual equivalences of I Def 4.31(1) (I Prop 4.32(2)), which are defined by observations.
   - Comparing requirements would serve in both places. The census of every use (Section 7, item 3) confirms it: equal requirements suffice wherever equal obligations are used.
   - The core keeps obligations for programmes, as the presentation of a requirement, and a general requirement R, for Paper II's operators and Paper I's general form. Section 7 asks whether programmes should carry the requirement instead.
   - **Carried out on 2026-12-22** (Section 7, item 3). Programmes carry a requirement, and the core says so (entries 14, 15, 19, 20 and 23). Equivalence of programmes asks for equal requirements (I Def 3.19), and the relations of I Def 4.31(2) ask the two requirements to agree off H and at the labels. "Obligations" is kept for a set of expressions that presents a requirement (I Def 3.2).
5. **E_{B,R} is not idempotent outside the covering regime** (the example in entry 22).
6. **Weights.** Execution multiplies weights and does not divide them (I Prop 3.14). The series divides by the number of symmetries (II Def 4.6), and symmetries that move no position count (I Ex 6.1).

**Corrections that the test forced on the first draft of the core.**
1. A plain programme labels each list by itself (I Def 3.6). Without this, links and requirements, which read labels, would give plain programmes no links.
2. The isomorphisms of a programme act on positions through a functor that need not be faithful. The first draft made each one a bijection of positions.
3. Every programme has a series in Paper I, with coefficients in [0, ∞]. The first draft gave a series only to programmes finite in each degree.
4. Equivalence of programmes needs equal obligations, which is more than any execution or context reads (finding 4). Since 2026-12-22 it needs equal requirements (I Def 3.19).
5. The fifth predicate is F_[ ], which accepts exactly [ ]. The first draft wrote F_∅.
6. "Pair" had two senses: the term (t, u) and two positions. Entry 2 now writes (t, u), and entry 11 says "pair of positions".
7. Further additions:
   - the clauses of a series, "presents", and the execution of a series (entry 21);
   - copies and images under maps of symbols (entry 24);
   - wires (entry 25);
   - types on pairs (R, φ) (entry 29);
   - both tensors and both units (entry 30);
   - II's field of characteristic 0 (entries 13 and 21);
   - "principal product" takes a chain of n ≥ 1 flows (entry 12).

## 7. Decisions and open questions

**Decided by the owner on 2026-12-16.** Asked whether to adopt the following provisionally for future writing, the owner answered "yes":
- "binary clause" for Paper IV's notion (Section 4.2);
- "flow" kept for Paper II's contraction flow, in its standard sense;
- "fusion" dropped: contraction across a product, with the bracket kept as a letter;
- "the composite of a chain" in place of "principal product";
- the core vocabulary of Section 2, with the added words of Section 4.

The same answer started three pieces of work: the investigation of obligations (item 3), roles (item 4) and the test of "configuration" (item 5). Renaming in the papers and in the Lean library needs a separate word from the owner. The reasons for the decided names are kept below as they were proposed.

**Decided by the owner later on 2026-12-16,** provisionally, for future writing:
- a programme carries its requirement R directly, with Req(labels) ⊆ R. Obligations are presentations of the requirements determined by their ground instances (item 3);
- the set of symbols is fixed once, and every result that takes a fresh symbol states that enough exist (item 3);
- "configuration" only for an element of a contraction system with its positions, C ∈ 𝕂[S]. It is kept apart from its class, from a list and from a clause (item 5).

The same reply asked for a check: does dropping the enlargement of the set of symbols narrow any theorem? A requirement has no *unique* extension to new symbols, but an extension may still exist. The check was done the same day (record on #681, 2026-12-16): extensions always exist, and a few results of Papers I and II need explicit hypotheses once the set of symbols stays fixed.

**Approved by the owner on 2026-12-16, after that check:** the set of symbols stays fixed within each mathematical setting, and the results state the hypotheses on unused symbols that the check found. In particular:
- a symbol that heads no literal is not thereby unused: a hypothesis says whether it may occur inside terms;
- an infinite set of symbols is not assumed to leave unused symbols for every programme, since a requirement may have literals headed by every symbol;
- a programme whose requirement is complete has no unused required heads, so results that need one exclude it;
- Paper II's freezing names the set of symbols it maps into;
- the results on extending a requirement to more symbols stay, as results in their own right, instead of an implicit enlargement of the set of symbols.

**Carried out on 2026-12-22: the requirement a programme carries** (the first decision above, and item 3; the decisions are unchanged). Numbers in this record are those of the restatement branches; the ids are the same on every head.
- Paper I, on structure/requirements (PR #775): a programme carries a requirement Req(X), a set of literals closed under renaming that contains what its labels require, the representation invariant (I Def 3.4, STR-021). A set of expressions presents the requirement of the literals complementary to one of its literals, and is then a set of obligations for it (I Def 3.2, STR-019). A requirement is presented by a set of expressions exactly when it is ground (I Thm C.6(4), STR-228). The support of a programme is gone; the support |m| of a multiplicity stays.
- Paper II, on algebra/requirements (PR #771): programmes and algebraic programmes carry a requirement set (II Defs 4.6 and 4.1, ALG-030 and ALG-027), and privacy is stated with requirements (II Def 5.23, ALG-062).
- Paper III's summary of Papers I and II, on logic/requirements (PR #773): its Section 1 says that each programme carries a requirement, and that for a fixed requirement staging is substitution of polynomial functors.
- The Lean names are still to come: the library still speaks of obligations.

Paper I now states two facts of the census that item 3 used. The hypothesis that the requirement is ground cannot be dropped from the gadget, for any plain programme (the paragraph after I Prop A.41, STR-201). Beyond what its labels require, a context's requirement acts only as a filter, so the relations of I Def 4.31(1) (STR-073) do not change when the contexts carry the requirement that their labels present (I Section 4, "The requirement of a context").

In the words of the restatement, "obligations" means only a set of expressions that presents a requirement, and "presentation" only a presentation of a programme (I Def 3.5, STR-022). So the first decision's "Obligations are presentations of the requirements determined by their ground instances" is now said: a set of obligations presents a requirement, and the requirements so presented are exactly the ground ones.

1. **"Flow"** (decided).
   - The four questions justify a word for Paper IV's notion. They do not justify the word "flow" (the review's point, which I accept).
   - Paper II's contraction flow is a flow in the standard sense (II Thm 4.18(1)). As syntax, Paper IV's flows are binary Horn clauses, and they are not exactly the flows of the literature (Section 4.2).
   - **Recommendation, changed:** keep "flow" for Paper II, in its standard sense. Call Paper IV's notion a **binary clause**, defined where it is introduced: a clause of one negative literal, one positive literal and no term. "Binary" alone would say only that there are two entries, so the convention is stated. "Balanced binary clause" and "binary clause on a" follow. The theory map's principle 5 uses established vocabulary where the identity holds exactly, and here it holds for both.
   - **"Composite" for the principal product** (a candidate from the second review) is an exact identification [hand, from IV Prop 2.8].
     - Give each place of a chain E₁⋯E_n its own fresh symbol b_1, …, b_{n+1}, so that the j-th binary clause becomes a map {b_j⁺} → {b_{j+1}⁺}.
     - Executing on b_2, …, b_n, an accepted interaction is a path or a cycle (IV Prop 2.8). No cycle closes, since each link goes from the j-th clause to the (j+1)-th, and the only path is the whole chain.
     - So the composite of the separated clauses is their principal product, one clause of weight 1, or 0 when the equations have no unifier. Renaming b_1 and b_{n+1} back gives Paper IV's principal product.
     - Executing directly on a repeated symbol is a different operation: on one symbol it accepts only cycles, so no open chain survives.
     - "The composite of a chain" can therefore replace "principal product".
     - This is the theory map's identity I21. There the separation is Paper III's convention that interfaces sharing symbols are replaced by copies (III Def 2.7).
   - **Candidates compared:**
     - "binary clause": two literals, as in the binary Horn clauses that IV Section 9 cites. It qualifies a core word and introduces no new one.
     - "flow" for IV: not the literature's notion exactly, and it would take the standard word from Paper II.
     - "rule": Paper IV already uses it for binary lists on one symbol (IV Def 5.1), and Paper III's "three rules" are laws of execution (III Lemma 2.6). It also suggests a direction that [a⁻(x), b⁺(y)] does not have.
     - "two-literal list": plain, but long in Paper IV's statements.
     - "arc" or "dipole": pictures that no reader would recognise.
   - The first draft recommended the opposite, keeping "flow" for IV because the literature uses it. That went against the owner's rule of 2026-12-14 that a literature name is no reason to drop one of ours.
2. **"Fusion"** (decided: dropped).
   - The test and the review both support dissolving it.
   - Paper II already defines the bracket from contraction and the product, {F, G}_B := D_B(FG) − D_B(F)G − F D_B(G) (II Def 3.9). On two classes, the bracket is the contraction of their product along the pairs with one end in each (II Prop 3.10). The bracket keeps its letter.
   - "Fusion" is current usage, not an owner decision (`docs/vocabulary.md`).
3. **Obligations or requirements** (Section 6, finding 4; investigated, and adopted provisionally by the owner on 2026-12-16). A census of every use in Papers I to III and in the Lean library (record on #681, 2026-12-16) found:
   - **No result needs a requirement closed under generalisation.**
     - Papers II and III, and the Lean library, need only a set of literals closed under renaming. Paper II already defines requirement sets that way (II Def 2.10).
     - Paper I needs ground requirements in exactly two results: I Thm 7.16 (stubs) and I Prop A.41 (the gadget). The gadget fails beyond ground requirements, for every plain gadget.
   - **The invariant is used only as Req(labels) ⊆ R,** and equal requirements suffice wherever equal obligations are used.
   - **The requirements allowed for contexts change no contextual equivalence,** since I Def 4.31(1) compares labelled residuals and a context's extra requirement acts only as a filter on them.
   - **Recommendation:** a programme carries a requirement R, a set of literals closed under renaming, with Req(labels) ⊆ R.
     - Obligations become presentations. A requirement has one exactly when it is ground (I Thm C.6), and those are exactly the requirements that stubs encode (I Thm 7.16).
     - The set of symbols is fixed once, because a requirement does not determine its extension to new symbols.
     - This replaces the earlier "full" option, which asked for sets of ground literals: no proof needs them.
   - **Fresh symbols (correction on #681, after an external review).** Fixing the set of symbols once does not give a symbol fresh for every programme.
     - A requirement may have literals on every symbol: completeness on all symbols requires every literal.
     - Paper I's Section 2 keeps its presupposition that enough fresh symbols exist. The symbols a programme uses now include the literals of its requirement.
     - Its fallback, enlarging the set of symbols, is dropped.
     - Each result that takes a fresh symbol assumes that enough exist. For example, the stub symbol g of I Thm 7.16 must be fresh for X and for S.
   - **Carried out** on 2026-12-22 in Papers I to III; the record follows the decisions above.
4. **Roles** (done in Section 2). Each core word carries a role mark and, where its setting is not lists, an abstract definition.
   - Each core word could be marked with the weakest setting in which it is defined and its results hold, as the theory map places notions (Section 2 of the map). For example, contraction systems for contraction, and any model of the rules of execution for the laws of composition.
   - The review asks for this, so that the abstract words are not defined only from lists.
   - The definitions would stay in lists and substitution, the method the owner approved on 2026-12-16.
5. **"Configuration"** (tested, and adopted provisionally by the owner on 2026-12-16). Two ways to do without the word were tested on all 605 printed uses (record on #681, 2026-12-16):
   - **"An element of 𝕂[S]"** works as notation but not as the word. 𝕂 occurs in neither Paper III nor Paper IV, nor in the files that hold 441 of the 605 uses. Titles, algebras and twisted configurations need a noun.
   - **"A 𝕂-structure on S"** collides with our own words:
     - Paper II's species structures (solvable matchings);
     - "structural maximality";
     - Paper I's title.
     
     "Labelled structure" would also invert our meaning.
   - **Adopted:** keep "configuration" in one sense, an element of a contraction system with its positions. It is the counterpart of a list, written C ∈ 𝕂[S] where 𝕂 is in scope.
     - Its classes span the configuration algebra Λ(𝕂), which keeps its name.
     - A list up to variants is "the class of a list", and a clause is a clause.
     - Machine configurations in Paper IV keep the word.
6. **The core itself** (decided).
   - The core words, with the added words of Section 4, are the vocabulary for future writing, provisionally (the owner, 2026-12-16).
   - Renaming in the papers and in Lean follows only on the owner's word, as a separate step.

## 8. After the reviews

An external review of this note (2026-12-16) asked for the changes below. Each was checked in the papers before it was made.
- **Made:**
  - Entry 11 separates the pairing conditions, with and without labels, from partners and from solvability (II Def 2.3).
  - Entry 14 keeps the groups of a presentation, not only their images (I Def 3.5).
  - Entries 14 and 15, and Section 6, say that obligations are read only through their requirement (I Prop 3.22, Thm C.6). Finding 4 no longer says that they matter beyond it.
  - Section 6, finding 3, states the condition on a programme added between stages.
  - Entry 29 asks a map between pairs to respect their idempotents (III Lemma 7.3).
  - Section 4.1 says that the labels of a contraction system may be elements of any set. It keeps "configuration" in one sense, and entry 10 separates lists, classes and programmes.
  - Packing is a local word (Section 4.3).
  - The recommendation on "flow" changed (Section 7).
  - Section 1 says that thirty is not a target.
- **Already there:** entry 14 said that the action on positions need not be faithful, and entry 23 stated the condition on W.
- **Second review, the same day:**
  - "Binary clause" is defined explicitly, since "binary" alone says only that there are two entries (Section 7).
  - The correspondence with binary Horn clauses is syntactic only (Section 4.2).
  - Obligations are a presentation that need not be finite (Section 7). The first revision's record called it finite, which was wrong.
  - "Configuration" stays provisional, to be tested (Section 7). The first revision had rejected "object on S" because "object" is used for groupoids and categories; that reason was weak.
- **Third review, the same day:**
  - "The composite of a chain" was checked: once each place of a chain has its own symbol, the only accepted interaction is the chain itself. It is the theory map's identity I21 (Section 7).
  - Dropping "configuration" needs a word for its classes too, the basis of Paper II's configuration algebra. The test covers them (Section 7, item 5).
  - A requirement has three levels: the requirement, its ground literals, and a presentation by expressions (Section 7, item 3).
