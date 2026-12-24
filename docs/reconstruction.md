# Reconstructing the library

*Design, 9 December 2026, from `main` at `5991ff9d`. On the same day the user approved it and asked for the rebuild to go ahead without further confirmation.*

On 9 December 2026 the user decided to rebuild the Lean library in plain mathematical language before rewriting the paper. This note is the design: what the objects are, what must be proved again, and how the change happens. It replaces the migration plan of [the architecture document](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/architecture.md). That plan moves modules into theories without reconsidering their definitions, and its module moves (steps M1–M6) have not started.

Marks: **[Lean]** proved in the library, and **[Lean: modules]** proved in the modules named, paths under `TranscendentalSyntax/`; **[hand]** proved by hand in #58 notes or the paper, and not in the library.

## 1. Aim and scope

- **Aim.** One library whose core definitions a mathematician can read without knowing transcendental syntax: terms and substitution, clauses, interactions between clauses, which interactions count as complete, and composition. The vocabulary of Girard and of Eng and Seiller appears in one place, `Sources/`, which relates their definitions to these.
- **Scope.** The calculus is general: any symbols, any terms, and programmes indexed by any type. Its correspondence target is the objective fragment of Eng and Seiller's 2022 paper (ES2022), which the paper studies. There a ray is uncoloured, or a colour applied to uncoloured terms ("only rays with colours as prefix will be used", ES2022, Section 2.1). ES2022's internal colours, features found only in the 2020 paper, and Girard's later systems have no counterpart here. Transcendental syntax is the programme; stellar resolution is its reference calculus, not its boundary.
- **Vocabulary.** On 9 December 2026 the user chose *term* for ray, *clause* for star and *programme* for constellation, and asked why *colour* was still used. It is not: a colour is a signed *symbol* (§2.2, §3).
- **Not an aim.** Porting all 946 modules (298 in the main library, 156 in `Calibration` and 492 in `Experiments`). The paper's 50 Lean references rest on 135 of them, about 80,000 lines. §4 lists what is rebuilt; everything else stays in the archive.
- **The archive.** The tag `pre-reconstruction` on `5991ff9d`, the commit the paper cites. Everything proved there stays checkable there.

## 2. The objects

Each subsection answers one question and states the decision.

### 2.1 Terms

A term is a variable, a symbol, or a pair of terms:

```lean
inductive Term (Symbol : Type) where
  | var : Nat → Term Symbol
  | symbol : Symbol → Term Symbol
  | pair : Term Symbol → Term Symbol → Term Symbol
```

This is the type of the certified unifier, which was in `FiniteModel/Term.lean` and is now `Terms/Term.lean`, with `atom` renamed `symbol`. Its 18 modules prove the unifier total and its result principal [Lean]. It becomes the only term type. The signature-based terms of `Syntax.lean`, where a star is a function `Fin n → Term σ`, are retired.

- **Lists are notation.** With a designated symbol `nil`, the list `[t₁, …, tₙ]` is `pair t₁ (pair t₂ (… (pair tₙ nil)))`. Every nested list of the simplification series is a term built from `nil`. The converse fails: a pair whose second part is a variable, such as `[x | y]`, is a term but not a list.
- **No grammar restriction.** Such pairs are kept. Unification is closed on all terms and no result needs proper lists, so restricting the grammar would only add preservation lemmas.
- **Ranked terms are an encoding.** ES2022's terms have function symbols with arities. Its `f(t₁, …, tₙ)` is encoded as `pair (symbol f) [t₁, …, tₙ]`, and the encoding preserves and reflects principal unifiers. This is a theorem, not an identity. The five `BinaryUnifier*` modules already compile signed ranked terms into binary terms and carry principal solutions across [Lean]. They import the old library, so `Sources/RankedTerms` proves the encoding again for the new terms [Lean], and the five modules stay in the archive (§6, decision 8).

### 2.2 Literals and clauses

```lean
inductive Sign where
  | pos
  | neg

structure Literal (Symbol : Type) where
  sign : Sign
  symbol : Symbol
  arg : Term Symbol

inductive Item (Symbol : Type) where
  | term : Term Symbol → Item Symbol
  | literal : Literal Symbol → Item Symbol

abbrev Clause (Symbol : Type) := List (Item Symbol)
```

- A **literal** `+f(t)` or `−f(t)` is a signed symbol applied to a term. ES2022's colour `+f` is exactly a signed symbol: a polarity juxtaposed to a symbol f, its underlying symbol (Definition 2.1). Its ray `+f(t₁, …, tₙ)` is the literal `+f([t₁, …, tₙ])`. ES2022 itself observes that such rays "look like atomic first-order formulas P(t), ¬P(t)" (Section 2.1).
- **One vocabulary of symbols.** A symbol occurs inside terms, or signed at the head of a literal. Nothing in the theory compares the two uses, so ES2022's separate colours and function symbols are recovered by taking `Symbol` to be their disjoint union.
- **Signs occur only at the head of a literal, by construction.** Every clause is therefore in ES2022's objective fragment without a hypothesis, and substitution never turns a term into a literal. Mathematically `±f(t)` is a term with a signed head, so the items of a clause are its terms, as the user chose. Lean gives literals their own type only to keep signs at the head.
- Two literals are **complementary** when their signs differ, their symbols are equal and their arguments unify after renaming apart. This is ES2022's duality (Definition 2.11): `r ⋈ r′` when `{r = op(r′)}` has a solution, where `op` flips the sign. No literal is complementary to itself, because its sign is not opposite to its own.
- **Signs and symbols are structure, not an encoding in lists.** The simplification series encodes them in lists: `±c(t)` as `[c, [t]]` or `[[t], c]`, linked through the pattern `[[x, y], [y, x]]`. That encoding needs side conditions in every proof: no bare variable as a linking term, and no symbol that is a one-element list. It becomes a theorem in `Examples/`, not the definition [Lean: `Examples/Encodings/ListEncoding`, `Examples/Encodings/ListReading`]. The exact side condition is that no term item has a two-element list as an instance: no term item is a variable, `[a, b]`, `[a | x]` or `[a, b | x]`. Excluding variables and two-element lists is not enough, since `[c | x]` links with the encoding of `−c(t)`. A symbol is never a one-element list, because symbols are atoms.
- A **clause** is a finite list of items: terms and literals. Its variables are local: each use of a clause renames them apart.
- A **programme** is a finite list of clauses when written. Theorems are stated for a **family** of clauses indexed by any type, because an execution (§2.6) can have infinitely many results and staging feeds them back as a programme.

### 2.3 Interactions

An interaction over a family `P : ι → Clause Symbol` is finite data, the `[I, M]` of the simplification series:

- **instances**: a list of indices i₀, …, iₖ into the family. Instance n is a copy of the clause P iₙ, and its variable x is the variable (n, x) of the interaction;
- **links**: a list of pairs of occurrences. An occurrence is an instance number and a position in that instance's clause.

It is **admissible on the symbols A** when:

1. every occurrence it names exists;
2. its links are **disjoint**: no occurrence is in two links, and no link joins an occurrence to itself (ES2022's ray-injectivity);
3. each link joins two complementary literals whose symbol is in A, as the edges of ES2022's dependency graph join dual rays (Definition 2.14);
4. it is **connected**: the multigraph on the instances, with one edge per link, is connected and has at least one instance (Definition 2.16).

Loops (a link between two positions of one instance) and parallel links are allowed: correct diagrams need not be trees.

An interaction is **solvable** when its equations, one per link between the two arguments, have a common unifier; the certified unifier then gives a principal one. Its **resolvent** is the list of its unlinked items, ordered by instance and then by position, with the principal unifier applied. It is defined up to renaming of variables, and it depends on the order of the instances: exchanging two instances permutes it. So isomorphic interactions (§2.4) have resolvents equal up to permutation and renaming. Execution fixes one representative of each class, and the class's resolvent is the representative's. This is ES2022's correctness and actualisation (Definition 2.23).

### 2.4 When two interactions are the same

Two interactions over the same family are **isomorphic** when a bijection of their instances preserves the family index of each instance and carries links to links, positions included. Equal clauses at two different indices stay distinct, as stars at different indices do in the current library's `DiagramOverIsomorphism`. An isomorphism may exchange two instances of one index, but never two positions of one clause. Execution counts isomorphism classes. This is the paper's convention (Definitions 2.6 and 2.8) and Maestracci's (his thesis, Definitions 405 and 419). The results on witness symmetry depend on it.

Among admissible interactions, `Interaction.Iso` is exactly this isomorphism. Outside them it is weaker. Its maps are unconstrained beyond the instances, so it can relate an interaction to one with a repeated link, or with a link at a missing instance. The definition is kept (§6, decision 10). Theorems that carry admissibility or acceptance along an isomorphism ask that the target's links be disjoint and name existing instances; those for solvability, resolvents and completeness need nothing.

### 2.5 Completion

An interaction is **complete** when it links every *required* literal. Completions differ only in which literals they require:

| Completion | Literals required of an interaction on A | In the sources |
| --- | --- | --- |
| all | none | resolution |
| closed on A | every literal whose symbol is in A | Maestracci's saturation (thesis, Definition 431); Girard's normal forms |
| structurally maximal on A | every literal whose symbol is in A and that is complementary to a literal of the programme | ES2022's saturation (Definition 2.19; the paper's Fact 2.10) |

- **Structurally maximal** interactions are the maximal elements of the order in which one admissible interaction extends another by instances and links. This is ES2022's saturation and the paper's Fact 2.10 [Lean: `Execution/Maximality`, item F32]. The order ignores solvability, hence *structurally*. In Φ = [+a(X), +b(X)] + [−a(c)] + [−b(d)], the interaction linking the first two clauses is solvable and no solvable interaction extends it. Yet it is not structurally maximal, because its +b(X) is complementary to −b(d).
- **Closure's requirement depends only on symbols; structural maximality's depends on the whole programme.** Staging recomputes the requirement on resolvents, so a literal can stop being required. In the example, executing a first gives the resolvent [+b(c)], which is not complementary to −b(d). This is the instantiation loss; consumption and drop-out are the other two ways (§4.2, item 1).

Execution on A with a completion keeps the solvable admissible interactions on A that are complete.

### 2.6 Execution

The execution is the collection of accepted interactions up to isomorphism, each with its resolvent. It is not a list of resolvents: two classes with equal resolvents stay two, because ES2022's tests count classes and merging them changes those tests. The set of resolvents and the number of classes are observations of the execution (§2.8).

Families and executions may be infinite, but every interaction is finite. Lean states this with types of interactions and their quotient by isomorphism; no infinite list is ever formed.

### 2.7 Composition

Staging executes the symbols A first and then the symbols B. The second stage runs over the family indexed by the classes of the first execution, each class standing for its resolvent. Two operations relate staged and direct interactions. Both are defined for interactions before any completion is chosen:

- **expansion** replaces each instance of a first-stage class by a copy of a representative of that class;
- **contraction** cuts a direct interaction into its components of A-links and replaces each by its class.

Each completion then adds its own hypotheses. For closure, the symbols executed first must be private to their part. For structural maximality, the paper's conditions (Sep), (L1) and (L2) apply. Rigidity, meaning that no automorphism of a component moves its unlinked occurrences, concerns how classes are represented and is the same for every completion.

The library states staging generically (§6, decision 9). A first part `Ψ` gives *pieces* `k : K`, each standing for an interaction `rep k` over `Ψ`. The rest `Ψ′` is kept, the first stage uses the symbols `A`, and the second stage uses symbols `C ⊇ A`. The staged programme is `Ψ′` with the resolvent of each piece; the direct programme is `Ψ′` with `Ψ`. Three cases are specialisations:

- the paper's star bracketing: `A = C`, all symbols, with `K` the classes of the first execution and `rep` their representatives;
- staging by symbols: no rest;
- hiding: enriched executions as pieces.

### 2.8 Observations

- the set of resolvents, compared up to permutation and renaming;
- the number of classes: finite, or exactly one;
- ES2022's orthogonalities: ⊥fin (finitely many classes), ⊥1 (exactly one class) and ⊥R (exactly one class, whose resolvent is, up to permutation and renaming, the clause of all terms of the programme). When the programme has infinitely many terms, they form no clause, and ⊥R fails.

The library's tests are ⊥fin and ⊥1. Under closure, staging preserves them, and preserves uniqueness with a given resolvent. It does not preserve ⊥R, whose expected resolvent is recomputed from the staged programme (§4.2, item 4). ⊥R stays with the sources, in `Sources/Tests/`, and its counterexample is in `Audit/`.

In ⊥R's expected resolvent the terms of different clauses are renamed apart; the old library joined them as printed. The two readings agree when every term is ground, as in the ⊥R counterexamples of the audit and of §4.2, item 4, and can differ otherwise (§6, decision 12).

## 3. Vocabulary

Three rules: use the established mathematical word where one exists; drop words that only transcendental syntax uses; give each word one meaning.

| ES2022 and Eng's thesis | Here | Note |
| --- | --- | --- |
| ray | term | the user's choice; an uncoloured ray is a term, a coloured ray a literal; Lean calls either an item of a clause |
| star | clause | the user's choice; a list of items, with no disjunctive reading intended |
| constellation | programme | the user's choice; a family of clauses in theorems |
| colour ±f | signed symbol | ES2022's colour is a polarity juxtaposed to a symbol (Definition 2.1) |
| underlying symbol ⌊c⌋ | symbol | |
| coloured ray c(t₁, …, tₙ) | literal ±f(t) | ES2022 compares these rays to atomic formulas (Section 2.1) |
| uncoloured ray | term | |
| polarity | sign | |
| dual | complementary | resolution's word |
| diagram | interaction | |
| ray-injective | with disjoint links | |
| correct | solvable | |
| actualisation, output star | resolvent | what resolution leaves; "residual" already means something else in rewriting |
| fusion | resolution step | |
| free ray | unlinked item | |
| saturated | structurally maximal | the order ignores solvability; in resolution provers, "saturated" means closed under inferences |
| set of colours A | set of symbols A | a selection by symbol contains both signs, so ES2022's closure condition under op (F2) always holds |
| execution Ex_A | execution on A | |
| orthogonality ⊥ | orthogonality | standard in realizability |
| behaviour | biorthogonally closed set | |
| vehicle | the programme under test | |

The old names stay in the archive and in `Sources/`, which states the sources' definitions in their own words and proves that they agree with these.

## 4. What is rebuilt

### 4.1 The paper's results

The paper (branch `paper/compositionality`) cites 50 declarations, F1–F50 of its appendix on Lean declarations. What must be rebuilt are their statements, not the declarations themselves: one general theorem may replace several of them. Section 6 of the paper, on limits, cites no Lean declaration; its results are proved by hand there and are not part of this list.

Every item is now proved. The last column names the modules; [the results map](results-map.md) gives, item by item, the paper's statement, its modules and their main declarations, and §4.5 lists what is proved beyond the appendix and what is not proved.

| Group | Paper items | New home | Status |
| --- | --- | --- | --- |
| Terms, unification, staged unification | F33, and the certified unifier | `Terms/` | [Lean: `Terms/`] |
| Literals, complementarity and its instances, no self-complementary literal | F1, F2, F4, F31 | `Interactions/`; F1 holds by construction and F2 automatically, since symbols are selected by name | [Lean: `Interactions/Literals`; in ES2022's words `Sources/ES2022`, `Sources/Correspondence`] |
| Execution as classes and as resolvents; structural maximality as the absence of linkable unlinked items; covers; stuck clauses; the loop [+b(X), −b(X)] | F7–F9, F13, F32, F34, F35 | `Execution/` | [Lean: `Execution/`, `Interactions/Invariance`, `Cycles/Loop`; in ES2022's words `Sources/Correspondence`, `Audit/Constellations`] |
| Expansion, contraction and their surjection; counts per resolvent; the split by hypothesis; rigidity, rigidity from finiteness and the finite case; instantiation; the ground case; staging by symbols | F14, F15, F36–F44 | `Staging/` | [Lean: `Staging/`, `Execution/Rigidity`, `Terms/Unification/PrincipalRenaming`, `Examples/Staging/Irredundance`, `Examples/Staging/WitnessSymmetry`, `Examples/Staging/Competition`] |
| Enriched execution and hiding: the embedding of diagrams, adequacy, congruence, hiding twice, counts | F45–F50 | `Execution/Labelled/`, `Staging/Labelled/` | [Lean: `Execution/Labelled/`, `Staging/Labelled/`, `Examples/Execution/LabelsAtWork`] |
| The library's own staging results under structural maximality | F28–F30 | `Staging/` | [Lean: `Staging/RenamingStages`, `Staging/Locations`, `Sources/Tests/Trefoil`, `Examples/Tests/LocatedLinear`] |
| The audit: statements of ES2022 and Eng's thesis that fail | F3, F5, F6, F10–F12, F16–F27 | `Audit/` | [Lean: `Audit/`, `Sources/ES2022`, `Sources/Correspondence`, with the examples they read in `Examples/`] |

### 4.2 The closure results

These were found during the simplification series and proved by hand. Each is now proved in the library, in the modules marked after it; [the results map](results-map.md) names the declarations. What stays by hand is marked [hand].

1. **Structural maximality is closure on the required literals** (§2.5). Given the paper's Fact 2.10 this is immediate. Its content is the account of what staging loses. Closure's requirement depends only on symbols and survives staging. Structural maximality's is recomputed on resolvents and shrinks in three ways: a required literal is instantiated so that its partners no longer match (instantiation), its partners are linked in the first stage (consumption), or their clauses produce no first-stage class (drop-out). Competition, where each occurrence is used once, belongs to interaction itself and remains under closure. So under closure staging adds no resolvent, with no premise: each staged class has a direct class whose resolvent is a variant of its own. In the paper's examples, consumption leaves only competition, which changes the counts and not the resolvents, and drop-out disappears. Closure loses in a way of its own instead (stranding). A clause of the first part whose selected literals have all their partners in the second part must have them linked in the first stage, so it occurs in no first-stage class, and the direct classes that link it to the second part are lost. Structural maximality does not require those literals in the first stage, and keeps these classes. So each completion's failure mirrors the other's virtue: structural maximality recomputes its requirement on the part executed, and closure does not. Privacy rules out competition and stranding alike, since both need a link between the two parts on a symbol of the first stage. An earlier draft stated this item as a first pass that turns every literal with no complementary literal into a term. That transforms the programme and changes resolvents, so the requirement form replaces it. [Lean: `Execution/Completion`, `Execution/Maximality`, `Staging/Counting`, `Examples/Staging/Eligibility`, `Examples/Staging/Consumption`, `Examples/Staging/DropOut`, `Examples/Staging/ClosedCompetition`, `Examples/Staging/ClosedConsumption`, `Examples/Staging/ClosedDropOut`, `Examples/Staging/Stranding`]
2. **Closure composes.** Staging by symbols holds with no premise, and staging by parts holds when the symbols executed first are private, on sets of resolvents. [Lean: `Staging/StagingBySymbols`, `Staging/Counting`]
3. **Counting under closure.** Assume the symbols executed first are private. Then expansion maps staged classes onto direct classes, with finitely many staged classes over each direct one. If either side is finite, every direct class is a tree and expansion is a bijection. So ⊥fin and ⊥1 are invariant under staging. This is the closure counterpart of the paper's finite case (Theorem 4.7, Lemma 4.11, Proposition 4.12, Corollary 4.13), with privacy in place of (Sep), (L1) and (L2). Privacy is degenerate when both stages execute the same symbols, so these results concern a first stage on fewer symbols than the second, as in hiding. [Lean: `Staging/Surjection`, `Staging/Fibres`, `Staging/FiniteCase`, `Sources/Tests/Staging`]
4. **⊥R is not invariant under staging.** [Lean: `Audit/RootsStaging`] Take Φ = [p, +a, +b] + [−a] + [−a, +d], with a private to Φ, against the test [−b]:
   - Executed at once, there is one class, with resolvent [p], which is all the terms of the programme, so ⊥R holds.
   - Staged, the first stage gives [p, +b] and [p, +b, +d]. Against [−b] there is still one class, with resolvent [p]. But the terms of the staged programme are [p, p], because the class [p, +b, +d] never completes and still carries p. So ⊥R fails.
   - Uniqueness and the resolvent survive; what changes is the expected resolvent, which ⊥R recomputes from the staged programme.
   - Under structural maximality the class with +d is kept, and both sides fail ⊥R. The failure is closure's.
5. **Witness symmetry survives closure.** [Lean: `Examples/Staging/WitnessSymmetry`, `Examples/Staging/WitnessSymmetryBySymbols`] The paper's Example 3.6 refutes the counted forms of Maestracci's staging laws (paper §7.1, from `347cc8c3`) [hand].
6. **MLL.** In the vehicles and tests of ES2022's Definition 4.27, every literal has a complementary literal, so closure and structural maximality agree there [Lean: `Execution/Agreement`, `Sources/MLL`], and ES2022's Theorem 4.31 carries over to closure, by hand from this agreement. Theorem 4.31 itself is not rebuilt (§4.3).

### 4.3 Adequacy check

ES2022's correctness criterion for MLL (its Theorem 4.31) is a check of the new definitions, with bounded scope. The library proves item 6 of §4.2: on the vehicles and tests of Definition 4.27, closure and structural maximality keep the same interactions. Theorem 4.31 itself is not rebuilt.

### 4.4 Not rebuilt

The following stay at the archive tag:

- the rest of the 946 modules, including the C3 programme's experiments;
- calibrations not listed in §4.1;
- superseded definitions;
- the deferred topics: higher identity, dependence and new type systems.

### 4.5 Beyond the appendix, and what is not proved

The [scope audit](scope-audit.md) compares each item, and each closure result of §4.2, with the paper's own statement.

Proved beyond the items of the paper's appendix:

- **Closure throughout.** Expansion, contraction, the surjection, the counts, rigidity, the fibres and the finite case hold for closure, with the first-stage symbols inside the second-stage ones, as well as for structural maximality, where the results on executions use one selection for both stages, as in the paper (§6, decision 9).
- **Staging.** The rest of Proposition 4.10, item 2 (the fibres of expansion are the classes of the reattachments, finitely many, and expansion is injective at a class exactly when (Rig^exact) holds there), and its item 3 (`Staging/Fibres`). Proposition 4.18 on sets and on counts (`Staging/StagingBySymbols`). Corollary 4.17 itself, on sets and on counts, and for ground triples on both bracketings (`Staging/Classification`). Associativity under the conditions for both bracketings (`Staging/Associativity`), and the trefoil property and the adjunction under them (`Sources/Tests/Trefoil`).
- **Irredundance and classification.** Proposition 4.20 for every row of Table 4, with each condition checked (`Examples/Staging/Irredundance`), and the counts of Example 3.6 for the resolvent [a, d] (`Examples/Staging/WitnessSymmetry`). Proposition 4.21 on sets and on counts (`Staging/Classification`).
- **Hiding.** Theorem 5.11, item 2, with both directions of its equivalence on counts (`Staging/Labelled/Fibres`, and `Lists/Execution/Weighted/Counts` in the Mathlib package), and item 3's necessity of Rig_pub(A, B) (`Staging/Labelled/Probe`). Theorem 5.22, items (i), (iii), (v) and (vi), and item (ii) for union and, under rigidity, for ≡N (`Execution/Labelled/Objects`, `Staging/Labelled/Coherence`, `Staging/Labelled/Algebra`, `Staging/Labelled/Fibres`). Hiding twice on counts under rigidity (`Staging/Labelled/Coherence`). Proposition 5.15, union with disjoint private symbols (`Execution/Labelled/Union`).
- **Sources.** ES2022's definitions related to the library's: diagrams and interactions, correctness and solvability, saturation and structural maximality, and the two executions in bijection (`Sources/Correspondence`); the term bridge (`Sources/RankedTerms`); ES2022's proof-structures, vehicles and tests for MLL (`Sources/MLL`). The counts of F17 are exact, where the archive proved "at least two".

Not proved:

- **Hiding.** Theorem 5.22, item (iv), staging. The general step from ≈_set to ≡E and from ≈ to ≡N (the paragraph after Definition 5.8). Remark 5.12, which item 3 of Theorem 5.11 cites: Rig_pub(A, B) is not necessary for the same counts. Proposition 5.21 (`prop:coherence`), the equivalence of ≈ with the injectivity of q over each labelled residual that finitely many classes have. That the library's ≡E and ≡N, whose contexts may have any index type, agree with the paper's, whose contexts are countable (Definition 5.1).
- **Example 5.9.** As in the paper's appendix, Exh_P(Ψ) is given as computed by hand: its computation from Ψ is not proved. The comparison Ex(Ψ ⊎ T) = {[d]} is proved for the same clauses (`Examples.Eligibility.direct_maximal`).
- **F30's located corollaries of F28 and F29.** Locatedness gives their hypotheses (`Located.onlyRenames`, `Located.everyClauseInClass`), but the corollaries are not stated.
- **ES2022's Lemma 5.2 as printed**, which fails (F19). `Sources/Tests/Staging` proves the comparisons it makes for ⊥fin and ⊥1, under the conditions of staging.
- **The audit, by hand only.**
  - The premises marked with a dagger in Table 2. The library reads ES2022's Definition 3.15 as `ES2022.NoSharedVariables`, and the thesis's §64.7 as `ES2022.NoSharedRays`, with walks of at least one edge (`ES2022.SharedRayIn`). The conditions of F26 and F27 are proved to give these premises. Not in Lean: ES2022's stronger gloss of Definition 3.15 ("no path from one constellation to the other"), the path and single-link readings of §64.7, and the premise of §69.46 read over all three constellations. Every path and every single link is a walk, so a premise proved with walks holds in the other two readings.
  - In the row of Lemma 5.2: that ⊥1 and ⊥fin do not separate [+c, +d] ⊎ [−c] from [−c, −d] on sets. The library proves the failure for ⊥R on sets.
  - Remark 3.8 (`rem:inert`) in general. The library has the triple 𝒜′ with an empty third party (`ES2022.Competition.not_theorem6943_counts`).
  - Not stated: the thesis's §§69.8 and 69.31, and ES2022's Lemmas 6.5 and 6.6.
- **Smaller gaps.** That every class of the loop [+b(X), −b(X)] is a cycle: the library proves infinitely many classes and the single entry (Remark 2.15). That the automorphisms of the cycles of Example 3.6 are rotations: the library proves it for the cycles of the loop (F13). The multiplicities of Example 3.6 other than that of [a, d], such as [a, a, d], three times staged.
- **Outside the library by design.** ES2022's Theorem 4.31 (§4.3); the paper's Section 6, on limits, proved by hand there; and the reading of Example 3.6 against Maestracci's counted staging laws (§4.2, item 5).

## 5. How the change happens

- **In `main`, by small pull requests**, next to the old library, with no long-lived branch.
- **The old library was frozen** while the new one was built: it got no moves, renames or new results, and the migration plan of the architecture document stopped. The first implementation pull request retired its checks (the unit map, the DAG check and the declaration-move mode) and kept the build, the axiom audit and the import check.
- **New modules** live in new directories of `TranscendentalSyntax/` (§7), under names that could not clash with the old ones. The certified unifier moved there whole, with `atom` renamed `symbol`, and the old library's bridge imported it from there.
- **A transitional correspondence** was planned, to prove that structurally maximal execution here and the old `rayInjectiveExecutionRaw` agree on objective constellations, by a bijection of classes that preserves resolvents, and to carry old results across while their native proofs were written. *It was not built* (§6, decision 7): every result received a native proof, and `Sources/Correspondence` relates ES2022's own definitions to the new ones.
- **Deletion.** The plan was to delete an old module once nothing in §4 depended on it, or once its statements had new proofs, and the old library once §4.1 and §4.2 were covered. The old library stayed whole until then, and one pull request deleted it: the 280 modules of the old main library outside the seven directories, `Calibration` (157 files) and `Experiments` (493 files), with the documents, ledgers, scripts and checks that described them. `Calibration`'s role passed to `Sources/`, and everything deleted stays at the archive tag (§1).
- **Research paused** during the reconstruction, except for what the reconstruction itself needed.

The pull requests, in the order planned:

1. this note;
2. terms and the unifier in `Terms/`, and the migration checks retired;
3. literals, clauses, interactions, isomorphism, solvability and resolvents;
4. expansion and contraction, for interactions;
5. completion and execution, with §4.2's items 1 and 2;
6. the counting theorem (§4.2, item 3) and the paper's finite case, which share a proof;
7. the transitional correspondence, which was not built (§6, decision 7);
8. the paper's remaining results, group by group (old modules were not deleted group by group, see *Deletion* above);
9. `Sources/`: the sources' definitions in their own words, the term bridge, and the audit;
10. the deletion of the old library, its documents and its checks, which leaves one library.

## 6. Decisions

The first version of this note listed six choices. The user settled the vocabulary's first rows and asked for the rebuild to proceed without further confirmation. The rest follow the recommendations on which both reviews of this note agreed.

1. Binary terms with list notation and no grammar restriction (§2.1).
2. Signs and symbols as structure, with literals as their own type and the list encoding as a theorem (§2.2).
3. The vocabulary of §3: *term*, *clause*, *programme* and *symbol* (the user's), *resolvent* and *structurally maximal*.
4. The tests kept under closure are ⊥fin and ⊥1, with the failure of ⊥R recorded in `Audit/`. ES2022 states that ⊥1, like ⊥R, gives a fully complete model of MLL.
5. ES2022's MLL criterion is in scope as an adequacy check, bounded as in §4.3.
6. The archive tag is `pre-reconstruction`.

These were settled during the rebuild, on 10 December 2026:

7. No transitional correspondence (§5). Native proofs replaced it.
8. The term bridge is proved again in `Sources/RankedTerms` (§2.1). The `BinaryUnifier*` modules import the old library and stay in the archive.
9. Staging is generic over pieces, with first-stage symbols `A` inside second-stage symbols `C` (§2.7). Star bracketing, staging by symbols and hiding are cases of it, so expansion and contraction are proved once.
10. `Interaction.Iso` keeps its definition, with the caveat of §2.4 stated in its documentation.
11. The list encoding's side condition is the exact one of §2.2.

This was settled after the review of the reconstruction, on 10 December 2026:

12. ⊥R's roots are renamed apart: the terms of the clause at position `n` of the list are renamed by `slot n` (`Sources/Tests/Roots`). ES2022's Definition 5.1 does not say how the variables of different stars are kept apart, and neither reading is claimed to be ES2022's. The old library joined the roots as printed; that reading is kept for comparison (`Audit/PrintedRoots`, and in the audit `ES2022.Test.printedRoots`, which is not one of ES2022's tests).
    - The two readings agree when every term is ground (`Orthogonal.printedRoots_iff_roots`, `Orthogonal.printedRootsSets_iff_rootsSets`). So each ⊥R counterexample of the audit (`Audit/`) and of §4.2, item 4 (`Audit/RootsStaging`) holds in both readings, with its twin for the roots as printed next to it.
    - With variables they can differ. Two presentations of one programme, clause by clause variants of each other, are told apart by ⊥R as printed, while ⊥R renamed apart fails for both (`Examples/Tests/Presentations`, `Audit/RootsPresentation`).
    - ⊥R renamed apart does not depend on the presentation. It is unchanged under every bijection of the indices of the union that carries each clause to a variant, on counts and on sets (`Orthogonal.roots_of_reindex`, `Orthogonal.rootsSets_of_reindex`). So it is symmetric (`Orthogonal.roots_comm`) and unchanged when each clause is replaced by a variant (`Orthogonal.roots_of_variant`), as ⊥fin and ⊥1 are. ⊥R as printed is not, by the previous item.

## 7. The final layout

The core's modules, in the folder `transcendental-syntax/` since 2026-12-16:

```
TranscendentalSyntax/
  Terms/                 terms, lists as nested pairs, size
    Unification/         substitution, unification and the certified unifier
      Fuel/              the unifier with fuel, and the fuel it needs
  Interactions/          signs, literals, clauses, interactions, isomorphism, resolvents
  Execution/             completion, execution, observations, rigidity
    Labelled/            clauses with labelled items, and their execution
  Staging/               expansion, contraction, staging, and their counts
    Labelled/            staging labelled execution: adequacy, coherence, fibres, rigidity
  Ground/                ground probes, fresh constants and ground witnesses
  Width/
    Chains/              paths of clause copies, their closure, height and pruning
    BinaryClauses/       interactions, executions and residuals of binary clauses
    Patterns/            finite shapes, supports, alphabets and patterns
    Scanner/             the scanner programme and its theorems
    SplitScanner/        the split scanner programme and its theorems
  Cycles/                cyclic words and the loop
    ReverseProbes/       reverse ground probes and the cyclic words they read
    Counters/            counters on cyclic words
  Sources/               ES2022 in its own words, its MLL vehicles, the term bridge, the correspondence
    Tests/               ES2022's tests: orthogonality, ⊥fin, ⊥1, ⊥R, covers, the trefoil
  Examples/
    Tools/               tools that compute the executions of small programmes
    Staging/             counterexamples about staging
    Execution/           examples of labelled execution and instantiation
    Tests/               examples about tests and presentations
    Encodings/           the list encoding
  Audit/                 the statements of ES2022 and of Eng's thesis that fail, with their witnesses
```

The rebuild left seven directories: `Terms`, `Interactions`, `Execution`, `Composition`, `Testing`, `Sources` and `Examples`. On 16 December 2026 the placement plan of the theory map (#682) replaced them with the folders above. The modules moved with no statement changed:
- `Composition/` became `Staging/`, and its hiding modules went to `Execution/Labelled/` and `Staging/Labelled/`;
- `Testing/` and `Sources/Roots` became `Sources/Tests/`;
- `Sources/Audit/`, with `Sources/PrintedRoots`, `Sources/RootsStaging` and `Sources/RootsPresentation`, became `Audit/`;
- the unifier went to `Terms/Unification/`;
- the ground, width and cycle modules left `Terms/`, `Interactions/` and `Execution/` for folders of their own, and the loop and its cycles left `Examples/` for `Cycles/`, since the theory uses them.

A module may import only from its own folder and from the folders that its folder reaches by the permitted edges listed in `.github/scripts/check_import_boundary.py`.

The second package, `transcendental-syntax-mathlib/`, lists its folders in the Layout section of its README, and their permitted edges in `PACKAGE_FOLDERS` of the same script. On 23 December 2026 its graph and proof-net modules left `Lists/AtOne/Logic/` for two folders of their own, with no statement changed but the names:
- `Graphs/` (multigraphs, walks, forests, splitting vertices and the cherry lemma) imports only Mathlib, and its declarations moved from the namespace `Contraction.AtOne` to `TranscendentalSyntax.Graphs`;
- `ProofNets/` (formulas, switchings, linkings, proof nets, sequentialization and mix nets) imports `Graphs/` and the core module `Interactions/Sign`, and its declarations moved to `TranscendentalSyntax.ProofNets`;
- `Lists/AtOne/Logic/ProofNets.lean`, which gives the series of a linking and proves that proof nets are uniform, became `Lists/AtOne/Logic/UniformProofs.lean`.

There is one library, `TranscendentalSyntax`. The old modules outside these directories, `Calibration` and `Experiments` are at the archive tag `pre-reconstruction`.
