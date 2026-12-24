# Vocabulary

**Status: the inventory of current usage, 2026-12-16. Not a naming baseline.** Nothing has been renamed.
- **What it records.** The words the four papers and the Lean library use now, region by region (Section 2); the words with several senses (Section 3); the census counts (Section 8); and the findings made on the way (Section 9).
- **What it no longer does.** It began as a proposal of the series' names. On 2026-12-16 the owner said "go" to a stricter method instead: a small core of words, each defined from lists and substitution, tested by restating the principal results of the four papers in those words. That note is `docs/essential-vocabulary.md`; it replaces this file as the naming proposal.
- **The seven choices of Section 6** are no longer asked. The essential vocabulary answers them by its four questions.
- **Sections 1, 4, 5 and 7** record the earlier proposal's method and recommendations. They are kept as a record, not as recommendations.
- **Starting point.** The inventory starts from the notions of the theory map (`docs/theory-map.md`). The owner accepted the map's Sections 2, 3 and 6 as the provisional baseline on 2026-12-16.
- **2026-12-22.** Papers I to III were restated so that a programme carries a requirement, and "obligations" are only sets of expressions that present one (`docs/essential-vocabulary.md`, Section 7, item 3). The rows on requirements and obligations, presentations, Int_{A,R}, structural maximality, support and "presents", question 7, the obligation row of Section 8 and the finding on "free of A" follow the restatement.
- **2026-12-23.** The owner renamed compatible types to slack types: the three kinds of type are slack, interval and tight. The row on (R, U, X) in Section 2.4 follows.

## 1. How the vocabulary is designed

**Three decisions for each notion,** taken separately:
1. **Need.** Does the theory need the notion?
2. **Name or describe.** Does it deserve a name, or is it better described by its defining operation where it is used?
3. **Name.** If it is named, which word, in the papers and in Lean?

**When a notion is named.** At least one of these holds:
- it is a starting point or a node of the dependency graph (map, Section 2);
- it appears in the statement of a principal or core result (map, Section 6);
- it appears in the statements of at least three results across the series.

Otherwise it is described where it is used. A device used inside one proof is not part of the vocabulary.

**Rules.**
- **The owner's:**
  - a new name wins over an old one and over the literature's, and the literature's name is given once, where the notion is introduced;
  - plain words, not the jargon of older sources;
  - lists, not sets, at the foundations;
  - every word on the owner's list of unclear words (2026-12-13) is either replaced or kept with a plain gloss for its first use (Section 5);
  - the owner's decisions on record: hiding is renamed (2026-12-12), and the specification the owner approved writes execution X_A; the notation +, ×, ⊗⁺ and ⊗⁻ (2026-12-13); slack, interval and tight types (2026-12-23).
- **Not decided by the owner** (corrected 2026-12-16). "Configuration", "contraction" for a pair inside one configuration, "fusion" for joining two, and "compatible type" are current usage, not decisions. The owner's rule of 2026-12-11, that new names win when they collide with older ones, does not choose them, and "compatible type" was recorded only as a candidate; the owner renamed it "slack type" on 2026-12-23.
- **The map's:**
  - one word, one sense, across the four papers and Lean;
  - two names for one object are unified; one name for different objects is split;
  - one construction in several models, or one law at several levels, keeps one name, with a qualifier for the model or the level;
  - an instance of a general construction takes the general name with a qualifier;
  - an established name is used only where the identity with the established notion holds exactly.
- **Fixed phrases.** Phrases of the literature keep their standard sense, because each is one word of its own: compact closed, closed walk, closed under, full completeness, NP-complete, free group, the contraction rule of logic. The rule of one sense applies to the words this theory defines.

**Flags.**
- **(P)** marks a provisional name. Its notion depends on an open foundational question, or on a result that is not yet in a paper. Section 7 lists them.
- **[recalled]** marks a literature name that has not been checked against its source. It is checked before a paper uses it.

**Lean.** Lean uses the same words, in Lean's conventions: `UpperCamelCase` for types and structures, `lowerCamelCase` for functions and theorems. No prefix names a paper, an edition or a research stage.

**Evidence.**
- **Five region dossiers,** one card per notion, 159 cards in all. Each card gives the sources, the census counts, the candidates and the collisions.
- **Citations.** Every paper citation in the dossiers was checked by script against the four results ledgers.
- **Census.** A word census gives the counts, over the four papers (I d2e32359, II a8191558, III b4852e2b, IV e2082f50) and the Lean library (main 603d9447 and the open pull requests). It counts words in the papers' text with LaTeX commands removed, separately inside statements, and in Lean declaration names and comments.
- **Checks by hand.** The findings that change a recommendation were checked by hand against the papers; Section 9 lists them.

## 2. The vocabulary, by region

**How to read the tables.** Each table gives:
- the notion, in plain words;
- its name, in the papers and in Lean;
- the words it replaces;
- notes.

"Described" means the notion gets no name and is said in words where it is used. "Dropped" means the word goes.

### 2.1 Syntax, programmes and series

| Notion | Name | Replaces | Notes |
| --- | --- | --- | --- |
| symbols; the designated symbol; a symbol used as a term | **symbol**, **nil**, **constant** | IV's "constant term" of a series becomes "the coefficient of [ ]" | Lean must not call the papers' [ ] `nil`. |
| variables | **variable**, **shared variable** (glossed) | "y stays free" becomes "y is left unchanged"; z becomes **the indeterminate z** | |
| terms | **term**, **ground term**, **tuple** | for series, "term" becomes **monomial** | The term (t, u) gets no name of its own; "pair" is the contraction word (2.2). |
| term geometry | **address**, **depth** of an address, **height** of a term, **size**, **linear term** | I's "node" and "depth of a term"; IV's "occurrence of a term" becomes "the subterm at an address" | The terms cut at a height are described. |
| signs | **sign**, **opposite sign**, **signed symbol** | "colour", except when quoting Eng and Seiller | |
| literals | **literal**, **argument**, **the symbol of** a literal, **on B** | | I Def 2.1 (STR-005). |
| expressions | **expression**; an expression that is a term is a **bare term** | "plain term" (Section 6, question 4); IV's and Lean's "item" | Lean `Item` becomes `Expression`. |
| substitutions | **substitution**, **instance**, **generalisation**, **renaming**, **variant**, **renamed apart** | | "Instance" keeps only this sense (question 2). Lean `Item.rename` becomes `mapVars`; it accepts maps that are not injective. |
| unifiers | **unifier**, **principal unifier**, **solvable** | | Robinson's "most general unifier" is named once. "Principal" is exact (Section 9). "Coequaliser" is not adopted: it is exact only among finite sets of variables. |
| staged unification, I Fact 2.4 (STR-008) | **staged unification** | | One law at every level keeps one name (map I4; question 3). |
| complementarity | **complementary**, **partner** | | |
| lists and their places | **list**, **position** | II Def 2.2's "occurrence of K"; Lean `Occurrence`, "port" and "item" for a position | The notation ⊔ is the owner's to choose. |
| labelled expressions, I Def 3.1 (STR-018) | **labelled expression**, with its **expression** and its **label** | "value" for the expression; I's gloss "original pattern" for the label | Lean `LabelledExpression {expr, label}`. |
| programmes without labels: I Def 2.9, II's weighted plain programmes, III's programmes | **plain programme**; weights and degrees default to 1 | III's "programme"; Lean `Family` and #679's `Programme` | One Lean `PlainProgramme`, with its series `.series`. |
| programmes, I Def 3.4 (STR-021) | **programme**; Aut x are its **symmetries** | core `EnrichedObject` ("enriched" means something else for categories) | F4 settles that the programme is the groupoid. |
| requirements and obligations, I Defs 3.2 and 3.4 (STR-019, STR-021) | a programme **carries** a **requirement**, a set of literals closed under renaming that contains what its labels require; a set of expressions **presents** the requirement of the literals complementary to one of its literals, and is then a set of **obligations** for it | the obligations of a programme, which Paper I replaced by its requirement (adopted provisionally by the owner on 2026-12-16, carried out on 2026-12-22); I's "support", the obligations that are not labels, went with them | "Obligation" keeps only the second sense (question 7). Paper II says "requirement set" (II Def 2.10, ALG-011). |
| weights and degrees | **weight**, **degree**, **series in z**, **the weight of a class** w/\|Aut\| | "graded series"; the verb "grade" becomes "count by degree"; "groupoid weight"; Lean `groupoidWeight`, `classWeight` | |
| the series of a programme | **the series of X**, μ(X); μ is **weighted cardinality**; **series at 1**, **σ at 1** | "the value σ(1)" | Baez and Dolan's groupoid cardinality is named once. |
| presentations | **skeletal programme**; **a skeleton of X**; X **presents** σ when its series is σ | "skeletal presentation" | IV's two appendix devices called "skeleton" are renamed. Since 2026-12-22 "presentation" means only a presentation of a programme, and Paper I keeps "skeletal presentation" (I Def 3.5, STR-022). |
| clauses | **clause**: an entry of a programme. The clauses of a series are those of its plain programme. Otherwise say **monomial** and **coefficient** | I Def 6.19's "patterns" (STR-119), which are the possible clauses (Section 9) | Lean `Clause`, which is a list, becomes `List (Expression Symbol)`. |
| where literals lie | **lies on R**; **off A** (has no literal on A) | II's "B-free"; I's "one-sided literal family", described as "has no bare term and lies on an interface" | Section 3, "free". |
| the unification systems | **the labelled**, **plain** and **ground unification systems**; **forgetting labels**; **labelling by itself** | "stellar resolution" for the labelled system (Section 9) | Eng and Seiller's stellar resolution is named once, for the plain system. Never "system of equations". |
| empty things | **nil**, **the empty configuration [ ]**, **the empty programme 0**, **the zero series 0** | "the empty series" | Paper III needs [ ] ≠ 0. |
| fresh symbols | described; "Sym is infinite" is stated once, in Paper I Section 2 | | |
| most general members | **most general**, Max(M), **ground instance** | | |
| separated and shared variables | described, with the gloss of "shared variable" | | |
| tidy unifiers | **tidy** | | Apt's "relevant" [recalled] is named once. |
| the plain programme of a series | **the plain programme of σ** | "the programme of its clauses", "flattening", Pat_u, Lean `clauseProgramme` | |

### 2.2 Contraction

| Notion | Name | Replaces | Notes |
| --- | --- | --- | --- |
| labels on positions, and the relation that lets two be joined | **sort**, **complementary**, **partner** | "type" in contraction systems: I Def 4.2 (STR-045), II's types | "Type" stays with Paper III's types. The Lean name avoids the keyword `Sort`. |
| what contraction acts on | **configuration**, **configuration on S** | "transport" s_* becomes **reindexing** | #677 `transport` becomes `reindex`. |
| side by side | **product**, **configuration algebra**, **the empty configuration**; **connected**, always with its object named | | |
| two positions with complementary sorts | **pair**; a **cross pair** has one end in each factor | "admissible pair" | |
| a set of pairs, no two sharing a position | **linking**; its pairs are **links**; **complete linking**, **solvable linking** | "matching"; "pairing" in Wick's sense and in I's introduction | III's linking of a formula is a complete linking. Lean `IsLinking`; `IsCompleteLinking` for main's `IsClosed` and `IsClosedOn`. |
| joining pairs, K/M and C/N | **contraction** (current usage), **the contraction of K along M**, **averaged contraction** | K/M called "residual" (II Def 2.3 and four other places); "averaged value"; "global contraction" and "pair contraction", described | Lean main `Matching.residual` becomes `contract`. |
| the data and laws of contraction | **contraction system**, structural or linear | | Circuit algebras, Feynman categories and wheeled PROPs are named once [recalled]. |
| the category of contractions of F3 | **the contraction category** Ctr(𝕋) (P) | | Named only if the F3 theorem enters a paper. |
| the axioms | (C1) **sorts kept**, (C2) **naturality**, (C3) **locality**, (C4) **staging**, (U) **unitarity**, (R) **realisation** | "products realised" and "realisation by fusion", two names for one condition, become **realisation by fusion** | Lean `RealisedByFusion`. |
| maps between systems (F1) | **morphism of contraction systems** (P); **structural**, **total**, **partial**, **reflecting**, **rescaled by a cocycle** | "strict", "twisted"; "pullback" of selections becomes **the selection induced along F** | Lean `LinearContractionSystem.Hom`. The lax clause and the level maps are described. |
| the free system, and its evaluation (F1) | **the graph system** Gr(G) (P); ev(Γ) is **the residual of Γ** | "free system Fr(G)", since Fr is freezing's letter | Stated once as "the free contraction system on G". |
| combining two systems | **disjoint product** ⊠, **pointwise product** × | | Subordinate. The species names (Cauchy, Hadamard) are given once. |
| systems whose sorts carry signs but no symbols (F5) | described: **a system without symbols**; **𝔉 with symbols in α**, 𝔉[α] (P) | "frame", "symbol extension" | Lean `WithSymbols`. |
| two-position configurations acting as an identity (F5) | **identity series** (P) | "symmetric unit series"; "D8 unit" becomes "identity configuration" | The **wire** is the identity series with symbols on its ends (2.3). "Hub" is a proof device. |
| contraction of a product along one cross pair | **fusion** (current usage) | | A subordinate instance of contraction. |
| D_B | **contraction operator** | | Lean `contraction` becomes `contractionOperator`. |
| {F, G}_B, II Def 3.9 (ALG-017) | **fusion bracket** | | ½{F, G}_B is exactly the carré du champ of D_B (Section 9), which is named once. |
| selections | **selection**, **multiplicity**, **support** \|m\|, **marks**, **parameter vector**, **edge weight** | free and forced pairs and links become **optional** and **forced**; "forced support" becomes **the executed symbols** | Always "edge weight", never "weight" alone. |
| the graph on sorts, II Def 5.2 (ALG-043) | **complementarity graph on B** | "contraction graph"; II Def 7.5's "edges" become **ground flows** | Missing from the map. |
| the projections | **requirement projection**; the **completeness projection** cp_B is its case | Lean `closure`, `closureHom`, `closureMap` (now `completenessProjection`); `Free`, `ListFree`, `IsFreeSeries` and pr679's `Configuration.Free` (now named for "off B"); #677 `project` (now `requirementProjection`) | Missing from the map. |
| E_{B,R} and E_σ | **linking operator** E (question 6) | "expectation", except "conditional expectation" under the full condition and "Gaussian expectation" on ground configurations | Lean `expectation` becomes `linkingOperator`; main `hide` becomes `execute`. |
| II's two regimes | **covering condition**, **full condition** | "covering regime", "full regime" | Paper I's "L is covering on A" is the same condition. |
| freezing | **freezing** | | The labels `def:uncolouring` and `prop:uncolouring` are renamed. |
| II Thm 3.15 (ALG-022), II Thm 4.9 (ALG-033) | **the exponential formula**, for contraction and for execution | "Contraction correspondence", "Correspondence" | Lean `Contraction.ExponentialFormula` already has this name. |
| factors off B pass through E | **module law** (Section 3, "module") | | The same law as Paper I's at the level of programmes. |
| staging at every level | **staging**, **stage** (question 3); **tower law**; **idempotence** | "exactness" | |
| II's contraction flow | described: **execution with parameters τ**, S_τ; **the Hopf–Cole equation of execution** [recalled]; **heat semigroup** e^{τD} | "flow", which is Paper IV's | |
| the ground system | **location**, **polynomial algebra**, **Wick's theorem**, **ground flow** | II's "edge" | Seiller's "project" and "wager" only when quoting him. |
| degree | **degree**; "graded by degree" only | "grade"; "loop grading" becomes "the loop degree" | |

### 2.3 Interactions, execution and composition

| Notion | Name | Replaces | Notes |
| --- | --- | --- | --- |
| interaction, I Def 2.10 (STR-014) | **interaction** | | Lean `Admissible` bundles more than Paper I's "admissible": split it or document it. |
| a member of an interaction | **copy** (question 2) | "instance"; "lone instance" becomes "single copy"; "residual instance" becomes "copy of a residual" | Lean `instances` becomes `copies`, `InstanceIso` becomes `CopyIso`. |
| a place in an interaction | **position** (v, r) | "occurrence", "occurrence map" (now "position map"), "port" | Paper I Lemma 4.12 already says "the positions (v, r)". |
| a joined pair | **link**, **linked**, **unlinked**, **loop** | | A link is a pair that has been chosen. The links of an interaction form a linking of the product of its copies (2.2). |
| what remains after the links are solved | **residual**, **plain residual** | Lean core `resolvent` becomes `plainResidual` | One sense (Section 3). |
| residual programme | a qualifier phrase | | In 17 statements. |
| isomorphism, automorphism, class | kept; a **class** is an equivalence class, of isomorphism unless the relation is named | III's "classes of foci" become **kinds of pole** | |
| Int_{A,R}(X), I Def 3.12 (STR-029) | described: the execution relative to the requirement R | "interaction groupoid" | Until 2026-12-22, Int_{A,O}(X), relative to a set O of obligations. |
| free action | described in the statement: "an automorphism that fixes one copy is the identity" | | I Lemma B.5 (STR-215) and III Lemma 2.3 (LOG-003) differ (Section 9): state them as one lemma. |
| requirement | **requirement**, **required** | Lean "linkable" (48 names) becomes `Required` | |
| every position on A is linked | **complete on A** | Lean `Completion.closed`; "under closure" in about 410 Lean comment lines; `closedEmbed` | Lean `Requirement.complete`, `completeEmbed`. |
| structural maximality | **partner-complete** | "structurally maximal"; Lean `.maximal` | Every occurrence on A whose label lies in Req(X) is linked (I Defs 3.7 and 3.9, STR-024, STR-026). |
| the choice between the two, I Def 3.9 (STR-026) | **the requirement** | "completion"; III's "requirement rule 𝒪" becomes "requirement 𝒪" | Lean `Completion` becomes `Requirement`. |
| no requirement | described: the empty requirement | Lean `.all` becomes `.none` | Not a model of the laws (F5). |
| an interaction that execution keeps | **accepted** | | Poles say **passes** (Section 3). |
| admissible on A | dropped: say "an interaction on A", as Paper III does | | |
| connected, solvable | kept | | |
| correct | dropped, except when quoting Eng and Seiller once | | |
| execution X_A | **execution** (Section 1), at every level | Lean `hide` and `hiding` (about 80 names); `Composition/Hiding/` becomes `Composition/Execution/`; `EnrichedExecution` becomes `Execution` | |
| the staging law | **staging**: Paper III's (X2), which is Paper I's "(3) Contextual staging" | "contextual" | Paper I's "(L1) Staging" is its case without a context (Section 9). |
| stage, staged | kept, with the gloss (question 3) | Lean `Staging.Contraction`, which is Paper I's collapse, becomes `Staging.Collapse` | |
| independent parts (X3) | described, as a corollary | | #678's class field `execute_union` is derivable and can go. |
| the axioms of execution | **laws of execution** | "rules of execution"; Lean `ExecutionRules` | Lean `ExecutionLaws`. |
| execution leaves no literal on R and adds none | **the literal law** | "support" for the law | This frees "support" for its standard sense. |
| (X1) presentation invariance | described, as a theorem about models (F5) | | |
| relabelling symbols along a map | **symbol map**; **injective** or **merging** | "relabelling" | "Renaming" stays with variables. Lean `relabel` becomes `Series.map`. |
| the identity law | **identity law** | the map's "wires law" | |
| the wire | **wire**, in every case: III's wires, II's same-symbol wire, Paper I's identity and swap wires; **the wire of a system** | | Gloss in Section 5. |
| port | dropped: say position or symbol | Paper I Cor 9.2 "Four ports" (STR-172) becomes "Four positions"; Lean `Interface.ports` becomes `Interface.symbols` | |
| hub | a proof device of the identity law | | |
| sum X + Y | **sum** | Lean `EnrichedObject.union`; pr674 `glued…` | |
| private and public symbols | kept | | |
| module, I Def 4.21 (STR-063) | described: "a programme with private symbols H" | "module" as a noun | Section 3, "module". |
| module law | **module law** | | One law at two levels: Paper I Cor 4.26 (L2) and Paper II's E_B(FG) = F·E_B(G) for F off B. |
| context, plain context | kept | | One sense, shared with Section 2.4. |
| privacy (P1), (P2) | kept | | |
| narrow | described where used | | 5 uses. |
| interface, dual, lies on | kept | | |
| boundary, meaning interface | dropped | Paper I Prop 7.27; pr659; pr674 | |
| shared symbols | described: "the symbols of the middle interface" | | |
| Prog, trace, compact closed | kept, with a gloss for compact closed | III's cup_R and cap_R become **the unit and counit of the duality** | "Cap" keeps one sense (Section 3). |
| Prog⁺ | described: "the positive part" | | |
| Prog₀ | **Prog_pf** | Prog₀, which reads as width 0 beside IV's Prog_k | Alternative: Prog_lit. |
| Kar(Prog) | described: "Prog with its idempotents split" | "idempotent completion" | The Karoubi envelope is named once. |
| PROG (F4) | **the bicategory of programmes** (P); h₁PROG is its category of 1-cells up to equivalence | "PROG", "Prog₂" | |
| the two moves (F4) | described: "forgetting groups into weights" and "adding the weights of equal clauses" | | |
| models | **model of the laws**; **trivial model**; **literal-free model** | "one-point model"; "vacuum model"; III Lemma 2.14(4) "The vacuum" becomes "Composing with zero" | |
| gluing Γ[δ], and expansion | **insertion** | "gluing", "expansion"; Lean `expansionEquiv` | Paper I Def 4.17 (STR-060) defines expansion as a gluing. |
| collapse | **collapse** (Paper I) | III's "collapse theorem" becomes **the degeneration theorem** | |
| first-stage component | a qualifier phrase | Lean "block" and "piece" become component and representative | |
| classification | dropped | `prop:classification` becomes `prop:failure-mechanisms`; Lean `Composition/Classification.lean` is renamed to match | IV says "the complexity of each problem". |
| inert | **inert**, one sense at two levels | | In 17 statements; missing from the map. |
| survivor | described: "an unlinked position on A" | | |
| interactions with every position linked (I App B) | **fully linked** interactions and classes | "closed interactions", "closed classes" | "Closed" stays with closure (Section 3). |
| Paper I's plain-staging devices | **stub** and **cap** are kept; the rest are proof devices | | Stubs are in 23 statements and caps in 10. |

### 2.4 Observation and types

| Notion | Name | Replaces | Notes |
| --- | --- | --- | --- |
| a category with two chosen objects and a predicate on maps between them | **a category with a pole** | | Lean `Pole (I K : C)` for `Focus`. |
| the pass-or-fail predicate on outcomes, III Def 3.2 (LOG-015) | **pole** (question 1); the outcome **passes** or **fails** | "focus", "foci"; "accepts" and "rejects" | IV's 6 analytic "poles" become **singularity**. Track words: **one-point pole**, **pole on weights**, **pole on counts**. |
| how a pole treats added scalars | **absorbed**, **fatal**, **bounded pole**, **absorbing pole** | III Prop 3.17's "classes" become **kinds of pole** | Lean `ScalarFocus.unit`, which is F₁, becomes `one`. |
| maps I → R and R → I | **point**, **test**. A test is a context whose observation is pass or fail | I's masking "points" become **elements**; IV's "sign test" becomes **sign check**; I's ⊥^fin and ⊥^1 become **orthogonalities** | ⊥^fin and ⊥^1 are poles on counts; by F4 they are not relations on Prog. |
| x ∘ u | **outcome** | II's "outcomes" of contraction become **results** of contraction | |
| maps I → I | **scalar**: a series without literals | IV's u([ ]), "the scalar", becomes **the weight of [ ]**; numbers are "number" or "coefficient" | The phase space is named once. |
| the relation u ⊥ x | **passes** | Lean `Orthogonal` becomes `Passes` | Orthogonality is named once. |
| polars | **polar** | III Lemma 3.10 "Transfer" (LOG-018) becomes "Moving a map across a test" | Reciprocity is named once, for its converse. |
| Galois closure | **closure**, **closed predicate** | "principal closed predicate" becomes "the closure of u" | "Extent", "fact" and "behaviour" are named once. |
| indistinguishability | **observational equivalence**, qualified by the reading and the contexts | "contextual equivalence", I Def 4.31 (STR-073); Lean `FocusEquivalent` | Lean `ObservationallyEquivalent`. The syntactic congruence is named once. |
| keeping part of an outcome | **reading**: on sets, on counts, on weights, by a pole, by erasure; **observation** = reading after outcome; **measurement**; **augmentation** | I Def 6.2 (STR-102) "Observations" becomes "Readings"; II's "Observation" environment becomes "Finding"; I Lemma 4.12 (STR-055) "The stellar reading" becomes **the stellar translation** | |
| readings that commute with execution | **weighted cardinality** μ, **cycle index**, **character**, **ground weight**; **valuation** and **the valuation law** | | "Valuation" in F6's wide sense: any V the observation factors through. |
| (R, U, X) with U ⊥ X | **slack type** (the owner's decision, 2026-12-23); **map** of types | "compatible type" (renamed 2026-12-23) | The name is Hyland and Schalk's. "Double glueing" and Wille's "preconcept" [recalled] are named once. |
| both sides closed | **interval type** ⟨U, U′⟩; **guarantees**, **allows**; **lower and upper endpoints** | "ends" of an interval | |
| each side forced by the other | **tight type** | | "Formal concept" is named once, at the Lean identity. |
| swapping points and tests | **dual** | | |
| side by side | **tensor** ⊗⁺, **par** ⊗⁻, their **units**, the **mix rule** | | |
| the type of maps | described: "the type of maps from A to B", A ⊸ B; **currying** | | "Internal hom" is named once. |
| additive, multiplicative | MLL and MELL as literature names, with a gloss | | The algebraic senses are said in words: "keeps sums", "keeps products". |
| a point in every interpretation | **uniform point**, **interpretation**; "characterises the proofs", "singles out the proofs" | | |
| linkings and nets | **proof net**, **mix net**, **switching graph**, **axiom linking** | III's "base test" becomes "total-weight test" | Caps, traps and blocks are proof devices. |
| tests recognise the wire | the phrase **the wire is closed** | III's "probes" become "tests into the wire's interface"; III's "counter" clause is described | |
| poles that see part of an outcome | **erasure**; "the pole factors through …" | "determined by the augmentation" | |
| copying | **the exponential** !, **commutative comonoid**, **linear exponential comonad**, **Karoubi envelope**, **cofree**, **duplication** | II's e^σ becomes **the exponential series** | "The contraction rule" only for the proof rule. |
| many copies to one symbol | **packing**, **code**, **decoder**, **symmetriser** | | |
| types on !R | **lift of the exponential to a kind** | III Thm 7.26 becomes "Points of an exponential are packings", without "rigid"; IV Section 8's "lift" becomes **region series** | |
| one point below another | **observational preorder** ≤_φ; **count vector**, **count cone** | | Not the finiteness order (2.5). The specialisation preorder is named once. |
| presentation costs, IV Def 8.1 (RES-086) | **test basis**, **test number**, **finitely based**, **finitely generated**, **finitely presented** | | "Generates", not "presents", for the least number of points. |
| maps that agree on points | **point-equal**, **point equality**, **the point quotient** | | |
| frames | **frame**, Paper I's sense (question 5) | IV's frames become **layer** (Lean `layerL`, `layerR`); Lean `WeightedHiding.Frame` is described as a choice of automorphisms | |
| D* ⅋ D admits everything | **degenerate**, **lossless**, **lossy**, **half map** | III Thm 5.10 (LOG-054) "The collapse theorem" becomes **the degeneration theorem** | |
| missing from the map | **measurement**, **observational preorder** (Section 2.9 of the map) | | Also: reciprocity, as a numbered converse of III Lemma 3.10; poles on counts (P). |

### 2.5 Masking, full abstraction and resources

| Notion | Name | Replaces | Notes |
| --- | --- | --- | --- |
| sums over a finite order, I Def 6.14 (STR-114) | **masking**, **masked**, **masked element**, **the unmasked part** N(u), **the transform** û, **cancellative up to absorption**, **up-set** | "masked point", "normal form N"; Lean `zeta`, `indexedZeta` and the `zeta_*` theorems | Rota's zeta transform is named once. |
| sums over derivations, I Def 6.16 (STR-116) | **derivation system**, **derivation**, **source**, **pattern**, **locally finite** | II's "derivation" in the Leibniz sense is reworded ("satisfies the Leibniz rule", 3 places) | The "observable" is described as "a sum of monomials closed under substitution". |
| full abstraction | **full abstraction**, always qualified by the reading and the contexts | | "Boundary full abstraction" is not coined. |
| adequacy | **adequacy**, only for "equal invariants give equal outcomes in every context" | #673's "local adequacy" becomes "local solvability" | |
| probes | **probe**: a context chosen to read one coefficient | | III's maps R → R_w are described (2.4). |
| inversion | described: "inverting the transform" | | |
| flow, IV Def 2.3 (RES-004) | **flow**, **input** and **output**, **input term** and **output term**, **balanced** | "left argument", "right argument" | Girard's flows are named once. |
| the number of distinct variables of a flow, and its supremum over a series | **width** | IV's "rank" | Lean `Flow.width`, `Series.width`; Lean's staging `width` (a block size) becomes `blockSize`. |
| IV Def 4.52 (RES-040) | **width at φ** | "rank at a focus" | Cor 4.54 becomes "Execution keeps width two"; Thm 6.14 becomes "Deciding the width". |
| cycle rank, matrix rank, rank of a free group | **cycle rank**, "matrix rank", "rank of a free group" | the bare "rank" of I App B | "Rank" keeps only these standard senses. |
| excess | **excess**, Paper III's (b − 1)/\|V\| only | IV Thm 3.1(3) becomes "width minus 2 is subadditive"; IV's word excess becomes "the height of the stack after each prefix" | |
| IV Def 2.4 (RES-005) | **the composite of the flows**: the residual of the path that links them | "principal product"; Lemma 2.6 "Products in stages" becomes "Composites two at a time" | Lean `Flow.composite`. |
| overlay | a proof device of IV Sections 2 and 3 | "unified term" | The most general common instance is named once. |
| IV Def 4.2 (RES-020) | **finite point of flows**; **flow part** | "finite flat point" | |
| ground words | **ground flow**, **ground weight**, **ground relation** | "ground pair" | |
| maximal flows | **most general flows** | "maximal flows" | As in I Thm C.5. |
| IV Def 4.7 (RES-025) | **the unmasked part** N(u) | "normal form" | Lean `normalSupport`, `normalRank` become `unmaskedSupport`, `unmaskedWidth`. |
| IV's regime, inside Def 4.11 | **the class of the scalar part at φ**; the number is **the weight of [ ]**; the regime rule becomes **the class's monoid** | "regime" | Paper II's "regime" goes too (2.2). |
| N_φ, IV Def 4.11 (RES-029) | **the unmasked part at φ**: the class of the scalar part, with the unmasked part of the flow part | "normal form at a focus"; Thm 4.12 "Transport" becomes "What a pole sees" | |
| other normal forms | described: I's observational normal form becomes "the form with no private link"; the normal forms of sets of obligations become "most general obligations" | | "Normal form" keeps the sources' sense, the result of normalisation. |
| the orders | **observational preorder at φ**; **finiteness order** ⊑, IV Def 4.14 (RES-032) | "flow order" | |
| IV Section 4.7 | **transport plan**, **rectangle** | | Kantorovich's couplings with a capacity inequality. |
| the width line (map 4.10) | dropped as a notion, since F8b is "no" | | "Width" names a measure, not a law; the results keep their own titles, with "rank" read as "width". |
| height bounds | **address automaton**; H_d and UH are described | IV Def 7.6's "its stack" becomes "address" | |
| IV Def 5.1 (RES-044) | **flow on a**; **one-symbol programme**; **balanced flows**; **word**, **rotation**, **cyclic word**, **solvable word** | IV's "rule" (345 uses, 69 in statements) | |
| automata | **symbolic automaton**, **step matrix**, **closed walk**; an automaton **recognises** words | IV Thm 5.5 "The bridge" becomes "Walks bound words"; automata's "accept" | |
| ζ = exp ϖ | **zeta function**; **Hall's count**; **the log-determinant formula** | the map's "covering law" | Bowen and Lanford are named once [recalled]. |
| counters | **counter**, in the automata sense only; **binary counter** | | |
| charge | **charge**, for one flow and for a word alike | Lean `displacement` | With F8a, the ℤ^d case of the net voltage. |
| control compatibility | **closed walk** in the control graph | Lean `ControlCompatible` | Lean `IsClosedWalk`. "Compatible" stays with the condition U ⊥ X of types. |
| IV Def 6.2 (RES-058) | **input of width k**; **Width_k** | "instance of rank k"; Rank_k | |
| IV Section 7 | **interaction on R**; **tree interaction**; **cover** | IV's "matching" and "tree matching"; the "covering" of Γ; Prop 7.15 "Contraction" becomes "Bounded components" | Fragment, cell, clash, round and decoration stay local words. |
| hidden | **executed symbols**, IV's S; **scalar part**, #674's hidden scalar; **private states**; **internal variables**, II's hidden parameters | "hidden" | RES proposed "closed part" for #674's scalar; "closed" stays with closure. |
| the I5 bridge | described: "reading counter programmes as charged edges" | | "Transfer" is retired (Section 3). |
| the scanner | **the scanner**, an example family; ballast, pruning and forks are proof devices | Lean's `Resource` prefix | |
| control (Q, s, t), F8a | **control graph**, **forced control graph** (P); **input end** and **output end** of a flow | "canonical control", "ports" | Alternative: junction graph. |
| group labels, F8a | **voltage**, **net voltage** (P), **solvability groupoid** (P) | "acceptance groupoid", which collides with X_A | Gross and Tucker's voltage graphs [recalled]; until they are checked, say "labels" and "the product of the labels". |
| Φ_x(u) = (x ∘ u_fl)([ ]) | **the contribution of u to x** | | In five IV statements. Lean `contribution`. |

## 3. Words with several senses

Each word keeps one sense. The table says which, and what the other senses become.

| Word | The sense it keeps | The other senses become |
| --- | --- | --- |
| instance | substitution instance | a member of an interaction: **copy** (question 2); IV's "instance of rank k": **input of width k**; the map's "instance of a construction": **case** |
| accept | an interaction that execution keeps is **accepted** | a pole: **passes**; automata: **recognise** |
| closed, closure | Galois closure: closure, closed predicate, "the wire is closed" | Lean's completeness: **complete**; I App B: **fully linked**; #674's closed part: **scalar part**; F1's closed readings and closed values: described |
| complete | every position on A is linked: **complete on A**, **complete linking**, **completeness projection** | structural maximality: **partner-complete**; the completion: **the requirement**. Full completeness and NP-completeness are fixed phrases |
| matching | retired | **linking** (2.2); IV's matching: **interaction on R**; the one-sided matching: "the substitution that gives the instance"; bracket matching: "the pop answers the push"; Lean `Readings.Matching`, a bijection, is renamed |
| pair | two positions with complementary sorts | the term (t, u): "the term (t, u)"; IV's ground pair: **ground flow**; Wick's "pairings": **complete linkings** |
| link | a pair that has been chosen; the links of an interaction | none |
| residual | what remains of an interaction after its links are solved | K/M: **the contraction of K along M** |
| position | a place in a list, a configuration or an interaction | none; it absorbs "occurrence", "port" and "item" |
| type | Paper III's types | the labels of positions: **sort**; cycle types are a fixed phrase |
| rule | an inference rule of logic: the mix rule, the contraction rule | the rules of execution: **laws of execution**; IV's rules: **flows on a**; the regime rule: **the class's monoid**; F8a's "rule monoids": **flow monoids** |
| frame | Paper I's frame (question 5) | IV's frames: **layer**; F5's frame: **system without symbols**; Lean `WeightedHiding.Frame`: described |
| module | the **module law** | Paper I's modules: "programmes with private symbols"; Lean files stay "modules" in Lean's own sense |
| support | the standard sense: where something is nonzero, as in \|m\| | the law: **the literal law** |
| gluing | Hyland and Schalk's **double glueing**, named once | Γ[δ] and expansion: **insertion**; sums: **sum**; sums of monoids over one element: **sum over d** |
| sum over d | H is the **sum** of H₁ and H₂ **over d** when the Hilbert basis of H splits into two nonempty sets that generate H₁ and H₂, d ≠ 0 lies in both, and the groups of H₁ and H₂ meet in ℤd (II Section 3.6, the prose definition before Thm 3.35 (ALG-300)) | gluing (García Sánchez, Ojeda and Rosales), named once |
| cap | a clause that closes off one position (Papers I, III and IV) | III's cap_R and cup_R: **the counit and unit of the duality** |
| renaming | renaming variables | symbols: **symbol map** |
| normal form | the result of normalisation, in the sources | masking: **unmasked part**; IV's N_φ: **unmasked part at φ**; the others are described |
| rank | cycle rank, matrix rank, the rank of a free group | IV: **width**, **width at φ**; Lean's `RankedTerms` keeps the standard "ranked alphabet" |
| derivation | Paper I's derivation systems | II: "satisfies the Leibniz rule" |
| regime | retired | II: **covering condition**, **full condition**; IV: **the class of the scalar part at φ** |
| transfer | retired | III Lemma 3.10: "moving a map across a test"; I5: described; F1's "five transfers": "the five results carried along morphisms" |
| bridge | retired as a word of the theory; it stays a role label of the map | IV Thm 5.5: "Walks bound words" |
| principal | principal unifier | IV's principal product: **composite**; the principal closed predicate: **the closure of u**; Paper I's principal residual: **residual** |
| collapse | Paper I's collapse | III Thm 5.10: **the degeneration theorem**; Lean `Staging.Contraction`: `Staging.Collapse` |
| contraction | the current sense: joining pairs | IV Prop 7.15: "Bounded components"; Lean's collapse functions: collapse; Lean `contraction A`: `contractionOperator`. The contraction rule of logic is a fixed phrase |
| lift | the standard sense: a lift along a functor, or along a covering | IV Section 8's lift series: **region series** |
| rigid | Paper I Def 6.7 (STR-107) and Paper II | III Thm 7.26: "rigid" dropped |
| probe | a context chosen to read one coefficient | III's maps R → R_w: "tests into the wire's interface" |
| reading, observation | reading: a function on outcomes; observation: a reading after an outcome | Paper I's "three observations": readings; II's "Observation" environment: "Finding"; MOR's "closed reading": described |
| outcome | III's x ∘ u | II's outcomes of contraction: **results**; F2's outcome systems: **result systems** (P) |
| scalar | a series without literals, a map I → I | IV's u([ ]): **the weight of [ ]** |
| unit | the monoidal unit, the units of types, the unit of an adjunction | Lean `ScalarFocus.unit`: `one`; RUL's "unit series": **identity series** |
| end | the two ends of a pair, of a link, of a wire, of a flow | an interval: **lower and upper endpoints** |
| class | an equivalence class, of isomorphism unless the relation is named | III's classes of foci: **kinds of pole**; complexity classes are a fixed phrase |
| free | the standard senses: free group, free action, free variable, cofree | "free of A" and "B-free": **off A**; free pairs and links: **optional**; the free system: **graph system**; "y stays free": "y is left unchanged" |
| plain | without labels: plain programme, plain residual, plain system, plain context | plain term: **bare term** (question 4) |
| value | retired as a word of the theory | the expression of a labelled expression: **expression**; σ(1): **σ at 1**; averaged value: **averaged contraction** |
| pattern | Paper I's derivation systems | I Def 6.19's patterns: **clauses** |
| presents | a programme presents the series it has; and, in the owner's vocabulary for the restatement of 2026-12-22, a set of expressions presents the requirement of the literals complementary to one of its literals (I Def 3.2, STR-019; II Def 2.10, ALG-011) | a skeleton: **skeleton**; types: **finitely presented** stays |
| grade | retired | **degree**; graded series: **series in z** |
| edge | an edge of a graph | II Def 7.5: **ground flow** |
| flow | Paper IV's flows | II's contraction flow: **execution with parameters τ** |
| expectation | only where exact: "conditional expectation" under the full condition, "Gaussian expectation" on ground configurations | E: **linking operator** (question 6) |
| hidden | retired | Section 2.5 |
| counter | the automata sense | III's counter clause: described |
| mark | the marks of a selection | IV's marked test: **tagged test**; Paper I's marked caps are proof devices |
| transport | IV's transport plans | s_*: **reindexing**; IV Thm 4.12: "What a pole sees"; I Lemma 3.13: retitled by its content |
| order | the standard senses: a partial order, the order of a group, the order of an operator | the named orders take qualifiers: observational preorder, finiteness order, instance order |

## 4. Words retired

Each word below goes, and the place given has its replacement:
- **accepts, rejects** (for poles); **admissible** (for interactions); **boundary** (meaning interface); **classification**; **completion**; **correct**;
- **cup** and **cap_R**; **expansion**; **focus** (question 1); **gluing**; **grade**; **hidden**; **hiding**;
- **interaction groupoid**; **item**; **matching**; **occurrence**; **one-point model**; **port**; **principal product**;
- **regime**; **relabelling**; **rule** (outside logic); **slack** (named once); **stellar resolution** (for the labelled system); **transfer**; **vacuum**; **value**.

## 5. Glosses for first use

The owner's list of unclear words, with the decision and the gloss for the first use of each word that stays.

- **focus.** Replaced by **pole** (question 1). Gloss: "A pole is a yes-or-no question asked of every outcome. When a point meets a test, executing them together leaves an outcome, a series without literals, and the pole says whether it counts as a success. If it does, the point passes the test."
- **port.** Dropped: say position or symbol.
- **wire.** Kept. "A wire is a clause of two literals with opposite signs that share one variable, such as [a⁻(y), b⁺(y)]. Linking a⁺(t) to its first literal passes t on, so that b⁺(t) is left."
- **link.** Kept. "A link joins two positions whose literals have the same symbol, opposite signs and arguments that can be made equal; it asks that one substitution make the two arguments equal. Positions joined by no link are unlinked."
- **occurrence.** Replaced by **position**. "A position of an interaction is a pair (v, r): the r-th entry of the list of copy v."
- **shared variable.** Kept. "A variable is shared when it occurs in two expressions of one list. A substitution for it changes both at once, which is what ties the positions of a list together."
- **classification.** Dropped.
- **unification, unifier.** Kept. "A unifier of some equations between terms is a substitution that makes the two sides of each equation equal; unification is the search for one. A unifier is principal when every other unifier is obtained from it by a further substitution, so it is the most general solution. Robinson's algorithm finds one whenever a unifier exists."
- **matching.** Replaced by **linking**. "A linking of a configuration is a set of its pairs, no two sharing a position. Contracting along it joins all its pairs at once."
- **residual.** Kept, for interactions only. "The residual of an interaction is what remains after its links are solved: the list of its unlinked positions, each with its expression under the most general solution of the link equations, and with its label when there are labels."
- **pair, pairing.** "A pair is two positions of one configuration whose sorts are complementary: two places that contraction may join." "Pairing" is replaced by **complete linking**.
- **configuration.** Kept. "A configuration is what contraction works on. It is a finite list of expressions, whose places are called positions, taken up to renaming its variables and renumbering its positions. In a general contraction system it is any object with a finite set of positions, each carrying a sort."
- **closure.** Kept, in the Galois sense only. "The closure of a predicate U on the points of R is satisfied by the points that pass every test that all the points of U pass. U is closed when its closure is U itself, that is, when tests alone decide which points satisfy U."
- **tight, slack.** **Tight type** is kept: "A type is tight when neither list can grow: its points are all the points that pass its tests, and its tests are all the tests that its points pass." "Slack" is replaced by **compatible type** (current usage, not an owner decision): "a list of guaranteed points and a list of tests to be passed, every guaranteed point passing every listed test".
- **points.** Kept. "A point of an interface R is a programme on R that only gives out: every literal lies on R, with the sign R gives it. A test of R is a programme on R with the opposite signs." For readers of category theory: the points are the maps I → R.
- **stage.** Kept (question 3). "Staging is executing in stages: first on A, then, after adding programmes with no literal on A, on B. The staging law says that this gives what executing everything on A ∪ B at once gives. A stage is one of these successive executions."
- **grade.** Replaced by **degree** and **series in z**. "A series in z gives each configuration a whole number, its degree, recorded as the power of z it multiplies; degrees add when configurations multiply. Setting z = 1 forgets the degrees and gives the series at 1."
- **frame.** Kept in Paper I's sense (question 5). "A frame of an object x by a list K is a one-to-one correspondence between the positions of K and the positions of the list of x that keeps labels and expressions up to renaming. The framed fibre counts the objects together with a frame; the character counts how many of them a symmetry of K leaves fixed."
- **Categorical words:**
  - **adjunction**, kept: "Two constructions F and H are adjoint when the maps from F(A) to B correspond one to one to the maps from A to H(B), compatibly with composing on either side."
  - **unit and counit**, kept: "The counit is the map from F(H(B)) to B that corresponds to the identity of H(B); the unit is the map from A to H(F(A)) that corresponds to the identity of F(A)."
  - **comonoid**, kept: "A commutative comonoid on R is a way to copy R into two copies and to discard it, such that copying and then discarding one copy changes nothing, the order of copying does not matter, and the two copies can be swapped."
  - **cofree**, kept: "The cofree comonoid on R is the most general way of copying R: every other comonoid with a map to R factors through it in exactly one way."
  - **compact closed**, kept: "Every interface R has a dual R*, with the same symbols and opposite signs. The wires of R, read as maps I → R* ⊗ R and R ⊗ R* → I, turn an output into an input; turning twice gives back the identity."
  - **internal hom**, described: "the type whose points are exactly the maps from A to B, chosen so that a map from A ⊗⁺ B to D is the same thing as a map from B to the type of maps from A to D (currying)".
- **additive, multiplicative.** Kept as literature names. "In linear logic the multiplicative connectives, tensor and par, put two formulas side by side, and both are used; the additive connectives offer a choice between two formulas, of which one is used." The algebraic senses are said in words.

## 6. Choices for the owner

*Record only: these choices are no longer asked (2026-12-16). The essential vocabulary (`docs/essential-vocabulary.md`) answers them.*

Each choice comes with a recommendation; the counts are from the census, as uses (uses inside statements).

1. **Focus or pole.**
   - **Recommended: pole.** Paper III's "focus" is Hyland and Schalk's word: they call an orthogonality given by a focus "focussed" (III cites their Ex. 5.1(2)). But the word is on the owner's list, and a logic paper must disclaim Andreoli's focusing for it.
   - "Pole" is Krivine's word for the set of outcomes that defines orthogonality in classical realizability [recalled]. It pairs with "polar", which the papers already use.
   - **Cost:** "focus" and "foci" are used III 329 (91) and IV 179 (26), with Lean 18 declaration names; IV's 6 analytic "poles" become "singularity".
   - **Alternative:** keep "focus", with a gloss and the disclaimer.
2. **Instance or copy, for a member of an interaction.**
   - **Recommended: copy.** "Instance" also means substitution instance, the standard sense of unification, and the two senses share about 2,000 uses.
   - **Alternative:** keep "instance", and always write "substitution instance" for the other sense. That is cheaper, but it leaves two senses.
3. **Staging and stage.**
   - **Recommended: keep both, in one sense, with the gloss of Section 5.** The law is one law at every level (map I4): unification, contraction, execution and the algebra. Every alternative collides: "step" (proof steps, IV's 223 uses, the diagram step), "phase" (Lean `Phase`), "parts" (scalar part, flow part, unmasked part), "splitting" (III Lemma 7.3), "sequence" (Paper II).
   - **Cost if kept:** only the stray senses change. Lean's `Staging` namespace stops holding the collapse.
4. **Plain term.**
   - **Recommended: bare term**, so that "plain" keeps only "without labels".
   - **Cost:** "plain term" is used I 29 (6), II 10 (3), III 141 (19) and IV 94 (7).
   - **Alternatives:** "unsigned term"; or keep "plain term" and say "unlabelled" for the other sense.
5. **Frame, in Paper I.**
   - **Recommended: keep "frame" with the gloss.** It is exact by analogy with the frame of a vector space, an isomorphism from a fixed model. Once IV's frames become "layer", it has one sense.
   - **Alternative:** "identification", which is plainer, but which the papers also use in its ordinary sense.
6. **Expectation, in Paper II.**
   - **Recommended: the linking operator E,** keeping the letter. Paper II shows that E is a conditional expectation in the full regime: Section 5, and II Cor 5.15 for stellar resolution under completeness. In the covering regime its witnesses break linearity, and E is only an idempotent with the tower property. It is Gaussian only on ground configurations. Those phrases are kept where they hold.
   - **Cost:** "expectation" is used II 45 (9), with Lean 68 declaration names.
   - **Alternative:** keep "expectation" with a caveat at its definition.
7. **Obligations.**
   - **Recommended: keep "obligation",** with a gloss that gives the direction: "an obligation of X is an expression of X whose partners must be linked whenever they occur".
   - The dossier noted that the word can read backwards, since the obligations are the expressions that require, and the partners are what is required.
   - **Cost if renamed:** I 600 (124) and II 203 (51).
   - **Alternatives:** "demand"; "trigger"; or carrying the required literals R = Req(O) instead, as Paper II does, which changes Paper I's starting data.
   - **Outcome.** The owner chose the last alternative later on 2026-12-16 (`docs/essential-vocabulary.md`, Section 7, item 3), and on 2026-12-22 Papers I to III were restated with it: a programme carries a requirement (I Def 3.4, STR-021). Paper I keeps "obligations" only for a set of expressions that presents a requirement (I Def 3.2, STR-019), and "presentation" only for a presentation of a programme (I Def 3.5, STR-022).

## 7. Names that wait for open questions

These names are provisional, marked (P) above. Each waits on the result it names entering a paper, or on an open question.
- **F1, morphisms:** morphism of contraction systems; reflecting; rescaled by a cocycle; the selection induced along F; the graph system Gr(G); the residual of Γ. The lax clause and the level maps are described.
- **F2, lifts:** "outcome system" becomes **result system**, since "outcome" is Paper III's word. "Square system", "monomial system" and "free atomic system" are the track's working names.
- **F3:** the contraction category Ctr(𝕋).
- **F4:**
  - the bicategory of programmes;
  - h₁PROG, its category of 1-cells up to equivalence;
  - the two moves, described;
  - poles on counts.
- **F5:**
  - a system without symbols;
  - 𝔉 with symbols in α;
  - the identity series;
  - the wire of a system.
- **F6 and F7:** no names. The observation frame, the focus with normal forms and the graph polarity of the tracks need none.
- **F8:**
  - control graph, forced control graph (alternative: junction graph);
  - voltage and net voltage, after a check against Gross and Tucker;
  - the solvability groupoid;
  - charge.

## 8. What each rename touches

Uses in the four papers, with uses inside statements in parentheses, and Lean declaration names and comment lines. Where a word has several senses, the count covers them all, and the edit touches only the sense that changes.

| Rename | I | II | III | IV | Lean (names, comments) |
| --- | --- | --- | --- | --- | --- |
| focus, foci → pole, poles | 0 | 0 | 329 (91) | 179 (26) | 18, 148 |
| instance → copy (member sense only) | 928 (165) | 165 (22) | 349 (56) | 600 (72) | 117, 1384 |
| matching → linking, interaction on R | 67 (15) | 122 (37) | 9 (2) | 191 (39) | 43, 157 |
| occurrence → position | 345 (54) | 141 (21) | 60 (7) | 137 (16) | 88, 547 |
| port(s) → position, symbol | 9 (2) | 0 | 0 | 11 | 75, 243 |
| item → expression, position | 14 (2) | 10 | 2 | 12 (4) | 107, 765 |
| rank → width, cycle rank | 31 (6) | 19 (5) | 38 (10) | 361 (79) | 39, 33 |
| rule → law, flow on a | 7 | 8 | 104 (19) | 345 (69) | 30, 92 |
| plain term → bare term | 29 (6) | 10 (3) | 141 (19) | 94 (7) | 0, 3 |
| type → sort (contraction systems only) | 305 (95) | 269 (68) | kept | kept | 15, 413 |
| regime → condition, class | 2 | 85 (16) | 0 | 32 (9) | 0, 34 |
| hidden → executed, internal, private | 0 | 58 (22) | 0 | 18 (3) | 14, 37 |
| expectation → linking operator | 0 | 45 (9) | 2 (1) | 0 | 68, 46 |
| frame → layer (IV only) | kept | 0 | 0 | 89 (3) | 36, 74 |
| normal form → unmasked part | 29 (3) | 5 | 0 | 55 (7) | 0, 13 |
| transfer → described | 2 | 1 | 29 (1) | 27 | 12, 42 |
| value → expression, σ at 1 | 330 (58) | 179 (31) | 53 (5) | 181 (4) | 58, 194 |
| pattern → clause (I Def 6.19 only) | 79 (20) | 0 | 0 | 4 | 32, 142 |
| closure (Lean's completeness) → complete | 3 | 0 | 46 (7) | 23 | 56, 333 |
| residual (K/M only) → contraction | | II Def 2.3 and four places | | | `Matching.residual` |
| staging, stage, obligation | no change if questions 3 and 7 keep them; since 2026-12-22 "obligation" stays only for a set of expressions that presents a requirement | | | | |

## 9. Findings made on the way

Checked by hand unless marked as reported.
- **Map §2.5 cited I Def 2.2 for literals.** Literals are in I Def 2.1 (STR-005); I Def 2.2 (STR-006) is "Unifiers". The map is corrected with this proposal.
- **"Principal" is exact.** The unifiers of E form a right ideal of the monoid of substitutions under θσ, since t[θσ] = (t[θ])[σ]. By I Def 2.2, θ is principal exactly when that ideal is θ·Subst, the principal right ideal it generates.
- **I Def 6.19's patterns are the possible clauses.** II Def 2.9 (ALG-010) defines the clauses of a series as the pairs (n, K) with a nonzero coefficient. I Def 6.19 (STR-119) defines patterns as all pairs (n, K) with K a configuration of literals, and Pat_u has one clause for each. So the patterns are the clauses of Pat_u, with weight u(n, K), possibly 0. The dossier's "exactly" needs these two qualifiers.
- **Paper I calls its labelled system "stellar resolution"** (I Lemma 4.5, STR-048), but Eng and Seiller's model has no labels. Paper II says "stellar resolution without labels" for theirs (II Prop 3.10).
- **The fusion bracket.** II Def 3.9 (ALG-017) defines {F, G}_B := D_B(FG) − D_B(F)G − F·D_B(G). So ½{F, G}_B is exactly the carré du champ of D_B. Paper II also calls the bracket "a derivation in each argument", the Leibniz sense that Section 3 rewords.
- **The unmasked part is least for the finiteness order, not in a closure.** At the pole F_fin the empty point passes every test, so it lies in every closure.
- **"Regime" has two unrelated senses:** II's covering and full regimes (85 uses), and IV's class of the scalar (32 uses).
- **"Free of A" is exactly "no required literal on A".** Since 2026-12-22 this is Paper I's definition: X is free of A when Req_A(X), the set of the literals of its requirement on A, is empty (I Def 3.6, STR-023). For a set O of obligations it reads as before: a literal on A is required when it has a partner in O, and every literal has partners, so Req_A(O) = ∅ exactly when no literal of O is on A, which was Paper I's earlier definition. By the representation invariant, a programme free of A has no label on A (I, after Def 3.6).
- **Lean drift:**
  - the header of `Terms/StagedUnification.lean` cites "Fact 2.16"; the result is I Fact 2.4;
  - core `Staging.Contraction` is Paper I's collapse, reported by two regions independently;
  - `Admissible` bundles more than Paper I's "admissible" (reported);
  - #678's class field `execute_union` is derivable from the other laws (reported; it agrees with F5's record, where (X3) is derived);
  - core `Item.rename` accepts maps that are not injective (reported).
- **Two statements that differ:**
  - I Lemma B.5 (STR-215) and III Lemma 2.3 (LOG-003), both titled "Free action": III's bound is per index, and I's adds positions and the ends of links (reported);
  - Paper I's "(L1) Staging" is its "(3) Contextual staging" without a context (reported).
- **One condition with two names.** "Products realised" (II Thm 5.14(2), #677) and "realisation by fusion" (map §5.1) are the same condition (reported).
