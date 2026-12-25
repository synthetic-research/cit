# Mechanisation record of Paper I

This record belongs to *A Theory of Compositional Interaction I: Structure*
(Paper I). Its appendix "Mechanisation and computed checks" has one table
of the results that a Lean library proves; this record gives, for each
item of that table, the declarations and what they prove. The computed
checks are in `computed-checks.md`, next to this file.

The items were written for the previous version of Paper I (commit
`c48c002f` of this repository), and they name results as that version
does: by kind and name, or by LaTeX label where a result has no name. The
rewrite keeps the label of every result that survives with its meaning.
Results of the previous version's appendices on the statements of Eng and
Seiller are now in the companion note *Where the sources' statements fail* (marked "(companion
note)"), and those of its appendix on structural maximality that Paper I
does not restate are in the supplement *Composition under structural
maximality* (marked "(supplement)"). Mathematics is written in LaTeX
notation; $\mathrm{a}$, $\mathrm{b}$, ... are symbols, and
$\textsf{separated}$ and the other words in that font name the conditions
of Paper I.

## The library

We did not find, in the sources searched, a mechanised formalisation of stellar resolution. The implementations we found are executable prototypes: the program of Eng's thesis [Eng's thesis, section 51.1], and Stellogen (<https://github.com/engboris/stellogen>), which presents itself as an experimental proof of concept.

The library formalises the calculus of Sections "The calculus" and "Execution that remembers" in Lean 4. Paper I cites its results as proved at commit `8438f77d` of its main branch, except Theorems "The staging theorem", "Forgetting the groups" and "Weights" and Lemma `lem:orbit-stabiliser`, whose status comments cite commit `e8beedce` for the declarations added since: the staging theorem as an equivalence of groupoids with collapse as its quasi-inverse, the counts of Theorem "Forgetting the groups" and the necessity of $\textsf{rigid}_{\mathrm{pub}}(A, B)$, the weights graded by degree, Theorems "Forgetting the groups" and "Weights"(3) for every $A$ and $B$, and Theorem "Weights"(1) for $Y + W$. Theorem "Staging one configuration" and Lemmas "Selections form a monoid" and "Maps and equivalences" cite commit `5a68ddc7`, for the contraction systems of Definition "Contraction systems" (*Contraction systems and staging one configuration*, below); Lemma "Contraction of products" cites commit `14a91df5`, for the products of finite families of configurations (in the same subsection). The status comment of the paragraph after Lemma "Inert survivors" cites commit `0e8f3800`, where the declarations of *Survivors never link*, below, hold for every requirement. The declarations below have their current names, as do those in the status comments of Paper I, which the ledger check verifies. Since `8438f77d` four renames, which change nothing else, have changed names used here: `EnrichedObject` became `Programme`, `EnrichedExecution` became `ProgrammeExecution` and the example namespace `EnrichedLabels` became `LabelsAtWork`, each with the declarations in its namespace, and the field `support` of a programme became `extraObligations`. A later change gave a programme its requirement as a field, `Programme.requirement`: `extraObligations` and the obligations `Programme.Obligation`, its labels together with its extra obligations, are gone, and the declarations below that read them read the requirement instead. `Programme.LabelsUnlinkable`, `Programme.labelsUnlinkable_hide` and `Programme.LabelsUnlinkable.union`, cited below, are kept, deprecated, as old names of `Programme.LabelsNotRequired`, `Programme.labelsNotRequired_hide` and `Programme.LabelsNotRequired.union`. Paths are current too. The core, in the folder `transcendental-syntax/TranscendentalSyntax`, depends on nothing beyond Lean itself, and its names omit the prefix `TranscendentalSyntax`. A second package in the same repository, in the folder `transcendental-syntax-mathlib/TranscendentalSyntaxMathlib`, depends on Mathlib and on the core; the names cited below from it begin with `Contraction`. Its continuous integration builds both with every warning treated as an error, checks that every project import is used, and runs an axiom audit, which checks that every declaration depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and fails on `sorry`. Its unifier, `TotalExecutableUnifier.solve`, returns, with no fuel, either a principal unifier with its certificate or a proof that there is none. The proofs are classical, and the library computes principal unifiers but not executions: it takes the classes of accepted interactions as a quotient, with chosen representatives. Its directory `Sources/` states the definitions of Eng and Seiller in their own words, and relates ES2022's terms, diagrams and execution to the library's (the companion note, section "ES2022's definitions"). Its results map (`docs/results-map.md`) names, for each item F1-F50 and C1-C6 below, the modules that prove it. The results on the limits of plain representations in Section "Limits of plain representations", among them sealing (Theorem "Sealing without stubs loses eligibility"), the counts (Theorem "Counts") and the lower bounds (Proposition "Lower bounds for plain representations"), are not formalised.

### Names

The declarations keep the library's spelling, which uses other words for some notions. The library's general objects are programmes whose groups are trivial; they carry no weights and no degrees, which no residual and no count reads, and the package gives weights and degrees beside a programme. The dictionary follows.

- `Item`: an expression. `Clause`: a list of expressions.

- `Programme`: a programme whose groups are trivial, given by a family of labelled lists, indexed by any type, and its requirement, `Programme.requirement`, a set of literals closed under renaming (`Programme.closedUnderRenaming`, read on variants, literals each an instance of the other) that contains what its labels require (`Programme.representationInvariant`, the representation invariant). `Programme.presented` gives the programme whose requirement is the one that its labels and a further set of literals present (`presentedRequirement`); such a requirement is ground (`Programme.presented_ground`, for the predicate `GroundRequirement`).

- `Programme.embed`: a plain programme read as a programme, each expression labelled by itself, with the requirement that its literals present (`Programme.requirement_embed`). The text writes it as the plain programme itself.

- `Programme.union`: the sum; `W.union X` is $W + X$, with the context first.

- `Programme.hide`: execution. `X.hide A` is the skeletal presentation of $X_A$ with its groups forgotten, $(X_A)^\flat$: one labelled list for each class, the residual of a chosen representative, and the requirement of $X$. `Programme.compose`: `X.compose A Y` is $((X + Y)_A)^\flat$.

- `Programme.ofModule`: for a plain module $P$ with private symbols $H$, the programme $(P_H)^\flat$ with the requirement that its labels and the public literals of $P$ present, the pruned requirement of Proposition "Executing private symbols".

- `Execution`: the classes of the execution $P^\gamma_A$ of a plain programme $P$ under a completion $\gamma$. Of the constructors of `Completion`, `maximal` is structural maximality and `closed` is completeness, and declaration names use the two words in these senses; a third constructor, `all`, requires nothing and is not used here. `ProgrammeExecution`: the classes of $X_A$, for a programme $X$ whose groups are trivial. `Execution.rep` and `ProgrammeExecution.rep` choose their representatives $\delta_\kappa$.

- `resolvent`, as in `Execution.resolvent` and `ProgrammeExecution.resolvent`: the plain residual of a class; `residual`, as in `ProgrammeExecution.residual`: its residual.

- `Clause.Variant`: variants of lists; `LabelledClause.Variant`: variants of labelled lists that keep the labels as they are, which is finer than isomorphism of labelled lists.

- `Readings.SameClauses` and `Readings.SameCounts`: two plain programmes have the same image under $\operatorname{Res}$, or under $\#$. `Execution.SameResolvents` and `Execution.SameCounts`: $\operatorname{Res}(r(P^\gamma_A)) = \operatorname{Res}(r(Q^{\gamma'}_B))$ and $\#(r(P^\gamma_A)) = \#(r(Q^{\gamma'}_B))$. `Programme.ResolventsAgree` and `Programme.CountsAgree`: the same comparisons of $r(X_A)$ and $r(Y_B)$, for programmes whose groups are trivial. So the library compares executions by their plain residuals.

- `Programme.SameClauses` and `Programme.SameCounts`: $\approx_{\mathrm{set}}$ and $\approx_{\#}$ (Definition "Contextual equivalence"(2)) in a finer reading, which keeps labels and asks for equal requirements, with no expression removed.

- `Programme.ContextEquivE` and `Programme.ContextEquivN`: the contextual equivalences on sets and on counts, $\simeq^{H}_{\mathrm{set}}$ and $\simeq^{H}_{\#}$ (Definition "Contextual equivalence"(1)), for programmes whose groups are trivial, read on plain residuals and against contexts whose groups are trivial.

- `Programme.Avoids`: free of. `Programme.LabelsUnlinkable`: well formed.

- `Programme.expansionClass`: the comparison $q$ of Theorem "Forgetting the groups", the map on classes induced by expansion, defined when $A \subseteq B$. In the package, `Contraction.comparison` is $q$ for every $A$ and $B$, when $W$ is free of $A$.

- `Programme.RigidPub`: $\textsf{rigid}_{\mathrm{pub}}(A, B)$. `Staging.RigidAt`: $\textsf{rigid}^{\mathrm{exact}}$ at an interaction. `Staging.Rigid`: the condition *rigid* (Definition "Conditions on a staging").

- `Staging.staged` and `Staging.direct`: the plain programmes $Q + r(P_A)$, with the plain residuals of the chosen representatives, and $Q + P$, whose executions are the staged and direct executions of Definition "Plain staging". `Staging.expand` is expansion, from the interactions over the first to those over the second, and `Staging.Contraction` a collapse of a direct interaction into blocks (Lemmas "Plain expansion" (supplement) and "Plain collapse" (supplement)).

- In the package, `Contraction.SymmetricIso`: an isomorphism of interactions over $Y + W$, where $Y$ is a skeletal presentation of $X_A$ with its groups (Section "Staging"): a bijection of instances that keeps indices, with an automorphism of $\delta_\kappa$ at each instance of a clause $\kappa$ of $Y$, that carries the links onto the links. `Contraction.SymmetricClass`: the classes of $\mathcal{I}_B(Y + W)$. `Contraction.groupoidWeight`: the groupoid weight $w(\Gamma)/|\operatorname{Aut}(\Gamma)|$. `Contraction.hiddenWeight`: the weights $w(\delta_\kappa)/|\operatorname{Aut}(\delta_\kappa)|$ of $Y'$, the programme $Z'$ of Theorem "Weights"(1) for $Z = Y$. `Contraction.weightedExecution`: the weights of an execution at a labelled configuration $K$, the sum of the groupoid weights of the classes whose residual is a variant of $K$. `Contraction.AcceptedInteraction` and `Contraction.StagedInteraction`: the groupoids $\mathcal{I}_C(Z)$, for a programme $Z$ whose groups are trivial, with the isomorphisms of interactions (`Contraction.InstanceIso`), and $\mathcal{I}_B(Y + W)$, with `Contraction.SymmetricIso`. `Contraction.interactionDegree` and `Contraction.classDegree`: with degrees beside a programme, the degree of an interaction, the sum of the degrees of its instances, and that of a class, the degree of its representative; `Contraction.classWeight`: the weight of a class, that of its representative. `Contraction.gradedWeightedExecution`: the coefficient of the weights of an execution at $z^n K$, the sum of the groupoid weights of the classes of degree $n$ whose residual is a variant of $K$.

## The declarations

Items F1-F50 and C1-C6 have the numbers of the results map, and the table of the appendix "Mechanisation and computed checks" of Paper I cites them by these numbers. Each points to the result that it proves and says what Lean proves, in the terms of Paper I. Where a Lean statement is more general or narrower than the text's, or states it in another form, the item says how, and it says which parts are proved by hand. The declarations of the package, and those that the text cites outside the items, follow the items, without numbers, grouped by the result they support.

### F1

The syntax of Section "The calculus". Signs occur only at the head of a literal, so every clause lies in the fragment of ES2022's syntax to which this paper is restricted, and every plain programme is the translation of one written in ES2022's syntax (the companion note, section "ES2022's definitions", *Scope 1*). Against that fragment the library's syntax is a reformulation, and more general: terms are built from pairs, a literal has one argument, so that several arguments form a list, one set of symbols serves in literals and in terms, no arities are imposed, and plain programmes may be indexed by any set.

*Lean:* The syntax: `Literal`, `Item`, `Clause`. In ES2022's words: `ES2022.Ray`, `ES2022.Ray.toItem`, `ES2022.programme_constellation`

### F2

Sets of symbols in place of ES2022's sets of signed symbols (the companion note, section "ES2022's definitions", *Scope 2*): a set of symbols, read as a set of signed symbols, contains both signs of each of its symbols, and the sets of signed symbols closed under ES2022's $\operatorname{op}$ are exactly those of this form. In the library this holds by definition; the declarations state it in ES2022's words.

*Lean:* `ES2022.OpClosed`, `ES2022.OpClosed.mem_iff`, `ES2022.colours_opClosed`, `ES2022.underlyingSymbols_colours`

### F3

A failure outside the paper's scope (the companion note, section "ES2022's definitions", *Scope 2*, and the companion note, section "The sources' statements that fail as printed", *Further statements*): with sets of signed symbols not closed under $\operatorname{op}$, the plain programme $[\mathrm{a}^+(x)] + [\mathrm{a}^-(y)]$, with the sets of signed symbols $A = \{+a\}$ and $B = \{-a\}$, refutes both equations of ES2022's Theorem 3.18 and the thesis's Theorem 64.10, since its one link is allowed by $A \cup B$ but by neither $A$ nor $B$. The library's calculus cannot express such sets, so Lean states the failure in ES2022's words.

*Lean:* `ES2022.SignedSelections.not_theorem318`, `ES2022.SignedSelections.not_theorem318_second`, `ES2022.SignedSelections.not_theorem6410`

### F4

No literal is complementary to itself, since its sign is not opposite to its own (Section "The calculus"). The proofs of Proposition "Equivalent obligations", the rigidity lemma (`lem:rigidity`), Theorem "Sealing without stubs loses eligibility", Proposition "Lower bounds for plain representations" and Theorem "Counts without finiteness" use it.

*Lean:* `Literal.not_complementary_self`; in ES2022's words, `ES2022.not_dual_self`

### F5

A reading of ES2022's Definition 2.16 that the companion note, section "ES2022's definitions" sets aside (*Scope 3*). ES2022's diagrams are our interactions; read with occurrences as vertices, its condition that the graph of links be simple leaves no diagram with a link that is saturated, that is, maximal for ES2022's order of extension among the diagrams that meet the condition. Interactions have disjoint links instead (Definition "Interactions over programmes").

*Lean:* `ES2022.SimpleDiagram.not_saturated_of_edge`, `ES2022.SimpleDiagram.edgeCount_eq_zero_of_saturated`

### F6

What ES2022 calls correctness (the companion note, section "ES2022's definitions", *Correctness*): for links between complementary literals, its unification problem has the solutions of the equations of Definition "Residuals", so it is solvability.

*Lean:* `ES2022.Diagram.Correct`, `ES2022.Diagram.solves_problem_iff`, `ES2022.Diagram.solves_equations_iff`, `ES2022.Diagram.correct_iff_solvable`

### F7

The execution of a plain programme, read through its plain residuals: the plain programme $r(P^\gamma_A)$, with one clause for each class (Definitions "Execution" and "Forgetting"). The plain residual of a class does not depend, up to variants, on its representative or on the principal unifier (Definition "Residuals" and Proposition "The residual functor"(3)). Lean defines this execution for every completion (Definition "The two completions") and any index set. ES2022's execution on a set of signed symbols closed under $\operatorname{op}$ is in bijection with the library's under structural maximality on its symbols, with plain residuals that are variants (the companion note, section "ES2022's definitions", *Saturation and execution*).

*Lean:* `Execution`, `Execution.rep`, `Execution.resolvent`, `Execution.resolvent_mk_variant`, `Interaction.Iso.resolvent_variant`. ES2022's execution as classes, in bijection with the library's: `ES2022.Execution`, `ES2022.Execution.toExecution`, `ES2022.Execution.ofExecution`, `ES2022.Execution.ofExecution_toExecution`, `ES2022.Execution.toExecution_ofExecution`, `ES2022.Execution.actualisation_variant_resolvent`; as a plain programme, `ES2022.ex`

### F8

The observations $\operatorname{Res}$ and $\#$ of Definition "Observations" on plain programmes, and the comparisons of executions that follow it, $\operatorname{Res}(r(P_A)) = \operatorname{Res}(r(Q_B))$ and $\#(r(P_A)) = \#(r(Q_B))$. Lean has no object for the set of plain residuals or for the counts, only these relations between plain programmes and between executions. Two variants differ by a permutation and a renaming.

*Lean:* `Execution.SameResolvents`, `Execution.sameResolvents_iff`, `Readings.SameClauses`, `Execution.SameCounts`; variants, `Clause.Variant.renaming`; in ES2022's words, `ES2022.same_entries_iff`

### F9

Remark `rem:finite`: executed on $\{\mathrm{b}\}$, the plain programme $[\mathrm{b}^+(x), \mathrm{b}^-(x)]$ has infinitely many classes and, under both completions, the single plain residual $[\,]$. Lean proves the infinitely many classes for every completion, and that the cycles are covers of the loop, accepted and pairwise not isomorphic. It does not state that every class is a cycle, which the remark proves by hand.

*Lean:* `Examples.Loop.not_finiteClasses`, `Examples.Loop.execution_resolvent_eq_nil`, `Examples.Loop.execution_resolvent_variant`, `Examples.Loop.nonempty_execution`; the cycles, `Examples.Loop.cover_loop`, `Examples.Loop.cycle_accepted`, `Examples.Loop.cycle_not_isomorphic`

### F10

The triples $\mathcal{A}$ (consumption, Example "The triple A"), $\mathcal{A}'$ (competition, Example "Competition"(1)) and $\mathcal{B}$ (drop-out, Example "Lost eligibility"(2)) as failures of associativity, of ES2022's Theorem 5.20 and of the thesis's section 69.43, with their premises proved (the table of the companion note): $\mathcal{A}$ and $\mathcal{B}$ on sets and on counts, $\mathcal{A}'$ on counts. For $\mathcal{A}$, the left staging is faithful on counts and the right one is not faithful on sets. Through $\mathcal{A}'$ and $\mathcal{B}$, the rows of Table `tab:irredundance` where *separated* fails on counts and where *finds partners* fails by drop-out, each with every condition checked. For the drop-out example, the right bracketing of $\mathcal{B}$, Lean lists the classes of the first stage and of both sides, as Example "Lost eligibility"(2) gives them, and proves that the two sides differ on sets.

*Lean:* $\mathcal{A}$: `ES2022.Consumption.not_theorem520_tripleA`, `ES2022.Consumption.not_theorem6943_tripleA`, `Examples.TripleA.bracketings_differ`, `Examples.TripleA.left_faithful`, `Examples.TripleA.right_unfaithful`. $\mathcal{A}'$: `ES2022.Competition.not_theorem520_counts`, `ES2022.Competition.not_theorem6943_counts`, `Examples.Competition.OnCounts.bracketings_differ`, `Examples.Competition.OnCounts.sameResolvents`, `Examples.Competition.OnCounts.not_sameCounts`. $\mathcal{B}$: `ES2022.DropOut.not_theorem520`, `ES2022.DropOut.not_theorem6943`, `Examples.DropOut.bracketings_differ`; the drop-out example, with the first stage `Examples.DropOut.First.listing`, the staged side `Examples.DropOut.Staged.staged` and `Examples.DropOut.Staged.listing`, the direct side `Examples.DropOut.direct` and `Examples.DropOut.Union.listing`, and the comparison `Examples.DropOut.not_sameResolvents`. The two rows: `Examples.Irredundance.SeparatedFailsOnCounts.row`, `Examples.Irredundance.FindsPartnersFailsByDropOut.row`

### F11

The consumption example (Example "Lost eligibility"(1)): with $[\mathrm{c}^+] + [\mathrm{c}^-]$ executed first and $[\mathrm{c}^-]$ the rest, $\operatorname{St} = [\mathrm{c}^-] + [\,]$ and $\operatorname{Dir} = [\,] + [\,]$, so that $\operatorname{Res}(\operatorname{St}) \ne \operatorname{Res}(\operatorname{Dir})$; and the same pair as a failure of ES2022's Lemma 3.17, on sets and on counts (the table of the companion note). Lean lists the classes of the first stage and of both sides, as given here, and proves that the two sides differ on sets. Example "Two readings" uses the listing of the direct classes.

*Lean:* `ES2022.Consumption.not_lemma317`, `ES2022.Consumption.not_lemma317_all`; the executions, with the first stage `Examples.Pair.listing`, the staged side `Examples.Consumed.staged` and `Examples.Consumed.listing`, the direct side `Examples.Consumed.direct` and `Examples.Three.listing`, and the comparison `Examples.Consumed.not_sameResolvents`

### F12

The instantiation example (Example "Lost eligibility"(3), Figure `fig:instantiation`): the first stage has exactly one class, $[\mathrm{c}^-(x), \mathrm{e}^+(x)] \overset{\mathrm{c}}{\text{---}} [\mathrm{c}^+(\mathrm{a})]$; $\operatorname{Dir}$ has exactly one class, with the plain residual $[\mathrm{d}]$, and $\operatorname{St}$ exactly three, with the plain residuals $[\mathrm{e}^+(\mathrm{a})]$, $[\mathrm{e}^-(\mathrm{b})]$ and $[\mathrm{d}]$. As a failure of ES2022's Corollary 5.22 and of the thesis's section 69.46, for $\perp^1$ and $\perp^{\mathrm{roots}}$ on sets and on counts, with the premise proved (the table of the companion note); and the row of Table `tab:irredundance` where *keeps partners* and *finds partners* fail by instantiation, with every condition checked. Example "Labels and requirements at work"(1) reuses the two plain programmes.

*Lean:* `ES2022.Adjunction.not_corollary522_one`, `ES2022.Adjunction.not_corollary522_roots`, `ES2022.Adjunction.not_corollary6946_one`, `ES2022.Adjunction.not_corollary6946_roots`; the classes, `Examples.Eligibility.first_maximal`, `Examples.Eligibility.direct_maximal`, `Examples.Eligibility.staged_maximal`; the row, `Examples.Irredundance.BothFailByInstantiation.row`

### F13

The automorphisms of the cycles that cover the loop $[\mathrm{b}^+(x), \mathrm{b}^-(x)]$ (Remark `rem:finite`): every automorphism of the cycle of $n$ instances is a rotation, and the rotations form a group of order $n$. Example "Witness symmetry" and Proposition "Counts and weights are independent" use this for the cycles of $[\mathrm{b}^+, \mathrm{b}^-, \mathrm{e}^+]$, whose instances are of another clause; Lean states it for the cycles of the loop only. The library builds the cycles of every clause alike, so the proof carries over unchanged; this step is by hand.

*Lean:* `Examples.Loop.aut_cyclic`, `Examples.Loop.eq_rotation`, `Examples.Loop.rotation_trans`, `Examples.Loop.rotation_inj`, `Examples.Loop.cycle_not_isomorphic`, `Examples.Loop.cover_loop`

### F14

Example "Competition"(2), with both sets of plain residuals, and three rows of Table `tab:irredundance`: where *separated* fails on sets, which is that example, where only *keeps partners* fails, and where only *finds partners* fails. In each row the conditions hold and fail as the row says. For the last two rows Lean computes the plain residual at which the two sides differ, not the full sets of the table, which are computed by hand.

*Lean:* The rows: `Examples.Irredundance.SeparatedFailsOnSets.row`, `Examples.Irredundance.KeepsPartnersFails.row`, `Examples.Irredundance.FindsPartnersFails.row`; the example, `Examples.Competition.OnSets.not_sameResolvents`, with the sets `Examples.Competition.OnSets.Union.resolventsAre`, `Examples.Competition.OnSets.Staged.resolventsAre`

### F15

Witness symmetry (Example "Witness symmetry") and the row of Table `tab:irredundance` where *rigid* fails: expansion is not injective, and over the plain residual $[\mathrm{a}, \mathrm{d}]$ there are exactly one direct class and exactly two staged classes, under structural maximality and under completeness; *rigid* fails, and, as Proposition "Every failure exhibits a mechanism" then says, an automorphism of a class of the first stage moves an unlinked occurrence. The proof of Proposition "Counting classes, a symmetric boundary" uses the direct count, and the companion note, section "The sources' statements that fail as printed", *Maestracci's staging laws*, both counts. The rest of the example is by hand: the description of the classes, $\operatorname{Res}(\operatorname{St}) = \operatorname{Res}(\operatorname{Dir})$, and the counts over $[\mathrm{a}, \mathrm{a}, \mathrm{d}]$.

*Lean:* `Examples.WitnessSymmetry.expand_not_injective`, `Examples.Irredundance.RigidFails.row`; the counts, `Examples.WitnessSymmetry.direct_maximal`, `Examples.WitnessSymmetry.staged_maximal`, `Examples.Irredundance.RigidFails.not_sameCounts`, `Examples.Irredundance.RigidFails.not_rigid`, `Examples.Irredundance.RigidFails.symmetry`; under completeness, `Examples.WitnessSymmetry.direct_closed`, `Examples.WitnessSymmetry.staged_closed`

### F16

The first witness of staging by symbols, by instantiation (the companion note, section "The sources' statements that fail as printed", *The witnesses of staging by symbols*): executing $\{\mathrm{b}, \mathrm{c}\}$ first gives two classes, and executing the three symbols at once none, so ES2022's Theorem 3.18 and the thesis's Theorem 64.10 fail, on sets and on counts (the table of the companion note). Under completeness neither side has a class.

*Lean:* `ES2022.ColourBracketing.not_theorem318`, `ES2022.ColourBracketing.not_theorem6410`; the classes, `Examples.StagingBySymbols.first_maximal`, `Examples.StagingBySymbols.direct_maximal`, `Examples.StagingBySymbols.staged_maximal`; under completeness, `Examples.StagingBySymbols.direct_closed`, `Examples.StagingBySymbols.staged_closed`

### F17

The second witness of staging by symbols, by witness symmetry (as for [F16](#f16)): executing $\{\mathrm{a}, \mathrm{b}\}$ at once gives exactly one class whose plain residual consists of a plain term $\mathrm{d}(x)$ and a plain term $\mathrm{e}(y)$, and executing $\{\mathrm{b}\}$ first gives exactly two, so ES2022's Theorem 3.18 and the thesis's Theorem 64.10 fail on counts (the table of the companion note). Lean proves the failure on counts; that the two sides agree on sets is by hand.

*Lean:* `ES2022.WitnessSymmetry.not_theorem318_counts`, `ES2022.WitnessSymmetry.not_theorem6410_counts`; the classes, `Examples.WitnessSymmetryBySymbols.direct_maximal`, `Examples.WitnessSymmetryBySymbols.staged_maximal`, `Examples.WitnessSymmetryBySymbols.expand_not_injective`

### F18

The two witnesses of staging by symbols as failures of ES2022's Lemma 3.17 and of the thesis's Lemma 64.9 with their second plain programme empty (the table of the companion note): instantiation on sets and on counts, witness symmetry on counts.

*Lean:* Instantiation: `ES2022.ColourBracketing.not_lemma317`, `ES2022.ColourBracketing.not_lemma649`. Witness symmetry: `ES2022.WitnessSymmetry.not_lemma317_counts`, `ES2022.WitnessSymmetry.not_lemma649_counts`

### F19

ES2022's Lemma 5.2 (the table of the companion note): the four witnesses of the table's row that Lean proves, in its order, and a fifth that the table does not list, $K + G$ against $[\mathrm{e}^-]$, for $\perp^1$ on sets and on counts. That $\perp^1$ and $\perp^{\mathrm{fin}}$ do not separate the two-symbol witness on sets, the table's "alone", is by hand (the companion note, section "The sources' statements that fail as printed", *Two claims of the table by hand*).

*Lean:* $[\mathrm{c}^+] + [\mathrm{c}^-]$ against $[\mathrm{c}^-]$: `ES2022.Consumption.not_lemma52_one_entries`, `ES2022.Consumption.not_lemma52_roots_entries`. $[\mathrm{c}^+, \mathrm{d}^+] + [\mathrm{c}^-]$ against $[\mathrm{c}^-, \mathrm{d}^-]$: `ES2022.TwoColours.not_lemma52_roots_entries`, `ES2022.TwoColours.not_lemma52_one_counts`, `ES2022.TwoColours.not_lemma52_fin_counts`. $K + [\mathrm{d}]$ against $[\mathrm{e}^-]$: `ES2022.DropOutUncoloured.not_lemma52_one`, `ES2022.DropOutUncoloured.not_lemma52_roots`. $G + K$ against $[\mathrm{b}^-, \mathrm{b'}^-, \mathrm{e}^-]$: `ES2022.DropOutCycles.not_lemma52_fin`. The fifth witness: `ES2022.DropOut.not_lemma52_one`

### F20

ES2022's Lemma 5.12, which has no premise (the table of the companion note): a pair $(P, Q)$ that refutes Lemma 5.2 refutes Lemma 5.12 through the biorthogonally closed set $\{Q\}^{\perp}$. One general lemma, with an instance for each failure of Lemma 5.2 in [F19](#f19).

*Lean:* `ES2022.not_lemma512`; the instances, `ES2022.Consumption.not_lemma512_one_entries`, `ES2022.Consumption.not_lemma512_roots_entries`, `ES2022.TwoColours.not_lemma512_roots_entries`, `ES2022.TwoColours.not_lemma512_one_counts`, `ES2022.TwoColours.not_lemma512_fin_counts`, `ES2022.DropOut.not_lemma512_one`, `ES2022.DropOutUncoloured.not_lemma512_one`, `ES2022.DropOutUncoloured.not_lemma512_roots`, `ES2022.DropOutCycles.not_lemma512_fin`

### F21

The consumption triple $([\mathrm{c}^+], [\mathrm{c}^-], [\mathrm{c}^-])$ as a failure of associativity, ES2022's Theorem 5.20, on sets and on counts (the table of the companion note).

*Lean:* `ES2022.Consumption.not_theorem520`

### F22

The same triple as a failure of ES2022's Theorem 5.21 for $\perp^1$ on sets (the table of the companion note). The theorem fails for $\perp^{\mathrm{roots}}$ on sets too, since this instance of it is an instance of Corollary 5.22, which fails there ([F24](#f24)); only that identification is by hand (the companion note, section "The sources' statements that fail as printed", *Two claims of the table by hand*).

*Lean:* `ES2022.Consumption.not_theorem521_one_entries`

### F23

The drop-out triples $([\mathrm{e}^-], K, G)$ for $\perp^1$, $([\mathrm{e}^-], K, [\mathrm{d}])$ for $\perp^{\mathrm{roots}}$ and $(J, K, \mathbf{0})$ for $\perp^{\mathrm{fin}}$, with $J = [\mathrm{a}^+, \mathrm{a}^-, \mathrm{e}^-]$, as failures of ES2022's Theorem 5.21 and of the thesis's section 69.44, on sets and on counts (the table of the companion note; the companion note, section "The sources' statements that fail as printed", *Two witnesses in words*). Their third parties are empty or link nothing outside themselves, so the premises hold ([F26](#f26)).

*Lean:* $\perp^1$: `ES2022.DropOut.not_theorem521_one`, `ES2022.DropOut.not_theorem6944_one`. $\perp^{\mathrm{roots}}$: `ES2022.DropOutUncoloured.not_theorem521_roots`, `ES2022.DropOutUncoloured.not_theorem6944_roots`. $\perp^{\mathrm{fin}}$: `ES2022.DropOutCycles.not_theorem521_fin`, `ES2022.DropOutCycles.not_theorem6944_fin`

### F24

ES2022's Corollary 5.22, for its consumption witnesses (the table of the companion note): $([\mathrm{c}^+], [\mathrm{c}^-], [\mathrm{c}^-])$, for $\perp^1$ and $\perp^{\mathrm{roots}}$ on sets, and $([\mathrm{c}^+, \mathrm{d}^+], [\mathrm{c}^-], [\mathrm{c}^-, \mathrm{d}^-])$, for $\perp^{\mathrm{roots}}$ on sets and for $\perp^1$ and $\perp^{\mathrm{fin}}$ on counts. That $\perp^1$ and $\perp^{\mathrm{fin}}$ do not separate the second triple on sets is by hand (the companion note, section "The sources' statements that fail as printed", *Two claims of the table by hand*).

*Lean:* `ES2022.Consumption.not_corollary522_one_entries`, `ES2022.Consumption.not_corollary522_roots_entries`, `ES2022.TwoColours.not_corollary522_roots_entries`, `ES2022.TwoColours.not_corollary522_one_counts`, `ES2022.TwoColours.not_corollary522_fin_counts`

### F25

The thesis's section 69.46 for the two consumption triples (the table of the companion note), with its premise read over the sum of the last two plain programmes of the triple, $\Phi_a \uplus \Phi_b$ in the thesis's notation, and proved ([F27](#f27)). The one-symbol triple separates the two sides only on sets, which Lean proves too (`ES2022.Consumption.counts_iff`); since the thesis counts classes, in its reading the failure rests on the two-symbol triple, for $\perp^1$ and $\perp^{\mathrm{fin}}$ on counts.

*Lean:* `ES2022.Consumption.not_corollary6946_one_entries`, `ES2022.Consumption.not_corollary6946_roots_entries`, `ES2022.TwoColours.not_corollary6946_roots_entries`, `ES2022.TwoColours.not_corollary6946_one_counts`, `ES2022.TwoColours.not_corollary6946_fin_counts`

### F26

Lemma "A separated party" (companion note): when no literal of one of three plain programmes (ES2022's constellations), with its symbol in $A$, is complementary to a literal of the other two, the three share no variable, in the sense of ES2022's Definition 3.15, and no ray (an expression), in that of the thesis's section 64.7, both read with walks; and the third parties of the triples of [F23](#f23) are of this kind. That paths and single links, which are walks, give the same conclusion is by hand.

*Lean:* `ES2022.Separated`, `ES2022.noSharedVariables$_3$_of_separated`, `ES2022.noSharedRays$_3$_of_separated`, `ES2022.separated_of_isolated`; the third parties, `ES2022.DropOut.separated_G`, `ES2022.DropOutUncoloured.separated_D`, `ES2022.DropOutCycles.separated_empty`

### F27

Lemma "No link across" (companion note): when no literal of $P$ with its symbol in $A$ is complementary to a literal of $Q$, the two share no variable, in the sense of ES2022's Definition 3.15, and no ray, in that of the thesis's section 64.7 read over $P + Q$, both read with walks. This gives the two-party premise of the thesis's section 69.46 for the two consumption triples of [F25](#f25).

*Lean:* `ES2022.NoLinkAcross`, `ES2022.NoLinkAcross.noSharedVariables`, `ES2022.NoLinkAcross.noSharedRays`, `ES2022.noLinkAcross_of_isolated`; the two triples, `ES2022.Consumption.noSharedRays_minusMinus`, `ES2022.TwoColours.noSharedRays_ab`

### F28

Remark "The library's hypotheses" (supplement): under semantic separation and normalisation for each order of the stages, staging by symbols gives the same plain residuals as the execution on $A \cup B$, in either order; the two hypotheses imply the condition of Proposition "Staging by symbols", and the converse fails. In Lean, $A$ and $B$ need not be disjoint. Lean also proves Proposition "Staging by symbols", under its conditions and for any two sets of symbols (below, *Declarations cited outside the items*).

*Lean:* `Staging.sameResolvents_confluence`, `Staging.sameResolvents_stages_comm`, under `Staging.OnlyRenames` and `Staging.EveryClauseInClass`; they give the condition of Proposition "Staging by symbols", `Staging.keepsPartnersInResolvents_of_onlyRenames`; the converse fails, `Examples.OnlyRenames.not_onlyRenames`, `Examples.OnlyRenames.sameResolvents_twoStages_example`

### F29

Remark "A second programme next to the first stage" (supplement), a second programme next to the first stage: when no literal of $Q$ has its symbol in $A$, under semantic separation and normalisation for the execution of $P$ on $A$,

$$\operatorname{Res}\bigl(r((Q + r(P_A))_{A \cup B})\bigr) = \operatorname{Res}\bigl(r((Q + P)_{A \cup B})\bigr),$$

under structural maximality, and also with the second stage on $B$ alone. This has the shape of ES2022's Lemma 3.17, with the first stage on $A$, and holds on sets. Lean derives it from forms of *separated*, *keeps partners* and *finds partners* for a second stage on more symbols. By hand are the remark's consequence $\operatorname{Res}(\operatorname{St}) = \operatorname{Res}(\operatorname{Dir})$, when every literal of $P$ with a partner in $P$ has its symbol in a set that no literal of $Q$ has, and Proposition "Redundancy under the library's hypotheses", which recovers the result from Proposition "Executing part of a plain programme".

*Lean:* `Staging.sameResolvents_preExecution`, `Staging.sameResolvents_preExecution_second`

### F30

Remark "Located linear programmes" (supplement), and linearity in Section "Stellar resolution and structural maximality": for three plain programmes whose sum is located linear on $A$, associativity on sets and, when the sum has finitely many classes, on counts, and the trefoil property and the adjunction for $\perp^{\mathrm{fin}}$ and $\perp^1$, on sets and on counts, derived from Corollary "Plain staging under structural maximality". A triple with a variable meets every hypothesis. The located forms of [F28](#f28) and [F29](#f29) are not stated.

*Lean:* `LocatedLinear`, `LocatedLinear.conditionsHold`, `LocatedLinear.bracketing`, `Staging.sameResolvents_bracketings_of_locatedLinear`, `Staging.sameCounts_bracketings_of_locatedLinear`; the trefoil property and the adjunction, `Orthogonal.trefoil_finiteResolvents_of_locatedLinear`, `Orthogonal.trefoil_oneResolvent_of_locatedLinear`, `Orthogonal.trefoil_finiteClasses_of_locatedLinear`, `Orthogonal.trefoil_oneClass_of_locatedLinear`, `Orthogonal.adjunction_finiteResolvents_of_locatedLinear`, `Orthogonal.adjunction_oneResolvent_of_locatedLinear`, `Orthogonal.adjunction_finiteClasses_of_locatedLinear`, `Orthogonal.adjunction_oneClass_of_locatedLinear`; the triple, `Examples.LocatedLinear.triple`

### F31

Fact "Complementarity descends from instances": complementarity descends from instances, so a value is complementary to no more literals than the literal it comes from. Corollary "Residuals never link", the lifts of Appendix "Expansion and collapse" (supplement) and the proofs on the limits of plain representations (Section "Limits of plain representations") use it.

*Lean:* `Literal.Complementary.of_subst`; in ES2022's words, `ES2022.Dual.of_subst`

### F32

Fact "Structural maximality is maximality": for a plain programme $P$, a connected interaction admissible on $A$ is complete on $A$ relative to $\operatorname{ob}(P)$ exactly when no connected interaction admissible on $A$ extends it strictly. The fact needs connectedness (Appendix "Structural maximality is maximality" (supplement)); the library's admissibility includes it, with nonemptiness. So structural maximality is ES2022's saturation (the companion note, section "ES2022's definitions", *Saturation and execution*).

*Lean:* `Interaction.complete_maximal_iff`; in ES2022's words, `ES2022.Diagram.saturated_iff_not_linkable`, `ES2022.Diagram.saturated_iff_complete`, `ES2022.Diagram.saturated_iff_not_strictlyExtends`

### F33

Fact "Staged unification", staged unification, both items. Section "Plain residuals and their limits" and the supplement use it to solve an interaction one block at a time and to cut a unifier into blocks. In Lean, sets of equations are lists, and union is concatenation.

*Lean:* `FiniteUnification.Principal.factor_append` (item 1), `FiniteUnification.Principal.compose_append`, `FiniteUnification.Principal.solvable_append_iff` (item 2)

### F34

Fact "Covers": an accepted interaction with a link on a cycle has accepted covers of every degree, pairwise not isomorphic, so the execution has infinitely many classes; when the execution is finite, every class is a tree, with no loop and no parallel links. Lean proves it for plain programmes, every completion and every set of symbols, reading a link on a cycle as a link that is not a bridge.

*Lean:* `Execution.not_finiteClasses_of_not_isBridge`, `Execution.isTree_of_finiteClasses`, `Execution.isTree_rep_of_finiteClasses`, `Interaction.cover_not_isomorphic`, `Interaction.Accepted.cover`, `Interaction.not_isBridge_iff`; no loop and no parallel links, `Interaction.IsTree.not_loop`, `Interaction.IsTree.not_parallel`

### F35

Lemma "A stuck list", a stuck clause, behind drop-out: under either completion, when $K = [\mathrm{c}^-, \mathrm{c}^+, \mathrm{c}^+, \mathrm{e}^+]$ is the only clause with a literal whose symbol is $\mathrm{c}$, no accepted interaction has an instance of $K$. Lean proves it for any arguments of the literals of $K$, and in general: a clause whose literals with a symbol $f$ are not equally many with each sign, when it is the only clause with such literals, lies in no admissible complete interaction whose completion requires them.

*Lean:* `Interaction.stuckClause_not_mem_instances_maximal`, `Interaction.stuckClause_not_mem_instances_closed`; in general, `Interaction.not_mem_instances_of_countLiterals_ne`

### F36

Lemmas "Plain expansion" (supplement) and "Plain collapse" (supplement), plain expansion and plain collapse, and Corollary "Direction of failure", the direction of failure, which follows from them. Lean proves the lemmas as stated, and more generally: with a first stage given by any interactions admissible on $A$ in place of the representatives $\delta_\kappa$ (below, *any representatives*); items 1 and 2 of Lemma "Plain expansion" (supplement) and items 2 and 3 of Lemma "Plain collapse" (supplement) for every completion; and, under completeness, that expansions are complete, with no condition, and that blocks are, when the symbols executed first are private (*private*), as staging under completeness uses (Theorem "Plain staging under completeness").

*Lean:* Lemma "Plain expansion" (supplement): `Staging.admissible_expand`, `Staging.solvable_expand_iff`, `Staging.variant_resolvent_expand`, `Staging.expand_spec`, `Staging.Isomorphic.expand`, `Staging.complete_expand_maximal`, `Staging.complete_expand_closed`, combined in `Staging.accepted_expand_maximal`, `Staging.accepted_expand_closed`. Lemma "Plain collapse" (supplement), item 1: `Staging.admissible_blockOf`, `Staging.solvable_blockOf`, `Staging.complete_blockOf_maximal`, `Staging.complete_blockOf_closed`; items 2 and 3: `Staging.Contraction.admissible`, `Staging.Contraction.solvable`, `Staging.Contraction.resolvent_variant`, `Staging.Contraction.iso`, `Staging.Contraction.complete`; collapses exist, `Staging.Contraction.nonempty`, `Staging.exists_class_of_blocks`. Corollary "Direction of failure": `Staging.not_separated_of_direct_only`, `Staging.not_keepsPartners_or_not_findsPartners_of_staged_only`, from `Staging.exists_staged_of_separated`, `Staging.exists_direct_of_keepsPartners`

### F37

Theorem "Expansion is a surjection": under *separated*, *keeps partners* and *finds partners*, expansion is a surjection from the staged classes onto the direct classes that keeps plain residuals up to variants, and under *rigid* a bijection; injectivity needs no *separated*. Lean also proves it under completeness, with *private* in place of the three conditions, as Theorem "Plain staging under completeness" and the companion note, section "The sources' statements that fail as printed", *Maestracci's staging laws*, use, and for any representatives ([F36](#f36)).

*Lean:* Structural maximality: `Staging.expandMaximal`, `Staging.resolvent_expandMaximal`, `Staging.expandMaximal_surjective`. Completeness: `Staging.expandClosed`, `Staging.resolvent_expandClosed`, `Staging.expandClosed_surjective`. Any representatives: `Staging.expandClass`, `Staging.resolvent_expandClass`, `Staging.expandClass_surjective`. Under *rigid*: `Staging.expandMaximal_bijective`, `Staging.expandClosed_bijective`, `Staging.expandClass_injective`; injectivity without *separated*, `Staging.expandMaximal_injective`, `Staging.expandClosed_injective`

### F38

Corollary "Plain staging under structural maximality": under *separated*, *keeps partners* and *finds partners*, $\operatorname{Res}(\operatorname{St}) = \operatorname{Res}(\operatorname{Dir})$, and $|\operatorname{St}(C)| \ge |\operatorname{Dir}(C)|$ for every configuration $C$, through a surjection $\operatorname{St}(C) \to \operatorname{Dir}(C)$ and an injection back; with *rigid*, $\#(\operatorname{St}) = \#(\operatorname{Dir})$. Lean also proves their forms under completeness, with *private*; Theorem "Plain staging under completeness" uses them for staging by parts, on sets and, with *rigid*, on counts.

*Lean:* Items 1 and 2: `Staging.sameResolvents_maximal`, `Staging.exists_surjective_with_maximal`, `Staging.exists_injective_with_maximal`, `Staging.exactlyWith_le_maximal`, and their `_closed` forms. Item 3: `Staging.sameCounts_maximal`, `Staging.exists_bijective_with_maximal`, `Staging.sameCounts_closed`

### F39

Proposition "Counts, hypothesis by hypothesis": under *separated*, an injection $\operatorname{Dir}(C) \to \operatorname{St}(C)$ by collapse; under *keeps partners* and *finds partners*, the fibres of expansion, finitely many classes of reattachments, so that expansion is injective at a staged class exactly when $\textsf{rigid}^{\mathrm{exact}}$ holds there; and the direction in which the counts fail. Lean states item 3 with the absence of an injection, which a strict inequality implies, and proves item 2 under completeness too, as the companion note, section "The sources' statements that fail as printed", *Maestracci's staging laws*, uses.

*Lean:* Item 1: `Staging.contractMaximal`, `Staging.contractRep`, `Staging.contractMaximal_injective`, `Staging.exists_injective_contract_maximal`, `Staging.exactlyWith_le_separated`. Item 2: `Staging.expandMaximal_eq_iff`, `Staging.exists_list_of_expandMaximal_eq`, `Staging.expandMaximal_injectiveAt_iff`, `Staging.exists_injective_expand_maximal`, `Staging.exactlyWith_le_expand_maximal`, `Staging.RigidAt.of_rigid`, `Staging.expandMaximal_injective`, and their `_closed` forms; for any representatives, `Staging.expandClass_eq_iff`, `Staging.exists_list_of_expandClass_eq`, `Staging.expandClass_injectiveAt_iff`, `Staging.expandClass_injective_of_rigidAt`, `Staging.accepted_reattach`, `Staging.isomorphic_expand_reattach`. Item 3: `Staging.not_separated_of_count`, `Staging.count_failure_maximal`

### F40

the rigidity lemma (`lem:rigidity`): every automorphism of an admissible interaction that is a tree fixes every instance, with neither solvability nor a completion assumed. Proposition "Rigidity from finiteness" rests on it, and the proof of Theorem "Forgetting the groups"(3) reads its argument on labels.

*Lean:* `Interaction.Iso.toFun_eq_self_of_isTree`, `Interaction.Iso.exists_fixed_of_isTree`

### F41

Proposition "Rigidity from finiteness", rigidity from finiteness, in both cases: the first for any completion of either stage, the second under *keeps partners* and *finds partners* for structural maximality, and with no condition under completeness.

*Lean:* `Staging.Rigid.of_finiteClasses`, `Staging.Rigid.of_finiteClasses_direct_maximal`, `Staging.Rigid.of_finiteClasses_direct_closed`; for any representatives, `Staging.Rigid.of_finiteClasses_direct`, `Staging.Rigid.of_isTree`, `Staging.isTree_of_isTree_expand`

### F42

Corollary "The finite case", the finite case, as a bijection $\operatorname{St}(C) \to \operatorname{Dir}(C)$ for every configuration $C$, and under completeness with *private*. Under *separated*, *keeps partners* and *finds partners*, the staged execution is finite exactly when the direct one is, and expansion is then a bijection; the text after the corollary uses both.

*Lean:* `Staging.sameCounts_maximal_of_finiteClasses`, `Staging.exists_bijective_with_maximal_of_finiteClasses`, and their `_closed` forms; finite together, `Staging.finiteClasses_iff_maximal`; expansion a bijection, `Staging.bijective_of_finiteClasses_maximal`, `Staging.bijective_of_finiteClasses_closed`

### F43

Proposition `prop:instantiation` (supplement): *separated*, *in pieces* and *keeps each partner* imply *keeps partners* and *finds partners*; *keeps each partner* alone gives *keeps partners*.

*Lean:* `Staging.keepsPartners_findsPartners_of_keepsEachPartner`, `Staging.KeepsEachPartner.keepsPartners`, `Staging.KeepsEachPartner.findsPartners`

### F44

Proposition `prop:hbr` (supplement) and Corollary "The ground case", the ground case: *variables separated* implies *keeps each partner*, which holds trivially when $P$ has no variables; for such $P$, under *separated* and *in pieces*, $\operatorname{Res}(\operatorname{St}) = \operatorname{Res}(\operatorname{Dir})$, and $\#(\operatorname{St}) = \#(\operatorname{Dir})$ when the first stage or the direct execution is finite, which gives associativity up to presentation, read as the same counts of the two staged executions. On sets, *separated*, *in pieces* and *variables separated* suffice, without groundness. The example after the corollary, with $\mathrm{e}^+(y)$, is computed by hand.

*Lean:* `Staging.VariablesSeparated.keepsEachPartner`, `Staging.Ground.variablesSeparated`, `Staging.Ground.keepsEachPartner`, `Staging.Ground.keepsPartners_findsPartners`, `FiniteUnification.Principal.undo_unused`. Corollary "The ground case": `Staging.Ground.sameResolvents`, `Staging.Ground.sameCounts`, `Staging.Ground.sameCounts_bracketings`; on sets without groundness, `Staging.VariablesSeparated.sameResolvents`

### F45

Proposition `prop:embedding`, plain programmes as programmes, and its agreement with the library. The library defines the execution of plain programmes separately, `Execution`, with the completion as a parameter, and proves that it agrees with the execution of a plain programme $P$ read as a programme by `Programme.embed`: an interaction is accepted on $B$ in the second exactly when it is accepted on $B$ for structural maximality in the first; the classes correspond through the same representatives, with plain residuals that are variants; the labels of the residuals are the expressions of $P$ and their values the plain residual; and the same holds for sums. Lean states it as an equivalence of acceptance and a correspondence of classes. Proposition "Executing private symbols" uses it to identify the labelled lists of $P_H$.

*Lean:* `Programme.embedding`, `Programme.embedding_union`, `Programme.accepted_embed`, `Programme.complete_embed`, `Programme.embedClass`, `Programme.embedClassInv`, `Programme.embedClassInv_embedClass`, `Programme.embedClass_embedClassInv`, `Programme.resolvent_embedClass`, `Programme.residual_embed_values`, `Programme.residual_embed_labels`, `Programme.embed_union`

### F46

Theorem "Forgetting the groups", forgetting the groups, for programmes whose groups are trivial and for $A \subseteq B$, so that $A \cup B = B$. The programme $Y^\flat$ is `X.hide A`, and the comparison $q$ is `Programme.expansionClass`. Lean proves (1): $q$ is onto, keeps residuals up to variants, and maps the staged classes over each plain residual onto the direct ones; it states the equality of the sets of residuals on plain residuals, and the equality on residuals follows from the first two facts; this is Corollary "Staging on sets"(1) for $A \subseteq B$, which [F49](#f49) gives on residuals for every $A$ and $B$. Of (2), the core proves the fibres, as the classes of the reattachments, and their finiteness; that $q$ is injective at a class exactly when $\textsf{rigid}^{\mathrm{exact}}$ holds there; that, when the counts of plain residuals agree, $q$ is injective over each plain residual with finitely many direct classes; and that these counts agree when $q$ is injective over every plain residual. The package proves the rest of (2), the counts with the cardinal arithmetic of the proof, for every reading of residuals that does not separate variants, and refined by degree (*Counts*, in the package section below). Of (3), the core proves the sufficiency of $\textsf{rigid}_{\mathrm{pub}}(A, B)$, the tree and finite cases, and its necessity: $\textsf{rigid}_{\mathrm{pub}}(A, B)$ holds exactly when $q$ is injective for every $W$ free of $A$, and the plain programmes $W$ free of $A$, read by `Programme.embed`, suffice. Where it fails, an automorphism of a representative $\delta_\kappa$ moves an unlinked occurrence whose label has its symbol in $B \setminus A$; the probe of the proof, `Programme.probe`, has one clause $[\operatorname{opp}(e_t)]$ for each unlinked occurrence $t$ of $\delta_\kappa$ whose label has its symbol in $B \setminus A$, with $e_t$ its value; it caps a residual instance of $\kappa$, the capped interaction is accepted on $B$, and $\textsf{rigid}^{\mathrm{exact}}$ fails there, so $q$ is not injective at its class. From these, the package proves the theorem for every $A$ and $B$ (*Every $A$ and $B$*, in the package section below). By hand are the theorem for programmes with groups, and Remark `rem:rig-not-necessary`, which shows that $\textsf{rigid}_{\mathrm{pub}}(A, B)$ is not necessary for the same counts. Corollaries "Staging on sets"(2) and (3) and `cor:modules-counts` are instances of the theorem, with $X = P$, $A = H$, $B = \mathcal{S}$ and $W = T$, read through Proposition `prop:embedding` ([F45](#f45)). For plain contexts, Lean states Corollary "Staging on sets"(2) on plain residuals, and Corollary `cor:modules-counts`(1) on the counts of plain residuals under $\textsf{rigid}_{\mathrm{pub}}(H, \mathcal{S})$, as the declarations of [F50](#f50) with $\mathcal{S}$ as their $A$ and $H$ as their $B$; otherwise the combination is by hand, and the statements on counts are in Lean or by hand as the parts of (2) and (3) that they use are.

*Lean:* (1): `Programme.expansionClass`, `Programme.expansionClass_surjective`, `Programme.expansionClass_surjective_withResolvent`, `Programme.residual_expansionClass`, `Programme.hiding_resolventsAgree`, `Programme.hiding_sameClauses`. (2), in part: `Programme.expansionClass_eq_iff`, `Programme.exists_list_of_expansionClass_eq`, `Programme.expansionClass_injectiveAt_iff`, `Programme.injectiveOn_of_countsAgree`, `Programme.countsAgree_of_injectiveOn`. (3): `Programme.RigidPub`, `Programme.rigidAt_of_rigidPub`, `Programme.expansionClass_injective_of_rigidPub`, `Programme.hiding_sameCounts_of_rigidPub`, `Programme.rigidPub_of_isTree`, `Programme.rigidPub_of_finiteClasses`, `Programme.expansionClass_injective_of_isTree`, `Programme.expansionClass_injective_of_finiteClasses`, and the necessity, `Programme.rigidPub_iff`, `Programme.rigidPub_iff_embed`, with the probe, `Programme.probe`, `Interaction.probed`, `Programme.accepted_probed`, `Programme.probeInteraction`, `Programme.not_rigidAt_probeInteraction`, `Programme.not_injective_expansionClass_probe`

### F47

Theorem "The algebra of execution"(ii), congruence, and its form with the groups forgotten, Corollary `cor:forgetting-laws`(ii), for programmes whose groups are trivial and the contextual equivalences of the library, which compare plain residuals: if $X$ and $Z$ are equivalent for $H$, then so are $X + V$ and $Z + V$, for $V$ free of $H$, and $(X_A)^\flat$ and $(Z_A)^\flat$ are equivalent for $H \cup A$, for every $A$; on counts, the latter under $\textsf{rigid}_{\mathrm{pub}}(A, \mathcal{S})$ for $X$ and for $Z$. Lean states the congruence for execution on any set of symbols, and on one symbol. The text after Theorem "The algebra of execution" uses it on sets. The contexts of the library are programmes whose groups are trivial, indexed by any type of the universe of the programmes' index types.

*Lean:* On plain residuals, a coarser relation than the paper's, which keeps labels (see the glossary). For execution: `Programme.ContextEquivE.hide`, `Programme.ContextEquivE.hide_symbol`; on counts, under $\textsf{rigid}_{\mathrm{pub}}(A, \mathcal{S})$, `Programme.ContextEquivN.hide`, `Programme.ContextEquivN.hide_symbol`. For sums: `Programme.ContextEquivE.union`, `Programme.ContextEquivN.union`

### F48

Example "Labels and requirements at work"(1), labels at work: against $T$, the only class is that of $[\mathrm{d}]$; with the label forgotten, as in plain staging, the clause $[\mathrm{e}^+(\mathrm{a})]$ alone is accepted; and $r((P + T)_{\mathcal{S}}) = [\mathrm{d}]$, for the plain programmes of [F12](#f12). Lean takes $(P_{\mathrm{c}})^\flat$ with its requirement pruned to the one that $\{\mathrm{e}^+(x)\}$ presents, the form of `Programme.ofModule`: the labelled list $[(\mathrm{e}^+(\mathrm{a}) \mid \mathrm{e}^+(x))]$, with the requirement that its label and the public literal $\mathrm{e}^+(x)$ of $P$ present (`Programme.presented`). The requirement of $P_{\mathrm{c}}$, the one that the expressions of $P$ present, also contains the literals on $\mathrm{c}$ that $\mathrm{c}^-(x)$ and $\mathrm{c}^+(\mathrm{a})$ require, which are not labels (Proposition "Executing private symbols"), so it may be pruned (Lemma "Pruning"). Lean gives this programme, `LabelsAtWork.hidden`, as the example computes it by hand, and does not compute it from $P$; that computation, the pruning, and item 2 of the example are by hand.

*Lean:* `LabelsAtWork.class_eq_dClass`, `LabelsAtWork.residual_dClass`, `LabelsAtWork.accepted_iff`; with the label forgotten, `LabelsAtWork.plain_value_accepted`. The plain execution: `Examples.Eligibility.direct_maximal`, `Examples.Eligibility.resolvent_direct_d`

### F49

Executing twice, with the groups forgotten, for programmes whose groups are trivial. Against every context $W$ free of $A \cup B$,

$$\operatorname{Res}\bigl(r((W + (((X_A)^\flat)_B)^\flat)_{\mathcal{S}})\bigr) = \operatorname{Res}\bigl(r((W + (X_{A \cup B})^\flat)_{\mathcal{S}})\bigr),$$

so $(((X_A)^\flat)_B)^\flat$ and $(X_{A \cup B})^\flat$ are related by $\simeq^{A \cup B}_{\mathrm{set}}$ read on plain residuals, as the text after Theorem "The algebra of execution" states. The programmes themselves are compared in Corollary `cor:forgetting-laws`(i) and, with the groups forgotten, Theorem "The algebra of execution"(iii): $(((X_A)^\flat)_B)^\flat$, $(X_{A \cup B})^\flat$ and $(((X_B)^\flat)_A)^\flat$ are related by $\approx_{\mathrm{set}}$, and the first two by $\approx_{\#}$ under $\textsf{rigid}_{\mathrm{pub}}(A, B)$ for $X$. Next to a context $W$ free of $A$, $(((X_A)^\flat + W)_B)^\flat \approx_{\mathrm{set}} ((X + W)_{A \cup B})^\flat$, which gives Corollary "Staging on sets"(1) for every $A$ and $B$. Lean proves these relations in a finer reading, which keeps labels and asks for equal requirements, with no expression removed. Theorem "The algebra of execution"(vi), with the groups forgotten, is their instance with $X = P$, $A = H$ and $B = \{f\}$, on counts under $\textsf{rigid}_{\mathrm{pub}}(H, \{f\})$ for $P$; only its description of the requirement after pruning (Lemma "The requirement after execution") is by hand. In Lean, as in the text, $A$ and $B$ need not be disjoint.

*Lean:* Against contexts: `Programme.hide_hide_resolventsAgree`, `Programme.hide_hide_contextEquivE`. The programmes compared: `Programme.hide_hide_sameClauses`, in the other order `Programme.hide_or_sameClauses_hide_hide`, under $\textsf{rigid}_{\mathrm{pub}}(A, B)$ `Programme.hide_hide_sameCounts`; next to a context, `Programme.hide_union_hide_sameClauses`

### F50

Proposition "Executing part of a plain programme", executing part of a plain programme, with the groups forgotten: when no literal of $Q$ has its symbol in $B$,

$$\operatorname{Res}\bigl(r(((P_B)^\flat + Q)_{A \cup B})\bigr) = \operatorname{Res}\bigl(r((P + Q)_{A \cup B})\bigr),$$

and under $\textsf{rigid}_{\mathrm{pub}}(B, A \cup B)$ for $P$ the counts of plain residuals agree, with a bijection of classes over each plain residual; they agree too when the comparison $q$ is injective. The direct side is the library's execution of the plain programme $Q + P$, read through Proposition `prop:embedding` (`Programme.embed_union_sameCounts`). The proposition states the equality of residuals and of counts on residuals, which its proof derives from Theorem "Forgetting the groups"(1) and (3); Lean states them on plain residuals. The equivalence with the groups kept is by hand. In Lean, as in the proposition, $A$ and $B$ need not be disjoint.

*Lean:* `Programme.hide_embed_sameClauses`, `Programme.embed_union_sameCounts`; on counts, `Programme.hide_embed_sameCounts_of_injective`, `Programme.hide_embed_sameCounts_of_rigidPub`, `Programme.hide_embed_bijective_withResolvent`

### C1

Where information is lost, under each completion (Section "Plain residuals and their limits", Table `tab:mechanisms`). The two completions of Definition "The two completions", with Fact "Structural maximality is maximality" ([F32](#f32)). Under completeness staging adds no plain residual, with no premise (Proposition "Plain staging adds no plain residual"). Competition remains under completeness, on counts and on sets, since for the programmes of Example "Competition" the two completions accept the same interactions. Lost eligibility belongs to structural maximality: under it the instantiation, consumption and drop-out examples add plain residuals (Example "Lost eligibility"), while under completeness the instantiation example has the one class with plain residual $[\mathrm{d}]$ on both sides, the consumption example keeps only competition, with the same plain residuals and not the same counts, and the drop-out example gives $G$ on both sides, on sets and on counts, while on all symbols neither side has a class. Stranding is completeness's own loss (Example "Stranding"): with $[\mathrm{c}^+]$ executed first and $[\mathrm{c}^-]$ the rest, the staged execution has no class under completeness and the direct one has one, while under structural maximality both have the one class $[\mathrm{c}^-] \overset{\mathrm{c}}{\text{---}} [\mathrm{c}^+]$.

*Lean:* The completions: `Completion`, `Completion.Requires`, `Interaction.Complete`, `Interaction.complete_maximal_iff`. No plain residual added under completeness: `Staging.exists_variant_direct_closed`. Competition under completeness: `Examples.maximal_iff_closed`, `Examples.Competition.OnSets.closed_not_sameResolvents`, `Examples.Competition.OnCounts.closed_not_sameCounts`. Instantiation: `Examples.Eligibility.direct_maximal` and `Examples.Eligibility.staged_maximal` differ, `Examples.Eligibility.direct_closed` and `Examples.Eligibility.staged_closed` agree. Consumption: `Examples.Consumed.not_sameResolvents`; under completeness, `Examples.Consumed.closed_sameResolvents`, `Examples.Consumed.closed_not_sameCounts`. Drop-out: `Examples.DropOut.not_sameResolvents`; under completeness, `Examples.DropOut.closed_sameResolvents`, `Examples.DropOut.closed_sameCounts`, and on all symbols `Examples.DropOut.allClosed_sameCounts`. Stranding: `Examples.Stranding.closed_not_sameResolvents`, against `Examples.Stranding.maximal_sameResolvents` and `Examples.Stranding.maximal_sameCounts`

### C2

Theorem "Plain staging under completeness", staging under completeness: by symbols, the same plain residuals with no premise, for any two sets of symbols, and the same counts under rigidity; by parts, the same plain residuals when the symbols executed first are private to their part (*private*), and with *rigid* the same counts ([F38](#f38)). On sets these are Maestracci's two staging laws, the second under a premise stronger than his (the companion note, section "The sources' statements that fail as printed", *Maestracci's staging laws*); Proposition "Executing part of a plain programme" is their counterpart under structural maximality.

*Lean:* `Staging.sameResolvents_twoStages_closed`, and on counts under rigidity `Staging.sameCounts_twoStages_closed`, with `Staging.RigidSecondStage`; `Staging.sameResolvents_closed`, under `Staging.Private`

### C3

Theorem "Counting under completeness" and Corollary "Tests under completeness", counting under completeness, under *private*: expansion maps the staged classes onto the direct ones, with finitely many over each; the two executions are finite together, and have exactly one class together; if either is finite, every accepted direct interaction is a tree and expansion is a bijection, and the counts also agree when the first stage is finite; so $\perp^{\mathrm{fin}}$ and $\perp^1$ are invariant under staging, on counts and on sets. That finitely many staged classes lie over each direct class follows from the fibres and the surjection; no single theorem states it.

*Lean:* `Staging.expandClosed_surjective`, `Staging.exists_list_of_expandClosed_eq`, `Staging.isTree_of_finiteClasses_closed`, `Staging.bijective_of_finiteClasses_closed`, `Staging.sameCounts_closed_of_finiteClasses`, `Staging.finiteClasses_iff_closed`, `Staging.oneClass_iff_closed`; the tests, `Orthogonal.finiteClasses_staged_iff_closed`, `Orthogonal.oneClass_staged_iff_closed`, `Orthogonal.finiteResolvents_staged_iff_closed`, `Orthogonal.oneResolvent_staged_iff_closed`

### C4

Example "roots under staging": under completeness, $\perp^{\mathrm{roots}}$ is not invariant under staging, on sets and on counts, even when the symbols executed first are private to their part (*private*); under structural maximality both sides fail. The terms are ground, so the roots as printed, with their variables as written, give the same verdicts.

*Lean:* `Examples.RootsStaging.direct_roots`, `Examples.RootsStaging.staged_oneClass`, `Examples.RootsStaging.staged_not_roots`, `Examples.RootsStaging.staged_not_rootsSets`; under structural maximality, `Examples.RootsStaging.Maximal.direct_not_roots`, `Examples.RootsStaging.Maximal.staged_not_roots`; with the roots as printed, `Examples.RootsStaging.direct_printedRoots`, `Examples.RootsStaging.staged_not_printedRoots`

### C5

Witness symmetry under completeness: one direct class and two staged ones with the same plain residual, in staging by parts with the first stage on $\{\mathrm{b}\}$ and the second on $\{\mathrm{b}, \mathrm{e}\}$ (Example "Witness symmetry"), and in staging by symbols on the witness of [F17](#f17), whose second stage repeats the symbol of the first. So *rigid* cannot be dropped from Theorem "Plain staging under completeness". the companion note, section "The sources' statements that fail as printed", *Maestracci's staging laws*, reads those laws on counts: for his second law Lean proves the counts of the text, and for his first the same failure on the witness of [F17](#f17) rather than on the text's plain programme. The order $\mathrm{e}$ then $\mathrm{b}$, and the identification of classes with his multisets, are by hand.

*Lean:* `Examples.WitnessSymmetry.direct_closed`, `Examples.WitnessSymmetry.staged_closed`, `Examples.WitnessSymmetryBySymbols.direct_closed`, `Examples.WitnessSymmetryBySymbols.staged_closed`

### C6

Remark "Where every literal has a partner": when every literal on $A$ of a plain programme has a partner in it, completeness and structural maximality on $A$ require the same literals and accept the same interactions, so $\perp^{\mathrm{fin}}$ and $\perp^1$ give the same verdicts under both. ES2022's proof structures of multiplicative linear logic, as plain programmes under test and as tests, are of this kind. ES2022's Theorem 4.31 itself is not rebuilt in Lean. Without the hypothesis, every interaction accepted under completeness is accepted under structural maximality.

*Lean:* `EveryLiteralHasPartner.accepted_iff`, `EveryLiteralHasPartner.complete_iff`, `EveryLiteralHasPartner.finiteClasses_iff`, `EveryLiteralHasPartner.oneClass_iff`; the proof structures, `ES2022.MLL.ProofStructure.everyLiteralHasPartner`, `ES2022.MLL.ProofStructure.accepted_iff`, `ES2022.MLL.ProofStructure.oneClass_iff`, `ES2022.MLL.ProofStructure.finiteClasses_iff`; without the hypothesis, `Interaction.accepted_maximal_of_closed`

## The package `Contraction`

The package proves, for programmes whose groups are trivial, the staging theorem for one execution with the groups of its classes kept, as an equivalence of groupoids, the counts of Theorem "Forgetting the groups", and the weights of Theorem "Weights", graded by degree, the last two also for every $A$ and $B$, with item (1) of Theorem "Weights" for $Y + W$. Throughout, $X$ and $W$ are programmes whose groups are trivial, $Y$ is the skeletal presentation of $X_A$ with its groups $\operatorname{Aut}(\delta_\kappa)$, whose isomorphisms of interactions are `Contraction.SymmetricIso`, and $Y^\flat$ is `X.hide A`. The interactions over $Y + W$ are those over $Y^\flat + W$, accepted under the same conditions (Corollary "One execution, with the groups of its classes"(3)); Lean states acceptance over $Y^\flat + W$. Each paragraph names the hypotheses of its declarations: $A \subseteq B$, or $W$ free of $A$, or both. The last two subsections are of another kind: they prove Theorems "Staging one configuration" and "Families" for every contraction system of Definition "Contraction systems" that satisfies the axioms they ask, (C1), (C2) and (C4) for the first, (C2), (C3) and (C4) for the second.

### Survivors never link

Corollary "Survivors never link"(4): when $W$ is free of $A$, an interaction over $Y + W$ is accepted on $A \cup B$ exactly when it is accepted on $B$. The core library gives items (2) and (3) in the form that $Y^\flat + W$ is well formed for $A$, and the change of the set of symbols for every programme well formed for $A$. The general statement, for programmes with groups, is by hand.

*Lean:* `Contraction.accepted_union_hide_or_iff`; in the core library, `Programme.labelsUnlinkable_hide`, `Programme.LabelsUnlinkable.union`, `Programme.accepted_or_iff`

### Decomposition

Lemma "Decomposition": for an interaction $\Gamma$ over $Y + W$ admissible on $B$, two instances of $\operatorname{Expand}(\Gamma)$ are joined by a path of links on $A$ between instances of $X$ exactly when they come from the same instance of $\Gamma$, so that the copy of each $\delta_v$ is one such set and each instance of $W$ is joined to no other; and, for $A \subseteq B$ and $W$ free of $A$, a link of $\operatorname{Expand}(\Gamma)$ joins two instances of $X$ on a symbol of $A$ exactly when its symbol is in $A$. Together these give the $A$-components of the lemma, for $A \subseteq B$. The general statement is by hand.

*Lean:* `Contraction.same_expand_hide_iff`, `Contraction.inner_expand_iff`

### Expansion, collapse and staging

Propositions "Expansion" and "Collapse" and Theorem "The staging theorem", on interactions and their isomorphisms. For $A \subseteq B$, the expansion of an interaction over $Y + W$ accepted on $B$ is an interaction over $X + W$ accepted on $B$, with a residual that is a variant of its own, by the core library; for every $A$ and $B$, when $W$ is free of $A$, the expansion is accepted on $A \cup B$. Expansion sends each isomorphism between two interactions over $Y + W$ accepted on $B$ to an isomorphism between their expansions, and keeps identities and composites, so it is a functor. For $A \subseteq B$, and for every $A$ and $B$ when $W$ is free of $A$, it is a bijection on each set of isomorphisms between two accepted interactions, so it is full and faithful. For $A \subseteq B$, isomorphic interactions over $Y + W$ have residuals that are variants, and, when $W$ is also free of $A$, every interaction over $X + W$ accepted on $B$ is isomorphic to an expansion, as collapse gives in Proposition "Collapse"(3). For every $A$ and $B$, with $W$ free of $A$, expansion induces a bijection of classes onto $\pi_0\mathcal{I}_{A \cup B}(X + W)$ that keeps residuals up to variants (*One execution*, below), so every interaction over $X + W$ accepted on $A \cup B$ is isomorphic to an expansion. Whenever $W$ is free of $A$, for every $A$ and $B$, these declarations give Theorem "The staging theorem" for programmes whose groups are trivial, read on the skeletal presentation $Y$, as an equivalence of groupoids, `Contraction.stagingEquivalence`, from `Contraction.StagedInteraction`, which is $\mathcal{I}_B(Y + W)$, to `Contraction.AcceptedInteraction`, which is $\mathcal{I}_{A \cup B}(X + W)$. Expansion is a fully faithful functor, `Contraction.expansionFunctor`. Collapse, `Contraction.collapse`, cuts an interaction over $X + W$ accepted on $A \cup B$ along its links on $A$ into blocks, with the core's `Staging.Contraction`, and sends each block to the class of $\mathcal{I}_A(X)$ that it represents, through a chosen isomorphism onto the representative (`Contraction.blockContraction`); it sends an isomorphism to the unique isomorphism whose expansion it is, read through these. The composites are isomorphic to the identities, `Contraction.collapseIso` and the unit of the equivalence. Expansion and collapse keep weights and degrees: the weight of an interaction is the product of the weights of its instances, its degree their sum, and a residual instance of a class $\kappa$ has the weight and the degree of $\delta_\kappa$. The text's collapse needs no choice, as there $X_A$ is the whole groupoid $\mathcal{I}_A(X)$; on the skeletal presentation the composites are isomorphic to the identities through the chosen isomorphisms, not by renamings of instances alone. By hand are the equivalence over $\mathcal{R}_c$ on isomorphisms (the library has no groupoid $\mathcal{R}_c$, and Lean compares the residuals of objects, up to variants), the consequences $(X_A)_B \simeq X_{A \cup B}$ and $X_\emptyset \simeq X$, programmes with groups, and the general form, (i) and (ii).

*Lean:* `Contraction.SymmetricIso.acceptedExpansion`, `Contraction.SymmetricIso.acceptedExpansion_refl`, `Contraction.SymmetricIso.acceptedExpansion_trans`, `Contraction.SymmetricIso.acceptedExpansion_bijective`, `Contraction.SymmetricIso.acceptedExpansion_bijective_of_avoids`, `Contraction.SymmetricIso.residual_variant`, `Contraction.exists_accepted_iso_expand`, `Contraction.accepted_expand_or`; the equivalence: `Contraction.AcceptedInteraction`, `Contraction.StagedInteraction`, `Contraction.expansionFunctor`, `Contraction.expansionFullyFaithful`, `Contraction.blockContraction`, `Contraction.collapse`, `Contraction.collapseIso`, `Contraction.stagingEquivalence`, `Contraction.stagingEquivalence_unitIso`, `Contraction.stagingEquivalence_counitIso`, `Contraction.residual_expansionFunctor`; weights and degrees: `Contraction.interactionDegree`, `Contraction.classWeight`, `Contraction.classDegree`, `Contraction.interactionWeight_expand`, `Contraction.interactionDegree_expand`, `Contraction.interactionWeight_expansionFunctor`, `Contraction.interactionDegree_expansionFunctor`, `Contraction.interactionWeight_collapse`, `Contraction.interactionDegree_collapse`; in the core library, `Programme.accepted_expand`, `Programme.residual_expand_variant`

### One execution

Corollary "One execution, with the groups of its classes". (1) Expansion induces a bijection from $\pi_0\mathcal{I}_B(Y + W)$ onto $\pi_0\mathcal{I}_B(X + W)$ for $A \subseteq B$, and onto $\pi_0\mathcal{I}_{A \cup B}(X + W)$ for every $A$ and $B$, both when $W$ is free of $A$, and both keep residuals up to variants. (2) For $A \subseteq B$, it maps $\operatorname{Aut}(\Gamma)$ isomorphically onto $\operatorname{Aut}(\operatorname{Expand}(\Gamma))$; for every $A$ and $B$, with $W$ free of $A$, it is a bijection between them (*Expansion, collapse and staging*, above). (3) For $A \subseteq B$, two classes of $\mathcal{I}_B(Y^\flat + W)$ have the same image under the comparison $q$ exactly when they lie in one class of $\mathcal{I}_B(Y + W)$; `Contraction.toSymmetricClass` sends a class to the class that contains it.

*Lean:* (1): `Contraction.SymmetricClass.expansionEquiv`, `Contraction.SymmetricClass.expansionEquivOr`, `Contraction.SymmetricClass.residual_expansionClass`, `Contraction.SymmetricClass.residual_expansionEquivOr`. (2): `Contraction.autMulEquiv`. (3): `Contraction.expansionClass_eq_iff_toSymmetricClass_eq`

### Counts

Theorem "Forgetting the groups"(2), its counts, for $A \subseteq B$ and $W$ free of $A$. The fibres of $q$ are finite, by the core. A surjection with finite fibres onto an infinite set has a domain of the same cardinal, $|\operatorname{Dir}(K)| \le |\operatorname{St}(K)| \le |\operatorname{Dir}(K)| \cdot \aleph_0 = |\operatorname{Dir}(K)|$, and onto a finite set it is a bijection exactly when the two have the same number of elements. Lean states the counts for every reading $r$ of a residual as a configuration $K$ that does not separate variants of labelled lists, `LabelledClause.Variant`, which keep the labels: $\operatorname{St}(K)$ and $\operatorname{Dir}(K)$ are the staged and the direct classes whose residual reads as $K$. Reading a residual as its labelled configuration, which renames labels too, is such a reading, and so is reading it as its plain residual. For every such reading, the counts agree exactly when $q$ is injective over every $K$ with $\operatorname{Dir}(K)$ finite, and $\operatorname{St}(K)$ has more elements than $\operatorname{Dir}(K)$ at such a $K$ where $q$ is not injective; on plain residuals, with the core's `Programme.CountsAgree`, the first is `Contraction.countsAgree_iff_injective`. As $q$ keeps degrees, with the degree of $\delta_\kappa$ at a residual instance of $\kappa$, the same holds for the classes of each degree. Programmes with groups are by hand; every $A$ and $B$ is in *Every $A$ and $B$*, below.

*Lean:* `Contraction.finite_fibre_expansionClass`, `Contraction.mk_eq_of_surjective_of_finite_fibres`, `Contraction.mk_eq_iff_of_surjective_of_finite_fibres`, `Contraction.mk_lt_of_surjective_of_not_injective`, `Contraction.mk_staged_eq_iff`, `Contraction.counts_eq_iff`, `Contraction.mk_direct_lt_staged`, `Contraction.countsAgree_iff_injective`, `Contraction.classDegree_expansionClass`, `Contraction.mk_staged_degree_eq_iff`, `Contraction.countsByDegree_eq_iff`, `Contraction.mk_direct_lt_staged_degree`

### Weights

Lemma `lem:orbit-stabiliser` and Theorem "Weights"(3), for $A \subseteq B$, so that $A \cup B = B$, with weights on the indices, each a nonnegative real number or infinity, and, for the grading, degrees. The first identity of the lemma, for $Z = Y + W$ with $J'$ the indices of $Y$, is the first identity of (3); Lean states it over the classes contained in a class of $\mathcal{I}_B(Y + W)$, and over a fibre of $q$, with $|\operatorname{Aut}(\operatorname{Expand}(\Gamma))|$ in place of $|\operatorname{Aut}(\Gamma)|$. Its second identity is stated over a fibre of $q$: the groupoid weights over $Y' + W$ of the classes in the fibre add up to the groupoid weight of the direct class. When $W$ is also free of $A$, the second display of (3) holds at every labelled configuration: the weights of $(Y' + W)_B$ and of $(X + W)_B$ there agree, summed over the degrees, and so do their coefficients at $z^n K$ for every degree $n$, with degrees on the indices of $X$ and $W$ and the degree of $\delta_\kappa$ on the index $\kappa$ of $Y'$; the obligations, which agree by Proposition `prop:execution-programme`, are not compared. By hand are the lemma for other programmes and sets of indices, item (1) of the theorem for other programmes than $Y + W$, and item (2); item (3) for every $A$ and $B$ is in *Every $A$ and $B$*, and item (1) for $Y + W$ in *The groups as weights, for $Y + W$*, below.

*Lean:* The weights: `Contraction.groupoidWeight`, `Contraction.hiddenWeight`, `Contraction.weightedExecution`. The identities: `Contraction.finsum_inv_autCard_symmetricClass`, `Contraction.tsum_inv_autCard_fibre`, `Contraction.tsum_groupoidWeight_fibre`. The executions: `Contraction.weightedExecution_union_hide`; graded by degree, `Contraction.gradedWeightedExecution`, `Contraction.tsum_gradedWeightedExecution`, `Contraction.tsum_groupoidWeight_preimage`, `Contraction.gradedWeightedExecution_union_hide`

### Every $A$ and $B$

Theorems "Forgetting the groups" and "Weights"(3) with no hypothesis on $A$ and $B$, as in their setting, for $W$ free of $A$. Over a programme, two selections that accept the same interactions have the same classes, with isomorphic representatives, so with residuals that are variants, the same degrees and the same groupoid weights. When $W$ is free of $A$, the interactions over $Y^\flat + W$ accepted on $B$ are those accepted on $A \cup B$ (*Survivors never link*, above). So the comparison $q \colon \pi_0\mathcal{I}_B(Y^\flat + W) \to \pi_0\mathcal{I}_{A \cup B}(X + W)$, `Contraction.comparison`, is `Programme.expansionClass` for $A \subseteq A \cup B$ after the bijection of classes `Contraction.orClassEquiv`, and each statement for $A \subseteq B$ above gives its statement for every $A$ and $B$: (1) of Theorem "Forgetting the groups", with the equality of the sets of residuals from the core; (2), the fibres as the classes of the reattachments, their finiteness, injectivity at a class exactly under $\textsf{rigid}^{\mathrm{exact}}$, and the counts, summed over the degrees and degree by degree; (3), as $\textsf{rigid}_{\mathrm{pub}}(A, A \cup B)$ is $\textsf{rigid}_{\mathrm{pub}}(A, B)$; and both identities of Theorem "Weights"(3), the first on the classes contained in a class of $\mathcal{I}_B(Y + W)$, the second at every degree and summed over the degrees. Programmes with groups are by hand.

*Lean:* `Contraction.classEquivOfAccepted`, `Contraction.orClassEquiv`, `Contraction.comparison`, `Contraction.comparison_surjective`, `Contraction.residual_comparison`, `Contraction.classDegree_comparison`, `Contraction.comparison_eq_iff`, `Contraction.finite_fibre_comparison`, `Contraction.comparison_injectiveAt_iff`, `Contraction.counts_eq_iff_or`, `Contraction.mk_direct_lt_staged_or`, `Contraction.countsByDegree_eq_iff_or`, `Contraction.mk_direct_lt_staged_degree_or`, `Contraction.rigidPub_or_iff`, `Contraction.rigidPub_iff_or`, `Contraction.rigidPub_iff_embed_or`, `Contraction.finsum_inv_autCard_symmetricClass_or`, `Contraction.gradedWeightedExecution_eq_of_accepted`, `Contraction.weightedExecution_eq_of_accepted`, `Contraction.gradedWeightedExecution_union_hide_or`, `Contraction.weightedExecution_union_hide_or`; in the core library, `Programme.hide_union_hide_sameClauses`

### The groups as weights, for $Y + W$

Theorem "Weights"(1) for $Z = Y + W$, with $W$ free of $A$, for every $B$, which is also the last sentence of Lemma `lem:orbit-stabiliser` for $Z = Y + W$ with $J'$ the indices of $Y$. The series of $(Y + W)_B$ is taken over the symmetric classes, the classes of $\mathcal{I}_B(Y + W)$: each contributes $w(\Gamma) / |\operatorname{Aut}_{Y + W}(\Gamma)|$ for a representative $\Gamma$, where $\operatorname{Aut}_{Y + W}(\Gamma)$ is the group of its symmetric automorphisms and a residual instance of a class $\kappa$ has the weight $w(\delta_\kappa)$ and the degree $n(\delta_\kappa)$, at its degree and its residual up to variants that keep labels. As in the proof of item (3), it is the series of $(X + W)_{A \cup B}$: the symmetric classes correspond to the classes of $X + W$ on $A \cup B$ (Theorem "The staging theorem"), and expansion keeps residuals up to variants, weights and degrees, and maps the symmetric automorphisms of $\Gamma$ onto the automorphisms of $\operatorname{Expand}(\Gamma)$. With the second identity of item (3) it is the series of $(Y' + W)_B$, at every degree and labelled list and summed over the degrees. The paper proves item (1) for every programme with a skeletal presentation, by the orbit-stabiliser theorem (Lemma `lem:orbit-stabiliser`); other programmes with groups, and $Y + W$ when $W$ is not free of $A$, are by hand.

*Lean:* `Contraction.symmetricGradedWeightedExecution`, `Contraction.expansionEquivOr_eq_mk`, `Contraction.symmetricGradedWeightedExecution_eq`, `Contraction.symmetricGradedWeightedExecution_eq_hidden`, `Contraction.tsum_symmetricGradedWeightedExecution_eq_hidden`

### Contraction systems and staging one configuration

Definition "Contraction systems", with contraction partial as in Paper I, and the products of finite families of configurations of the paragraph after it; Lemma "Contraction of products", for every contraction system that satisfies (C2), (C3) and (C4); Definitions "Selections" and "The two groupoids of a selection"(1); Lemma "Selections form a monoid"(1); the parts of Lemma "Maps and equivalences" on the groupoids of marked matchings, $E_\sigma(Y)$; and Theorem "Staging one configuration", for every contraction system that satisfies (C1), (C2) and (C4) and every groupoid $Y$ over $\mathcal{R}_k$. Lean reads the text in the following ways, none of which changes a statement. A set of positions is a type, and the positions outside a set $N$ of pairs, $S \setminus \bigcup N$, form the subtype `Contraction.Unmatched`. The text's equalities of such sets, as $(S \setminus \bigcup N) \setminus \bigcup N' = S \setminus \bigcup (N \sqcup N')$, are literal; Lean has in their place the canonical bijections that fix every position of $S$, so the identity natural isomorphisms of Theorem "Staging one configuration"(1) and (2) are these bijections (`Contraction.ContractionSystem.merge_pos`, `Contraction.ContractionSystem.unit_pos`). Configurations are given on every type, with the laws asked on finite ones, which alone are objects of $\mathcal{R}_k$. A selection gives marks to every pair of types; $E_\sigma(Y)$ and the composite read them only on complementary pairs, so they are those of Paper I. The selections and their monoid are those of the package's shared core (`Algebra/Selections.lean`), which gives marks in any additive monoid; Paper I's are those with marks in $\mathbb{N}$. An isomorphism of groupoids is a functor bijective on objects, full and faithful. The equations of part (3) compare functors into $E_\tau(Y)$ for selections $\tau$ that the monoid laws make equal, such as $(\sigma_1 \sigma_2) \sigma_3$ and $\sigma_1 (\sigma_2 \sigma_3)$, which Lean does not identify by definition; they are heterogeneous equalities (`HEq`), obtained from the agreement of the functors on the matchings and marks of every object and on morphisms. Merge's inverse splits a matching by its marks: the pairs $\lambda$ with $d(\lambda) \le m(\lambda)$ form the first stage. A product $\prod_v C_v$ is formed along a list of the indices, each once, bracketed to the right, which the text allows, and closed by the unit, which the right unit law removes (`Contraction.ContractionSystem.transport_mul_one`), so that one index gives $C_v$ (`Contraction.ContractionSystem.prod_unique`); every order of the indices gives the same product (`Contraction.ContractionSystem.prod_eq_listProd`); that products are natural in bijections and nest is proved for Theorem "Families" (`Contraction.ContractionSystem.transport_prod`, `Contraction.ContractionSystem.prod_sigma`), and that they do not depend on the bracketing is not used. In Lemma "Contraction of products", a product of contractions is undefined when one of them is, and the positions outside $\bigsqcup_v N_v$ form a subtype, which the bijection that keeps tags and positions (`Contraction.ContractionSystem.sigmaUnmatchedEquiv`) identifies with $\{(v, r) : r \in S_v \setminus \bigcup N_v\}$; the proof is the text's induction, along a list of the indices. By hand are Lemma "Selections form a monoid"(2) and (3), and Theorem "Two stages are one marked stage". Families and executions, in Lemma "Maps and equivalences" and Theorem "Families", are in the next subsection, and the rest of Lemma "Maps and equivalences" in the one after it.

*Lean:* the systems: `Contraction.ContractionSystem`, `Contraction.ContractionSystem.TypesKept`, `Contraction.ContractionSystem.Natural`, `Contraction.ContractionSystem.Local`, `Contraction.ContractionSystem.Staged`, `Contraction.ContractionSystem.Configurations`, `Contraction.ContractionSystem.GroupoidOver`, `Contraction.ContractionSystem.MapOver`; products and Lemma "Contraction of products": `Contraction.ContractionSystem.listProd`, `Contraction.ContractionSystem.prod`, `Contraction.ContractionSystem.prod_eq_listProd`, `Contraction.ContractionSystem.exists_tagEquiv_perm`, `Contraction.ContractionSystem.transport_mul_one`, `Contraction.ContractionSystem.prod_unique`, `Contraction.ContractionSystem.transport_prod`, `Contraction.ContractionSystem.prod_sigma`, `Contraction.ContractionSystem.prodOpt`, `Contraction.ContractionSystem.sigmaPairs`, `Contraction.ContractionSystem.sigmaUnmatchedEquiv`, `Contraction.ContractionSystem.isMatching_prod_sigmaPairs`, `Contraction.ContractionSystem.contract_prod`, `Contraction.ContractionSystem.exists_contract_listProd`, `Contraction.ContractionSystem.contract_mul_inr`; selections: `Contraction.Selection`, `Contraction.Selection.instMonoid`; marked matchings: `Contraction.ContractionSystem.Marked`, `Contraction.ContractionSystem.Marked.instGroupoid`, `Contraction.ContractionSystem.Marked.resFunctor`, `Contraction.ContractionSystem.marked`, `Contraction.ContractionSystem.markedMap`, `Contraction.ContractionSystem.markedMap_keeps`; the theorem: (1) `Contraction.ContractionSystem.merge`, `Contraction.ContractionSystem.merge_bijective`, `Contraction.ContractionSystem.merge_full`, `Contraction.ContractionSystem.merge_faithful`, `Contraction.ContractionSystem.merge_pos`, `Contraction.ContractionSystem.merge_keeps`, `Contraction.ContractionSystem.merge_naturality`, `Contraction.ContractionSystem.merge_naturality_pos`, `Contraction.ContractionSystem.mem_N_iff_merge`; (2) `Contraction.ContractionSystem.unit`, `Contraction.ContractionSystem.unit_bijective`, `Contraction.ContractionSystem.unit_full`, `Contraction.ContractionSystem.unit_faithful`, `Contraction.ContractionSystem.unit_pos`, `Contraction.ContractionSystem.unit_keeps`; (3) `Contraction.ContractionSystem.merge_assoc`, `Contraction.ContractionSystem.merge_unit_left`, `Contraction.ContractionSystem.merge_unit_right`, `Contraction.ContractionSystem.Marked.functor_hext`

### Families

Definition "The two groupoids of a selection"(2) and (3), the parts of Lemma "Maps and equivalences" on families and executions, and Theorem "Families", for every contraction system that satisfies (C2), (C3) and (C4) and every groupoid $X$ over $\mathcal{R}_k$. The readings of the previous subsection hold, and the following. The families are those of the package's shared core (`Algebra/IndexedFamilies.lean`): their index sets are finite types with decidable equality, in the universe of positions. "Nonempty and connected by its matching" is the connectedness of the graph of the links, which includes nonemptiness. An equivalence of groupoids is a functor that is full, faithful and essentially surjective; a natural isomorphism as in the definition makes two maps isomorphic over $\mathcal{R}_k$ (`Contraction.ContractionSystem.MapOver.IsoOverBy`), and the statements name it. The union is the functor of a map over $\mathcal{R}_k$ whose bijections on residuals send $(j, (v, r))$ to $((j, v), r)$. Cut cuts an object along the connected components of the graph of its links; it is a functor through the full faithfulness of the union, and a map over $\mathcal{R}_k$ whose bijections on residuals send $(u, q)$ to $(D, (u, q))$, for the component $D$ of $u$ (`Contraction.ContractionSystem.cutMap_pos`); they are defined as those that make the renamings isomorphisms over $\mathcal{R}_k$, $a_{\mathrm{Cut}(\Delta)}^{-1}\, p(\varepsilon_\Delta)^{-1}$ (`Contraction.ContractionSystem.MapOver.quasiInverse`). The composite of Cut after the union is isomorphic over $\mathcal{R}_k$ to the identity by an isomorphism towards the identity, the inverse of the text's $\omega$, whose components have the renamings as their unions (`Contraction.ContractionSystem.map_unionCutIso_hom`) and identities as their morphisms of instances. Naturality in a map $(G, a)$ over $\mathcal{R}_k$ is the equality of the union after $\operatorname{Fam}(\operatorname{Int}_\sigma(G, a))$ and $E_\sigma(\operatorname{Fam}(G, a))$ after the union as functors, with the same positions from their bijections on residuals; their objects have the same instances, and equal pairs and marks, but not by definition. The rest of Lemma "Maps and equivalences" is in the next subsection.

*Lean:* families and executions: `Contraction.ContractionSystem.Family`, `Contraction.ContractionSystem.fam`, `Contraction.ContractionSystem.Family.linkGraph`, `Contraction.ContractionSystem.Execution`, `Contraction.ContractionSystem.int`, `Contraction.ContractionSystem.famMap`, `Contraction.ContractionSystem.famMap_keeps`, `Contraction.ContractionSystem.intMap`, `Contraction.ContractionSystem.intMap_toMarked`, `Contraction.ContractionSystem.intMap_pos`, `Contraction.ContractionSystem.intMap_keeps`; maps over $\mathcal{R}_k$: `Contraction.ContractionSystem.MapOver.id`, `Contraction.ContractionSystem.MapOver.comp`, `Contraction.ContractionSystem.MapOver.IsoOverBy`, `Contraction.ContractionSystem.MapOver.IsoOver`, `Contraction.ContractionSystem.MapOver.quasiInverse`; the theorem: `Contraction.ContractionSystem.unionMarked`, `Contraction.ContractionSystem.contract_unionN`, `Contraction.ContractionSystem.unionFunctor`, `Contraction.ContractionSystem.unionIso`, `Contraction.ContractionSystem.unionMap`, `Contraction.ContractionSystem.unionMap_pos`, `Contraction.ContractionSystem.unionMap_keeps`, `Contraction.ContractionSystem.unionMap_isEquivalence`, `Contraction.ContractionSystem.unionMap_naturality_obj`, `Contraction.ContractionSystem.unionMap_naturality`, `Contraction.ContractionSystem.unionMap_naturality_pos`, `Contraction.ContractionSystem.unionMap_natural_by`, `Contraction.ContractionSystem.unionNatIso_hom_app_base`, `Contraction.ContractionSystem.unionMap_natural`, `Contraction.ContractionSystem.cut`, `Contraction.ContractionSystem.isSome_contract_cut`, `Contraction.ContractionSystem.connected_cut`, `Contraction.ContractionSystem.cutHom`, `Contraction.ContractionSystem.cutHom_renames`, `Contraction.ContractionSystem.cutHom_base_g`, `Contraction.ContractionSystem.cutFunctor`, `Contraction.ContractionSystem.cutMap`, `Contraction.ContractionSystem.cutMap_pos`, `Contraction.ContractionSystem.cutUnionIso_hom_app`, `Contraction.ContractionSystem.cutMap_comp_unionMap_by`, `Contraction.ContractionSystem.cutMap_comp_unionMap`, `Contraction.ContractionSystem.unionMap_comp_cutMap_by`, `Contraction.ContractionSystem.unionMap_comp_cutMap`, `Contraction.ContractionSystem.map_unionCutIso_hom`, `Contraction.ContractionSystem.unionCutIso_hom_app_g_heq`, `Contraction.ContractionSystem.nonempty_iso_union_iff_connected`

### Maps and equivalences

The rest of Lemma "Maps and equivalences": in (2), that the maps that a map over $\mathcal{R}_k$ induces on marked matchings, families and executions keep identities and composites, and that an isomorphism over $\mathcal{R}_k$ between two maps induces one between the induced maps, with the components $\beta_y$ or $(\mathrm{id}, (\beta_{x_v})_v)$; and (3); for every contraction system that satisfies (C2) and all groupoids over $\mathcal{R}_k$. The readings of the two previous subsections hold, and the following. Identities and composites are kept as equalities of maps over $\mathcal{R}_k$, composed as in the text, first $(G, a)$ and then $(G', a')$; two maps over $\mathcal{R}_k$ are equal when their functors are equal and their bijections agree at every object (`Contraction.ContractionSystem.MapOver.ext`), heterogeneously, since the targets of the bijections depend on the functors. On families, every natural isomorphism $\beta$ induces a natural isomorphism, which is over $\mathcal{R}_k$ when $\beta$ is. Lean proves (3) from (2), not by the appendix's direct argument: an equivalence over $\mathcal{R}_k$ has a map back over $\mathcal{R}_k$ whose composites with it are isomorphic over $\mathcal{R}_k$ to the identities (`Contraction.ContractionSystem.MapOver.exists_quasiInverse`); the induced maps of the two maps then have composites isomorphic to the identities, by the identities, the composites and the isomorphisms of (2), and such a map back makes a map over $\mathcal{R}_k$ an equivalence (`Contraction.ContractionSystem.MapOver.isEquivalence_of_comp`).

*Lean:* maps over $\mathcal{R}_k$: `Contraction.ContractionSystem.MapOver.ext`, `Contraction.ContractionSystem.MapOver.IsoOverBy.pos`, `Contraction.ContractionSystem.MapOver.exists_quasiInverse`, `Contraction.ContractionSystem.MapOver.isEquivalence_of_comp`; identities and composites: `Contraction.ContractionSystem.markedMap_id`, `Contraction.ContractionSystem.markedMap_comp`, `Contraction.ContractionSystem.famMap_id`, `Contraction.ContractionSystem.famMap_comp`, `Contraction.ContractionSystem.intMap_id`, `Contraction.ContractionSystem.intMap_comp`; isomorphisms: `Contraction.ContractionSystem.markedMapIso`, `Contraction.ContractionSystem.markedMapIso_hom_app_base`, `Contraction.ContractionSystem.markedMap_isoOverBy`, `Contraction.ContractionSystem.famMapIso`, `Contraction.ContractionSystem.famMapIso_hom_app`, `Contraction.ContractionSystem.famMap_isoOverBy`, `Contraction.ContractionSystem.intMapIso`, `Contraction.ContractionSystem.intMapIso_hom_app_base`, `Contraction.ContractionSystem.intMap_isoOverBy`; (3): `Contraction.ContractionSystem.markedMap_isEquivalence`, `Contraction.ContractionSystem.famMap_isEquivalence`, `Contraction.ContractionSystem.intMap_isEquivalence`

## Declarations cited outside the items

The text rests also on the following declarations, listed by the result they support.

- ES2022's terms (the companion note, section "ES2022's definitions", *Terms*): the encoding is one-to-one, `RankedTerm.encode_injective`; it preserves and reflects solutions, `RankedTerm.solvable_iff`, and principal solutions, `RankedTerm.principal_encodeSubst_iff`; and every solvable system has a principal solution, `RankedTerm.exists_principal`.

- The failing statements (the companion note, section "The sources' statements that fail as printed"): each is refuted for the selections closed under $\operatorname{op}$, which the printed statement implies, `ES2022.Lemma317.opClosed` and its companions; the readings of the premises, `ES2022.NoSharedVariables` and `ES2022.NoSharedRays`; the clause $J$ of the drop-out triples, `ES2022.DropOutCycles.J`.

- The tests (the companion note, section "The sources' statements that fail as printed"): with the roots renamed apart, $\perp^{\mathrm{roots}}$ is unchanged under every bijection of the indices that carries each clause to a variant, on counts and on sets, `Orthogonal.roots_of_reindex`, `Orthogonal.rootsSets_of_reindex`; so it is symmetric, `Orthogonal.roots_comm`, and unchanged when each clause is replaced by a variant, `Orthogonal.roots_of_variant`, as $\perp^{\mathrm{fin}}$ and $\perp^1$ are, for instance `Orthogonal.finiteClasses_comm` and `Orthogonal.finiteClasses_of_variant`. With the roots as printed, $\perp^{\mathrm{roots}}$ tells apart two plain programmes whose clauses are variants of each other, index by index, `Examples.Presentations.printed_distinguishes`; the two readings agree when every term is ground, `Orthogonal.printedRoots_iff_roots`, `Orthogonal.printedRootsSets_iff_rootsSets`; and each declaration of [F12](#f12), [F19](#f19), [F20](#f20), [F23](#f23), [F24](#f24) and [F25](#f25) whose name contains `roots` has a twin with `printedRoots` in its place, which proves the same failure with the roots as printed.

- Labels and values: Lean reads links on values, and for solvable interactions this agrees with links read on labels, `LabelsAtWork.accepted_iff`, `Programme.admissible_labels_iff`.

- Example "Two readings", its last two executions: `Examples.Three.listing`, `Examples.Pair.oneClass` and `Examples.readings`, for structural maximality; completeness accepts the same interactions there, since every literal has a partner, `EveryLiteralHasPartner.accepted_iff`. The programme $[\mathrm{c}^+(x), \mathrm{d}(x)] + [\mathrm{c}^-(\mathrm{a})]$, alone and beside $[\mathrm{c}^-(\mathrm{b})]$, is by hand.

- Definition "Blocks": the block of an instance, `Staging.blockOf`. Definition "Conditions on a staging": `Staging.Separated`, `Staging.KeepsPartners`, `Staging.FindsPartners` and `Staging.Rigid`, with the completion as a parameter, and `Staging.Private`.

- Proposition "Every failure exhibits a mechanism": `Staging.not_conditions_of_not_sameResolvents` (the first claim), `Staging.exists_competition_of_not_separated` (1), `Staging.findsPartners_failure_cases` (the cases of (2)), `Staging.exists_instantiation_of_not_keepsPartners` (3), `Staging.exists_symmetry_of_not_sameCounts` (the last claim).

- Proposition "Staging by symbols": `Staging.sameResolvents_twoStages` on sets and `Staging.sameCounts_twoStages` on counts, with `Staging.KeepsPartnersInResolvents` and `Staging.RigidSecondStage` for its two conditions.

- Corollary "Staging on sets": besides [F45](#f45), [F46](#f46) and [F49](#f49), `Programme.ofModule_union`, for the pruned programmes of Proposition "Executing private symbols".

- Theorem "The algebra of execution", with the groups forgotten: (i) sums, `Programme.union_comm` and its companions; (ii) [F47](#f47); (iii) [F49](#f49); (iv) associativity, `Programme.compose_assoc_sameClauses`, `Programme.compose_assoc_sameCounts`, and on plain residuals `Programme.compose_assoc_contextEquivE`; (v) idempotence, `Programme.hide_hide_self`. Corollary `cor:forgetting-laws`: (i) [F49](#f49); (ii) [F47](#f47); (iii) `Programme.compose_assoc_sameClauses`, `Programme.compose_assoc_sameCounts`; (iv) `Programme.hide_hide_self`.
