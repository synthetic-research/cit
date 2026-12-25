# Scope audit: the library against the paper

This audit compares each result the library proves for the paper with the paper's own statement: the items F1–F50 of the paper's Appendix C, *Lean declarations*, and the six closure results C1–C6 of [`reconstruction.md`, §4.2](reconstruction.md#42-the-closure-results), which the paper does not state. The [results map](results-map.md) says where each result is proved; this audit says how the Lean statement compares with the paper's, and where it could go when the paper is rewritten.

- **What was compared.** The library at `b7524a9c` and the paper *Compositionality and Information Loss in Stellar Resolution*, `tex/compositionality/main.tex` on the branch `paper/compositionality` at `347cc8c3`, with its numbers as compiled. The comparison is with the paper's statement, not with the old library's declaration that its appendix cites.
- **How.** Each Lean statement was read from its elaborated type, and each paper statement from the source through its label. Every entry was checked against both.
- **Names.** Modules are paths under `TranscendentalSyntax/`, without `.lean`. Declaration names omit the prefix `TranscendentalSyntax.`; inside an entry, a name may omit the namespace given just before it.
- **Notation.** ≃_E and ≃_# are the paper's comparisons of two executions, the same resolvents and the same counts (`Execution.SameResolvents`, `Execution.SameCounts`). ≡E and ≡N, the paper's ≡_E and ≡_#, are the contextual equivalences of hiding (`Programme.ContextEquivE`, `Programme.ContextEquivN`). U is the direct execution and S the staged one.
- **⊥R.** The library renames the roots of different clauses apart (`reconstruction.md`, §6, decision 12). The paper's ⊥R results were checked in the old library, which joined them as printed. Every ⊥R counterexample of the audit has ground terms, so it holds in both readings, and each has its twin for the roots as printed next to it.
- **What the verdicts measure.** A verdict compares the library's statement with the paper's. It is not a measure of how much is formalised, and several verdicts carry a qualification (F9, for one, is narrower on the cycles). The Evidence column says what is not in Lean. 35 of the 56 entries are entirely in Lean. In 9 more, only the reading of a source is by hand: that a Lean statement says what the source says. In the other 12, part of the mathematics is argued by hand. Results of the paper with no Lean counterpart, such as those of Section 6, are not entries.

Each entry has these fields:

- **Paper.** The paper's statement, quoted or summarised.
- **Lean.** The declarations that state it.
- **Hypotheses.** What the Lean statement assumes beyond the paper's hypotheses.
- **Completion.** Closure, structural maximality, hiding's acceptance, or any completion.
- **Observation.** What is compared: classes, sets of resolvents, counts, or the tests.
- **Compared with the paper.** *Same*; *more general* (weaker hypotheses or a stronger conclusion); *narrower* (part of the statement is not proved); *reformulated* (a different but equivalent form); or *new*, for the closure results.
- **Evidence.** Lean, or what is argued by hand.
- **For the rewrite.** Where the result could go in the rewritten paper. These are recommendations only: the paper's organisation is decided separately.

## Summary

| Item | Paper | Compared with the paper | Completion | Observation | Evidence | For the rewrite |
| --- | --- | --- | --- | --- | --- | --- |
| F1 | Definition 2.1 | Reformulated, more general | Not applicable | Not applicable | Lean; a reading by hand | The definitions |
| F2 | Section 2.1 | Same | Not applicable | Not applicable | Lean; a reading by hand | The definitions |
| F3 | Section 2.1 | More general | ES2022's | Both readings | Lean; readings by hand | At most a line in the appendix |
| F4 | Section 2.1 | Same | Not applicable | Not applicable | Lean | The definitions |
| F5 | Section 2.3 | Same | ES2022's | Not applicable | Lean; a reading by hand | The appendix; a remark |
| F6 | Definition 2.8 | Same | Not applicable | Not applicable | Lean; a reading by hand | The appendix |
| F7 | Definition 2.11(1) | More general | Any | Resolvents up to variants | Lean | Core definition |
| F8 | Definition 2.11(2) | Reformulated | Any | Sets | Lean | Core definition |
| F9 | Remark 2.15 | More general; narrower on the cycles | Any; the resolvent for closure and structural maximality | Counts and sets | Lean | Example |
| F10 | Table 2; Examples 3.4(1), 3.5(2); Table 4 | More general | Structural maximality; 𝒜′ also closure | Both readings; 𝒜′ on counts | Lean; readings by hand | Counterexamples |
| F11 | Section 3.2; Example 3.5(1) | Same | Structural maximality | Both readings | Lean; a reading by hand | Mechanism |
| F12 | Example 3.5(3); Tables 2 and 4 | More general | Structural maximality; under closure the two sides agree | Both readings | Lean; readings by hand | Central example |
| F13 | Example 3.6 | Same, for the loop | Not applicable | Not applicable | Lean; Example 3.6's cycles by hand | Example |
| F14 | Table 4; Example 3.4(2) | Same; rows 5 and 6 compute only the differing resolvent | Structural maximality; row 2 also closure | Sets | Lean | Proposition 4.20 |
| F15 | Example 3.6; Table 4 | More general than the item; narrower than Example 3.6 | Structural maximality and closure | Counts for [a, d] | Lean; the rest by hand | Main example of witness symmetry |
| F16 | Section 3.2; Table 2 | Same | Structural maximality; under closure neither side has a class | Both readings | Lean | Appendix |
| F17 | Section 3.2; Table 2 | Same, on counts | Structural maximality | Counts | Lean; sets by hand | Appendix |
| F18 | Table 2 | Same | Structural maximality | Both readings; witness symmetry on counts | Lean | Appendix |
| F19 | Table 2 | Same; more for the second witness | Structural maximality | As listed | Lean; "alone" by hand | Appendix |
| F20 | Table 2 | Same | Structural maximality | As in F19 | Lean | Appendix |
| F21 | Table 2 | Same | Structural maximality | Both readings | Lean | Appendix |
| F22 | Table 2 | Same; ⊥R on sets fails too, by hand | Structural maximality | ⊥1 on sets | Lean; ⊥R on sets by hand | Appendix |
| F23 | Table 2 | Same | Structural maximality | Both readings | Lean | Appendix |
| F24 | Table 2 | Same | Structural maximality | Sets; counts | Lean; ⊥1 and ⊥fin on sets by hand | Appendix |
| F25 | Table 2 | More general | Structural maximality | Sets; counts | Lean; a reading by hand | Appendix |
| F26 | Section 3.3 | More general | Not applicable | Not applicable | Lean for walks | Appendix |
| F27 | Section 3.3 | More general | Not applicable | Not applicable | Lean | Appendix |
| F28 | Remark 4.19 | More general | Structural maximality | Sets | Lean | Remark |
| F29 | Section 4.9; Proposition A.4 | More general | Structural maximality | Sets | Lean | Remark |
| F30 | Section 4.9 | More general | Structural maximality | Sets and counts | Lean | Remark |
| F31 | Fact 2.3 | Same | Not applicable | Not applicable | Lean | Lemma |
| F32 | Fact 2.10 | Same | Structural maximality | Not applicable | Lean | One sentence |
| F33 | Fact 2.16 | More general | Not applicable | Not applicable | Lean | Lemma |
| F34 | Fact 2.17 | More general | Any | Finiteness | Lean | Lemma |
| F35 | Lemma 3.3 | More general | Structural maximality and closure | Not applicable | Lean | Mechanism |
| F36 | Lemmas 4.5, 4.6; Corollary 4.9 | Same; more general beyond | Any; structural maximality with one selection; closure | Resolvents up to variants | Lean | Core |
| F37 | Theorem 4.7 | Same; more general beyond | Structural maximality; closure; any | Classes | Lean | Core theorem |
| F38 | Corollary 4.8 | Same | Structural maximality and closure | Sets and counts | Lean | Corollary |
| F39 | Proposition 4.10 | Same | Structural maximality; closure; any | Classes and fibres | Lean | Core theorem |
| F40 | Lemma 4.11 | Same | Not applicable | Not applicable | Lean | Lemma |
| F41 | Proposition 4.12 | Same; more general beyond | Any; structural maximality and closure | Finiteness | Lean | Lemma |
| F42 | Corollary 4.13 | Same; more general beyond | Structural maximality and closure | Counts | Lean | Core theorem |
| F43 | Proposition 4.15 | Same | Any | Not applicable | Lean | Lemma |
| F44 | Proposition 4.16; Corollary 4.17 | Same | Any; structural maximality | Sets and counts | Lean; one example by hand | Positive associativity |
| F45 | Proposition 5.3 | Reformulated | Hiding's; structural maximality | Classes | Lean | Lemma |
| F46 | Theorem 5.11 | Same | Hiding's | Sets and counts | Lean; Remark 5.12 by hand | Core theorem |
| F47 | Theorem 5.22(ii) | More general, for possibly finer relations | Hiding's | ≡E and ≡N | Lean | Core theorem |
| F48 | Example 5.9(1) | Narrower | Hiding's; structural maximality | Classes | Lean; Exh_P(Ψ) by hand | Example |
| F49 | Remark 5.25 | Same | Hiding's | Sets | Lean | Remark |
| F50 | Proposition 5.19 | More general | Hiding's; structural maximality | Sets and counts | Lean | Core theorem |
| C1 | Design note §4.2, item 1 | New | Closure and structural maximality | Sets and counts | Lean | The account of loss |
| C2 | Design note §4.2, item 2 | New | Closure | Sets; counts | Lean | Core theorem |
| C3 | Design note §4.2, item 3 | New | Closure | Counts and tests | Lean | Core theorem, in the hiding setting |
| C4 | Design note §4.2, item 4 | New | Closure | ⊥R | Lean | Counterexample |
| C5 | Design note §4.2, item 5 | New | Closure and structural maximality | Counts | Lean; parts by hand | Counterexample |
| C6 | Design note §4.2, item 6 | New | Closure against structural maximality | Tests | Lean; Theorem 4.31 by hand | Remark or appendix |

## Findings

### Corrected in the library's documents with this audit

1. **The walk reading of the thesis's §64.7.** The design note (§4.5) said the walk reading is not in Lean. `ES2022.SharedRayIn` uses walks of at least one edge, so `ES2022.NoSharedRays` is that reading. The note also called the conditions of F26 and F27 surrogates; they are proved to give the premises.
2. **One selection under structural maximality.** The design note (§4.5) and the results map said that staging holds for both completions with the first-stage symbols inside the second-stage ones. That is true for closure and for the generic lemmas. Under structural maximality, every result on executions uses one selection for both stages, as the paper does: the expansion of a complete interaction is complete only when the second-stage symbols lie inside the first-stage ones (`Staging.complete_expand_maximal`).
3. **Example 5.9.** The design note (§4.5) and `Examples/Execution/LabelsAtWork` said that Ex(Ψ ⊎ T) = {[d]} is not proved. `Examples.Eligibility.direct_maximal` proves it for the same clauses.
4. **A missing lemma.** The header of `Cycles/Cycle` cited `cycleAt_unit`, which does not exist. The equation holds by definition.
5. **Pointers.** The headers of `Staging/Counting`, `Staging/FiniteCase` and `Staging/Surjection` said that a result is "not proved here" without saying where it is proved. They now point to `Staging/FiniteCase`, `Staging/Fibres` and `Staging/Injectivity`.
6. **Notation.** `Staging/Classification`, `Examples/Tools/Listing` and `Examples/Staging/Competition` wrote ≡E and ≡N for the paper's ≃_E and ≃_#, and `Staging/Classification` wrote ≢E and ≢N for its ≄_E and ≄_#. In the paper (as ≡_E and ≡_#) and in the labelled modules (`Execution/Labelled/`, `Staging/Labelled/`), ≡E and ≡N are the contextual equivalences. The quotations of Corollary 4.17 and Example 3.4 are now verbatim, with the paper's (H2′); the library writes that condition (H2), and `Staging/Instantiation` now says so.
7. **The results map.** Some rows omitted declarations that prove their item. Several row titles, copied from the paper's appendix, described less than is now proved (F33, F38, F39, F42, F44). F49's row attributed to Remark 5.25 results that compare objects with ≈_set and ≈, which belong to Proposition 5.21 and Theorem 5.22. The map now gives each row's verdict.

### Narrower than the paper, or not proved

- **F46, hiding adequacy.** Remark 5.12, which item 3 cites: Rig_pub(A, B) is not necessary for ≃_#. The rest of Theorem 5.11 is the same as the paper's.
- **F47.** The contexts of the library's ≡E and ≡N may have any index type, where the paper's are countable. The congruences are proved for the library's relations, which may be finer.
- **F48.** Exh_P(Ψ) is given as the paper computes it by hand.
- **F9 and F13.** That every class of the loop is a cycle. The automorphisms of the cycles of Example 3.6, whose instances are of another clause (the proof for the loop carries over unchanged).
- **F15.** The other multiplicities of Example 3.6, such as [a, a, d], and U ≃_E S there.
- **F30.** The located corollaries of F28 and F29.
- **C5.** Maestracci's first law in the order e then b, and the identification with his multisets.
- **C6.** ES2022's Theorem 4.31 itself.

### Out of date or wrong in the paper at `347cc8c3`

For the rewrite. None of these affects a result.

1. **Statuses.** Now proved in Lean, but described as unformalised or by hand:
   - the counts of Example 3.6 (F15);
   - the premises of Section 3.3 and the word "surrogate" for F25–F27 and in Table 2;
   - Proposition 4.18 and Remark 4.19;
   - the sketch for F30 ("not checked here");
   - Fact 2.16(2) ("not cited from Lean");
   - the fibres and item 3 of Proposition 4.10, and Section 7.1 on them;
   - Corollary 4.17;
   - in Section 8.1: Theorem 5.11, item 2, and the necessity of Rig_pub(A, B) in its item 3; that the proofs do not use (W1) for the context (every labelled item now satisfies it); and the rest of Theorem 5.22.
   
   F13 is also said to be "in the library's experiments".
2. **Weaker than proved.** After Corollary 4.13, "not of the staged execution": under (Sep), (L1) and (L2), the staged execution is finite exactly when the direct one is (`Staging.finiteClasses_iff_maximal`). Table 2 lists Theorem 5.21 as failing for ⊥1 on sets with the consumption triple. By hand it also fails for ⊥R on sets, since that instance is also an instance of Corollary 5.22.
3. **Unstated.** The witness of F17 is not printed, and its failure is on counts only.
4. **Found during the reconstruction.**
   - The caption of the audit table says that all witnesses are ground except instantiation; the witness-symmetry witness has variables too.
   - F18's citation leaves out the symmetry half.
   - The star [+f, −f, −e] of F23 is `ES2022.DropOutCycles.J` = [+a, −a, −e] in Lean.
   - Appendix C cites the old library's names; the results map gives the new ones.

## Entries

### F1–F14: syntax, execution and the examples of Section 3

#### F1. Objective rays and constellations
- **Paper.** Definition 2.1 (`def:rays`), the objective fragment: a ray is an uncoloured term, or a colour applied to uncoloured terms. Constellations are countable families over a signature with arities (Definition 2.5).
- **Lean.**
  - `Literal`, `Item`, `Clause`: a literal is a sign, a symbol and one argument term, and a clause is a list of terms and literals. Signs occur only at the head of a literal, so every clause is objective by construction.
  - `ES2022.Ray` with `Ray.toItem`, and its inverse `Ray.ofItem`, give a bijection between rays and items.
  - `ES2022.programme_constellation` and `constellation_programme`: programmes and constellations translate into each other.
  - `Sources/RankedTerms`: ES2022's ranked terms encode injectively into binary terms, and the encoding preserves and reflects solutions and principal solutions.
- **Hypotheses.** Not applicable (definitions).
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Reformulated and more general:
  - terms are binary (`var`, `symbol`, `pair`), and a literal has one argument, so n arguments form a list;
  - one type of symbols serves for colours and function symbols;
  - no arities are imposed (`RankedTerm.RespectsArity` states them separately);
  - programmes are indexed by any type.
  
  "Objective" is no longer a predicate: no other syntax exists.
- **Evidence.** Lean. That ES2022's fragment is this one is a reading of its §2.2.
- **For the rewrite.** The definition of the syntax. The translation to ES2022's rays goes to the appendix on sources. Merge with F2 and F4.

#### F2. Selections closed under op
- **Paper.** Section 2.1, Choice 2: selections are read as sets of signed colours closed under op.
- **Lean.**
  - A selection is a set of symbols, `Symbol → Prop`.
  - In ES2022's words: `ES2022.OpClosed`, `OpClosed.mem_iff`, `colours_opClosed` and `underlyingSymbols_colours` give a bijection between sets of symbols and op-closed signed selections.
  - `ES2022.dual_iff`: for an op-closed selection, duality is complementarity on the underlying symbols.
- **Hypotheses.** `OpClosed A`, in the bridge lemmas only.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Same: the paper's choice is the library's definition.
- **Evidence.** Lean. Reading ES2022's "set of colours" as op-closed is by hand.
- **For the rewrite.** One sentence in the definitions. Merge with F1 and F4.

#### F3. Signed selections not closed under op
- **Paper.** Section 2.1: with signed selections not closed under op, a link dual for A ∪ B but for neither A nor B gives a further failure of ES2022's Theorem 3.18. This is outside the paper's scope.
- **Lean.**
  - `ES2022.SignedSelections.not_theorem318`, for every reading: Φ = [+a(X)] ⊎ [−a(Y)], A = {+a}, B = {−a}.
  - `not_theorem318_second`: the second equation fails too.
  - `not_theorem6410`: the thesis's Theorem 64.10 fails.
- **Hypotheses.** None beyond the paper's. The unbound Φ′ is read as ∅, as ES2022's proof does.
- **Completion.** ES2022's saturation. The library cannot express this selection.
- **Observation.** Both readings.
- **Compared with the paper.** More general: the second equation and the thesis's Theorem 64.10 fail as well.
- **Evidence.** Lean. The readings of "set of colours" and of Φ′ are by hand.
- **For the rewrite.** At most a line in the appendix on sources. A calculus that selects symbols cannot state it.

#### F4. No literal is complementary to itself
- **Paper.** No objective ray is dual to itself.
- **Lean.** `Literal.not_complementary_self`. In ES2022's words, `ES2022.not_dual_self`, for every selection, op-closed or not.
- **Hypotheses.** None.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Same.
- **Evidence.** Lean.
- **For the rewrite.** One sentence: complementary literals have opposite signs. Merge with F1 and F2.

#### F5. A simple ray linking graph leaves no saturated diagram with an edge
- **Paper.** Section 2.3: read with occurrences of rays as vertices, ES2022's condition that the ray linking graph be simple leaves no saturated diagram with an edge.
- **Lean.** `ES2022.SimpleDiagram.not_saturated_of_edge` and `edgeCount_eq_zero_of_saturated`, for every constellation and selection.
- **Hypotheses.** None.
- **Completion.** ES2022's maximality among simple diagrams.
- **Observation.** Not applicable.
- **Compared with the paper.** Same.
- **Evidence.** Lean. Reading the graph with occurrences as vertices is by hand. The other readings are not in Lean.
- **For the rewrite.** The appendix on sources, with a remark in the definitions on why links are disjoint.

#### F6. ES2022's correctness
- **Paper.** ES2022's correctness erases colours before unifying. For dual rays it comes to the same as Definition 2.8.
- **Lean.**
  - `ES2022.Diagram.Correct`.
  - `solves_problem_iff` and `solves_equations_iff`: the unification problem has the solutions of the library's equations.
  - `correct_iff_solvable`: a diagram is correct exactly when its interaction is solvable.
- **Hypotheses.** None; any selection.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Same.
- **Evidence.** Lean. That `Diagram.problem` is the problem ES2022 prints (its Definitions 2.21 and 2.23) is by hand.
- **For the rewrite.** The appendix on sources, merged with the bridge of F7 into one correspondence result.

#### F7. Execution, one clause for each class
- **Paper.** Definition 2.11(1): the execution has one star for each class, with its variables renamed apart.
- **Lean.**
  - `Execution P A c`: the accepted interactions up to isomorphism.
  - `Execution.rep`, `Execution.resolvent`: a representative, and its resolvent.
  - `Execution.resolvent_mk_variant`, `Interaction.Iso.resolvent_variant`, `Interaction.resolventWith_variant`: the resolvent of a class depends neither on the representative nor on the principal unifier, up to variants.
  - In ES2022's words: `ES2022.Execution.toExecution` and `ofExecution`, inverse to each other by `ofExecution_toExecution` and `toExecution_ofExecution`, and `actualisation_variant_resolvent`. For an op-closed selection, ES2022's classes are the library's, with variant resolvents.
- **Hypotheses.** `DecidableEq Symbol`. The bridge needs `OpClosed A`.
- **Completion.** Any completion. The bridge is for structural maximality.
- **Observation.** Clauses up to variants.
- **Compared with the paper.** More general: any completion and any index type.
- **Evidence.** Lean.
- **For the rewrite.** The definition is core. The bridge goes to the appendix with F6.

#### F8. Execution as a set of entries
- **Paper.** Definition 2.11(2): the entries of an execution are its stars up to renaming and reordering.
- **Lean.**
  - `Readings.SameClauses`: each clause of either family is a variant of one of the other.
  - `Execution.SameResolvents` (≃_E), and `Execution.sameResolvents_iff`, its form with every accepted interaction in place of the representatives.
  - `Clause.Variant.renaming`: variants differ by a permutation of items and a renaming of variables.
- **Hypotheses.** `DecidableEq Symbol`.
- **Completion.** Any, and independently on each side.
- **Observation.** Sets of resolvents.
- **Compared with the paper.** Reformulated: there is no object "the set of entries", only the relation ≃_E between executions. The converse of `Variant.renaming` is not stated.
- **Evidence.** Lean.
- **For the rewrite.** Core: the readings of an execution. Merge with Definition 2.13 (`Execution.SameCounts`, ≃_#), which the results map also lists under this item.

#### F9. The loop [+b(X), −b(X)]
- **Paper.** Remark 2.15: the star has infinitely many classes, its cyclic covers, and the single entry [ ].
- **Lean.**
  - `Examples.Loop.not_finiteClasses`: infinitely many classes, for every completion.
  - `execution_resolvent_eq_nil`, `execution_resolvent_variant`: every class has resolvent [ ], for closure and structural maximality.
  - `nonempty_execution`.
  - `cover_loop`, `cycle_accepted`, `cycle_not_isomorphic`: the cycles are covers of the loop, they are accepted, and different lengths give different classes.
- **Hypotheses.** The symbol b is selected. This is weaker than selecting every symbol.
- **Completion.** Infinitely many classes holds for every completion. The single resolvent holds for closure and structural maximality; nothing is claimed for `.all`.
- **Observation.** Counts of classes, and the set of resolvents.
- **Compared with the paper.** More general on completions. Narrower than Remark 2.15: that every class is a cycle is not stated. The classification lemma `Examples.Cycles.isomorphic_cycleAt` exists, and it is used only for Example 3.6.
- **Evidence.** Lean.
- **For the rewrite.** An example: finiteness counts classes, not resolvents. Merge with F13.

#### F10. The triples 𝒜, 𝒜′ and ℬ refute associativity
- **Paper.** The triples 𝒜 (consumption), 𝒜′ (competition, on counts) and ℬ (drop-out) refute ES2022's Theorem 5.20 and the thesis's §69.43 (Table 2). Through 𝒜′ and ℬ they give Examples 3.4(1) and 3.5(2), and rows 1 and 3 of Table 4.
- **Lean.**
  - 𝒜: `ES2022.Consumption.not_theorem520_tripleA`, `not_theorem6943_tripleA`, for every reading; `Examples.TripleA.bracketings_differ`, `left_faithful`, `right_unfaithful`.
  - 𝒜′: `ES2022.Competition.not_theorem520_counts`, `not_theorem6943_counts`; `Examples.Competition.OnCounts.bracketings_differ` (4 classes against 2), `sameResolvents`, `not_sameCounts`.
  - ℬ: `ES2022.DropOut.not_theorem520`, `not_theorem6943`, for every reading; `Examples.DropOut.bracketings_differ`, `not_sameResolvents`.
  - Rows 1 and 3: `Examples.Irredundance.SeparatedFailsOnCounts.row` and `FindsPartnersFailsByDropOut.row`, each with every condition of Definition 4.3 checked.
- **Hypotheses.** None beyond the paper's. The source premises are proved: the witnesses are ground, and the third party links nothing outside itself or is empty.
- **Completion.** Structural maximality. Under closure, on symbol c, 𝒜′ still separates the bracketings on counts and not on sets (`Examples/Staging/ClosedCompetition`). The staging of Example 3.5(1), 𝒜's right bracketing without its third clause, keeps the resolvents and changes the counts (`Examples/Staging/ClosedConsumption`). ℬ's right bracketing, where drop-out occurs, gives the same resolvents and the same counts (`Examples/Staging/ClosedDropOut`).
- **Observation.** 𝒜 and ℬ in both readings; 𝒜′ on counts only, since the two sides agree on sets.
- **Compared with the paper.** More general. The row theorems check every condition, and the source refutations hold for op-closed selections, which implies they hold as printed (`ES2022.Theorem520.opClosed`).
- **Evidence.** Lean. The readings of ES2022's Definition 3.15 and the thesis's §64.7 are by hand: walks with at least one edge, with the n-ary set computed inside the union.
- **For the rewrite.** Counterexamples to associativity: consumption, competition and drop-out. The source statements go to the audit appendix. Under closure the drop-out of ℬ disappears, and the consumption of Example 3.5(1) becomes competition, in Lean (C1), so the paper can present consumption and drop-out as effects of structural maximality.

#### F11. Consumption refutes ES2022's Lemma 3.17
- **Paper.** [+c] ⊎ [−c] against [−c] refutes ES2022's Lemma 3.17 (Section 3.2, Table 2). Example 3.5(1): S = {[ ], [−c]}, while U = {[ ]}, from two classes.
- **Lean.**
  - `ES2022.Consumption.not_lemma317`: for op-closed selections, in every reading.
  - `not_lemma317_all`: as printed.
  - `Examples.Consumed.not_sameResolvents`, with the listings `Consumed.listing` and `Three.listing`.
- **Hypotheses.** None beyond the paper's. The premise is proved: the witness is ground.
- **Completion.** Structural maximality.
- **Observation.** Both readings.
- **Compared with the paper.** Same.
- **Evidence.** Lean. The reading of Definition 3.15 is by hand. Under ES2022's stronger gloss ("no path from one constellation to the other") the witness does not meet the premise, as the paper says.
- **For the rewrite.** The consumption case of lost eligibility, and an audit row.

#### F12. The instantiation example refutes the adjunction
- **Paper.** Example 3.5(3): U has exactly one class and S does not. This refutes ES2022's Corollary 5.22 and the thesis's §69.46 (Table 2), and gives row 4 of Table 4.
- **Lean.**
  - `ES2022.Adjunction.not_corollary522_one`, `not_corollary522_roots`, `not_corollary6946_one`, `not_corollary6946_roots`, for every reading.
  - `Examples.Eligibility.direct_maximal`: one class, [d]. `staged_maximal`: exactly three classes, [+e(a)], [−e(b)] and [d].
  - `Examples.Irredundance.BothFailByInstantiation.row`.
- **Hypotheses.** None beyond the paper's. The premises are proved: Φa and Φb are ground, and no ray of one is dual to a ray of the other.
- **Completion.** Structural maximality. Under closure both sides have the single class [d] (`Examples.Eligibility.direct_closed`, `staged_closed`).
- **Observation.** ⊥1 and ⊥R in both readings, and the classes and resolvents of both sides.
- **Compared with the paper.** More general: S has exactly three classes, the failure holds in both readings, and row 4's conditions are checked.
- **Evidence.** Lean. The readings of the premises are by hand.
- **For the rewrite.** A central example: here closure and structural maximality part. The source statements go to the audit appendix.

#### F13. The automorphisms of the loop's covers are cyclic
- **Paper.** The automorphism groups of the covers of the loop [+b(X), −b(X)] are cyclic (Example 3.6). The paper places this "in the library's experiments".
- **Lean.**
  - `Examples.Loop.aut_cyclic`: every automorphism of the cycle of n instances is a rotation on its instances.
  - `eq_rotation`, `rotation_trans`, `rotation_inj`: the rotations form a group of order n.
  - `cover_loop`, `cycle_not_isomorphic`.
- **Hypotheses.** `0 < n`.
- **Completion, observation.** Not applicable: these are automorphisms of interactions.
- **Compared with the paper.** Same, for the cycles of the loop. The statement is not made for the cycles of Example 3.6, whose instances are of another clause. `Examples.Cycles.cycleAt i₀ n` has the same instances and links for every clause i₀, so the proof carries over unchanged; this is by hand.
- **Evidence.** Lean for the cycles of the loop. For the cycles of Example 3.6 the proof carries over unchanged; this is by hand.
- **For the rewrite.** An example, with F9 and Example 3.6. The words "in the library's experiments" are out of date.

#### F14. Rows 2, 5 and 6 of Table 4
- **Paper.** Rows 2, 5 and 6 of Table 4: the conditions hold and fail as the row says, and the row's differing resolvent belongs to one side only. Row 2 is Example 3.4(2).
- **Lean.**
  - `Examples.Irredundance.SeparatedFailsOnSets.row`, `KeepsPartnersFails.row` and `FindsPartnersFails.row`, each with every condition checked.
  - `Examples.Competition.OnSets.not_sameResolvents`, with the full sets in `OnSets.Union.resolventsAre` and `OnSets.Staged.resolventsAre`.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Structural maximality. Row 2 also holds under closure on symbol c (`Examples/Staging/ClosedCompetition`).
- **Observation.** Sets of resolvents.
- **Compared with the paper.** Same. For rows 5 and 6, only the differing resolvent is computed, not Table 4's full sets.
- **Evidence.** Lean.
- **For the rewrite.** Part of Proposition 4.20, which `Examples/Staging/Irredundance` now proves for every row. Present the seven rows as one result (F10, F12, F14, F15).

### F15–F30: the audit of the sources, and the old library's staging results

#### F15. Row 7 of Table 4: witness symmetry
- **Paper.** Example 3.6: the expansion is not injective. The paper says "its counts are not formalised". Example 3.6 gives U ≃_E S, with [a, d] once in U and twice in S, and [a, a, d] once in U and three times in S.
- **Lean.**
  - `Examples.WitnessSymmetry.expand_not_injective`, for structural maximality and for closure.
  - `direct_maximal`, `staged_maximal` and their closure forms: exactly one direct class and exactly two staged classes with resolvent [a, d].
  - `Examples.Irredundance.RigidFails.row`, `not_sameCounts`, `not_rigid`, `symmetry`.
- **Hypotheses.** None; this is a single example.
- **Completion.** Structural maximality, and closure.
- **Observation.** Counts of classes, for the resolvent [a, d].
- **Compared with the paper.** More general than the item: the counts for [a, d] are proved, and they survive closure. Narrower than Example 3.6: the counts for [a, a, d] and U ≃_E S are not stated.
- **Evidence.** Lean for [a, d]; the rest of Example 3.6 is by hand.
- **For the rewrite.** The main example of witness symmetry, which closure does not remove. "Its counts are not formalised" is out of date.

#### F16. Colour bracketing by instantiation refutes ES2022's Theorem 3.18
- **Paper.** The instantiation witness [+a(X), +b(X)] ⊎ [−b(0)] ⊎ [−a(Y), +c(Y)] ⊎ [−c(1)] refutes Theorem 3.18 (Section 3.2, Table 2).
- **Lean.**
  - `ES2022.ColourBracketing.not_theorem318` and `not_theorem6410`, for every reading.
  - `Examples.StagingBySymbols.first_maximal`, `staged_maximal` (two classes) and `direct_maximal` (none).
- **Hypotheses.** None beyond the paper's. The premise holds by `ES2022.noSharedVariables_empty`.
- **Completion.** Structural maximality. Under closure neither side has a class (`Examples.StagingBySymbols.staged_closed`, `direct_closed`), so nothing fails.
- **Observation.** Both readings.
- **Compared with the paper.** Same; the thesis's Theorem 64.10 fails as well.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix. Instantiation is an effect of structural maximality: under closure, staging by symbols holds on sets with no condition (`Staging.sameResolvents_twoStages_closed`).

#### F17. Colour bracketing by witness symmetry refutes Theorem 3.18
- **Paper.** A constellation whose two staged classes expand to one class refutes Theorem 3.18. The paper does not print it.
- **Lean.**
  - `ES2022.WitnessSymmetry.not_theorem318_counts`, `not_theorem6410_counts`.
  - `not_sameCounts`, with the witness [+b(x), −b(x), +a(y)] ⊎ [−a(z), d(z)] ⊎ [−a(z), e(z)].
  - `Examples.WitnessSymmetryBySymbols.direct_maximal`, `staged_maximal`, and their closure forms: exactly one and exactly two classes with resolvent [d(u), e(v)].
- **Hypotheses.** None beyond the paper's.
- **Completion.** Structural maximality. The closure listings give the same counts; that the counts differ under closure is not stated as a theorem.
- **Observation.** Counts only, and exact. On sets the two sides agree, by hand.
- **Compared with the paper.** Same, on counts. The paper does not say that the failure is on counts only.
- **Evidence.** Lean; the agreement on sets is by hand.
- **For the rewrite.** The audit appendix. Print the witness and say "on counts".

#### F18. Both colour-bracketing witnesses refute Lemma 3.17 at Φ′ = ∅
- **Paper.** Table 2: both witnesses refute ES2022's Lemma 3.17 with Φ′ = ∅, and the thesis's Lemma 64.9 likewise.
- **Lean.** `ES2022.ColourBracketing.not_lemma317`, `not_lemma649`, for every reading; `ES2022.WitnessSymmetry.not_lemma317_counts`, `not_lemma649_counts`.
- **Hypotheses.** None beyond the paper's. The premises hold for the empty Φ′.
- **Completion.** Structural maximality.
- **Observation.** Instantiation in both readings; witness symmetry on counts.
- **Compared with the paper.** Same.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix. Say that the witness-symmetry half is on counts only.

#### F19. ES2022's Lemma 5.2, witness by witness
- **Paper.** Table 2's row for Lemma 5.2 has four witnesses:
  1. [+c] ⊎ [−c] against [−c], for ⊥1 and ⊥R on sets;
  2. [+c, +d] ⊎ [−c] against [−c, −d], "separated by ⊥R alone, on sets";
  3. K ⊎ [d] against [−e], for ⊥1 and ⊥R in both readings;
  4. G ⊎ K against [−b, −b′, −e], for ⊥fin in both readings.
- **Lean.**
  1. `ES2022.Consumption.not_lemma52_one_entries`, `not_lemma52_roots_entries`.
  2. `ES2022.TwoColours.not_lemma52_roots_entries`, and also `not_lemma52_one_counts` and `not_lemma52_fin_counts`.
  3. `ES2022.DropOutUncoloured.not_lemma52_one`, `not_lemma52_roots`.
  4. `ES2022.DropOutCycles.not_lemma52_fin`.
  
  An extra witness, not in Table 2: `ES2022.DropOut.not_lemma52_one` (K ⊎ G against [−e]).
- **Hypotheses.** None beyond the paper's. The witnesses are ground, so the premise holds.
- **Completion.** Structural maximality, every symbol selected.
- **Observation.** As listed.
- **Compared with the paper.** Same for witnesses 1, 3 and 4. For witness 2, Lean adds ⊥1 and ⊥fin on counts. "⊥R alone" (that ⊥1 and ⊥fin do not separate the pair on sets) is by hand.
- **Evidence.** Lean, except "alone".
- **For the rewrite.** The audit appendix.

#### F20. ES2022's Lemma 5.12
- **Paper.** The witnesses of Lemma 5.2, through behaviours. The lemma has no premise.
- **Lean.** `ES2022.not_lemma512`: a pair that refutes the equivalence of Lemma 5.2 refutes Lemma 5.12, through the behaviour {Φ′}^⊥. It has nine instances, one for each refutation of Lemma 5.2.
- **Hypotheses.** None.
- **Completion.** Structural maximality, every symbol selected.
- **Observation.** As in F19.
- **Compared with the paper.** Same, by one general lemma. With no premise, the failure holds under every reading of Definition 3.15.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix. Add Lemma 5.12 to the statements that fail even under ES2022's stronger gloss.

#### F21. The triple ([+c], [−c], [−c]) refutes Theorem 5.20
- **Paper.** Table 2: the consumption triple refutes associativity, ES2022's Theorem 5.20.
- **Lean.** `ES2022.Consumption.not_theorem520`, for every reading.
- **Hypotheses.** None beyond the paper's. The triple is ground.
- **Completion.** Structural maximality.
- **Observation.** Both readings.
- **Compared with the paper.** Same.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix.

#### F22. The same triple refutes Theorem 5.21 for ⊥1 on sets
- **Paper.** Table 2: Theorem 5.21 fails for ⊥1 on sets.
- **Lean.** `ES2022.Consumption.not_theorem521_one_entries`.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Structural maximality.
- **Observation.** ⊥1, on sets.
- **Compared with the paper.** Same. Both understate the failure. Ex([−c] ⊎ [−c]) is [−c] ⊎ [−c], so this instance is also an instance of Corollary 5.22, which fails for ⊥R on sets (`not_corollary522_roots_entries`). So Theorem 5.21 fails for ⊥R on sets too. This is by hand; Lean does not state it.
- **Evidence.** Lean for the paper's statement. That Theorem 5.21 fails for ⊥R on sets too is by hand.
- **For the rewrite.** The audit appendix, adding ⊥R on sets.

#### F23. The drop-out triples refute Theorem 5.21 and the thesis's §69.44
- **Paper.** The drop-out triples refute ES2022's Theorem 5.21 and the thesis's §69.44, for ⊥1, ⊥R and ⊥fin in both readings, with an inert third party. The triples are ([−e], K, G), ([−e], K, [d]) and ([+f, −f, −e], K, ∅).
- **Lean.** `ES2022.DropOut.not_theorem521_one`, `not_theorem6944_one`; `ES2022.DropOutUncoloured.not_theorem521_roots`, `not_theorem6944_roots`; `ES2022.DropOutCycles.not_theorem521_fin`, `not_theorem6944_fin`. All three hold in every reading, and the third parties are separated (`DropOut.separated_G`, `DropOutUncoloured.separated_D`, `DropOutCycles.separated_empty`).
- **Hypotheses.** None beyond the paper's. The premise of §69.44 is proved by `noSharedRays₃_of_separated`.
- **Completion.** Structural maximality.
- **Observation.** Both readings, for each test.
- **Compared with the paper.** Same. The premise of §69.44 is now proved, read with walks, where the paper had a surrogate.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix. The paper's star [+f, −f, −e] is `DropOutCycles.J` = [+a, −a, −e] in Lean, the same star with f renamed a.

#### F24. ES2022's Corollary 5.22: the consumption witnesses
- **Paper.** Table 2: ([+c], [−c], [−c]) on sets, and ([+c, +d], [−c], [−c, −d]).
- **Lean.** `ES2022.Consumption.not_corollary522_one_entries`, `not_corollary522_roots_entries`; `ES2022.TwoColours.not_corollary522_roots_entries`, `not_corollary522_one_counts`, `not_corollary522_fin_counts`.
- **Hypotheses.** None beyond the paper's. The witnesses are ground.
- **Completion.** Structural maximality.
- **Observation.** The one-symbol triple fails for ⊥1 and ⊥R on sets. The two-symbol triple fails for ⊥R on sets, and for ⊥1 and ⊥fin on counts.
- **Compared with the paper.** Same. Lean names the tests, which Table 2 omits for the two-symbol triple.
- **Evidence.** Lean. That ⊥1 and ⊥fin do not separate the two-symbol triple on sets is by hand.
- **For the rewrite.** The audit appendix, naming the tests.

#### F25. The thesis's §69.46: the consumption witnesses
- **Paper.** §69.46 fails for the two consumption triples. "No link across Φa and Φb" (F27) serves as a surrogate for the premise, read over Φa ⊎ Φb. The one-symbol triple separates the two sides only on sets, while the thesis counts classes.
- **Lean.**
  - `ES2022.Consumption.not_corollary6946_one_entries`, `not_corollary6946_roots_entries`.
  - `ES2022.TwoColours.not_corollary6946_roots_entries`, `not_corollary6946_one_counts`, `not_corollary6946_fin_counts`.
  - `ES2022.Consumption.counts_iff`: on counts the one-symbol triple separates nothing.
  - The premise, read with walks over Φa ⊎ Φb, is proved by `Consumption.noSharedRays_minusMinus` and `TwoColours.noSharedRays_ab`.
- **Hypotheses.** None. The premise is proved, not assumed.
- **Completion.** Structural maximality.
- **Observation.** As in F24. In the thesis's reading, on counts, the failure rests on the two-symbol triple, for ⊥1 and ⊥fin.
- **Compared with the paper.** More general: the premise is formalised and proved, and "only on sets" is proved.
- **Evidence.** Lean. The choice of reading is by hand. Read over Φf ⊎ Φa ⊎ Φb, the premise would exclude both witnesses; this is by hand.
- **For the rewrite.** The audit appendix. The word "surrogate" is out of date.

#### F26. An inert third party meets the premise of the thesis's §64.7
- **Paper.** The third constellation is inert, as a surrogate for the premise of §64.7. "That this empties the set of §64.7 is our reading" (Section 3.3).
- **Lean.**
  - `ES2022.Separated`.
  - `ES2022.noSharedRays₃_of_separated` and `noSharedVariables₃_of_separated`: if any one of the three parties is separated, nothing is shared, for §64.7 read with walks and for Definition 3.15.
  - `separated_of_isolated`, and the instances `DropOut.separated_G`, `DropOutUncoloured.separated_D`, `DropOutCycles.separated_empty`.
- **Hypotheses.** As stated.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** More general: "our reading" is now a theorem, for walks, for any one of the parties, and for Definition 3.15 too.
- **Evidence.** Lean for walks. Paths and single links are walks, so the conclusion holds for them too; this is by hand.
- **For the rewrite.** The audit appendix, as a lemma.

#### F27. No link across Φa and Φb
- **Paper.** For the two consumption triples, no ray of Φa is dual to a ray of Φb, as a surrogate for the premise of §69.46.
- **Lean.** `ES2022.NoLinkAcross`, with `NoLinkAcross.noSharedRays`, `NoLinkAcross.noSharedVariables` and `noLinkAcross_of_isolated`. The instances are `Consumption.noSharedRays_minusMinus` and `TwoColours.noSharedRays_ab`.
- **Hypotheses.** As stated.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** More general: the condition is proved to give the premise itself, for §69.46 read with walks over Φa ⊎ Φb, and for Definition 3.15's two-party premise.
- **Evidence.** Lean.
- **For the rewrite.** The audit appendix.

#### F28. Staging by symbols on sets, in both orders
- **Paper.** Remark 4.19: the old library's colour-staged confluence on sets, under semantic separation and normalisation for each order of the stages; compare Proposition 4.18.
- **Lean.**
  - `Staging.sameResolvents_confluence`: Ex_B(Ex_A Φ) ≃_E Ex_{A∪B} Φ, and the same in the other order, from `OnlyRenames` and `EveryClauseInClass` for both orders.
  - `Staging.sameResolvents_stages_comm`: Ex_B(Ex_A Φ) ≃_E Ex_A(Ex_B Φ).
  - `Staging.keepsPartnersInResolvents_of_onlyRenames`, and `Staging.sameResolvents_twoStages`: Proposition 4.18 on sets, from (Lc) alone.
  - The converse fails: `Examples.OnlyRenames.not_onlyRenames` and `sameResolvents_twoStages_example`.
- **Hypotheses.** Variables are renamed by an injective map rather than a permutation, and A and B need not be disjoint.
- **Completion.** Structural maximality.
- **Observation.** Sets of resolvents.
- **Compared with the paper.** More general: a corollary of Proposition 4.18, which is now proved in Lean. The paper lists Proposition 4.18 as a hand proof.
- **Evidence.** Lean.
- **For the rewrite.** A remark after Proposition 4.18. Under closure, staging by symbols holds on sets with no condition.

#### F29. Pre-execution next to a programme without the first-stage symbols
- **Paper.** Section 4.9 and Proposition A.4, on sets, under semantic separation and normalisation. The proof is by hand, through hiding.
- **Lean.** `Staging.sameResolvents_preExecution`: Ex_{A∪B}(Ex_A Φ ⊎ Φ′) ≃_E Ex_{A∪B}(Φ ⊎ Φ′), when A is private to Φ, `OnlyRenames Φ A B` and `EveryClauseInClass Φ A`. `sameResolvents_preExecution_second` does the same with the second stage on B.
- **Hypotheses.** As stated. The library's A is the paper's first stage, which the paper calls B; A and B need not be disjoint.
- **Completion.** Structural maximality.
- **Observation.** Sets of resolvents.
- **Compared with the paper.** More general, and proved through the staging conditions instead of through hiding. Its shape is ES2022's Lemma 3.17, repaired on sets.
- **Evidence.** Lean.
- **For the rewrite.** A remark: Lemma 3.17 repaired on sets. Under closure, privacy alone suffices (`Staging.sameResolvents_closed`).

#### F30. Associativity and the trefoil property for linear located programmes
- **Paper.** Section 4.9: associativity and the trefoil property for colour-separated linear pairs, where each ray has at most one partner, and the adjunction. The paper sketches, "not checked here", that Corollary 4.8 subsumes them.
- **Lean.**
  - `LocatedLinear`: located on A, at most one partner, finitely many clauses.
  - `Staging.sameResolvents_bracketings_of_locatedLinear`: associativity on sets.
  - `Staging.sameCounts_bracketings_of_locatedLinear`: associativity on counts, when the union has finitely many classes.
  - `Orthogonal.trefoil_*_of_locatedLinear` and `adjunction_*_of_locatedLinear`: ⊥fin and ⊥1, on sets and on counts.
  - The sketch's steps: `AtMostOnePartner.separated`, `Located.keepsEachPartner`, `Located.everyClauseInClass`, `Staging.ConditionsHold.rigid_of_finiteClasses_direct`.
- **Hypotheses.** Every stage is on A. One pattern per symbol replaces the old condition on locations.
- **Completion.** Structural maximality.
- **Observation.** Sets and counts, for ⊥fin and ⊥1.
- **Compared with the paper.** More general: ⊥1 on counts is added, and the sketch is now a proof.
- **Evidence.** Lean. The located corollaries of F28 and F29 are not stated (`reconstruction.md`, §4.5).
- **For the rewrite.** A remark, as a corollary of the general staging theorems.

### F31–F44: unification, covers, and the theory of staging

Notation for this part:
- **(Sep), (L1), (L2), (Rig).** These are `Staging.Separated`, `KeepsPartners`, `FindsPartners` and `Rigid`.
- **One selection.** Under structural maximality, every result about executions uses one selection for both stages, as the paper does. The expansion of a complete interaction is complete only when the second-stage symbols lie inside the first-stage ones (`Staging.complete_expand_maximal`, hypothesis `hCA`). With A ⊆ C, that forces A = C.
- **Closure.** Under closure the first stage is on A and the second on any C ⊇ A. The hypothesis `Private Ψ' A` (no literal of Ψ′ on a symbol of A) takes the place of (Sep), (L1) and (L2).

#### F31. Complementarity descends from instances
- **Paper.** Fact 2.3: if μ(r) ⋈ ν(s), then r ⋈ s.
- **Lean.** `Literal.Complementary.of_subst`; in ES2022's words, `ES2022.Dual.of_subst`, for any selection.
- **Hypotheses.** None.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Same. ES2022's ranked terms enter only through the encoding of `Sources/RankedTerms`; the fact is not restated for them.
- **Evidence.** Lean.
- **For the rewrite.** A one-line lemma, used by Corollary 2.18, Proposition 4.16 and the reattachments of Proposition 4.10.

#### F32. Structural maximality is the absence of linkable unlinked items
- **Paper.** Fact 2.10: a ray-injective diagram is saturated if and only if none of its free ports is linkable.
- **Lean.**
  - `Interaction.complete_maximal_iff`: an admissible interaction is structurally maximal exactly when no admissible interaction strictly extends it.
  - In ES2022's words, for op-closed selections: `ES2022.Diagram.saturated_iff_not_linkable`, `saturated_iff_complete`, `saturated_iff_not_strictlyExtends`.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Structural maximality.
- **Observation.** Not applicable.
- **Compared with the paper.** Same, read the other way round. The library defines structural maximality by the required literals, and the fact says this is maximality.
- **Evidence.** Lean.
- **For the rewrite.** One sentence that justifies the name. The ES2022 forms go to the appendix on sources.

#### F33. Staged unification
- **Paper.** Fact 2.16. The appendix covers item (1) only: every solution of P ∪ Q factors through a principal solution u of P. Item (2), that τ ∘ u is principal when τ is principal for u(Q), is proved by hand.
- **Lean.**
  - `FiniteUnification.Principal.factor_append`: item (1).
  - `FiniteUnification.Principal.compose_append`: item (2).
  - `solvable_append_iff`: P ∪ Q is solvable exactly when u(Q) is.
- **Hypotheses.** None beyond the paper's. Sets of equations are lists, and union is concatenation.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** More general than the item: both items are proved, and so is the solvability criterion.
- **Evidence.** Lean, for both items.
- **For the rewrite.** A supporting lemma: cite Lean for both items, and drop the hand proof of (2).

#### F34. Covers: a cycle gives infinitely many classes
- **Paper.** Fact 2.17. A cycle in a class gives infinitely many classes. So, when the execution is finite, every class is a tree, with no cycle, no loop and no parallel edges.
- **Lean.**
  - `Execution.not_finiteClasses_of_not_isBridge`.
  - `Interaction.Accepted.cover`, `cover_not_isomorphic`: the covers of a class along a link that is not a bridge are accepted, and covers of different degrees are not isomorphic.
  - `Execution.isTree_of_finiteClasses`, `isTree_rep_of_finiteClasses`, and `Interaction.not_isBridge_iff`.
  - `Interaction.IsTree.not_loop`, `IsTree.not_parallel`.
- **Hypotheses.** None.
- **Completion.** Any completion, and any selection.
- **Observation.** Finitely many classes.
- **Compared with the paper.** More general: every completion and every selection. "An edge on a cycle" is read as "a link that is not a bridge".
- **Evidence.** Lean.
- **For the rewrite.** A supporting lemma for Proposition 4.12 and Corollary 4.13, stated once for every completion.

#### F35. A stuck clause
- **Paper.** Lemma 3.3: if K = [−c, +c, +c, +e] is the only star with a ray of colour c, then no saturated diagram contains K.
- **Lean.**
  - `Interaction.stuckClause_not_mem_instances_maximal` and `stuckClause_not_mem_instances_closed`, for any argument terms.
  - `Interaction.not_mem_instances_of_countLiterals_ne`: a clause with unequal numbers of +s and −s literals, which is the only clause with s-literals, is in no admissible complete interaction whose completion requires its s-literals.
- **Hypotheses.** c ≠ e, and c is selected. "The only star" is read as: every clause with a c-literal is K.
- **Completion.** Structural maximality and closure; the general form, any completion that requires the literals.
- **Observation.** Not applicable.
- **Compared with the paper.** More general: any argument terms, closure too, and a general counting criterion.
- **Evidence.** Lean.
- **For the rewrite.** The mechanism behind drop-out. State the counting criterion, with K as its instance.

#### F36. Expansion and contraction; Corollary 4.9
- **Paper.**
  - Lemma 4.5: expansion keeps correctness and the resolvent; isomorphic interactions have isomorphic expansions; under (L1) and (L2) it keeps saturation.
  - Lemma 4.6: under (Sep), blocks are correct and saturated; the contraction is correct and saturated, with the same resolvent; and contraction is a section of expansion up to isomorphism.
  - Corollary 4.9: a resolvent of U only means that (Sep) fails, and a resolvent of S only means that (L1) or (L2) fails.
- **Lean.**
  - Lemma 4.5: `Staging.expand_spec`, `Staging.Isomorphic.expand`, `complete_expand_maximal` and `complete_expand_closed`, combined as `accepted_expand_maximal` and `accepted_expand_closed`.
  - Lemma 4.6(1), in `Staging/Blocks`: `admissible_blockOf`, `solvable_blockOf`, `complete_blockOf_maximal` (under (Sep)), `complete_blockOf_closed` (under `Private`).
  - Lemma 4.6(2) and (3): `Staging.Contraction` with `.admissible`, `.solvable`, `.resolvent_variant`, `.complete` and `.iso`. Existence: `Contraction.nonempty`, `exists_class_of_blocks`.
  - Corollary 4.9: `Staging.not_separated_of_direct_only`, `not_keepsPartners_or_not_findsPartners_of_staged_only`.
- **Hypotheses.** None beyond the paper's. A contraction is the paper's choice of block representatives, given as data.
- **Completion.** Lemma 4.5(1)–(2) and Lemma 4.6(2)–(3): any. Lemma 4.5(3): structural maximality with one selection, or closure. Lemma 4.6(1): both. Corollary 4.9: structural maximality.
- **Observation.** Resolvents up to variants, for each interaction. Corollary 4.9 compares sets of resolvents.
- **Compared with the paper.** Same in the paper's setting. More general elsewhere: generic pieces, and closure.
- **Evidence.** Lean.
- **For the rewrite.** Core: every result of Section 4 rests on expansion and contraction. Corollary 4.9 could merge with Proposition 4.10(3).

#### F37. Expansion is onto, and one-to-one under (Rig)
- **Paper.** Theorem 4.7: under (Sep), (L1) and (L2), expansion induces a surjection q from the staged classes to the direct classes that keeps resolvents. If moreover (Rig) holds, q is a bijection.
- **Lean.**
  - Structural maximality: `Staging.expandMaximal` with `resolvent_expandMaximal`. `expandMaximal_surjective` needs (Sep), (L1) and (L2). `expandMaximal_bijective` adds (Rig). `expandMaximal_injective` needs (L1), (L2) and (Rig), but not (Sep).
  - Closure: `expandClosed`, `expandClosed_surjective` (under `Private`), `expandClosed_bijective`, `expandClosed_injective`.
  - Generic pieces: `expandClass`, `expandClass_surjective`, `expandClass_injective`.
- **Hypotheses.** For structural maximality, exactly the paper's. For closure, `Private Ψ' A` replaces (Sep), (L1) and (L2).
- **Completion.** Structural maximality (one selection), closure, and any completion for generic pieces.
- **Observation.** Classes, with their resolvents up to variants.
- **Compared with the paper.** Same for structural maximality, and more general overall. Injectivity does not need (Sep), as Proposition 4.10(2) says.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem.

#### F38. Corollary 4.8: sets, inequalities and counts
- **Paper.** Corollary 4.8, under (Sep), (L1) and (L2): (1) U ≃_E S; (2) |S_η| ≥ |U_η| for every entry η; (3) under (Rig), U ≃_# S.
- **Lean.**
  - (1): `Staging.sameResolvents_maximal`.
  - (2): `exists_injective_with_maximal`, `exists_surjective_with_maximal`, `exactlyWith_le_maximal`.
  - (3), in `Staging/FiniteCase`: `sameCounts_maximal` and `exists_bijective_with_maximal`.
  - The closure forms, under `Private`: `sameResolvents_closed`, `exactlyWith_le_closed`, `sameCounts_closed`, and the per-resolvent maps.
- **Hypotheses.** None beyond the paper's. Programmes are indexed by any type, not only countable ones, so the section of q is chosen classically.
- **Completion.** Structural maximality, and closure.
- **Observation.** (1) sets of resolvents; (2) maps of classes for each resolvent, and finite counts; (3) counts.
- **Compared with the paper.** Same, for all three items.
- **Evidence.** Lean.
- **For the rewrite.** A corollary of Theorem 4.7 and Proposition 4.10(1); it could merge with them.

#### F39. Proposition 4.10: injection, fibres and the direction of failure
- **Paper.** Proposition 4.10:
  1. under (Sep), contraction gives an injection U_η → S_η;
  2. under (L1) and (L2), the fibre of q over a class is the classes of its reattachments, and it is finite. So q is injective at ε exactly when (Rig^exact) holds there; (Sep) is not needed;
  3. if |U_η| > |S_η| then (Sep) fails, and if |S_η| > |U_η| then (L1) or (L2) fails, or (Rig^exact) fails at a staged class with resolvent η.
- **Lean.**
  1. `Staging.contractMaximal`, `contractMaximal_injective`, `exists_injective_contract_maximal`, `exactlyWith_le_separated`.
  2. `Staging.expandMaximal_eq_iff`, `exists_list_of_expandMaximal_eq` (the fibre lies in a finite list), `expandMaximal_injectiveAt_iff`, `exists_injective_expand_maximal`, `exactlyWith_le_expand_maximal`, `RigidAt.of_rigid`.
  3. `Staging.not_separated_of_count`, `count_failure_maximal`.
  
  The closure forms are `contractClosed_injective`, `expandClosed_eq_iff`, `expandClosed_injectiveAt_iff`, `not_private_of_count` and `count_failure_closed`.
- **Hypotheses.** None beyond the paper's. The injection of item 2 for one resolvent η needs (Rig^exact) only at the classes with resolvent η.
- **Completion.** Structural maximality, closure, and any completion for generic pieces.
- **Observation.** Classes; maps of classes for each resolvent; fibres.
- **Compared with the paper.** Same, for all three items. Item 3 is stated with injections: "no injection U_η → S_η" in place of |U_η| > |S_η|. The paper's hypothesis implies Lean's.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem. It contains Corollary 4.8(2) and the injectivity half of Theorem 4.7.

#### F40. Rigidity: a tree has no non-trivial automorphism
- **Paper.** Lemma 4.11: an interaction whose multigraph is a finite tree has no automorphism other than the identity.
- **Lean.** `Interaction.Iso.toFun_eq_self_of_isTree`: every automorphism of an admissible tree fixes every instance.
- **Hypotheses.** None. Neither solvability nor a completion is assumed.
- **Completion, observation.** Not applicable.
- **Compared with the paper.** Same. "The identity" is "fixes every instance", since an isomorphism keeps positions.
- **Evidence.** Lean.
- **For the rewrite.** A supporting lemma for Proposition 4.12; it could be folded into that proof.

#### F41. Rigidity from finiteness
- **Paper.** Proposition 4.12: (Rig) holds when Ex(Ψ) is finite, or when Ex(Ψ′ ⊎ Ψ) is finite and (L1) and (L2) hold.
- **Lean.**
  - `Staging.Rigid.of_finiteClasses`: first case, for any completion of either stage.
  - `Rigid.of_finiteClasses_direct_maximal`: second case, under (L1) and (L2).
  - `Rigid.of_finiteClasses_direct_closed`: second case under closure, with no condition.
  - Generic: `Rigid.of_finiteClasses_direct`, `Rigid.of_isTree`.
- **Hypotheses.** None beyond the paper's.
- **Completion.** First case: any. Second case: structural maximality, and closure.
- **Observation.** Finitely many classes, as a hypothesis.
- **Compared with the paper.** Same for the second case. More general for the first, and for closure.
- **Evidence.** Lean.
- **For the rewrite.** A supporting lemma for Corollary 4.13.

#### F42. The finite case
- **Paper.** Corollary 4.13: under (Sep), (L1) and (L2), if Ex(Ψ) or Ex(Ψ′ ⊎ Ψ) has finitely many classes, then U ≃_# S. The finiteness that matters is that of Ex(Ψ) or of the union, "not of the staged execution".
- **Lean.**
  - `Staging.sameCounts_maximal_of_finiteClasses` and `exists_bijective_with_maximal_of_finiteClasses`, with the paper's disjunction.
  - `finiteClasses_iff_maximal`: under (Sep), (L1) and (L2), the staged execution is finite exactly when the direct one is.
  - `bijective_of_finiteClasses_maximal`: q is a bijection when the staged or the direct execution is finite.
  - The closure forms, under `Private`.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Structural maximality, and closure.
- **Observation.** Counts, as a bijection of classes that keeps resolvents, also for each resolvent.
- **Compared with the paper.** Same, with bijections for each resolvent, and closure. `finiteClasses_iff_maximal` makes "not of the staged execution" too weak: under the three conditions, a finite staged execution suffices too.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem: the criterion that can be checked for equal counts.

#### F43. Instantiation conditions give (L1) and (L2)
- **Paper.** Proposition 4.15: (Sep), (H2′) and (Inst) imply (L1) and (L2) (Definition 4.14).
- **Lean.**
  - `Staging.keepsPartners_findsPartners_of_keepsEachPartner`, from `Separated`, `InPieces` and `KeepsEachPartner`.
  - `KeepsEachPartner.keepsPartners`: (Inst) alone gives (L1).
  - `KeepsEachPartner.findsPartners`: it gives (L2) with (Sep) and (H2′).
  - `inPieces_rep_iff`: (H2′) does not depend on the representatives.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Any completion of the first stage.
- **Observation.** Not applicable.
- **Compared with the paper.** Same when one selection is used, and more general otherwise. The library's docstrings write "(H2)" for the paper's (H2′), which the paper's macro prints with a prime.
- **Evidence.** Lean.
- **For the rewrite.** A supporting lemma, merged with Proposition 4.16.

#### F44. The ground case
- **Paper.**
  - Proposition 4.16: (Hbr) implies (Inst), and for ground Ψ, (Inst) holds trivially.
  - Corollary 4.17: for ground Ψ under (Sep) and (H2′), U ≃_E S, and U ≃_# S if Ex(Ψ) or the union is finite. Hence a ground triple whose two bracketings satisfy (Sep) and (H2′), and whose union is finite, is associative up to presentation.
- **Lean.**
  - `Staging.VariablesSeparated.keepsEachPartner`: (Hbr) gives (Inst).
  - `Ground.variablesSeparated`, `Ground.keepsEachPartner`, `Ground.keepsPartners_findsPartners`.
  - `Ground.sameResolvents` and `Ground.sameCounts`.
  - `Ground.sameCounts_bracketings`: the triple.
  - `VariablesSeparated.sameResolvents`: U ≃_E S under (Hbr), without groundness.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Proposition 4.16: any. Corollary 4.17: structural maximality with one selection; there is no closure form.
- **Observation.** Sets of resolvents, and counts.
- **Compared with the paper.** Same, in full. "Associativity up to presentation" is read as the same counts for the two staged programmes.
- **Evidence.** Lean. The example after the corollary (+e(Y) in place of +e(X)) is by hand only.
- **For the rewrite.** Corollary 4.17 is the positive associativity result. `VariablesSeparated.sameResolvents` gives its part on sets without groundness.

### F45–F50: hiding

In this part, "≈_set" and "≈" are `Programme.SameClauses` and `SameCounts`. They are finer than the paper's: labels are not renamed separately, and the obligations must be equal. In F45–F50 they occur only in conclusions.

*Note, 2026-12-22.* In Paper I as restated on structure/requirements (PR #775), a programme carries a requirement in place of obligations, and of the two requirements the corresponding relations of I Def 4.31(2) (STR-073) ask only that they agree off H and at the labels. `SameClauses` and `SameCounts` still ask for equal obligations, so they are finer than Paper I's relations too, in both respects. Since the requirement became a field of a programme, they ask for equal requirements (`Programme.SameRequirement`), which is still finer than Paper I's relations in both respects.

≡E and ≡N are `Programme.ContextEquivE` and `ContextEquivN`, and they match the paper's Definition 5.8, items 1 and 2, except for the size of their contexts. Their contexts are enriched objects of any index type in the universe, where the paper's are countable families with countable supports (Definition 5.1). So their relations may be finer than the paper's. The rewrite can adopt the library's definition, since every other result is stated for programmes of any index type.

#### F45. The embedding of plain programmes
- **Paper.** Proposition 5.3: for every constellation Φ and selection B, Ex_B(ι(Φ)) and Ex_B(Φ) have the same diagrams, classes and residual values, and the labels of the residuals are their templates. Also Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T).
- **Lean.**
  - `Programme.embedding`: hiding's acceptance on `embed P` is acceptance under structural maximality, and the classes correspond with variant resolvents.
  - `accepted_embed`, `complete_embed`, `required_embed`.
  - `residual_embed_values` and `residual_embed_labels`.
  - `embed_union`, `embedding_union`, `embed_union_sameCounts`.
- **Hypotheses.** None.
- **Completion.** Hiding's acceptance, against structural maximality.
- **Observation.** Acceptance, classes, and residual values and labels.
- **Compared with the paper.** Reformulated. "Same diagrams" becomes an equivalence of acceptance, and classes correspond through the same representative.
- **Evidence.** Lean.
- **For the rewrite.** A supporting lemma: plain execution is the enriched execution of ι(Φ).

#### F46. Hiding adequacy
- **Paper.** Theorem 5.11, for A ⊆ B and a context W in which no colour of A occurs:
  1. q is onto and keeps labelled resolvents, so the two executions are ≃_E;
  2. the fibres are the classes of the reattachments, finitely many; q is injective at a class exactly when (Rig^exact) holds there; and ≃_# holds exactly when q is injective over every η for which U_η is finite;
  3. Rig_pub(A, B) holds exactly when q is injective for every such W, and it holds for trees and for finite Cl_A(X); so it gives ≃_# against every such W, and it is not necessary for that (Remark 5.12).
- **Lean.**
  - Item 1: `Programme.expansionClass`, `expansionClass_surjective`, `hiding_resolventsAgree`, `hiding_sameClauses`.
  - Item 2: `expansionClass_eq_iff`, `exists_list_of_expansionClass_eq`, `expansionClass_injectiveAt_iff`. Also `injectiveOn_of_countsAgree` (≃_# gives injectivity over each η with finitely many classes) and `countsAgree_of_injectiveOn` (injectivity over every η gives ≃_#). The equivalence as stated, in both directions, is in the Mathlib package: `Contraction.countsAgree_iff_injective`, from the finite fibres, `Contraction.finite_fibre_expansionClass` (`TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Counts`, added after `b7524a9c`).
  - Item 3: `expansionClass_injective_of_rigidPub`, `hiding_sameCounts_of_rigidPub`, `rigidPub_of_isTree`, `rigidPub_of_finiteClasses`. The necessity of Rig_pub(A, B), by the paper's probe: `rigidPub_iff`, and `rigidPub_iff_embed` with plain contexts, the probe being `probe` (`Staging/Labelled/Probe`, added after `b7524a9c`).
- **Hypotheses.** A ⊆ B and `W.Avoids A`, as in the paper. Neither countability nor closure under op is needed. In item 3 the contexts range over the programmes whose index type lies in the universe of X's; the probe is one of them.
- **Completion.** Hiding's acceptance.
- **Observation.** Sets of labelled resolvents, and counts for each resolvent.
- **Compared with the paper.** Same. Item 1 is the same, with labelled resolvents compared up to `LabelledClause.Variant`. Item 2 is proved in both directions: ≃_# holds exactly when q is injective over every η for which U_η is finite. Item 3 is proved with the necessity of Rig_pub(A, B). Its last clause, that Rig_pub(A, B) is not necessary for ≃_#, is Remark 5.12.
- **Evidence.** Lean, except Remark 5.12, which is by hand (`reconstruction.md`, §4.5).
- **For the rewrite.** Core theorem.

#### F47. ≡E and ≡N are congruences
- **Paper.** Theorem 5.22(ii): for private colours P, ≡E and ≡N are congruences for union with objects free of P. If X ≡E Y for P, then Hide_c(X) ≡E Hide_c(Y) for P ∪ {c}; the same holds for ≡N when X and Y satisfy Rig_pub({c}, C). Whether ≡N is a congruence for hiding without rigidity is left open.
- **Lean.**
  - `Programme.ContextEquivE.union`, `ContextEquivN.union`.
  - `ContextEquivE.hide` and `ContextEquivN.hide`, for hiding any selection A, with `hide_symbol` the case of one symbol. `ContextEquivN.hide` assumes `RigidPub A all` for both objects.
- **Hypotheses.** None beyond the paper's.
- **Completion.** Hiding's acceptance, every symbol selected.
- **Observation.** ≡E (sets) and ≡N (counts).
- **Compared with the paper.** More general: any selection is hidden, not one colour. These are congruences of the library's ≡E and ≡N (see the note above this part). The open question stays open.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem: the algebra of hiding.

#### F48. Example 5.9(1)
- **Paper.** Ψ = [−c(X), +e(X)] ⊎ [+c(a)] with c private, and T = [−e(b)] ⊎ [d]. Exh_P(Ψ) is the labelled star [(+e(a) | +e(X))] with support {+e(X)}, and Ex(Exh_P(Ψ) ⊎ ι(T)) = {[d]} = Ex(Ψ ⊎ T), where plain staging gives {[+e(a)], [−e(b)], [d]}.
- **Lean.**
  - `LabelsAtWork.accepted_iff`, `class_eq_dClass`, `residual_dClass`: against ι(T), the only class is [d].
  - `plain_value_accepted`: without the label, [+e(a)] is accepted.
  - Ex(Ψ ⊎ T) = {[d]} is `Examples.Eligibility.direct_maximal`, with `resolvent_direct_d`, for the same programmes, with T first in the union. The plain staged classes are `staged_maximal`.
- **Hypotheses.** None.
- **Completion.** Hiding's acceptance, and structural maximality on the plain side.
- **Observation.** The list of classes, and the residual.
- **Compared with the paper.** Narrower: Exh_P(Ψ) is given as the paper computes it by hand, not computed from Ψ.
- **Evidence.** Lean and hand. The computation of Exh_P(Ψ) is by hand.
- **For the rewrite.** An example, with F12, since it uses the same programmes.

#### F49. Hiding twice
- **Paper.** Remark 5.25, on sets: Hide_D ∘ Hide_A and Hide_{A∪D} are ≡E, and ≡E is a congruence for hiding.
- **Lean.**
  - `Programme.hide_hide_resolventsAgree` and `hide_hide_contextEquivE`.
  - The congruence is F47's `ContextEquivE.hide`.
  - Beyond the remark: `hide_hide_sameClauses`, `hide_union_hide_sameClauses` (≈_set), and `hide_hide_sameCounts` (≈, under `RigidPub`).
- **Hypotheses.** None. A and D need not be disjoint.
- **Completion.** Hiding's acceptance.
- **Observation.** Sets of resolvents. The rows beyond the remark compare objects.
- **Compared with the paper.** Same for the remark. The rows beyond it belong to Proposition 5.21 and Theorem 5.22. The step from ≈_set to ≡E is not proved, so those rows give no ≡ result.
- **Evidence.** Lean.
- **For the rewrite.** A remark.

#### F50. Hiding on plain programmes
- **Paper.** Proposition 5.19: for objective Φ and Φ′, disjoint op-closed A and B, and no ray of Φ′ with a colour in B, Ex_{A∪B}(Hide_B(ι(Φ)) ⊎ ι(Φ′)) ≃_E Ex_{A∪B}(Φ ⊎ Φ′), and ≃_# under Rig_pub(B, A ∪ B).
- **Lean.** `Programme.hide_embed_sameClauses`; `hide_embed_sameCounts_of_injective`, `hide_embed_sameCounts_of_rigidPub`; `hide_embed_bijective_withResolvent`, a bijection for each resolvent; `avoids_embed`.
- **Hypotheses.** None beyond the paper's. A and B need not be disjoint.
- **Completion.** Hiding's acceptance, against structural maximality.
- **Observation.** Sets of resolvents, and counts for each resolvent.
- **Compared with the paper.** More general: A and B need not be disjoint.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem: hiding adequacy for plain programmes, the structurally maximal counterpart of staging by parts under closure (C2).

### C1–C6: the closure results

The paper states none of these. They come from the design note's §4.2. Each entry says what the paper has that is close.

#### C1. Structural maximality is closure on the required literals
- **Design note.** §4.2, item 1:
  - Closure's requirement depends only on symbols, and it survives staging.
  - Structural maximality's requirement is recomputed on resolvents, and it shrinks by instantiation, consumption and drop-out.
  - Competition remains under closure.
  - So under closure staging adds no resolvent. It loses by competition, and by stranding: a clause of the first part whose selected literals have all their partners in the second part occurs in no class of the first stage.
- **In the paper.** Fact 2.10 is the requirement form, and Examples 3.4 and 3.5 show the mechanisms under structural maximality. Section 7.1 describes Maestracci's saturation, which is closure. The paper has no example of stranding.
- **Lean.**
  - `Completion.Requires`; `Interaction.accepted_maximal_of_closed` and `complete_maximal_iff`.
  - Instantiation: `Examples.Eligibility` gives 1 direct class against 3 staged under structural maximality, and 1 against 1 under closure.
  - Competition under closure: `Examples/Staging/ClosedCompetition`, on counts (4 classes against 2) and on sets.
  - Under closure staging adds no resolvent, with no premise: `Staging.exists_variant_direct_closed`.
  - Consumption under closure, Ψ = [+c] ⊎ [−c] first, then Ψ′ = [−c], with c selected: the same resolvents, {[ ]}, and not the same counts, 1 staged class against 2 direct (`Examples.Consumed.closed_sameResolvents`, `closed_not_sameCounts`).
  - Drop-out under closure, Ψ = K ⊎ G first on {c}, then Ψ′ = [−e] on {c, e}: both sides are {G}, on sets and on counts (`Examples.DropOut.closed_sameResolvents`, `closed_sameCounts`); on every symbol both sides are empty (`allClosed_sameCounts`).
  - Stranding, Ψ = [+c] first, then Ψ′ = [−c], with c selected: under closure the staged execution is empty and the direct one is {[ ]} (`Examples.Stranding.closed_not_sameResolvents`); under structural maximality on every symbol both have the one class [ ] (`maximal_sameResolvents`, `maximal_sameCounts`).
- **Hypotheses.** None.
- **Completion.** Closure, and structural maximality.
- **Observation.** Acceptance, lists of classes, sets and counts.
- **Compared with the paper.** New, apart from Fact 2.10.
- **Evidence.** Lean.
- **For the rewrite.** The account of information loss: lost eligibility belongs to structural maximality, competition survives closure, and stranding is closure's own loss.

#### C2. Closure composes
- **Design note.** §4.2, item 2: staging by symbols holds with no premise, and staging by parts holds when the symbols executed first are private, on sets of resolvents.
- **In the paper.** Section 7.1 reports Maestracci's two laws, on sets. The structurally maximal analogues are Proposition 4.18 under (Lc) and Proposition 5.19.
- **Lean.**
  - `Staging.sameResolvents_twoStages_closed`: Ex_B(Ex_A Φ) ≃_E Ex_{A∪B} Φ, with no hypothesis.
  - `sameCounts_twoStages_closed`: the same on counts, under `RigidSecondStage`.
  - `sameResolvents_closed`: staging by parts, under `Private Ψ' A`.
- **Hypotheses.** Staging by parts needs `Private Ψ' A`: no literal of Ψ′ has a symbol of A. When both stages execute the same symbols, this leaves Ψ′ no literal to link, so its content is in a first stage on fewer symbols than the second. Without privacy half of it holds: staging adds no resolvent (`Staging.exists_variant_direct_closed`, C1).
- **Completion.** Closure.
- **Observation.** Sets of resolvents, and counts under rigidity.
- **Compared with the paper.** New. Against Maestracci's laws as the paper reports them: the first law is more general (the stages need not be disjoint), and the second is narrower (`Private` is stronger than "no edge of colour in C between Φ and Φ′").
- **Evidence.** Lean.
- **For the rewrite.** Core theorem. Under closure the plain staged programme composes, where structural maximality needs labels and a support (F50).

#### C3. Counting under closure
- **Design note.** §4.2, item 3: when the symbols executed first are private, expansion maps staged classes onto direct classes, with finitely many staged classes over each direct one; if either side is finite, every direct class is a tree and expansion is a bijection; so ⊥fin and ⊥1 are invariant.
- **In the paper.** The structurally maximal results: Theorem 4.7, Lemma 4.11, Proposition 4.12 and Corollary 4.13.
- **Lean.**
  - `Staging.expandClosed`, `expandClosed_surjective` (under `Private`), `exists_list_of_expandClosed_eq`, `expandClosed_injectiveAt_iff`, `expandClosed_bijective`.
  - `isTree_of_finiteClasses_closed`, `bijective_of_finiteClasses_closed`, `sameCounts_closed_of_finiteClasses`, `finiteClasses_iff_closed`, `oneClass_iff_closed`.
  - `Orthogonal.finiteClasses_staged_iff_closed`, `oneClass_staged_iff_closed`, `finiteResolvents_staged_iff_closed`, `oneResolvent_staged_iff_closed`.
- **Hypotheses.** A ⊆ C, and `Private Ψ' A`.
- **Completion.** Closure.
- **Observation.** Maps of classes, trees, counts, and ⊥fin and ⊥1 in both readings.
- **Compared with the paper.** New. "Finitely many over each direct class" follows from `Staging.exists_list_of_expandClosed_eq` and surjectivity; no single theorem states it. The design note's "closure removes (Sep), (L1) and (L2)" overstates the result: privacy takes their place, and with one selection for both stages privacy is degenerate. So these results concern a first stage on symbols private to the clauses executed first, as in hiding, and not the paper's star bracketing on every symbol.
- **Evidence.** Lean.
- **For the rewrite.** Core theorem in the hiding setting, with the invariance of ⊥fin and ⊥1 as a corollary.

#### C4. ⊥R is not invariant under staging
- **Design note.** §4.2, item 4: Φ = [p, +a, +b] + [−a] + [−a, +d] against [−b].
  - Executed at once, ⊥R holds.
  - Staged, there is one class [p], but the terms of the staged programme are [p, p], so ⊥R fails.
  - Under structural maximality both sides fail.
- **In the paper.** Table 2's ⊥R failures, under structural maximality.
- **Lean.** In `Audit/RootsStaging`, namespace `Examples.RootsStaging`: `direct_roots`, `staged_oneClass`, `staged_not_rootsSets`, `staged_not_roots`, and the structurally maximal control (`Maximal.direct_not_roots`, `Maximal.staged_not_roots`, and their forms on sets).
- **Hypotheses.** None; it is one example. The first stage is {a}, which is private, so the example lies inside C3's hypotheses.
- **Completion.** Closure, with structural maximality as the control.
- **Observation.** ⊥R on sets and counts, and ⊥1.
- **Compared with the paper.** New.
- **Evidence.** Lean.
- **For the rewrite.** A counterexample that justifies ⊥fin and ⊥1 as the tests.

#### C5. Witness symmetry survives closure
- **Design note.** §4.2, item 5. The refutation of Maestracci's counted staging laws is by hand.
- **In the paper.** Example 3.6, and Section 7.1, by hand.
- **Lean.**
  - `Examples.WitnessSymmetry.direct_closed` and `staged_closed`: 1 class against 2, with {b} then {b, e}.
  - `Examples.WitnessSymmetryBySymbols.direct_closed` and `staged_closed`, on another programme.
  - `expand_not_injective` in both modules.
- **Hypotheses.** None; these are examples.
- **Completion.** Closure, and structural maximality.
- **Observation.** Exact counts for one resolvent.
- **Compared with the paper.** For Maestracci's second law on [a, d]: the same. For the first law: narrower. Lean's witness is another programme, its stages overlap, and the order e then b is not computed.
- **Evidence.** Lean and hand. By hand: the identification with Maestracci's multisets, [a, a, d], and the order e then b.
- **For the rewrite.** A counterexample: rigidity is needed under closure too.

#### C6. MLL: closure and structural maximality agree
- **Design note.** §4.2, item 6: in the vehicles and tests of ES2022's Definition 4.27, every literal has a complementary literal, so closure and structural maximality agree, and ES2022's Theorem 4.31 carries over.
- **In the paper.** Nothing close.
- **Lean.**
  - `EveryLiteralHasPartner.requires_iff`, `complete_iff`, `accepted_iff`, `toMaximal`, `finiteClasses_iff`, `oneClass_iff`.
  - In `Sources/MLL`: `ES2022.MLL.ProofStructure.everyLiteralHasPartner`, `accepted_iff`, `oneClass_iff`, `finiteClasses_iff`.
- **Hypotheses.** `S.WellFormed`, part of ES2022's Definition 4.1; any switching and any selection.
- **Completion.** Closure against structural maximality.
- **Observation.** Acceptance, classes, ⊥fin and ⊥1.
- **Compared with the paper.** New.
- **Evidence.** Lean for the agreement. That ES2022's Theorem 4.31 carries over to closure follows from it by hand; the theorem itself is not rebuilt in Lean.
- **For the rewrite.** A remark, or the appendix on sources.
