# Core Lean library

The dependency-free Lake package `transcendental-syntax` provides the `TranscendentalSyntax` library. See the [research overview](../README.md) for the current manuscripts and their status.

## The objects

- A **term** is a variable, a symbol, or a pair of terms; lists are notation for nested pairs. A **literal** `+f(t)` or `−f(t)` is a signed symbol applied to a term, and a **clause** is a list of terms and literals. A **programme** is a family of clauses, indexed by any type.
- An **interaction** over a programme is a list of instances of its clauses and a list of links between their literals. It is admissible on a set of symbols A when its links are disjoint, join complementary literals whose symbol is in A, and connect its instances. It is **solvable** when the equations of its links have a common unifier, and its **resolvent** is what its unlinked items become under the principal one.
- An interaction is **complete** when it links every literal its **completion** requires: none, every literal on A (**closure**), or every literal on A that has a complementary literal in the programme (**structural maximality**, ES2022's saturation).
- The **execution** on A is the collection of isomorphism classes of the solvable, admissible and complete interactions, each with its resolvent. **Staging** executes some symbols first and the rest on the resolvents, and **expansion** and **contraction** relate staged and direct interactions.

The table in [`docs/reconstruction.md`, §3](../docs/reconstruction.md#3-vocabulary) maps the sources' words to these: a ray is a term, a star a clause, a constellation a programme, a colour a signed symbol, a diagram an interaction, and an actualisation a resolvent.

## Layout

The repository holds two Lake packages, the papers and their documents (paths relative to the repository root):

```
transcendental-syntax/           the core package: the library TranscendentalSyntax, with no dependencies
transcendental-syntax-mathlib/   the second package: the library TranscendentalSyntaxMathlib, on Mathlib and the core
tex/                             the four papers of the series, their ledgers and their checks
docs/                            the theory map, the vocabulary, the results map and the readings of the sources
```

The core library is `transcendental-syntax/TranscendentalSyntax.lean` and the folders below, inside `transcendental-syntax/` ([`docs/reconstruction.md`, §7](../docs/reconstruction.md#7-the-final-layout)):

```
TranscendentalSyntax/
  Terms/                 terms, lists as nested pairs, size, symbols
    Unification/         substitution, addresses, unification and the certified unifier
      Fuel/              the unifier with fuel, and the fuel it needs
  Interactions/          signs, literals, clauses, interactions, isomorphism, resolvents
  Execution/             completion, execution, observations, rigidity
    Labelled/            clauses with labelled items, and their execution
  Staging/               expansion, contraction, staging, and their counts
    Labelled/            staging labelled execution: adequacy, coherence, fibres, rigidity, probes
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

A module may import modules of its own folder and of the folders its folder reaches by the permitted edges, which `.github/scripts/check_import_boundary.py` lists and CI checks. So no theory imports `Examples/` or `Audit/`, and `Cycles/` itself imports from `Width/` only `Width/Chains/`, where Paper IV's balanced flows live. Each module's header states what it proves and under which hypotheses. `Terms/Unification/` holds the certified unifier: `TotalExecutableUnifier.solve` returns, with no fuel, either a principal unifier with its certificate or a proof that there is none. `Sources/` relates ES2022's terms, diagrams and execution to the library's, and states ES2022's proof-structures, vehicles and tests for multiplicative linear logic.

## Earlier formalisation and result maps

The [historical results map](../docs/results-map.md) and [scope audit](../docs/scope-audit.md) record the correspondence with earlier manuscripts. The four current papers now have individual [results ledgers](../tex/ledger/README.md).

## Paper IV in Lean

Paper IV (*The Resources of Execution*) has no mechanisation record, so this section records what the libraries prove of it.

- **Lemma 2.5 (Overlay, RES-006)**, in `TranscendentalSyntax/Width/Chains/OverlayAddresses.lean` (namespace `ResourceOverlay`), with addresses read from the root, as the paper reads them (`Term.subtermAt?` and `Term.VarAt`, in `TranscendentalSyntax/Terms/Unification/Addresses.lean`). For linear terms with no common variable and a principal unifier of the equation between them, `overlay_addresses` proves all four parts: the addresses of the unified term and its subterms there, the addresses of its variables, that it is linear, and its height. The proof goes through the structural overlay (`Overlay.isSome_iff`, `Overlay.varAt_iff`, `Overlay.height_eq`), whose variables a principal unifier sends to distinct variables (`principal_overlay`).
- **Lemma 2.9 (Replacing instances, RES-010)**, in `TranscendentalSyntax/Execution/Replacement.lean` and `TranscendentalSyntax/Execution/ReplacementResolvent.lean` (namespace `Interaction`), and `TranscendentalSyntax/Width/BinaryClauses/Replacement.lean` (namespace `ResourceInteraction`), for an interaction `δ` and a unifier `θ` of its equations, with the new interaction `δ.replace i' s` built as the paper builds it, from an index, a bijection of positions and a substitution for each instance of `δ` (`Replaces`, `moveOcc`). Part (1): it is accepted under completeness (`replace_accepted`), with the unifier that acts on each new instance as the substitution of that instance acts on its clause (`replaceSubst`, `itemWith_replace`, `replace_solves`); when the clause of an instance is a flow, so is the new one, up to the order of its two literals (`flow_replace`), and when the clauses of `δ` are flows and those of `δ.replace i' s` are flows written with the negative literal first, it has the links and the edges of `δ` and is a path or a cycle exactly when `δ` is, with its instances in the same order (`links_replace`, `edge_replace`, `order_replace`). For clauses written in either order, `TranscendentalSyntax/Width/BinaryClauses/SignedReplacement.lean` (namespace `ResourceInteraction`) reads paths and cycles by the signs of the literals, as the paper does (`SignedEdge`, `SignedOrder`), which on flows written with the negative literal first are `Edge` and `Order` (`signedEdge_iff_edge`, `signedOrder_iff_order`); for any programmes, `δ.replace i' s` has the signed edges of `δ` and is a path or a cycle, read by signs, exactly when `δ` is, with its instances in the same order (`signedEdge_replace`, `signedOrder_replace`), and a flow written in either order stays a flow (`flow_replace_literals`, `flow_replace_perm`). Part (2): every principal unifier of its equations, followed by some substitution, shows at each moved occurrence the item that `θ` shows at the occurrence of `δ` (`replace_factors_of_principal`, and `replace_factors` for the one that `unifier` computes), so the unlinked items of `δ` under `θ` form an instance of the resolvent of `δ.replace i' s`, up to order (`unlinked_replace`, `instanceOf_resolvent_replace`, `instanceOf_resolvent_replace_of_unifier`). Apart from `replace_accepted`, the lemmas ask at most that `δ` be admissible, where the paper asks that it be accepted under completeness.
- **Theorem 3.1 (Composition bound, RES-011)**, in `TranscendentalSyntax/Width/Chains/Composition.lean` (namespace `ResourceClosure`), with the rank of a flow as its number of distinct variables (`distinctVars`), which on a balanced flow is the number of occurrences of variables in either argument (`distinctVars_balanced`):
  - part (1), `product_bound`: the principal product of two balanced flows with no common variable is balanced, of rank at most `0` if a rank is `0` and `max(k, l, k + l - 2)` otherwise (`resourceBound`);
  - part (2), `product_bound_attained`: over any alphabet with a symbol, the bound is attained for all `k` and `l`, for every principal unifier; with `k = l = 3` the rank is `4` (`rank_three_gives_four`);
  - part (3), `product_excess` (the excess over `2` is subadditive) and `principal_path_excess`: the principal product of `n` balanced flows renamed apart is balanced, of rank at most `2 + Σ_j max(0, rk E_j - 2)`, by an induction along the path that unifies the links in stages (`FiniteUnification.Principal.compose_append`); the closure at the ranks `1` and `2` is `principal_path_rank_cap`, and for the residuals of paths `ResourceInteraction.accepted_capped`.
- **Theorem 3.2 (Two compact closed subcategories, RES-012)**, its step *Composition*, in `TranscendentalSyntax/Width/BinaryClauses/CappedProgrammes.lean` (namespace `ResourceInteraction`): for `k ≤ 2`, if the clauses of a programme are each `[ ]` or a balanced flow of rank at most `k`, with its literals in either order (`CappedClause`), so is the resolvent of every accepted interaction (`accepted_cappedClause`) and of every class of the execution on any set of symbols (`execution_cappedClause`); an instance of `[ ]` leaves the resolvent `[ ]`, and otherwise the instances are flows. The subcategories themselves are `Contraction.AtOne.CappedProg`, with its instances and scalars, in the second package.
- **Theorem 3.3 (The scanner, RES-013)**, for the scanner `σ_D` as Paper IV defines it, in `TranscendentalSyntax/Width/Scanner/` (namespace `ResourceScanner`, where the hidden symbol `e` is written `p`):
  - part (1), `scanner_flows` (`Sizes.lean`): the `4D + 3` flows are balanced and size-preserving, with the ranks `3`, `2` and `1` as numbers of distinct variables (`flowRank`), and each argument has at most `3D² + 7D + 9` nodes, from the exact count `ξ_i + |t| + |t'|` of a record (`nodes_record_exact`); the bound is reached (`argument_bound_attained`);
  - part (2), `scanner_execution` (`Classes.lean`): under completeness there is exactly one class of accepted interactions, a path through `5 · 2^D - 2` instances from the entry to the exit, with no automorphism but the identity, and its residual is a variant of `E_fine` (`fineFlow`), of rank `2^D`; there is no hidden cycle, because a potential drops by exactly `1` at every step (`potential_step` in `Potential.lean`, `no_hidden_cycle` in `Cycles.lean`); the weight `1` of the class is `Contraction.QuantitativeZeta.scanner_groupoidWeight_one` in the second package;
  - part (3), `scanner_size` (`Bits.lean`): the exact counts of nodes, leaves, symbols and bits (`scannerNodes_eq`, `scannerSymbolCount_eq`, `bits_eq`), the `3D + 9` symbols, `Θ(D³)` nodes and `n_D = Θ(D³ log D)` bits with explicit constants and binary logarithms, `D³ = Θ(n_D / log n_D)`, and `n_D^k < 2^D` for large `D`; the form `2^D = 2^{Θ((n_D / log n_D)^{1/3})}`, with the natural logarithm and cube roots, is `Contraction.ScannerSize.scanner_rank_bounds` in the second package.
- **Theorem 3.5 (Ground codes, RES-210)**, for the flows of the scanner `σ_D` with codes in place of the phase symbols and ground terms in place of the ballasts, in `TranscendentalSyntax/Width/Scanner/` (namespace `ResourceScanner`), for any three new symbols `nm enter`, `nm turn` and `nm done` that are distinct and differ from `a`, `b`, `e` (written `p`), `pad`, `left`, `right` and `stop`, for instance the fresh `tag q (D+1)`, which occur in no flow of `σ_D` (`codes_instances`):
  - part (1), `codes_flows` (`Codes.lean`): for every family of ground ballasts written with `pad`, of which (a) and (b) are instances (`codes_instances`), the `4D + 3` new flows (`codeFlow`) are written with the ten symbols of `codeSymbols` and the variables `0`, `1` and `2`, all of which occur when `D ≥ 1`, and they are balanced, with the ranks of the scanner, as the replacement keeps the variables, their depths and linearity (`recode_record`); size preservation in case (b) is in `codes_size`;
  - part (2), `codes_execution` (`CodeExecution.lean`): for ballasts ground at the levels `i ≤ D` of the records and three distinct new symbols (the condition on the seven symbols is not used), the new flows have the index type of the scanner, and an interaction is accepted for them on the hidden symbol under completeness exactly when it is accepted for the scanner (`codes_accepted_iff`), with the same solutions of its equations (`codes_solves_iff`), as two records, recoded, unify exactly when the records do (`recode_subst_iff`); so there is exactly one class of accepted interactions, a path through `5 · 2^D - 2` instances from the entry to the exit, with no automorphism but the identity, and its residual is a variant of `E_fine` with the same replacements in its two records (`codes_resolventWith`, `instanceOf_codeItem`), a balanced flow of rank `2^D` (`codes_balanced`); the replacement is one to one on the flows, for any ballasts (`codeFlow_inj` in `CodeInjectivity.lean`), though the proof does not use it; the weight `1` is `Contraction.QuantitativeZeta.codes_groupoidWeight_one` in the second package;
  - part (3), `codes_size` (`CodeSizes.lean`): `76D² + 140D + 54` nodes in all in case (a) and `16D³ + 92D² + 140D + 54` in case (b) (`codeNodes_short`, `codeNodes_long`), at most `14D + 9` and `3D² + 9D + 11` nodes in each argument, size preservation in case (b), where every record grows by `2D + 2` nodes (`nodes_recode_long`), and the sizes `228D² + 472D + 201` and `48D³ + 276D² + 472D + 201` with identifiers of four bits, proved as equalities for the count of `bits` (`codeBits_four`).
- **Proposition 3.8 (The scanner as a composite, RES-015)**, for `f_D` and `g_D` as Paper IV defines them, in `TranscendentalSyntax/Width/SplitScanner/` (namespace `ResourceScanner.Split`, where the relabelled copy `e'` of `e` is the symbol `Sym.p'`, which occurs in no argument): `split_composite` (`Composite.lean`) gives `rk f_D = 3` and `rk g_D = 1` (`F_ranks`, `G_ranks`); executed on `S = {e, e'}` under completeness, `f_D + g_D` has exactly one class (`split_one_class`), a path from the entry to the exit along the public word with a wire before each flow down, up and leaf, so through `5 · 2^D - 2` instances other than the wire and `5 · 2^D - 4` instances of the wire, with no automorphism but the identity; its residual is a variant of `E_fine` (`split_class_resolvent_variant`). With weights in `(0, ∞)`, the coefficient of the class is the product of the weights of the instances of the path, in `(0, ∞)`, and `1` when every weight is `1`: `Contraction.QuantitativeZeta.split_scanner_coefficient` in the second package.
- **Proposition 5.2 (Cycles and words, RES-045)**, part (2), in `TranscendentalSyntax/Cycles/GroundWalks.lean` (namespace `CyclicWord`), with steps and closed walks through ground terms as the paper defines them (`GroundStep`, `ClosedWalk`): a word is solvable exactly when it has a closed walk (`solvable_iff_closedWalk`): a solution of the local equations gives one once its remaining variables are sent to a symbol, the paper's `nil` (`localSolves_ground`, `closedWalk_of_localSolves`), and the step substitutions of a closed walk solve them (`localSolves_of_closedWalk`); and the rotations of a solvable word are solvable (`solvable_rotation`), by part (1). Parts (1) and (3) are in `TranscendentalSyntax/Cycles/Words.lean` and the second package.
- **Lemma 5.4 (A finite set of ground terms, RES-047)**, the second sentence of part (1), in `TranscendentalSyntax/Cycles/BoundedSteps.lean` (namespace `CyclicWord`), with `K` the ground terms of height at most `h` whose symbols lie in `S` (`Truncation.BoundedGround S h`, `boundedGround_iff`): for a balanced rule `(t, t')` (Definition 2.3, `ResourceClosure.balancedFlow`) with `t'` of height at most `h` and its symbols in `S`, a step `(t[θ], t'[θ])` from `K` stays in `K` (`step_bounded_balanced`). The proof needs only that each occurrence of a variable in `t'` has an occurrence of that variable in `t` at least as deep (`step_bounded`, the general form, with `boundedGround_mono`), and every step from a state of `K` is then a step between states (`exists_step`). The first sentence of part (1) is `Truncation.step_functional` and part (2) is `Truncation.localSolves_iff_bounded` and `Truncation.localSolves_iff_closedPath`, in `TranscendentalSyntax/Cycles/Truncation.lean` and `TranscendentalSyntax/Cycles/States.lean`.

## The archive

The tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), on commit `5991ff9d`, keeps the repository as it was before the reconstruction: 946 modules in three libraries (`TranscendentalSyntax`, `Calibration` and `Experiments`), its documents, its ledgers and its research scripts. The paper's version at `347cc8c3` cites that commit, and everything proved there stays checkable there:

```sh
git checkout pre-reconstruction
lake build
```

The readings of the sources in [`docs/`](../docs/README.md) link to the archive for the code and notes they cite.

## Build and check

Install [Lean 4](https://lean-lang.org/) with elan, which selects the pinned toolchain in `lean-toolchain`. From the repository root, build the core library:

```sh
cd transcendental-syntax
lake build --wfail
```

With `--wfail`, any warning fails the build, including those of Lean's default linters and of its extra linter set (`linter.extra` in `transcendental-syntax/lakefile.toml`). CI runs the same build on every push and pull request, and these checks, here run from `transcendental-syntax/`:

```sh
# Every module is in a listed folder, imports only along the permitted edges, and is reachable from the root.
python3 ../.github/scripts/test_check_import_boundary.py
python3 ../.github/scripts/check_import_boundary.py
# After the build: every project import is used, and the boundaries hold for the imports as Lean read them.
lake env lean --run ../.github/scripts/CheckImports.lean --imports lean-imports.tsv
python3 ../.github/scripts/check_import_boundary.py --lean-imports lean-imports.tsv
# After the build: every declaration depends only on propext, Classical.choice and Quot.sound.
lake env lean --run ../.github/scripts/CheckAxioms.lean
```

The axiom audit finds the modules in the source tree, so it also audits a module that the root does not import, and it fails on `sorry`, `native_decide` or any other axiom. CI also tests the audit: it plants a `sorry`, a `native_decide`, an axiom, a use of it and a use of that use in a new module, and requires the audit to report each of them. The boundary check reads each header itself, so that it can run before the build; after the build, it compares its reading with the imports that Lean read and checks the graph with Lean's, so no spelling of an import passes unchecked. An import needed for a reason the import check cannot see, such as notation, can be kept by ending its line with `-- import-check: keep`.

The directory [`transcendental-syntax-mathlib/`](../transcendental-syntax-mathlib/README.md) is a second Lake package, `transcendental-syntax-mathlib`, with the library `TranscendentalSyntaxMathlib` (namespace `Contraction`), which includes formalisation of the current research on weighted execution, contraction, logic and resources. It depends on Mathlib and on this library; this library does not depend on it. CI builds and checks it in a job of its own, with the same scripts pointed at it. Its README shows its folders and how they may import from each other and from this library.


## Language convention

Use UK English in explanatory text and documentation. Existing Lean identifiers, file paths, and external API names keep their spelling for compatibility.

Use Greek Unicode identifiers for mathematical metavariables in Lean proofs and research notation (e.g. `μ`, `ν`, `σ`, `ρ`, `θ`, `ψ`, `η`, `ζ`; hypotheses `hμ`, `hν`). Keep descriptive declaration and public API names unchanged. ASCII transliterations in external identifiers are left intact for compatibility.
