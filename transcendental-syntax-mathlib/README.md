# TranscendentalSyntaxMathlib

A Lean package that formalises the paper *Execution in Transcendental Syntax as an Algebra of
Contraction* (the contraction paper). Its Lean comments cite the paper at commit `a38b294d` of the
branch `paper/contraction`, by statement number.

## Design

- **A separate package.** The library `TranscendentalSyntaxMathlib`, whose declarations are in
  the namespace `Contraction`, lives in its own Lake package, `transcendental-syntax-mathlib`, in
  this directory, with its own `lakefile.toml`, `lean-toolchain` (the core's, Lean v4.37.0) and
  `lake-manifest.json`. It requires Mathlib at the tag `v4.37.0` and the core package
  `transcendental-syntax` by path (`../transcendental-syntax`). The core library stays free of
  dependencies: the core's `lakefile.toml` does not require Mathlib.
- **The core's syntax.** Terms, literals, items, lists of items, substitutions, the certified
  unifier and staged unification are the core's (`TranscendentalSyntax.Terms`,
  `TranscendentalSyntax.Interactions`); this package does not redefine them.
- **Mathlib's algebra.** The configuration algebra is `MonoidAlgebra k (Configuration Symbol)`
  over a field `k` of characteristic `0`, series are `PowerSeries` over it, and `z` is
  `PowerSeries.X`.
- **Positions.** A configuration is a class of lists of items up to renaming and permutation
  (Definition 2.2). Pairs, matchings and contractions are taken in families of items indexed by a
  finite type, so that the positions left by a contraction are a subtype of the old ones.
- **Not module-system files.** Mathlib is written for Lean's module system and the core is not;
  `allowNonModules` in `lakefile.toml` keeps Lake from warning about it.

## Layout

The library is the root `TranscendentalSyntaxMathlib.lean` and the folders below:

```
TranscendentalSyntaxMathlib/
  Algebra/                    the exponential of a locally nilpotent operator; exp and log of series
    Matrix/                   traces, determinants and matrices of formal series
      Boundary/               boundary elimination and its full abstraction for matrices
  Analysis/                   analysis: fibre sums, logarithmic series, tomography, forced measurements
  ContractionSystems/         contraction systems and their multiplicities
  ExecutionRules/             the rules of execution and the category of programmes
  Types/                      polars, scalars, types, intervals, tensor, duals, currying, par
  Connections/                modules that relate two of the theories above: Prog carries types
  Lists/                      the list model of the folders above; it may import the core
    ConfigurationAlgebra/     the configuration algebra: matching, expectation, staging, the unifier
    Families/                 families, their interactions, the exponential formula, weighted staging
    Execution/
      Weighted/               weighted execution
      Symmetric/              symmetric execution
    AtOne/                    series at 1
      Prog/                   the series at 1 as a model of the rules of execution, their Prog, its trace and dimensions
    Observation/              observation by zeta functions
    Cycles/                   cyclic words over the list model
      ReverseProbes/          the reverse-probe series, by cyclic words and their rotation orbits
      Counters/               counter programmes
    Translation/              the bridge between the two types of interactions
  Width/                      the largest residuals of paths of flows of rank two, on the core's terms
```

A module may import Mathlib, and modules of its own folder and of the folders its folder reaches
by the permitted edges, which `PACKAGE_FOLDERS` in `.github/scripts/check_import_boundary.py`
lists and CI checks. An edge may lead to a folder of the core, with what that folder reaches
there. So the folders outside `Lists/` and `Width/` do not depend on the list model: of the
core, only `ExecutionRules/` imports anything, its module of signs, which imports nothing.
`Width/` extends the core's `Width/Chains/`: it reaches that folder, with the unification and the
terms it reaches, and no other folder of this package. The graph also
lists `Connections/`, for modules that relate two of the theories above and import exactly those
two; its modules make `Prog`, over any model of the rules, with a focus on its scalars, an
instance of the types of `Types/`. Inside `Lists/`, `Families/` reaches `Execution/Weighted/` (an edge the
owner decided on 2026-12-16), so that the theory of families can be stated on the core's
interactions and their isomorphisms on the instances. `ConfigurationAlgebra/` reaches
`ContractionSystems/`, and `Algebra/` through it, so that the list model is a linear contraction
system and the theorems on contraction systems hold for it. `AtOne/Prog/` reaches `AtOne/` and
`ExecutionRules/`: it makes the series at 1 an instance of the rules of execution, the connection
I2 of `docs/placement-plan.md`, so that `ExecutionRules/` builds their Prog.

## What is formalised

| Module | The paper's statements |
| --- | --- |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean` | Definition 2.2: variants, configurations, their product and unit, the commutative monoid |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean` | Definition 3.1 (configuration algebra), Definition 3.4 (`A`-free configurations, closure projection), Proposition 3.5, Definition 3.6 (augmentation) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Series.lean` | Definition 3.3 (series, programmes, clauses, finite programmes), the augmentation of series and its value at `z = 1` (Definition 3.6) |
| `TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean` | Definition 3.3, the exponential and the logarithm of series, for power series over any commutative `ℚ`-algebra: inverse bijections between series without constant term and series with constant term `1`, with `e^(F + G) = e^F e^G`, commuting with ring homomorphisms applied coefficientwise |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Unifier.lean` | Fact 2.5 (tidy principal unifiers: existence and uniqueness up to a renaming); Fact 2.7 is the core's `FiniteUnification.Principal.factor_append`, `compose_append` and `solvable_append_iff` |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean` | Definition 2.6 (pairs, matchings, solvable, closed, contraction `C/M`) and its independence of the unifier and of the representing family, Lemma 2.8 (contracting in stages), Lemma 2.9 (separate factors) |
| `TranscendentalSyntaxMathlib/Algebra/Exponential.lean` | The exponential of a locally nilpotent operator, and `e^{D + D'} = e^D e^{D'}` for commuting ones (used in Section 4 and in the proof of Theorem 5.3) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean` | Definition 4.1 (contraction operator) and the facts after it, Proposition 4.6 (laws of contraction), Proposition 4.7 (matching identity) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Expectation.lean` | Definition 5.1 (expectation and hiding), Proposition 5.2 (expectation of a configuration), Theorem 5.3 (a conditional expectation: items (1), (2) and the tower property (3)) |
| `TranscendentalSyntaxMathlib/Lists/Families/MatchingOn.lean` | Definition 2.6, Lemma 2.9 and Proposition 5.2 restated for the positions of a finite set inside a family indexed by any type, as Section 6 uses them |
| `TranscendentalSyntaxMathlib/Lists/Families/Interaction.lean` | Definition 6.1 (families and the programmes they present), Definition 6.2 (instances, occurrences, interactions, isomorphisms), Definition 6.3 (weighted execution) |
| `TranscendentalSyntaxMathlib/Lists/Families/Relabelling.lean` | The remark after Definition 6.2: relabelling instances by a map that keeps indices keeps degree, weight, connectedness and the closed solvable matchings with their residuals |
| `TranscendentalSyntaxMathlib/Lists/Families/Components.lean` | Lemma 6.8(1) (components) for labelled instances: the decomposition at the component of an instance, and its form weighted by degrees |
| `TranscendentalSyntaxMathlib/Lists/Families/Copies.lean` | Lemma 6.6 (copies) in sequence form: in degree `d`, `e^{S_P}` sums over the sequences of indices of total degree `d`; with Proposition 5.2, the same for `E_A[e^{S_P}]` |
| `TranscendentalSyntaxMathlib/Lists/Families/ExponentialFormula.lean` | The step of the proof of Theorem 6.4 that groups interactions by components, on labelled instances: `d F_d = ∑ d₁ G_{d₁} F_{d₂}`, and the solution `F = e^G` of this equation |
| `TranscendentalSyntaxMathlib/Lists/Families/Orbits.lean` | The remark after Definition 6.2 (isomorphisms are relabellings and keep degree, weight, connectedness, closedness, solvability, residual and the number of automorphisms), Lemma 6.7 (orbits) in sequence form, with Mathlib's orbit–stabiliser theorem: the coefficients of the weighted execution as labelled sums |
| `TranscendentalSyntaxMathlib/Lists/Families/Correspondence.lean` | Theorem 6.4 (correspondence, `Family.hide_programme`: `H_A(S_P) = Ex_A(P)`), with `E_A[e^{S_P}] = exp(Ex_A(P))` on the way, and Corollary 6.5 (presentation invariance) |
| `TranscendentalSyntaxMathlib/Lists/Families/Measurement.lean` | Definition 9.1 (interaction measurement) with its second expression, the remark after it (the measurement of two families sums the symmetry weights of the classes of interactions of their sum, by Theorem 6.4; with nonnegative real weights, its value at `z = 1` is their total) and Lemma 9.2 (free action). Proposition 9.3 is not formalised |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Staging.lean` | Corollary 5.4 (staging), the remark after it (hiding nothing is the identity) and Corollary 5.5 (independent parts), with the step of its proof that hiding creates no literal; Corollary 5.5(2) without the hypothesis that `A₁` and `A₂` are disjoint |
| `TranscendentalSyntaxMathlib/Lists/Families/StagedFamily.lean` | Definition 7.1 (the staged family `⟨P⟩_A`, indexed by the classes of connected, solvable, closed interactions), the sentence after it (`⟨P⟩_A` presents `Ex_A(P)`) and Theorem 7.2 (weighted staging), for every decidable equality on the new indices |
| `TranscendentalSyntaxMathlib/Lists/Families/StagingOnSets.lean` | Corollary 7.4 (staging on sets), with positive real weights: the configurations with a nonzero coefficient in `Ex_A(P)` are the residuals of `P` on `A`, which do not depend on the weights; executing `⟨P⟩_A` on `B` gives the residuals of `P` on `A ∪ B`, and executing `⟨P⟩_A + Q` on `B` those of `P + Q` on `A ∪ B` when no literal of `Q` has its symbol in `A`; residuals degree by degree and forgetting the degree, and for the first paper's staged programme (weight `1` on each class) as well |
| `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Automorphisms.lean` | The paragraph after Definition 6.2, for isomorphisms, and the order `\|Aut Γ\|` of Definition 6.3, on the core's interactions: the first paper's isomorphisms (its Definition 2.6) taken on the instances (`InstanceIso`), which are the core's `Interaction.Iso` restricted to the instances when links join instances; the automorphisms form a finite group, of positive order (`InstanceIso.autCard`) invariant under isomorphism, and of order `1` for admissible trees (the first paper's Lemma 5.8) |
| `TranscendentalSyntaxMathlib/Lists/Families/Links.lean` | The paragraph after Definition 6.2, for one interaction of the first paper (its Definitions 2.6 and 2.7): links that match literals (`LinksMatch`: each joins a positive and a negative literal of one symbol in `A`, and no occurrence is in two links), which admissible interactions have (`linksMatch_of_admissible`) and whose links join instances (`LinksMatch.linksAtInstances`) |
| `TranscendentalSyntaxMathlib/Lists/Families/Classes.lean` | Definition 6.3 over the first paper's classes, on the core's interactions with no translation: the degree, the weight and the number of automorphisms of a class of its execution under closure (its Definition 2.9, the core's `Execution`), read on the representative the execution fixes (`Family.classDegree`, `Family.classWeight`, `Family.classAutCard`); they do not depend on the representative (`Family.classDegree_mk`, `Family.classWeight_mk`, `Family.classAutCard_mk`), since isomorphic interactions whose links match literals have the same indices (`indices_eq_of_isomorphic`); finitely many classes have each degree (`Family.finite_classesOfDegree`) |
| `TranscendentalSyntaxMathlib/Lists/Translation/Occurrences.lean` | The paragraph after Definition 6.2, for one interaction of the first paper (its Definitions 2.6–2.8): links that match literals (`LinksMatch`, from `Lists/Families/Links.lean`), and a link of a solvable interaction joins complementary literals (`complementary_of_solvable`); on the family of the occurrences, the links with their positive ends first are a matching on `A` (this paper's Definition 2.6), solvable when the interaction is, closed when it is complete for closure, and contracting to the resolvent (`LinksMatch.residualOn_eq`) |
| `TranscendentalSyntaxMathlib/Lists/Translation/Interactions.lean` | The paragraph after Definition 6.2: the translations between the first paper's interactions (the core's, with a sequence of instances) and those of Definition 6.2 (`Interaction.ofSequence`, `Interaction.toSequence`); they keep connectedness, solvability, closedness (complete for closure), the residual (the resolvent), the indices, degree, weight, isomorphisms and the number of automorphisms; the connected, solvable interactions are those admissible on `A` and solvable; both round trips give isomorphic interactions |
| `TranscendentalSyntaxMathlib/Lists/Translation/Execution.lean` | Definition 6.3 over the first paper's classes: the classes of its execution under closure (its Definition 2.9, the core's `Execution`) are the classes of connected, solvable, closed interactions (`executionEquiv`), with the resolvent as residual and the same degree, weight and number of automorphisms (those of `Lists/Families/Classes.lean`); so, in each degree, `Ex_A(P)` and, by Theorem 6.4, `H_A(S_P)` are finite sums over these classes of `w(κ)/\|Aut κ\|` times the resolvent (`Family.coeff_weightedExecution_eq_sum`, `Family.coeff_hide_programme_eq_finsum`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Weights.lean` | The first paper's Definition 6.26, items 1 and 2, on the core's enriched objects: weights beside an enriched object, side by side for a combination; the weight `w(δ)` and the groupoid weight `μ(δ) = w(δ)/\|Aut δ\|` of an interaction, kept by isomorphisms; the weighted execution (`weightedExecution`), which depends on the labelled clause only up to variants; the weights `μ(δ_κ)` of the weighted hiding (`hiddenWeight`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Frames.lean` | The frames, orbits, stabilisers and count of the proof of the first paper's Theorem 6.27, for any exposed, solvable, pairwise non-isomorphic pieces of a staged interaction: frames (an automorphism of the piece at each instance), as many as the product of the numbers of automorphisms of the pieces (`card_frame`); every reattachment is one along a frame; the pairs of a frame and an isomorphism of reattachments are the isomorphisms of expansions; so the frames with an isomorphic reattachment, times its number of automorphisms, are as many as the automorphisms of the expansion (`card_isomorphic_mul_autCard`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Adequacy.lean` | The first paper's Theorem 6.27 (weighted hiding adequacy), with no rigidity. Item 1, fibres: the fibre of `q` over a class consists of the contractions along frames and is finite; over it, `∑ 1/\|Aut Δ\| = ∏_j \|Aut δ_{κ_j}\| / \|Aut Γ\|`, in `ℚ≥0` and in `[0, ∞]` (`finsum_inv_autCard_fibre`, `tsum_inv_autCard_fibre`), and `∑ μ(Δ) = μ(Γ)` (`tsum_groupoidWeight_fibre`). Item 2, executions: when `W` is free of `A`, `⟨X ∖ A + W⟩^μ_B = ⟨X + W⟩^μ_B` (`weightedExecution_union_hide`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Colourings.lean` | Colourings of a coarse interaction, which choose at each instance an index over its coarse index: the action of the automorphisms on them; the classes over a coarse class, which are the classes of its colourings, one for each orbit (`colourClass_eq_iff`, `colourClass_surjective_fibre`); and their weights: the groupoid weight of the coarse interaction, with each coefficient summed over its fibre of the map of indices, is the sum of the groupoid weights of the classes over it (`colourClass_weighted_sum`). Paper III's merging of indices at 1 uses them (`Lists/AtOne/Presentation.lean`). |
| `TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Decomposition.lean` | The decomposition lemma of the first paper at 0a8a6b16 (the step *Fullness* of the proof of its Theorem 6.33): over exposed pieces, two instances of the expansion of an admissible staged interaction lie in one unit exactly when they lie in one copy, and an instance of the rest is a unit on its own (`same_expand_iff`, `unitOf_expand`); so for an interaction over `X ∖ A + W` (`same_expand_hide_iff`), whose units, when `W` is free of `A` and `A ⊆ B`, are the paper's `A`-components (`inner_expand_iff`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Isomorphisms.lean` | The first paper's Definition 6.32 (symmetric isomorphisms) and the paragraph after it, over a staged programme: a symmetric isomorphism (`SymmetricIso`) is a bijection of the instances that keeps indices, with an automorphism of the piece at each instance, that carries links onto links at the moved positions; identities, composites and inverses, with the groupoid laws, and the group `Aut_sym(δ)`; the isomorphisms are the symmetric isomorphisms whose automorphisms are identities, the reattachment along a frame is the image under `(id, t)`, and the symmetric isomorphisms are the pairs of a frame and an isomorphism from the reattachment along it (`SymmetricIso.equivFrameIso`); over `X ∖ A + W`, they keep acceptance |
| `TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Adequacy.lean` | The first paper's Theorem 6.33 (symmetric hiding adequacy) and the paragraph after its proof, with no rigidity. The expansion `E(π, g)` of a symmetric isomorphism (`SymmetricIso.expansion`) preserves identities and composites, is a bijection from the symmetric isomorphisms `δ' → δ''` onto the isomorphisms `exp(δ') → exp(δ'')` (`SymmetricIso.expansion_bijective`), and keeps residuals up to variants; every accepted interaction over `X + W` is isomorphic to an expansion. Part 1: the symmetric classes are in bijection with the classes of `X + W` on `B`, keeping residuals up to variants (`SymmetricClass.expansionEquiv`). Part 2: `Aut_sym(δ') ≃* Aut(exp(δ'))` (`autMulEquiv`). Part 3: the fibre of `q` over the class of `exp(δ')` is the set of classes in the symmetric class of `δ'` (`expansionClass_eq_expand_iff`). Then `∑_{[δ''] ⊆ [δ']_sym} 1/\|Aut δ''\| = ∏_v \|Aut δ_{κ(v)}\| / \|Aut_sym δ'\|` (`finsum_inv_autCard_symmetricClass`) |
| `TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Selection.lean` | The first paper's Theorem 6.33 without `A ⊆ B`, for `W` free of `A`, with `U` taken on `A ∪ B`. The interactions over `X ∖ A + W` accepted on `A ∪ B` are those accepted on `B` (`accepted_union_hide_or_iff`, from the core's `accepted_or_iff`). So `E` is a bijection from the symmetric isomorphisms `δ' → δ''` onto the isomorphisms `exp(δ') → exp(δ'')` (`SymmetricIso.acceptedExpansion_bijective_of_avoids`), and the symmetric classes on `B` are in bijection with the classes of `X + W` on `A ∪ B`, keeping residuals up to variants (`SymmetricClass.expansionEquivOr`) |
| `TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean` | Paper II at e8453b24, Theorem 5.6 (ALG-047) and Corollary 5.7 (ALG-048) in operator form: from the facts that their proofs use (`MultiplicityOperators`: the forced and free parts of Definition 5.4 (ALG-045) and the requirement projection, with the parts of Lemma 5.5 (ALG-046) that the proof meets), `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}` for parameters in any additive monoid (`expectation_mul_expectation`), `E_{(0,∅),R} = id`, and `E_{m',R} E_{m,R} = E_{m + m',R}` for multiplicities (`multiplicityExpectation_add`); on series with constant coefficient `0` over a commutative algebra on which the operators fix `1`, `(S_m)_{m'} = S_{m + m'}`, `S_0 = S`, staging in stages and its commutation, and `(S_A)_B = log cp_{A ∪ B,R} e^{D_{A ∪ B} + D^free_{A ∩ B}} e^S` (Corollary 5.7(1)–(3)) |
| `TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean` | Paper II at e8453b24, Definition 3.1 (ALG-013) and Lemma 3.2 (ALG-014): linear contraction systems (`LinearContractionSystem`), with positions in a fixed type acted on by its permutations, a product on configurations with disjoint positions, and a contraction along each matching whose results lose exactly the matched positions; axioms (C1)–(C4), (U) and (R) (`TypesKept`, `Natural`, `Local`, `Staged`, `Unitary`, `Realised`); under (C1), (C4) holds exactly when contraction along a matching is contraction pair by pair in every order (`staged_iff`) |
| `TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean` | Paper II at e8453b24, Definition 3.3 (ALG-015), Definition 5.4 (ALG-045), Lemma 5.5 (ALG-046) and Theorem 5.6 (ALG-047) in a linear contraction system, on formal combinations of configurations: the operator `D_c` that contracts each pair with a weight on its edge (`weighted`), which gives `D_Φ`, `D_B`, `D^forced_B` and `D^free_τ`, with `D_B = D^forced_B + D^free_{1_B}` (`contraction_eq_forced_add_free`); the requirement projection `cp_{B,R}` (`project`); local nilpotence with no axiom (`locallyNilpotent_weighted`); Lemma 5.5(1) under (C1) and (C4) (`weighted_comm`) and Lemma 5.5(2) under (C1) (`project_weighted_comm`); Theorem 5.6 under (C1) and (C4) (`expectation_mul_expectation`) |
| `TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean` | Paper II at e8453b24, the configuration algebra `Λ(𝕂)` as formal combinations of classes of configurations (after Lemma 3.2, ALG-014), and Theorem 5.6 (ALG-047) on it: operators that commute with transport pass to classes and keep products, sums, commutation, local nilpotence and exponentials (`descend`, `descend_locExp`); under (C2) `D_c` commutes with transport (`weighted_equivariant`) and `cp_{B,R}` does with no axiom (`project_equivariant`); under (C1), (C2) and (C4), `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}` on `Λ(𝕂)` (`classExpectation_mul_classExpectation`) |
| `TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean` | Paper II at e8453b24, Definition 5.2 (ALG-043), Theorem 5.12(1) (ALG-053) and Corollary 5.8(1) and (3) (ALG-049) on the configuration algebra: the contraction graph and the covering and full regimes (`Covering`, `Full`); `E_{B,R}` takes its values in `Img_{B,R}` with no axiom (`classExpectation_mem_image`), and under (C2) and (R) fixes `Img_{B,R} ∩ Λ_L` exactly in the covering regime, sufficiency with no axiom (`classExpectation_eq_self_iff`); `E_{m,R} = E_{m',R}` on `Λ_L` exactly when `m` and `m'` agree on `Sym_free` and have the same support in `Sym_cov`, sufficiency under (C1) alone, necessity under (C2) and (R) (`classMultiplicityExpectation_eq_iff`); the tower `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` exactly in the covering regime for `B ∩ B'`, under (C1), (C2), (C4) and (R) (`classExpectation_tower_iff`) |
| `TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean` | Paper II at e8453b24, Theorem 5.12(2) (ALG-053), the module law, for products of configurations on disjoint positions: under (C3) alone, `E_{B,R}[F G] = E_{B,R}[F] G` for every combination `F` when the configuration `G` has no position on `B` (`expectation_mulRight_of_noPositionOn`); under (C1) and (C3), for `F ∈ Λ_L` and `G ∈ Img_{B,R} ∩ Λ_L` in the full regime (`expectation_mulRight_of_full`); and, when products are realised, the identity in classes for all such configurations holds only in the full regime, with no axiom (`full_of_toOrbits_expectation_mul`, `toOrbits_module_law_iff`) |
| `TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean` | Paper III (Logic) at 964c2c6a: the rules of execution that the proof of its Theorem 2.8 (LOG-008) uses, as the axioms of the class `ExecutionRules` over a family of series `Series α`, one for each type of symbols: staging (X2) and independent parts (X3) of Lemma 2.6 (LOG-006), support, relabelling (the paragraph after Lemma 2.6) and the identity law (the step *Identities*). Derived: (X3) without `R ∩ S = ∅` (`execute_add_execute_of_noLiteralOn`); (X2) and (X3) from `(σ_R)_S = σ_{R ∪ S}`, support and the inertness of summands without literals on the executed set (`staging_of_rules`, `independent_of_rules`); the identity law along any injections (`execute_relabel_add_wires`); wires composed with wires (`execute_wires_add_wires`) |
| `TranscendentalSyntaxMathlib/ExecutionRules/Category.lean` | Paper III at 964c2c6a, Definition 2.7 (LOG-007) and the steps *Composition*, *Associativity* and *Identities* of the proof of Theorem 2.8 (LOG-008): interfaces as finite types of ports with signs (`Prog`), morphisms `R → S` as series over `R ⊕ S` that lie on `R* ⊗ S` (`Prog.Hom`), composition by execution (`Prog.comp`, computed in any type of symbols by `Prog.relabel_comp`), relabellings and their wires (`Prog.Relabelling`, `Prog.wires`), the identity law for any relabelling (`Prog.comp_wires`, `Prog.wires_comp`), and the instance `Category (Prog Series)` |
| `TranscendentalSyntaxMathlib/ExecutionRules/Monoidal.lean` | Paper III at 964c2c6a, the step *Tensor* of the proof of Theorem 2.8 (LOG-008): the tensor product of interfaces as the disjoint union of their ports (`Prog.tensorObj`, unit `Prog.unit`), `f ⊗ g := f + g` (`Prog.tensorHom`), the interchange law by independent parts (`Prog.tensorHom_comp_tensorHom`), wires of relabellings as isomorphisms (`Prog.wires_comp_wires`, `Prog.wiresIso`), the associativity, unit and symmetry isomorphisms as wires, natural by the identity law, and the instances `MonoidalCategory (Prog Series)` and `SymmetricCategory (Prog Series)` |
| `TranscendentalSyntaxMathlib/ExecutionRules/Duality.lean` | Paper III at 964c2c6a, the step *Duality* of the proof of Theorem 2.8 (LOG-008): the dual `R*` (`Prog.dual`), pairings of interfaces (`Prog.Pairing`) with their unit and counit as wires (`Prog.coevaluation`, `Prog.evaluation`; for `R*` and `R` these are the paper's `cup_R` and `cap_R`, the wires of `id_R`: `Prog.coevaluation_ofDual_series`, `Prog.evaluation_ofDual_series`), paths of wires executed by staging and independent parts (`ExecutionRules.execute_wires_path`), both zigzag identities (`Prog.coevaluation_evaluation`, `Prog.evaluation_coevaluation`), and the instances `ExactPairing R R*`, `ExactPairing R* R` and `RigidCategory (Prog Series)`: with `SymmetricCategory (Prog Series)`, `Prog` is compact closed |
| `TranscendentalSyntaxMathlib/ExecutionRules/Scalars.lean` | Paper III at 964c2c6a, the step *Scalars* of the proof of Theorem 2.8 (LOG-008) and the parts of Lemma 2.13 (LOG-013) that follow from the rules: scalars compose by addition and form the commutative monoid of series over no symbols (`Prog.scalar_comp_series`, `Prog.scalarsMulEquiv`, first claim of (1)); every series without literals is a scalar relabelled (`Prog.exists_scalar_relabel`); the action `f ↦ f + s` commutes with composition (`Prog.Hom.addScalar`, `Prog.addScalar_comp`, `Prog.comp_addScalar`, (3)); `dim I = 0` and `dim R = |R| · loop`, where the loop is the scalar that a cycle of two wires leaves (`Prog.dim_unit_series`, `Prog.dim_series`, `Prog.loop`, the parts of (5) that the rules give); and the one-point model of the rules (`ExecutionRules.onePoint`, `Prog.onePoint_scalar_eq_id`), in which every scalar is `0`, so that `[ ] ≠ 0` and `dim R ≠ 0` need further rules |
| `TranscendentalSyntaxMathlib/Types/Polars.lean` | Paper III (Logic) at 964c2c6a, for a focus `q` on the morphisms `I ⟶ K` of any category (Paper III has `K = I`): Definition 3.2 (orthogonality, polars, closure, LOG-015); Lemma 3.4 (the Galois connection, LOG-017): the closed predicates on the points of `R` are the extents of Mathlib's formal concepts (`Concept`) of the orthogonality relation, a complete lattice with intersections as meets and closures of unions as joins, and the polar is an order-reversing bijection onto the closed predicates on tests (`closedEquiv`, `testClosedEquiv`, `polarEquiv`); Lemma 3.5 (transfer, LOG-018) with (T) and (T′); and the paragraph after it: orthogonality relations that satisfy transfer come from a focus (`Focus.orthogonal_of_transfer`) |
| `TranscendentalSyntaxMathlib/Types/Scalars.lean` | Paper III at 964c2c6a: Definitions 3.7 and 3.8 (absorbed and fatal scalars, (U0), LOG-020, LOG-021); Proposition 3.9 (LOG-022), items 1–4 in a monoid, with commutativity used in item 2 only, the two counterexamples of item 3, and item 4 for any element that absorbs on both sides; item 5 for the scalars of any category with such a scalar; Proposition 3.10 (LOG-023) on the scalars of any category, with commutativity of the scalars a hypothesis where it is used (part of item 1, one case of item 2); the paragraph after Definition 3.7 (absorbed scalars keep closed predicates) |
| `TranscendentalSyntaxMathlib/Types/Types.lean` | Paper III at 964c2c6a: Definition 4.1 (LOG-028), items 1–3: the categories of compatible, interval and tight types, with faithful forgetful functors; Theorem 4.2 (adjoints, LOG-029): `L(R)` and `G(R)` are interval types exactly when `false` is closed on the points, respectively the tests, of `R` (for a scalar that absorbs on both sides, exactly when `q` rejects it), and then tight; `L ⊣ U ⊣ G` with identities as units and counits, on compatible types and on interval and tight types when `false` is closed on every object; `L' ⊣ U ⊣ G'` on interval and tight types at every focus; the forgetful functors preserve every limit and colimit |
| `TranscendentalSyntaxMathlib/Types/Intervals.lean` | Paper III at 964c2c6a: Theorem 4.3 (interval representation, LOG-030), items 1, 2 and 4: the interval types on `R` are the intervals `⟨U, U'⟩` of pairs `U ≤ U'` of closed predicates (`IntervalType.equivPairs`), equivalently the intervals `c ≤ d` of the lattice of formal concepts (`IntervalType.equivConcepts`), whose elements are the tight types (`TightType.equivConcepts`); the maps between intervals, and between tight types; Proposition 4.5 (the arrow picture, LOG-032): a fully faithful functor, bijective on objects, onto the arrows of tight types whose series is an identity; Theorem 4.8 (the ends are adjoints, LOG-035): `up ⊣ ι ⊣ low`, with identities as units and counits; its sentence on duals is in `TranscendentalSyntaxMathlib/Types/Duals.lean` |
| `TranscendentalSyntaxMathlib/Types/Closing.lean` | Paper III at 964c2c6a: Proposition 4.6 (closing one side, LOG-033): `clp` is left adjoint to the inclusion of the types with closed points and `clt` right adjoint to the inclusion of the types with closed tests; they restrict to a reflection and a coreflection onto interval types; the identity is a map `A ⟶ clp clt A` exactly when the tests of `A` are closed, and a map back exactly when its points are |
| `TranscendentalSyntaxMathlib/Types/Tensor.lean` | Paper III at 964c2c6a, in a monoidal category with its unit object as `I`: the endomorphisms of the unit object commute (`unit_scalars_commute`); Proposition 3.6 (LOG-019), items 1–3 for the tensor `cl(U + V)` of closed predicates (stability, associativity, commutativity and the unit up to the structure isomorphisms, joins), and item 4 for the par `pol(pol(U) + pol(V))` when `K = I`; Definition 4.9 (LOG-036): the compatible and the interval tensor and their units, with the tests of `A ⊗c B` written by partial evaluation, so that no dual object is needed; Proposition 4.10 (LOG-037), items 1 and 3 and the tensor of maps; Theorem 4.11 (LOG-038), item 1 for the tensor and its unit, the tensor of maps and of tight types, and the maps `1 ⟶ A`; Corollary 4.12 (LOG-039), item 2 for the tensor and the missing map `1 ⟶ L(I)`; Proposition 4.13 (LOG-040), item 1 for the tensor; Proposition 4.16 (LOG-043): `1 = ⟨Stab(q), Stab(q)⟩` and `⊥ = ⟨q, q⟩` |
| `TranscendentalSyntaxMathlib/Types/Duals.lean` | Paper III at 964c2c6a: the dual type of Definition 4.1(4) (LOG-028), taken over the opposite category, so that no dual object is needed; a morphism is a map `A ⟶ B` exactly when it is a map `B* ⟶ A*`, and the dual keeps interval and tight types; Theorem 4.3(3) (LOG-030), `⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`; the sentence on duals of Theorem 4.8 (LOG-035), `low(A*) = (up A)*` and `up(A*) = (low A)*` |
| `TranscendentalSyntaxMathlib/Types/Currying.lean` | Paper III at 964c2c6a, in a monoidal closed category, with no duals and no symmetry: the internal hom `A ⊸ B` of compatible types, Paper III's `A* ⅋c B`, whose points name the maps `A ⟶ B` (Proposition 4.10(1), LOG-037); Proposition 4.10(2), currying: the conditions (i)–(iii) and `C(A ⊗c B, D) = C(B, A ⊸ D)`; Theorem 4.11 (LOG-038), item 2: the maps `A ⟶ B` are `pol(U + pol(V)) ∧ pol(pol(X) + Y)`, a closed predicate, so that `clt(A ⊸ B)` is an interval type, and from item 3 currying for interval types, `I(A ⊗ B, D) = I(B, A ⊸ D)` |
| `TranscendentalSyntaxMathlib/Types/Par.lean` | Paper III at 964c2c6a, for a focus on the scalars of a monoidal category: the compatible and the interval par of Definition 4.9 (LOG-036), defined directly on `R ⊗ S`, so that no dual object is needed, and their action `f ⊗ g` on maps (Proposition 4.10(4), LOG-037); Theorem 4.11 (LOG-038), item 1 for the par, `A ⅋ B = ⟨(U ⅋ V') ∧ (U' ⅋ V), U' ⅋ V'⟩`, and the par of tight types; Corollary 4.12 (LOG-039), item 2 for the par, `G(R) ⅋c B = G(R ⊗ S)` and `G'(R) ⅋ B = G'(R ⊗ S)`; Proposition 4.13 (LOG-040), item 1 for the par: `up(A ⅋ B) = up A ⅋ up B`, the identity is a map `low A ⅋ low B ⟶ low(A ⅋ B)`, and `low` and `up` fix the units |
| `TranscendentalSyntaxMathlib/Connections/ProgTypes.lean` | Paper III (Logic) at bf83d994, for `Prog` over any model of the rules of execution, with a focus on its scalars (`Prog.focusOf`, `Prog.focusEquiv`; Definition 3.2, LOG-015), an instance of `Types/`: the zero point and test of every interface (`Prog.zeroHom`), the action of scalars on points and tests (`Prog.scalar_comp`, `Prog.comp_scalar`, `Prog.addScalar_comp_test`; Lemma 2.13(3), LOG-013); Proposition 3.14(1) (LOG-027) for a scalar that absorbs every scalar (`Prog.tfae_isClosed_empty`); Theorem 4.2 (LOG-029) with its hypothesis discharged (`Prog.isInterval_allTests_iff`, `Prog.intervalAllTestsAdjunction`, ...); Theorem 4.3(1) and (4) (LOG-030, `Prog.intervalTypeEquivPairs`, ...); Theorem 4.11 (LOG-038, `Prog.intervalTensor_eq_ival`, `Prog.intervalPar_eq_ival`, and with the monoidal closed structure of the left duals, `Prog.monoidalClosed`, `Prog.setOf_isMap_eq` and `Prog.isMap_curry_iff_intervalTensor`); Proposition 4.16 (LOG-043), first sentence |
| `TranscendentalSyntaxMathlib/Connections/Observation.lean` | Paper III (Logic) at bf83d994, on the scalars of a category with a focus and then for `Prog` over any model of the rules: Proposition 3.12(1) (LOG-025), with the hypothesis `s_∞ ≠ ζ` that it needs (`Focus.not_and_satisfiesU0_of_not_isAbsorbing`, `Prog.not_and_satisfiesU0_of_not_isAbsorbing`; the one-point model as counterexample, `Prog.onePoint_counterexample`); Proposition 3.13 (LOG-026): observational equivalence (`Focus.ObsEquiv`) is kept by morphisms, is the largest congruence of the focus on the scalars, and has the fatal scalars as one absorbing class, without commutativity (`Focus.ObsEquiv.comp`, `Focus.isCongruence_obsEquiv`, `Focus.IsCongruence.obsEquiv`, `Focus.mem_fatal_of_closure_eq_univ`, ...); Proposition 3.14(2), first claim, and 3.14(3) (LOG-027) over commuting, zero-sum-free and nontrivial scalars (`Focus.isClosed_iff_isTestClosed_of_comm`, `Focus.closure_union_eq_univ`, `Focus.not_isClosed_union`, `Prog.not_isClosed_union`) |
| `TranscendentalSyntaxMathlib/Connections/NoBestClosing.lean` | Paper III (Logic) at bf83d994: Theorem 4.7 (LOG-034), items 1 and 2 in any category with a focus where `false` is closed on the points and tests of every object, with reflections and coreflections into the interval types (`CompatibleType.exists_greatest_of_reflection`, `CompatibleType.exists_greatest_of_coreflection`, `CompatibleType.isTestClosed_iUnion_of_isRightAdjoint`, `CompatibleType.isClosed_iUnion_of_isLeftAdjoint`), and item 3(a), no left and no right adjoint at a focus that rejects `ζ` and is not absorbing (`CompatibleType.no_adjoint_of_not_isAbsorbing`, `Prog.no_adjoint_of_not_isAbsorbing`); Example 4.4 (LOG-031), last sentence (`Prog.isInterval_not_isTight_ofTests_empty`) |
| `TranscendentalSyntaxMathlib/Connections/FiveFoci.lean` | Paper III (Logic) at bf83d994, on the scalars `W → ℝ≥0∞` of the paper's series, with `[ ]` a point `e` of `W`: the five foci of Definition 3.2 (LOG-015) and `F_+`, `F_pow`, `G`, `M` (`Weights.finFocus`, `Weights.oneFocus`, `Weights.eFocus`, `Weights.goiFocus`, `Weights.setFocus`, `Weights.plusFocus`, `Weights.powFocus`); bounded foci (Definition 3.11, LOG-024, `Weights.IsBounded`); the five foci read only the weight of `[ ]` and the total weight of the other configurations (`Weights.readings`, `Weights.foci_iff_readings`), and `F_+` reads more (`Weights.plusFocus_reads_more`); Proposition 3.12 (LOG-025): items 1 and 2 (`Weights.rejects_top_of_not_isAbsorbing`, `Weights.not_isBounded_of_isAbsorbing`, `Weights.isBounded_false`, `Weights.isAbsorbing_false`) and the table of item 3 (`Weights.absorbed_eFocus`, ..., `Weights.absorbed_powFocus`, `Weights.classes`); for `Prog` over any model of the rules with an additive equivalence from its scalars to `W → ℝ≥0∞`, the absorbed scalars and classes carried over (`Prog.isAbsorbing_focusOf_iff`, `Prog.absorbed_focusOf_eq_id_iff`), Proposition 3.14(1) and Example 4.4 (LOG-031) at the seven foci (`Prog.sevenFoci`), and Proposition 3.14(3) and Theorem 4.7(3)(a) (LOG-034) at `F_e`, `F_1`, `F_+` and `F_pow` (`Prog.fourFoci`) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean` | Paper II at bf83d994, Proposition 3.11(2) (ALG-023), the configurations of the list model as a linear contraction system (Definition 3.1, ALG-013): the lists on positions in a fixed type up to variants fixing positions (`PlacedConfiguration`), their positions and types, the action of the permutations of the positions, and the product, side by side after renaming apart, associative on all configurations and commutative on disjoint positions |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean` | Paper II at bf83d994, Proposition 3.11(2) (ALG-023): contraction of configurations on positions along a set of pairs, independent of the principal unifier and of the representing list (`PlacedConfiguration.contract`), and the laws (C1)–(C4) for it, which need neither complementary types nor disjoint pairs (`typ_of_contract_eq_some`, `contract_smul`, `contract_mul`, `contract_empty`, `contract_union`) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean` | Paper II at bf83d994, Proposition 3.11(2) (ALG-023): the list model is a linear contraction system (`listSystem`) that satisfies (C1)–(C4), (U) and (R), and its products are realised, the closing sentence of Theorem 5.12 (ALG-053) (`listSystem_axioms`); for it, Theorem 5.6 (ALG-047), Corollary 5.8(1) and (3) (ALG-049), with the tower unconditional at the requirement set of all types, and Theorem 5.12(1) and (2) (ALG-053) |
| `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetPositions.lean` | Paper II at bf83d994, Proposition 3.11(2) (ALG-023): with infinitely many positions, the algebra of the list model as a linear contraction system is its configuration algebra (`classLinearEquiv`, with `forget_mul` and `forget_one`), and at the requirement set of all types `cp_{B,Types}` is the closure `π_B`, `D_B` is the contraction operator and `E_{(τ,B),Types}` is the expectation `E_B` of the list model (`forgetLinear_project_univ`, `forgetLinear_contraction`, `classLinearEquiv_classExpectation_univ`); from the theory of contraction systems, the contraction paper at a38b294d, Theorem 5.3(3) by Theorem 5.6 (ALG-047), Proposition 4.6(1) and (2), and the local nilpotence of `D_A` |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Symbols.lean` | Paper III (Logic) at bf83d994, the paragraph on relabelling after Lemma 2.6 (LOG-006), strengthened: execution at 1 commutes with injective maps of the symbols of literals and, apart, of the symbols inside terms, between any two types of symbols (`Series.execution_mapSymbols`, `Programme.execution_mapSymbols`); a principal unifier takes its symbols from its equations (`within_of_principal`) and goes along injective maps (`principal_mapSymbols`) |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Rules.lean` | Paper III at bf83d994, Lemma 2.6 (LOG-006) with the paragraph on relabelling after it, and the steps *Composition* and *Identities* of the proof of Theorem 2.8 (LOG-008): the sorted series at 1 (`SortedSeries Γ α`: the symbols of literals in `α`, those inside terms in a fixed `Γ`), with relabelling of heads along any map (`SortedSeries.mapHeads`), are an instance of the rules of execution (`SortedSeries.executionRules`); execution keeps series sorted (`Series.sorted_execution`) |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean` | Paper III at bf83d994, Definition 2.7 (LOG-007) and Theorem 2.8 (LOG-008) for the series at 1: Prog of the calculus (`CalculusProg Γ`) is symmetric monoidal and compact closed (`CalculusProg.symmetricCategory`, `CalculusProg.rigidCategory`), and its composite is execution at 1 (`CalculusProg.relabel_inl_comp_val`); Paper III's series in one set of symbols are the sorted series, with execution and relabelling along any map (`sortSeries`, `sortSeries_execution`, `sortSeries_map`); for interfaces placed in that set, the morphisms are the series that lie on `R* ⊗ S` (`CalculusProg.homEquiv`), and the composite is `(f + g)_S` (`CalculusProg.toSym_comp`) |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Trace.lean` | Paper III at bf83d994, Proposition 2.11 (LOG-011), (1), the formula of the trace: for every family of series that satisfies the rules of execution, the canonical trace of `f : R ⊗ Q → S ⊗ Q` (`Prog.trace`) is the execution, on both copies of `Q`, of `f` beside one wire from each output to its input (`Prog.relabel_inl_trace`); for the series at 1, where the identity law holds along any map (`SortedSeries.execute_add_wires_merge`), it is `(ρf)_Q`, with `ρ` merging the output `Q` into the input `Q`, for every interface `Q` (`CalculusProg.mapHeads_inl_trace`). The trace axioms, (2) and (3) are not proved |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Dimension.lean` | Paper III at bf83d994, Lemma 2.13(5) (LOG-013) with Example 2.9 (LOG-009): in the category of the series at 1, `dim R = ∞ · ∅` when `R` has a port (`CalculusProg.dim_series_of_nonempty`) and `dim R = 0` when it has none (`CalculusProg.dim_series_of_isEmpty`); the loop, the scalar of a cycle of two wires, is `∞ · ∅` (`CalculusProg.loop_series`), as every class of the cycle has the empty residual and its `d`-fold covers are classes of weights at least `1/(2d)` (`SortedSeries.execution_cycleProgramme`); an admissible interaction has at most as many automorphisms as instances (`Contraction.InstanceIso.autCard_le_length`). That the covers are all the classes, each of weight `1/d`, is not proved |
| `TranscendentalSyntaxMathlib/Analysis/PrimitiveWords.lean` | Paper II (Algebra) at 02a3ca34, Section 7.4: primitive words as in the definition before Lemma 7.5 (ALG-100) (`IsPrimitive`), for nonempty words exactly the words whose rotations by `0, …, n - 1` are distinct (`isPrimitive_iff_rotate`); every nonempty word is a power of exactly one primitive word (`exists_primitive_root`, `eq_of_power_eq_power`); primitive words up to rotation as Mathlib's `Cycle` (`IsPrimitiveCycle`, `PrimitiveCycle`); the numbers of the proof of Proposition 7.16 (ALG-111): `M_k(n)` (`cycleCount`) with `k ^ n = ∑_{d ∣ n} d M_k(d)` (`sum_divisors_mul_cycleCount`) and `k ^ n - n k ^ (n / 2) ≤ n M_k(n) ≤ k ^ n` (`pow_le_mul_cycleCount_add`, `mul_cycleCount_le`), and `L(i, j)` (`binaryCycleCount`) with `(i + j) L(i, j) ≤ C(i + j, i)` (`mul_binaryCycleCount_le_choose`), `C(n, i) ≤ n C(n - 2, i - 1)` (`choose_le_mul_choose`) and its values on one letter; weights of words up to rotation (`weight`); and, as a check of the definition, Moreau's formula `n M_k(n) = ∑_{d e = n} μ(d) k ^ e` (`mul_cycleCount_eq_sum_moebius`) |
| `TranscendentalSyntaxMathlib/Analysis/ForcedLogarithm.lean` | Paper II at 02a3ca34, the last step of the proofs of Proposition 7.16 (ALG-111) and of Proposition 7.17 (ALG-122, at 3944f494): the sums over primitive words up to rotation regrouped by length and by letter counts (`tsum_by_length`, `hasSum_by_length`, `hasSum_by_letterCounts`); `n M_k(n) / k ^ n → 1` (`tendsto_cycleCount_ratio`); the logarithm by Tannery's theorem, for values in a real Banach space, from a linear bound and a derivative at `0`, with the identity of `k` edges of equal weight for infinitely many `k` (`eq_neg_log_smul`) |
| `TranscendentalSyntaxMathlib/Analysis/ForcedDeterminant.lean` | Paper II at 02a3ca34, Proposition 7.16 (ALG-111), *The determinant is forced*, the forcing direction: a measurement `m : (0, 1) → [0, ∞]` that merging of `k` parallel edges keeps for every `k ≥ 2` is `∞` on `(0, 1)` or `-c log(1 - x)` with `c ≥ 0` (`determinant_forced`); the same from superadditivity and the identity of `k` edges of equal weight for infinitely many `k` (`forced_of_superadditive`). The converse is not formalised. |
| `TranscendentalSyntaxMathlib/Analysis/SignedMeasurements.lean` | Paper II at 3944f494, Proposition 7.17 (ALG-122), *Measurements of any sign*: with a power bound near `0` and absolute convergence, `m(x) = -c log(1 - x)` (`measurements_any_sign_real`); for values in a real Banach space with unconditional convergence, `m(x) = -log(1 - x) v` (`measurements_any_sign`); and the core theorem with the identity of two edges only near `0` and the identity of `k` edges of equal weight only for infinitely many `k` (`eq_neg_log_smul_of_merging`). The derivative at `0` is proved by a Cauchy estimate on `m(y) / y` (`norm_quotient_sub_le`) instead of the paper's additive limit. |
| `TranscendentalSyntaxMathlib/Width/ResidualCounts.lean` | The numbers of Theorem *Largest residuals*, being placed in Paper IV Section 3.4 after Theorem 3.8 (RES-018) at 1bc4e5e9: `m_o` (`largestOdd`), `a(d)` (`levelGain`), `c(d)` (`oneHoleBound`), `f(d)` (`twoHoleBound`) and `M(m, h)` (`largestResidual`), with `1 + f(0) = M(m, h)` (`one_add_twoHoleBound_zero`); the appendix Lemma *A sum of minima* in additive form, without its hypotheses on `m_o` (`min_le_sum_levelGain`), and Lemma *Comparing the two sums*, as `f - c` does not increase (`twoHoleExtra_antitone`, `oneHoleBound_le_twoHoleBound`). For all `m` and `h`. |

The modules in `TranscendentalSyntaxMathlib/ContractionSystems/` formalise Paper II
(*Algebra*) at e8453b24 and cite it by statement number and ledger id. They state the theory of
multiplicities of its Section 5 for operators and for the linear contraction systems of its
Definition 3.1, not only for stellar resolution. That the list model is one of these systems,
Proposition 3.11(2) at bf83d994, is proved in `Lists/ConfigurationAlgebra/` by
`PlacedConfiguration`, `PlacedContraction` and `ListContractionSystem`, and `ForgetPositions`
identifies its algebra and operators with those of the list model.

Definition 2.3, Lemma 2.4 and Proposition 3.2 (components, factorisation and the polynomial
algebra), Definition 4.3 (the fusion bracket) and Propositions 4.4 and 4.5 are not formalised:
the later statements formalised here do not use them.

Section 6 is formalised in sequence form: the instances of a sequence `σ` of `N` indices are
`(σ t, t)`, and Lemmas 6.6 and 6.7 are proved for these labelled instances, with the symmetric
group on `N` positions in place of the paper's `∏ᵢ 𝔖_{mᵢ}`. The paper's proof of Theorem 6.4
groups isomorphism classes of interactions by their components with Lemma 6.8(2) and (3); the
proof here uses the labelled exponential formula instead (Lemma 6.8(1) weighted by degrees and the
equation `z F' = z G' F`), so Lemma 6.8(2) and (3) are not formalised.

In Sections 5 and 7, Lemma 5.6 and the rest of Section 5 after Corollary 5.5, Remark 7.3,
Corollary 7.5 (staging on counts, which needs the rigidity of trees), Example 7.6 and
Proposition 7.7 are not formalised.

The modules in `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/` formalise weighted hiding, Section 6.7 of the first
paper at f4bcd4dd, on the core's enriched objects; their comments cite that paper. Item 3 of
Definition 6.26 (equality in weight), Corollary 6.28, Example 6.29, Proposition 6.30 and
Remark 6.31 are not formalised.

The modules in `TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/` formalise symmetric hiding, Section 6.7 of the first
paper at 0a8a6b16, on the core's enriched objects; their comments cite that paper. They state the
decomposition lemma, Definition 6.32 and Theorem 6.33, and Theorem 6.33 without `A ⊆ B` when `W` is
free of `A`, with `U` on `A ∪ B`. They use the frames of
`TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Frames.lean`, whose bijection from the pairs of a frame and an
isomorphism to the isomorphisms of expansions is stated there for two interactions. Example 6.34,
Remark 6.35 and Corollary 6.36 are not formalised.

The modules in `TranscendentalSyntaxMathlib/Types/` formalise Sections 3 and 4 of *A Theory of Compositional
Interaction III: Logic* (Paper III) at commit 964c2c6a, for a category with a focus in place of
the paper's category `Prog` of interfaces and series; their comments cite that paper and its
ledger ids (LOG-…). The statements about `Prog` itself are not formalised: Proposition 3.3,
Propositions 3.12–3.14, Example 4.4, Theorem 4.7, Examples 4.14 and 4.15, and Propositions 4.17
and 4.18. Where Theorem 4.2 uses Proposition 3.14(1), the condition that it gives (`false` is
closed on the points and the tests of every object) is a hypothesis. The dual type of Definition
4.1(4) is taken over the opposite category. The par of closed predicates is defined for `K = I`,
and Paper III's `A* ⅋c B` is the internal hom of a monoidal closed category. The monoidal and
`*`-autonomous structure of the categories of types is not formalised yet: Proposition 4.10(4)
beyond the tensor and the par of maps, the `*`-autonomy of Theorem 4.11(3), Corollary 4.12(1),
and Proposition 4.13(2).

## Balanced cyclic-word measurement

The following modules extend the contraction formalisation to the single-selected-port,
degree-one cyclic fragment of the existing execution calculus. They implement the
spectral finiteness result developed in [research issue #660](https://github.com/synthetic-research/transcendental-syntax/issues/660);
they are not claims that the full complexity hierarchy or exact zeta rationality has
been formalised.

| Module | Formalised result |
| --- | --- |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Words.lean` | Automorphisms of an indexed cyclic word are its index-preserving rotations; orbit size times automorphism cardinality equals word length. |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Execution.lean` | The existing execution quotient and symmetry-weighted coefficients agree with rooted accepted indexed words; the degree-one harmonic word sum is the existing measurement at one. |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Multiplicity.lean` | A range-restricted indexed rule has at most one ground successor for a given ground input; a nonempty closed path is determined by its root state, so its witness count is bounded by the finite state cardinality. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/IndexedTrace.lean` | Calculus-independent expansion of matrix power traces into indexed weighted closed state paths, retaining source-index multiplicity. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/HarmonicTrace.lean` | Calculus-independent absolute harmonic trace convergence iff complex spectral radius is below one, including the nonnegative real matrix specialisation via complexification. |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Trace.lean` | Transport from bounded ground paths to the matrix trace, comparison by the finite state cardinality, and `valueAtOne_hide_finite_iff_spectralRadius` for the existing hiding scalar. |

The last theorem assumes finite indexed rules, a selected port, the prescribed
two-literal programme, degree one, nonnegative real weights, a finite alphabet
with fallback symbol and compatible depth truncation (`Fits`), range restriction,
and a finite type of bounded ground states. Its radius is taken over the complexified
weighted adjacency matrix. The conclusion is an equivalence of finiteness, not
equality of the two scalar values. The core supplies the cyclic-word, bounded-state,
and truncation results in `transcendental-syntax/TranscendentalSyntax/Cycles/Words.lean`, `States.lean` and
`Truncation.lean`.

The mathematical proof was checked at commit
[`a92169f`](https://github.com/synthetic-research/transcendental-syntax/commit/a92169fe8e958fe22146df3cb85e9dc1de55a42d)
([strict CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254048365)).
The independent matrix modules are kept outside the first-paper translation directory;
their declaration names are unchanged.

## Independent counters and boundary observation

The following modules extend the cyclic-word measurement to programmes of independent
unary counters with a finite control, and observe such programmes through contexts on a
boundary. They formalise results developed in
[research issue #672](https://github.com/synthetic-research/transcendental-syntax/issues/672).
The core supplies the term-level results: a word of counter rules has a closed path exactly
when its charge is zero (`transcendental-syntax/TranscendentalSyntax/Cycles/Counters/Unary.lean`, with the indexed
and tuple forms in `UnaryIndexed.lean` and `Tuple.lean`); and the accepted
closed interactions of a counter programme are, up to isomorphism, those of the nonempty
control-compatible words whose charge is zero in every counter
(`transcendental-syntax/TranscendentalSyntax/Cycles/Counters/CyclicWord.lean`).

| Module | Formalised result |
| --- | --- |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/SeriesEquiv.lean` | Formal power series of matrices and matrices of formal power series are isomorphic as rings (`coefficientEquiv`); traces and constant coefficients are read coefficientwise. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/FormalGeometric.lean` | Coefficientwise sums of series of increasing order, and the geometric series of a formal power series with zero constant coefficient: a two-sided inverse of `1 - a` over any ring. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/SeriesGeometric.lean` | The geometric inverse of a matrix of formal power series whose entries have zero constant coefficient: a two-sided inverse of `1 - A`, each coefficient a finite partial sum of powers. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/TraceDerivative.lean` | Derivations act entrywise on matrices: Leibniz's rule for products, commutation with the trace, and `D tr(M^(b+1)) = (b+1) tr(M^b D(M))` (`derivation_trace_pow_succ`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/FirstVariation.lean` | Jacobi's formula in factored form: if `D(A) = A C` entrywise then `D(det A) = det A · tr C`, with no inverse in the base ring (`derivation_det_factored`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/FormalHarmonic.lean` | The harmonic trace `Σ_{k≥1} tr(A^k)/k` of a matrix of formal power series with zero constant coefficients over a commutative ℚ-algebra, and its derivative `tr((1 - A)⁻¹ A')` (`derivative_harmonic`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/FormalLogDet.lean` | The formal series `-log(1 - a)`, and the trace–log identity: the harmonic trace is `-log det(1 - A)` (`harmonic_eq_negLogDet`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/ControlTrace.lean` | Adjacency matrices of indexed control edges with additive charges: the charge-`b` coefficient of `tr(A^(n+1))` is the total weight of the closed control-compatible indexed words of charge `b` (`trace_charge_coeff`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/DegreeCharge.lean` | A joint degree–charge algebra regrouped as formal power series with charge-polynomial coefficients (`regroup`, injective), and the projection onto one charge (`chargeProjection`), at zero the Laurent constant term. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/Elimination.lean` | Eliminating hidden states: the effective boundary matrix `A + U (1 - D)⁻¹ V`, and `det(1 - M) = det(1 - D) · det(1 - A - U (1 - D)⁻¹ V)` for the block matrix `M` (`det_one_sub_fromBlocks`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/Harmonic.lean` | Formal logarithms of products add (`negLogOneSub_one_sub_mul`), so the harmonic trace of a block matrix is that of the hidden block plus that of the effective boundary matrix (`harmonic_fromBlocks`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/Response.lean` | The boundary block of the geometric inverse of a block matrix is the geometric inverse of its effective boundary matrix. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/Context.lean` | The measurement of a matrix, the charge-zero part of its harmonic trace; a boundary context changes only the boundary block, so a closed measurement is the hidden measurement plus that of the effective boundary with the context (`measurement_add_context`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/EdgeProbe.lean` | One-edge probes: an edge of weight `t` from `j` to `i` multiplies `det(1 - E)` by `1 - t (1 - E)⁻¹_{ij}` and adds `-log(1 - t (1 - E)⁻¹_{ij})` to the harmonic trace. |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/ChargeProbe.lean` | Degree-one, unit-weight probes of opposite charge: the charge-zero parts of `-log(1 - probe_b · f)` over all charges `b` determine `f` (`eq_of_projected_log_probes`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/FullAbstraction.lean` | Full abstraction for boundary pairs, an effective matrix and a hidden scalar: two pairs are equal iff every boundary context gives equal closed measurements, and the empty context with the one-edge probes already decides (`boundary_pair_eq_iff_contexts`, `boundary_pair_eq_iff_probes`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/BlockFullAbstraction.lean` | The same for open block systems whose hidden index types may differ: equal effective boundary matrices and hidden measurements iff equal closed measurements in every boundary context (`block_contexts_iff_boundary`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/RationalPrefix.lean` | Two rational formal power series whose denominators have constant coefficient one are equal iff their coefficients agree up to a bound computed from the degrees of the four polynomials (`rational_eq_iff_prefix`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/PolynomialResponse.lean` | Degree bounds for determinants and adjugates of polynomial matrices; each entry of `(1 - A)⁻¹` is the adjugate entry over `det(1 - A)` (`polynomial_geometric_numerator`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/Finite.lean` | Effective boundaries of polynomial block systems with entry degrees at most `ell` are equal iff their boundary responses agree through degree `(\|B ⊕ H₁\| + \|B ⊕ H₂\| - 1) · ell` (`polynomial_effective_eq_iff_prefix`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/LogLeadingCoefficient.lean` | At the first degree where two series with zero constant coefficient can differ, their formal `-log(1 - ·)` differ by exactly the difference of the series (`coeff_negLogOneSub_sub_eq`). |
| `TranscendentalSyntaxMathlib/Algebra/Matrix/Boundary/FiniteChargeProbe.lean` | Finitely many charge probes recover a prefix: through degree `N`, probing the charges in the supports of the two series determines their coefficients (`coeff_eq_of_prefixCharges_log_probes`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Grading.lean` | With positive source degrees, the accepted rooted words of each total degree form a finite set, and each coefficient of the augmented weighted execution of a two-literal programme is a finite sum over them, each word's weight divided by its length (`coeff_augmented_wordSum_positive`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/Trace.lean` | For counter programmes with injective control tags: an indexed word solves its local equations iff it is control compatible with total charge zero (`control_charge_iff_local`); the charge-zero coefficient of `tr(A^(n+1))` is the weight of the accepted rooted words of length `n + 1` (`trace_counter_wordSum`); with unit degrees, the coefficients of the augmented execution are these divided by the length (`coeff_augmented_counterTrace`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/Grading.lean` | The same with positive degrees, through a joint degree–charge adjacency (`coeff_augmented_gradedCounterTrace`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/LogDet.lean` | The augmented weighted execution of a counter programme is the charge-zero part of the harmonic trace of its degree–charge adjacency `A`, hence of `-log det(1 - A)` (`augmented_eq_projected_harmonic`, `augmented_eq_projected_negLogDet`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/Contexts.lean` | The disjoint union of two rule families adds their adjacencies (`counterSeriesAdjacency_sum`); one rule realises any vector of displacements, so the opposite-charge unit probe is the adjacency of an actual one-rule family (`counterSeriesAdjacency_probe`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/Gluing.lean` | The weighted source family of a finite counter system, whose augmented execution is the measurement of its adjacency (`counterFamily_measurement`); after gluing two systems it is the measurement of the sum (`gluedCounterFamily_measurement`), and after gluing a boundary-only context it splits into a hidden scalar and an effective boundary measurement (`gluedCounterFamily_boundary_measurement`). |
| `TranscendentalSyntaxMathlib/Lists/Cycles/Counters/FullAbstraction.lean` | Contextual full abstraction for finite counter sources with hidden states: two sources give the same augmented execution in every finite boundary-only counter context iff their effective boundary matrices and hidden scalars are equal (`source_boundary_eq_iff_contexts`). |

The execution theorems assume a finite indexed programme of the two-literal form
`CyclicWord.programme`, counter patterns with injective control tags, positive source
degrees (unit degrees in `coeff_augmented_counterTrace`) and weights in a field of
characteristic zero. The series are formal: a measurement is the charge-zero part, the
Laurent constant term, of a formal power series, and `-log det` is the formal series of
`FormalLogDet.lean`, not an analytic value. Contexts are boundary-only counter programmes
whose index types lie in `Type`. A finite form of the last theorem, comparing counter
sources through a bounded prefix, is not included: its module does not compile yet and
is kept on the branch `research/672-counter-finite-boundary`.

## Quantitative contextual observation

The quantitative research formalisation extends the existing weighted execution,
rather than defining a second execution calculus. Its scope is finite indexed
two-literal source presentations with nonnegative extended-real weights, fresh
constants for symbolic reconstruction, and arbitrary nonnegative scalar tests.
The following modules provide the quantitative normal forms and actual scanner
lower bound developed in [research issue #660](https://github.com/synthetic-research/transcendental-syntax/issues/660).

| Module | Formalised result |
| --- | --- |
| `TranscendentalSyntaxMathlib/Lists/Cycles/ReverseProbes/Cycle.lean` | Indexed cycle and scalar interaction correspondences. |
| `TranscendentalSyntaxMathlib/Analysis/FibreSum.lean` | Finite weighted fibres and symmetry-weighted sums. |
| `TranscendentalSyntaxMathlib/Analysis/Tomography.lean` | Ground reverse probes and their matching weights. |
| `TranscendentalSyntaxMathlib/Lists/Cycles/ReverseProbes/ProbeSeries.lean` | Exact reverse-probe harmonic series, scalar offsets and finite-focus tomography. |
| `TranscendentalSyntaxMathlib/Lists/Observation/NormalForms.lean` | Fresh-instance reconstruction, weighted aggregation, infinity masking and canonical finite-family normal forms. |
| `TranscendentalSyntaxMathlib/Lists/Observation/Zeta.lean` | Actual scalar adequacy under replacement, masking, relabelling, aggregation and common-support normalisation. The colourings it uses are in `TranscendentalSyntaxMathlib/Lists/Execution/Weighted/Colourings.lean`. |
| `TranscendentalSyntaxMathlib/Lists/Observation/Focus.lean` | Complete finite, GoI and unit focus classifications and minimum finite-presentation rank. |
| `TranscendentalSyntaxMathlib/Lists/Observation/ScannerTransport.lean` | Concrete broad/fine residual ranks, the actual hidden scanner's weight and residual, scalar erasure and clause-variant transport. |
| `TranscendentalSyntaxMathlib/Lists/Observation/ScannerObservation.lean` | Canonical contextual observation of actual weighted hiding and the lower bound `scanner_hidden_presentation_rank_lower_bound`; exact correspondence to original operand indices. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Completeness.lean` | Paper III's completeness as execution relative to every literal: an enriched object whose obligations meet every literal on `A` executes as its values under closure (`accepted_iff`, `executionEquiv`); the closed embedding of a programme. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Series.lean` | Paper III's series at 1 and their execution in `[0, ∞]`: configurations as the core's variant classes, heads, programmes with any indices and weights, presentation, the execution `σ_R` as a sum over classes of their weights divided by their numbers of automorphisms. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Presentation.lean` | Rule (X1) at 1 (Paper III, Lemma 2.6): every programme that presents `σ`, with any indices and weights in `[0, ∞]`, executes to `σ_R`; variants keep automorphism counts, and merging indices is an orbit count over colourings. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Support.lean` | The support of an execution at 1 (Paper III, Theorem 2.8, proof): `σ_R` has no literal on `R`, and its literals are literals of `σ` with their signs and symbols. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Staging.lean` | Rule (X2) at 1 (Paper III, Lemma 2.6): `σ_∅ = σ`, and `(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ` has no literal on `R`, from the first paper's weighted hiding adequacy read on configurations. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Parts.lean` | Rule (X3) at 1 (Paper III, Lemma 2.6) without its condition `R ∩ S = ∅`, and inert parts: `(τ + α)_S = τ_S + α` when `α` has no literal on `S`. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Relabelling.lean` | Relabelling at 1 (Paper III, after Lemma 2.6): a bijection of the symbols, acting on the heads of literals only, keeps links, equations and acceptance, so `(ρσ)_{ρ(R)} = ρ(σ_R)`. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Scalars.lean` | Paper III's scalars at 1 (Lemma 2.13, items 1 to 4): a zero-sum-free nontrivial monoid, the absorbing scalar `s_∞`, scalars passing through composition, and the vacuum: a series on an interface executes to its literal-free part. |
| `TranscendentalSyntaxMathlib/Lists/AtOne/Identity.lean` | The identity law at 1 (Paper III, Theorem 2.8, proof): a series executed on `S` with the wires of `S` is relabelled along them, with the same weights; every accepted interaction is one list with one wire on each of its literals on `S`, and has no automorphism but the identity. Through it, staging (X2) needs its condition on `R ∩ S` as well. |

The scanner lower bound is 2^D for the left-hole presentation rank of any
observationally equivalent finite flat presentation under the explicit fresh
symbol supply, finite positive source/broad weight and zero source offset
hypotheses. The competitor may have a nonnegative scalar offset. This is not
a lower bound on arbitrary compressed representations or on observation time.
The below-unit focus uses real nonnegative test weights, not just rational ones.

The complete mathematical formalisation passed strict CI at
[`c65fb20`](https://github.com/synthetic-research/transcendental-syntax/commit/c65fb2022e069c6ca4e8faeb123c041cae7d9283)
([run 49254187470](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254187470));
the first module extraction also passed at
[`5be75a5`](https://github.com/synthetic-research/transcendental-syntax/commit/5be75a55549774c44bf6cefd5b7fc386e088ad92)
([run 49255199458](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49255199458)).
The finer module split retains the mathematical theorem statements and proofs;
its new checkpoint requires a fresh strict build and audit.

## Build and check

From this directory:

```sh
lake exe cache get   # Mathlib's prebuilt files; never build Mathlib from source
lake build --wfail
lake env lean --run ../.github/scripts/CheckImports.lean --library TranscendentalSyntaxMathlib \
  --dependency TranscendentalSyntax --imports lean-imports.tsv
lake env lean --run ../.github/scripts/CheckAxioms.lean --library TranscendentalSyntaxMathlib
python3 ../.github/scripts/check_import_boundary.py --library TranscendentalSyntaxMathlib \
  --lean-imports lean-imports.tsv .
```

The build also builds the core library, in the core's `../transcendental-syntax/.lake`. CI runs these steps in
the job `transcendental-syntax-mathlib` of `.github/workflows/lean.yaml`:
- the check that every module of the package is in a folder of the layout above, imports only
  along the permitted edges, and is reachable from `TranscendentalSyntaxMathlib.lean` (so that
  Lake builds it);
- the build with warnings as errors;
- the check that every import of a package module or of a core module is used (imports of
  Mathlib are not checked);
- the first check again, with the imports that Lean read, which it compares with its own reading
  of each header;
- the audit of the axioms of every declaration of the package (only `propext`,
  `Classical.choice` and `Quot.sound`), and a self-test of the audit on planted declarations.
