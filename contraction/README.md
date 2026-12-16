# Contraction

A Lean package that formalises the paper *Execution in Transcendental Syntax as an Algebra of
Contraction* (the contraction paper). Its Lean comments cite the paper at commit `a38b294d` of the
branch `paper/contraction`, by statement number.

## Design

- **A separate package.** The library `Contraction` lives in its own Lake package, in this
  directory, with its own `lakefile.toml`, `lean-toolchain` (the core's, Lean v4.35.0) and
  `lake-manifest.json`. It requires Mathlib at the tag `v4.35.0` and the core package
  `transcendental-syntax` by path (`..`). The core library stays free of dependencies: the root
  `lakefile.toml` does not require Mathlib.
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

## What is formalised

| Module | The paper's statements |
| --- | --- |
| `Contraction/Configuration.lean` | Definition 2.2: variants, configurations, their product and unit, the commutative monoid |
| `Contraction/Algebra.lean` | Definition 3.1 (configuration algebra), Definition 3.4 (`A`-free configurations, closure projection), Proposition 3.5, Definition 3.6 (augmentation) |
| `Contraction/Series.lean` | Definition 3.3 (series, programmes, clauses, finite programmes, exponential and logarithm), the augmentation of series and its value at `z = 1` (Definition 3.6) |
| `Contraction/Unifier.lean` | Fact 2.5 (tidy principal unifiers: existence and uniqueness up to a renaming); Fact 2.7 is the core's `FiniteUnification.Principal.factor_append`, `compose_append` and `solvable_append_iff` |
| `Contraction/Matching.lean` | Definition 2.6 (pairs, matchings, solvable, closed, contraction `C/M`) and its independence of the unifier and of the representing family, Lemma 2.8 (contracting in stages), Lemma 2.9 (separate factors) |
| `Contraction/Exponential.lean` | The exponential of a locally nilpotent operator, and `e^{D + D'} = e^D e^{D'}` for commuting ones (used in Section 4 and in the proof of Theorem 5.3) |
| `Contraction/Operator.lean` | Definition 4.1 (contraction operator) and the facts after it, Proposition 4.6 (laws of contraction), Proposition 4.7 (matching identity) |
| `Contraction/Expectation.lean` | Definition 5.1 (expectation and hiding), Proposition 5.2 (expectation of a configuration), Theorem 5.3 (a conditional expectation: items (1), (2) and the tower property (3)) |
| `Contraction/MatchingOn.lean` | Definition 2.6, Lemma 2.9 and Proposition 5.2 restated for the positions of a finite set inside a family indexed by any type, as Section 6 uses them |
| `Contraction/Interaction.lean` | Definition 6.1 (families and the programmes they present), Definition 6.2 (instances, occurrences, interactions, isomorphisms), Definition 6.3 (weighted execution) |
| `Contraction/Relabelling.lean` | The remark after Definition 6.2: relabelling instances by a map that keeps indices keeps degree, weight, connectedness and the closed solvable matchings with their residuals |
| `Contraction/Components.lean` | Lemma 6.8(1) (components) for labelled instances: the decomposition at the component of an instance, and its form weighted by degrees |
| `Contraction/Copies.lean` | Lemma 6.6 (copies) in sequence form: in degree `d`, `e^{S_P}` sums over the sequences of indices of total degree `d`; with Proposition 5.2, the same for `E_A[e^{S_P}]` |
| `Contraction/ExponentialFormula.lean` | The step of the proof of Theorem 6.4 that groups interactions by components, on labelled instances: `d F_d = ∑ d₁ G_{d₁} F_{d₂}`, and the solution `F = e^G` of this equation |
| `Contraction/Orbits.lean` | The remark after Definition 6.2 (isomorphisms are relabellings and keep degree, weight, connectedness, closedness, solvability, residual and the number of automorphisms), Lemma 6.7 (orbits) in sequence form, with Mathlib's orbit–stabiliser theorem: the coefficients of the weighted execution as labelled sums |
| `Contraction/Correspondence.lean` | Theorem 6.4 (correspondence, `Family.hide_programme`: `H_A(S_P) = Ex_A(P)`), with `E_A[e^{S_P}] = exp(Ex_A(P))` on the way, and Corollary 6.5 (presentation invariance) |
| `Contraction/Measurement.lean` | Definition 9.1 (interaction measurement) with its second expression, the remark after it (the measurement of two families sums the symmetry weights of the classes of interactions of their sum, by Theorem 6.4; with nonnegative real weights, its value at `z = 1` is their total) and Lemma 9.2 (free action). Proposition 9.3 is not formalised |
| `Contraction/Staging.lean` | Corollary 5.4 (staging), the remark after it (hiding nothing is the identity) and Corollary 5.5 (independent parts), with the step of its proof that hiding creates no literal; Corollary 5.5(2) without the hypothesis that `A₁` and `A₂` are disjoint |
| `Contraction/StagedFamily.lean` | Definition 7.1 (the staged family `⟨P⟩_A`, indexed by the classes of connected, solvable, closed interactions), the sentence after it (`⟨P⟩_A` presents `Ex_A(P)`) and Theorem 7.2 (weighted staging), for every decidable equality on the new indices |
| `Contraction/StagingOnSets.lean` | Corollary 7.4 (staging on sets), with positive real weights: the configurations with a nonzero coefficient in `Ex_A(P)` are the residuals of `P` on `A`, which do not depend on the weights; executing `⟨P⟩_A` on `B` gives the residuals of `P` on `A ∪ B`, and executing `⟨P⟩_A + Q` on `B` those of `P + Q` on `A ∪ B` when no literal of `Q` has its symbol in `A`; residuals degree by degree and forgetting the degree, and for the first paper's staged programme (weight `1` on each class) as well |
| `Contraction/Translation/Automorphisms.lean` | The paragraph after Definition 6.2, for isomorphisms, and the order `\|Aut Γ\|` of Definition 6.3, on the core's interactions: the first paper's isomorphisms (its Definition 2.6) taken on the instances (`InstanceIso`), which are the core's `Interaction.Iso` restricted to the instances when links join instances; the automorphisms form a finite group, of positive order (`InstanceIso.autCard`) invariant under isomorphism, and of order `1` for admissible trees (the first paper's Lemma 5.8) |
| `Contraction/Translation/Occurrences.lean` | The paragraph after Definition 6.2, for one interaction of the first paper (its Definitions 2.6–2.8): links that match literals (`LinksMatch`), and a link of a solvable interaction joins complementary literals (`complementary_of_solvable`); on the family of the occurrences, the links with their positive ends first are a matching on `A` (this paper's Definition 2.6), solvable when the interaction is, closed when it is complete for closure, and contracting to the resolvent (`LinksMatch.residualOn_eq`) |
| `Contraction/Translation/Interactions.lean` | The paragraph after Definition 6.2: the translations between the first paper's interactions (the core's, with a sequence of instances) and those of Definition 6.2 (`Interaction.ofSequence`, `Interaction.toSequence`); they keep connectedness, solvability, closedness (complete for closure), the residual (the resolvent), the indices, degree, weight, isomorphisms and the number of automorphisms; the connected, solvable interactions are those admissible on `A` and solvable; both round trips give isomorphic interactions |
| `Contraction/Translation/Execution.lean` | Definition 6.3 over the first paper's classes: the classes of its execution under closure (its Definition 2.9, the core's `Execution`) are the classes of connected, solvable, closed interactions (`executionEquiv`), with the resolvent as residual and the same degree, weight and number of automorphisms; so, in each degree, `Ex_A(P)` and, by Theorem 6.4, `H_A(S_P)` are finite sums over these classes of `w(κ)/\|Aut κ\|` times the resolvent (`Family.coeff_weightedExecution_eq_sum`, `Family.coeff_hide_programme_eq_finsum`) |
| `Contraction/WeightedHiding/Weights.lean` | The first paper's Definition 6.26, items 1 and 2, on the core's enriched objects: weights beside an enriched object, side by side for a combination; the weight `w(δ)` and the groupoid weight `μ(δ) = w(δ)/\|Aut δ\|` of an interaction, kept by isomorphisms; the weighted execution (`weightedExecution`), which depends on the labelled clause only up to variants; the weights `μ(δ_κ)` of the weighted hiding (`hiddenWeight`) |
| `Contraction/WeightedHiding/Frames.lean` | The frames, orbits, stabilisers and count of the proof of the first paper's Theorem 6.27, for any exposed, solvable, pairwise non-isomorphic pieces of a staged interaction: frames (an automorphism of the piece at each instance), as many as the product of the numbers of automorphisms of the pieces (`card_frame`); every reattachment is one along a frame; the pairs of a frame and an isomorphism of reattachments are the isomorphisms of expansions; so the frames with an isomorphic reattachment, times its number of automorphisms, are as many as the automorphisms of the expansion (`card_isomorphic_mul_autCard`) |
| `Contraction/WeightedHiding/Adequacy.lean` | The first paper's Theorem 6.27 (weighted hiding adequacy), with no rigidity. Item 1, fibres: the fibre of `q` over a class consists of the contractions along frames and is finite; over it, `∑ 1/\|Aut Δ\| = ∏_j \|Aut δ_{κ_j}\| / \|Aut Γ\|`, in `ℚ≥0` and in `[0, ∞]` (`finsum_inv_autCard_fibre`, `tsum_inv_autCard_fibre`), and `∑ μ(Δ) = μ(Γ)` (`tsum_groupoidWeight_fibre`). Item 2, executions: when `W` is free of `A`, `⟨X ∖ A + W⟩^μ_B = ⟨X + W⟩^μ_B` (`weightedExecution_union_hide`) |
| `Contraction/SymmetricHiding/Decomposition.lean` | The decomposition lemma of the first paper at 0a8a6b16 (the step *Fullness* of the proof of its Theorem 6.33): over exposed pieces, two instances of the expansion of an admissible staged interaction lie in one unit exactly when they lie in one copy, and an instance of the rest is a unit on its own (`same_expand_iff`, `unitOf_expand`); so for an interaction over `X ∖ A + W` (`same_expand_hide_iff`), whose units, when `W` is free of `A` and `A ⊆ B`, are the paper's `A`-components (`inner_expand_iff`) |
| `Contraction/SymmetricHiding/Isomorphisms.lean` | The first paper's Definition 6.32 (symmetric isomorphisms) and the paragraph after it, over a staged programme: a symmetric isomorphism (`SymmetricIso`) is a bijection of the instances that keeps indices, with an automorphism of the piece at each instance, that carries links onto links at the moved positions; identities, composites and inverses, with the groupoid laws, and the group `Aut_sym(δ)`; the isomorphisms are the symmetric isomorphisms whose automorphisms are identities, the reattachment along a frame is the image under `(id, t)`, and the symmetric isomorphisms are the pairs of a frame and an isomorphism from the reattachment along it (`SymmetricIso.equivFrameIso`); over `X ∖ A + W`, they keep acceptance |
| `Contraction/SymmetricHiding/Adequacy.lean` | The first paper's Theorem 6.33 (symmetric hiding adequacy) and the paragraph after its proof, with no rigidity. The expansion `E(π, g)` of a symmetric isomorphism (`SymmetricIso.expansion`) preserves identities and composites, is a bijection from the symmetric isomorphisms `δ' → δ''` onto the isomorphisms `exp(δ') → exp(δ'')` (`SymmetricIso.expansion_bijective`), and keeps residuals up to variants; every accepted interaction over `X + W` is isomorphic to an expansion. Part 1: the symmetric classes are in bijection with the classes of `X + W` on `B`, keeping residuals up to variants (`SymmetricClass.expansionEquiv`). Part 2: `Aut_sym(δ') ≃* Aut(exp(δ'))` (`autMulEquiv`). Part 3: the fibre of `q` over the class of `exp(δ')` is the set of classes in the symmetric class of `δ'` (`expansionClass_eq_expand_iff`). Then `∑_{[δ''] ⊆ [δ']_sym} 1/\|Aut δ''\| = ∏_v \|Aut δ_{κ(v)}\| / \|Aut_sym δ'\|` (`finsum_inv_autCard_symmetricClass`) |
| `Contraction/SymmetricHiding/Selection.lean` | The first paper's Theorem 6.33 without `A ⊆ B`, for `W` free of `A`, with `U` taken on `A ∪ B`. The interactions over `X ∖ A + W` accepted on `A ∪ B` are those accepted on `B` (`accepted_union_hide_or_iff`, from the core's `accepted_or_iff`). So `E` is a bijection from the symmetric isomorphisms `δ' → δ''` onto the isomorphisms `exp(δ') → exp(δ'')` (`SymmetricIso.acceptedExpansion_bijective_of_avoids`), and the symmetric classes on `B` are in bijection with the classes of `X + W` on `A ∪ B`, keeping residuals up to variants (`SymmetricClass.expansionEquivOr`) |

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

The modules in `Contraction/WeightedHiding/` formalise weighted hiding, Section 6.7 of the first
paper at f4bcd4dd, on the core's enriched objects; their comments cite that paper. Item 3 of
Definition 6.26 (equality in weight), Corollary 6.28, Example 6.29, Proposition 6.30 and
Remark 6.31 are not formalised.

The modules in `Contraction/SymmetricHiding/` formalise symmetric hiding, Section 6.7 of the first
paper at 0a8a6b16, on the core's enriched objects; their comments cite that paper. They state the
decomposition lemma, Definition 6.32 and Theorem 6.33, and Theorem 6.33 without `A ⊆ B` when `W` is
free of `A`, with `U` on `A ∪ B`. They use the frames of
`Contraction/WeightedHiding/Frames.lean`, whose bijection from the pairs of a frame and an
isomorphism to the isomorphisms of expansions is stated there for two interactions. Example 6.34,
Remark 6.35 and Corollary 6.36 are not formalised.

## Balanced cyclic-word measurement

The following modules extend the contraction formalisation to the single-selected-port,
degree-one cyclic fragment of the existing execution calculus. They implement the
spectral finiteness result developed in [research issue #660](https://github.com/synthetic-research/transcendental-syntax/issues/660);
they are not claims that the full complexity hierarchy or exact zeta rationality has
been formalised.

| Module | Formalised result |
| --- | --- |
| `Contraction/Translation/CyclicWord.lean` | Automorphisms of an indexed cyclic word are its index-preserving rotations; orbit size times automorphism cardinality equals word length. |
| `Contraction/Translation/CyclicWordExecution.lean` | The existing execution quotient and symmetry-weighted coefficients agree with rooted accepted indexed words; the degree-one harmonic word sum is the existing measurement at one. |
| `Contraction/Translation/CyclicWordMultiplicity.lean` | A range-restricted indexed rule has at most one ground successor for a given ground input; a nonempty closed path is determined by its root state, so its witness count is bounded by the finite state cardinality. |
| `Contraction/Matrix/IndexedTrace.lean` | Calculus-independent expansion of matrix power traces into indexed weighted closed state paths, retaining source-index multiplicity. |
| `Contraction/Matrix/HarmonicTrace.lean` | Calculus-independent absolute harmonic trace convergence iff complex spectral radius is below one, including the nonnegative real matrix specialisation via complexification. |
| `Contraction/Translation/CyclicWordTrace.lean` | Transport from bounded ground paths to the matrix trace, comparison by the finite state cardinality, and `valueAtOne_hide_finite_iff_spectralRadius` for the existing hiding scalar. |

The last theorem assumes finite indexed rules, a selected port, the prescribed
two-literal programme, degree one, nonnegative real weights, a finite alphabet
with fallback symbol and compatible depth truncation (`Fits`), range restriction,
and a finite type of bounded ground states. Its radius is taken over the complexified
weighted adjacency matrix. The conclusion is an equivalence of finiteness, not
equality of the two scalar values. The core supplies the cyclic-word, bounded-state,
and truncation results in `TranscendentalSyntax/Execution/CyclicWord*.lean`.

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
when its charge is zero (`TranscendentalSyntax/Terms/UnaryCounter.lean`, with the indexed
and tuple forms in `UnaryCounterIndexed.lean` and `CounterTuple.lean`); and the accepted
closed interactions of a counter programme are, up to isomorphism, those of the nonempty
control-compatible words whose charge is zero in every counter
(`TranscendentalSyntax/Execution/CounterCyclicWord.lean`).

| Module | Formalised result |
| --- | --- |
| `Contraction/Matrix/SeriesEquiv.lean` | Formal power series of matrices and matrices of formal power series are isomorphic as rings (`coefficientEquiv`); traces and constant coefficients are read coefficientwise. |
| `Contraction/Matrix/FormalGeometric.lean` | Coefficientwise sums of series of increasing order, and the geometric series of a formal power series with zero constant coefficient: a two-sided inverse of `1 - a` over any ring. |
| `Contraction/Matrix/SeriesGeometric.lean` | The geometric inverse of a matrix of formal power series whose entries have zero constant coefficient: a two-sided inverse of `1 - A`, each coefficient a finite partial sum of powers. |
| `Contraction/Matrix/TraceDerivative.lean` | Derivations act entrywise on matrices: Leibniz's rule for products, commutation with the trace, and `D tr(M^(b+1)) = (b+1) tr(M^b D(M))` (`derivation_trace_pow_succ`). |
| `Contraction/Matrix/FirstVariation.lean` | Jacobi's formula in factored form: if `D(A) = A C` entrywise then `D(det A) = det A · tr C`, with no inverse in the base ring (`derivation_det_factored`). |
| `Contraction/Matrix/FormalHarmonic.lean` | The harmonic trace `Σ_{k≥1} tr(A^k)/k` of a matrix of formal power series with zero constant coefficients over a commutative ℚ-algebra, and its derivative `tr((1 - A)⁻¹ A')` (`derivative_harmonic`). |
| `Contraction/Matrix/FormalLogDet.lean` | The formal series `-log(1 - a)`, and the trace–log identity: the harmonic trace is `-log det(1 - A)` (`harmonic_eq_negLogDet`). |
| `Contraction/Matrix/ControlTrace.lean` | Adjacency matrices of indexed control edges with additive charges: the charge-`b` coefficient of `tr(A^(n+1))` is the total weight of the closed control-compatible indexed words of charge `b` (`trace_charge_coeff`). |
| `Contraction/Matrix/DegreeCharge.lean` | A joint degree–charge algebra regrouped as formal power series with charge-polynomial coefficients (`regroup`, injective), and the projection onto one charge (`chargeProjection`), at zero the Laurent constant term. |
| `Contraction/Matrix/BoundaryElimination.lean` | Eliminating hidden states: the effective boundary matrix `A + U (1 - D)⁻¹ V`, and `det(1 - M) = det(1 - D) · det(1 - A - U (1 - D)⁻¹ V)` for the block matrix `M` (`det_one_sub_fromBlocks`). |
| `Contraction/Matrix/BoundaryHarmonic.lean` | Formal logarithms of products add (`negLogOneSub_one_sub_mul`), so the harmonic trace of a block matrix is that of the hidden block plus that of the effective boundary matrix (`harmonic_fromBlocks`). |
| `Contraction/Matrix/BoundaryResponse.lean` | The boundary block of the geometric inverse of a block matrix is the geometric inverse of its effective boundary matrix. |
| `Contraction/Matrix/BoundaryContext.lean` | The measurement of a matrix, the charge-zero part of its harmonic trace; a boundary context changes only the boundary block, so a closed measurement is the hidden measurement plus that of the effective boundary with the context (`measurement_add_context`). |
| `Contraction/Matrix/EdgeProbe.lean` | One-edge probes: an edge of weight `t` from `j` to `i` multiplies `det(1 - E)` by `1 - t (1 - E)⁻¹_{ij}` and adds `-log(1 - t (1 - E)⁻¹_{ij})` to the harmonic trace. |
| `Contraction/Matrix/ChargeProbe.lean` | Degree-one, unit-weight probes of opposite charge: the charge-zero parts of `-log(1 - probe_b · f)` over all charges `b` determine `f` (`eq_of_projected_log_probes`). |
| `Contraction/Matrix/BoundaryFullAbstraction.lean` | Full abstraction for boundary pairs, an effective matrix and a hidden scalar: two pairs are equal iff every boundary context gives equal closed measurements, and the empty context with the one-edge probes already decides (`boundary_pair_eq_iff_contexts`, `boundary_pair_eq_iff_probes`). |
| `Contraction/Matrix/BlockFullAbstraction.lean` | The same for open block systems whose hidden index types may differ: equal effective boundary matrices and hidden measurements iff equal closed measurements in every boundary context (`block_contexts_iff_boundary`). |
| `Contraction/Matrix/RationalPrefix.lean` | Two rational formal power series whose denominators have constant coefficient one are equal iff their coefficients agree up to a bound computed from the degrees of the four polynomials (`rational_eq_iff_prefix`). |
| `Contraction/Matrix/PolynomialResponse.lean` | Degree bounds for determinants and adjugates of polynomial matrices; each entry of `(1 - A)⁻¹` is the adjugate entry over `det(1 - A)` (`polynomial_geometric_numerator`). |
| `Contraction/Matrix/FiniteBoundary.lean` | Effective boundaries of polynomial block systems with entry degrees at most `ell` are equal iff their boundary responses agree through degree `(\|B ⊕ H₁\| + \|B ⊕ H₂\| - 1) · ell` (`polynomial_effective_eq_iff_prefix`). |
| `Contraction/Matrix/LogLeadingCoefficient.lean` | At the first degree where two series with zero constant coefficient can differ, their formal `-log(1 - ·)` differ by exactly the difference of the series (`coeff_negLogOneSub_sub_eq`). |
| `Contraction/Matrix/FiniteChargeProbe.lean` | Finitely many charge probes recover a prefix: through degree `N`, probing the charges in the supports of the two series determines their coefficients (`coeff_eq_of_prefixCharges_log_probes`). |
| `Contraction/Translation/CyclicWordGrading.lean` | With positive source degrees, the accepted rooted words of each total degree form a finite set, and each coefficient of the augmented weighted execution of a two-literal programme is a finite sum over them, each word's weight divided by its length (`coeff_augmented_wordSum_positive`). |
| `Contraction/Translation/CounterCyclicWordTrace.lean` | For counter programmes with injective control tags: an indexed word solves its local equations iff it is control compatible with total charge zero (`control_charge_iff_local`); the charge-zero coefficient of `tr(A^(n+1))` is the weight of the accepted rooted words of length `n + 1` (`trace_counter_wordSum`); with unit degrees, the coefficients of the augmented execution are these divided by the length (`coeff_augmented_counterTrace`). |
| `Contraction/Translation/CounterCyclicWordGrading.lean` | The same with positive degrees, through a joint degree–charge adjacency (`coeff_augmented_gradedCounterTrace`). |
| `Contraction/Translation/CounterLogDet.lean` | The augmented weighted execution of a counter programme is the charge-zero part of the harmonic trace of its degree–charge adjacency `A`, hence of `-log det(1 - A)` (`augmented_eq_projected_harmonic`, `augmented_eq_projected_negLogDet`). |
| `Contraction/Translation/CounterContexts.lean` | The disjoint union of two rule families adds their adjacencies (`counterSeriesAdjacency_sum`); one rule realises any vector of displacements, so the opposite-charge unit probe is the adjacency of an actual one-rule family (`counterSeriesAdjacency_probe`). |
| `Contraction/Translation/CounterGluing.lean` | The weighted source family of a finite counter system, whose augmented execution is the measurement of its adjacency (`counterFamily_measurement`); after gluing two systems it is the measurement of the sum (`gluedCounterFamily_measurement`), and after gluing a boundary-only context it splits into a hidden scalar and an effective boundary measurement (`gluedCounterFamily_boundary_measurement`). |
| `Contraction/Translation/CounterFullAbstraction.lean` | Contextual full abstraction for finite counter sources with hidden states: two sources give the same augmented execution in every finite boundary-only counter context iff their effective boundary matrices and hidden scalars are equal (`source_boundary_eq_iff_contexts`). |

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
| `Contraction/QuantitativeCycle.lean` | Indexed cycle and scalar interaction correspondences. |
| `Contraction/QuantitativeFibreSum.lean` | Finite weighted fibres and symmetry-weighted sums. |
| `Contraction/QuantitativeTomography.lean` | Ground reverse probes and their matching weights. |
| `Contraction/QuantitativeProbeSeries.lean` | Exact reverse-probe harmonic series, scalar offsets and finite-focus tomography. |
| `Contraction/QuantitativeZeta/NormalForms.lean` | Fresh-instance reconstruction, weighted aggregation, infinity masking and canonical finite-family normal forms. |
| `Contraction/QuantitativeZeta.lean` | Actual scalar adequacy under replacement, masking, relabelling, aggregation and common-support normalisation. |
| `Contraction/QuantitativeZeta/Focus.lean` | Complete finite, GoI and unit focus classifications and minimum finite-presentation rank. |
| `Contraction/QuantitativeZeta/ScannerTransport.lean` | Concrete broad/fine residual ranks, the actual hidden scanner's weight and residual, scalar erasure and clause-variant transport. |
| `Contraction/QuantitativeZeta/ScannerObservation.lean` | Canonical contextual observation of actual weighted hiding and the lower bound `scanner_hidden_presentation_rank_lower_bound`; exact correspondence to original operand indices. |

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
lake env lean --run ../.github/scripts/CheckImports.lean --library Contraction \
  --dependency TranscendentalSyntax
lake env lean --run ../.github/scripts/CheckAxioms.lean --library Contraction
python3 ../.github/scripts/check_import_boundary.py --library Contraction .
```

The build also builds the core library, in the repository root's `.lake`. CI runs these steps in
the job `contraction` of `.github/workflows/lean.yaml`: the check that every module of the
package is under `Contraction/` and reachable from `Contraction.lean` (so that Lake builds it),
the build with warnings as errors, the check that every import of a package module or of a core module is used (imports of Mathlib are
not checked), the audit of the axioms of every declaration of the package (only `propext`,
`Classical.choice` and `Quot.sound`), and a self-test of the audit on planted declarations.
