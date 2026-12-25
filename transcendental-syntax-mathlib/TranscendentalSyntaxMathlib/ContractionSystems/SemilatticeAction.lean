import TranscendentalSyntaxMathlib.ContractionSystems.WeightedStaging

/-!
# The semilattice action

Paper II (Algebra) at main 57d4c6bb, Proposition 5.19, *The semilattice action* (ALG-058), and the
paragraph before it, in a linear contraction system (Definition 3.1, ALG-013), on the series of its
configuration algebra `Λ(𝕂)`, with infinitely many positions, over a field of characteristic `0`.
An algebraic programme `(S, R)` is a series `S ∈ zΛ[[z]]` with a requirement set `R`; its
execution `(S, R)_B = (S_B, R)` keeps `R`, with `S_B := log E_{B,R}[e^S]` (`algebraExecution`),
and sums are `(S, R) + (T, R') = (S + T, R ∪ R')` (Definition 4.1, ALG-027). The statements are
read on the series, `R` fixed, as Corollary 5.8(1) is read in `StagingCounts.lean`.

* `seriesLabels S`: the labels of a series, the types of the configurations of the classes in its
  coefficients. A series lies in `Λ_L[[z]]` exactly when its labels lie in `L`
  (`mem_seriesIn_typedAlgebra_iff`). The labels of `S + T` are labels of `S` or of `T`
  (`seriesLabels_add_subset`), and under (C1) and (C2) those of `S_B` are labels of `S`
  (`seriesLabels_algebraExecution_subset`), since `S_B ∈ zΛ_L[[z]]` for `S ∈ zΛ_L[[z]]`
  (`algebraExecution_mem_seriesIn_typedAlgebra`).
* `InvariantPair S R`: `(S, R)` is *invariant* when `R` contains every type with a partner among
  the labels of `S`, `Req(labels(S)) ⊆ R`. The pair `(μ(X), Req(X))` of a programme is invariant,
  by the representation invariant (`Programme.invariantPair_series`).
* **Proposition 5.19**: invariant pairs are closed under sums (`InvariantPair.add`) and, under (C1)
  and (C2), under execution (`InvariantPair.algebraExecution`); on them execution is a strict action
  of the semilattice `(𝒫(Sym), ∪, ∅)`: `(S, R)_∅ = (S, R)` (`algebraExecution_empty`,
  `SeriesLaws.lean`, for every pair) and, under (C1), (C2) and (C4),
  `((S, R)_A)_B = (S, R)_{A ∪ B}` (`InvariantPair.algebraExecution_algebraExecution`). In
  particular execution is idempotent (`InvariantPair.algebraExecution_algebraExecution_self`) and
  commutative (`InvariantPair.algebraExecution_comm`). The module law `(S + T)_A = S_A + T` holds
  for every `T` with no position on `A`, invariant or not (`algebraExecution_add_of_noPositionOn`,
  `SeriesLaws.lean`).

The proof is the paper's: the labels of an invariant pair are in the full regime for every set of
symbols, by Lemma 5.3(1) (ALG-044, `full_of_presented_subset`), hence in the covering regime for
`A ∩ B` (`InvariantPair.full`), and Corollary 5.16(1) with `T = 0` (ALG-055,
`algebraExecution_algebraExecution`) gives the action. Stellar resolution is
`Lists/ConfigurationAlgebra/LabelledSemilatticeAction.lean`.

The package declarations used are `LinearContractionSystem` with `TypesKept`, `Natural` and
`Staged` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `Full` and
`Full.covering` (`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `rep` and
`ClassAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `seriesIn`,
`mem_supportedAlgebra`, `typedAlgebra`, `algebraExpectationAt_indicator` and
`algebraExpectationAt_mem_typedAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `algebraExecution`,
`algebraExecution_algebraExecution`, `constantCoeff_coefficientwise_seriesExp`,
`one_mem_typedAlgebra`, `mul_mem_typedAlgebra`, `seriesExp_mem_seriesIn` and
`seriesLog_mem_seriesIn` (`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
`GroupoidOver.series`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`); and `presented`,
`presented_mono`, `presented_union`, `full_of_presented_subset`, `GroupoidOver.typesIn_labels`,
`GroupoidOver.series_mem_seriesIn_typedAlgebra` and `Programme` with its fields
(`TranscendentalSyntaxMathlib/ContractionSystems/WeightedStaging.lean`). No core declaration is
used.
-/

namespace Contraction

open CategoryTheory PowerSeries MultiplicityOperators

universe u v

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos] [Infinite Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## The labels of a series -/

/-- The *labels* of a series (Paper II at main 57d4c6bb, the paragraph before Proposition 5.19,
ALG-058): the types of the configurations of the classes in its coefficients. -/
def seriesLabels (S : PowerSeries K.ClassAlgebra) : Set Ty :=
  {a | ∃ n, ∃ c ∈ (coeff n S).coeff.support, ∃ p ∈ K.positions (K.rep c), K.typ (K.rep c) p = a}

variable {K}

/-- A series lies in `Λ_L[[z]]` exactly when its labels lie in `L`. -/
theorem mem_seriesIn_typedAlgebra_iff {L : Set Ty} {S : PowerSeries K.ClassAlgebra} :
    S ∈ seriesIn (K.typedAlgebra L) ↔ K.seriesLabels S ⊆ L := by
  constructor
  · rintro hS a ⟨n, c, hc, p, hp, rfl⟩
    have h := hS n
    rw [typedAlgebra, mem_supportedAlgebra, Finsupp.mem_supported] at h
    exact h hc p hp
  · intro h n
    rw [typedAlgebra, mem_supportedAlgebra, Finsupp.mem_supported]
    exact fun c hc p hp => h ⟨n, c, hc, p, hp, rfl⟩

/-- A series lies in `Λ_L[[z]]` for `L` its labels. -/
theorem mem_seriesIn_typedAlgebra_seriesLabels (S : PowerSeries K.ClassAlgebra) :
    S ∈ seriesIn (K.typedAlgebra (K.seriesLabels S)) :=
  mem_seriesIn_typedAlgebra_iff.2 subset_rfl

/-- The labels of `S + T` are labels of `S` or of `T` (the proof of Proposition 5.19). -/
theorem seriesLabels_add_subset (S T : PowerSeries K.ClassAlgebra) :
    K.seriesLabels (S + T) ⊆ K.seriesLabels S ∪ K.seriesLabels T :=
  mem_seriesIn_typedAlgebra_iff.1 (Submodule.add_mem _
    (mem_seriesIn_typedAlgebra_iff.2 Set.subset_union_left)
    (mem_seriesIn_typedAlgebra_iff.2 Set.subset_union_right))

/-! ## Invariant pairs -/

variable (K) in
/-- **Invariant pairs** (Paper II at main 57d4c6bb, the paragraph before Proposition 5.19,
ALG-058): the algebraic programme `(S, R)` is *invariant* when `R` contains every type with a
partner among the labels of `S`, `Req(labels(S)) ⊆ R`. -/
def InvariantPair (S : PowerSeries K.ClassAlgebra) (R : Set Ty) : Prop :=
  K.presented (K.seriesLabels S) ⊆ R

/-- **Proposition 5.19, sums** (ALG-058): invariant pairs are closed under sums,
`(S, R) + (T, R') = (S + T, R ∪ R')`. No axiom is used. -/
theorem InvariantPair.add {S T : PowerSeries K.ClassAlgebra} {R R' : Set Ty}
    (hS : K.InvariantPair S R) (hT : K.InvariantPair T R') : K.InvariantPair (S + T) (R ∪ R') :=
  (presented_mono (seriesLabels_add_subset S T)).trans
    ((presented_union _ _).subset.trans (Set.union_subset_union hS hT))

/-- Lemma 5.3(1) (ALG-044) for an invariant pair `(S, R)`: the labels of `S` are in the full regime
for every set of symbols. No axiom is used. -/
theorem InvariantPair.full {S : PowerSeries K.ClassAlgebra} {R : Set Ty}
    (hS : K.InvariantPair S R) (B : Set Sym) : K.Full (K.seriesLabels S) B R :=
  full_of_presented_subset hS B

/-! ## Programmes give invariant pairs -/

/-- **The pair of a programme is invariant** (the paragraph before Proposition 5.19, ALG-058):
`(μ(X), Req(X))` is invariant, by the representation invariant `Req(labels(X)) ⊆ Req(X)`, since
the labels of `μ(X)` are labels of `X`. No axiom is used. -/
theorem Programme.invariantPair_series {I : Type u} [Groupoid.{v} I] (X : K.Programme I) :
    K.InvariantPair X.toGroupoidOver.series X.requirement :=
  (presented_mono (mem_seriesIn_typedAlgebra_iff.1
    (X.toGroupoidOver.series_mem_seriesIn_typedAlgebra X.toGroupoidOver.typesIn_labels))).trans
    X.presented_labels_subset

/-! ## Execution keeps invariant pairs -/

variable [CharZero k]

variable (K) in
/-- Under (C1) and (C2), `S_B ∈ zΛ_L[[z]]` for every `S ∈ zΛ_L[[z]]`: contraction keeps the
types, and the projection only removes classes. -/
theorem algebraExecution_mem_seriesIn_typedAlgebra (h1 : K.TypesKept) (h2 : K.Natural)
    (R : Set Ty) (B : Set Sym) {L : Set Ty} {S : PowerSeries K.ClassAlgebra}
    (hS0 : constantCoeff S = 0) (hS : S ∈ seriesIn (K.typedAlgebra L)) :
    K.algebraExecution R B S ∈ seriesIn (K.typedAlgebra L) := by
  refine K.seriesLog_mem_seriesIn (K.one_mem_typedAlgebra _)
    (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy)
    (K.constantCoeff_coefficientwise_seriesExp h2 R B hS0) fun n => ?_
  rw [coeff_coefficientwise, ← K.algebraExpectationAt_indicator]
  exact K.algebraExpectationAt_mem_typedAlgebra h1 R _ B
    (K.seriesExp_mem_seriesIn (K.one_mem_typedAlgebra _)
      (fun _ hx _ hy => K.mul_mem_typedAlgebra hx hy) hS0 hS n)

/-- Under (C1) and (C2), the labels of `S_B` are labels of `S` (the proof of Proposition 5.19). -/
theorem seriesLabels_algebraExecution_subset (h1 : K.TypesKept) (h2 : K.Natural) (R : Set Ty)
    (B : Set Sym) {S : PowerSeries K.ClassAlgebra} (hS0 : constantCoeff S = 0) :
    K.seriesLabels (K.algebraExecution R B S) ⊆ K.seriesLabels S :=
  mem_seriesIn_typedAlgebra_iff.1 (K.algebraExecution_mem_seriesIn_typedAlgebra h1 h2 R B hS0
    (mem_seriesIn_typedAlgebra_seriesLabels S))

/-- **Proposition 5.19, execution** (ALG-058): under (C1) and (C2), invariant pairs are closed under
execution, `(S, R)_B = (S_B, R)`. -/
theorem InvariantPair.algebraExecution (h1 : K.TypesKept) (h2 : K.Natural)
    {S : PowerSeries K.ClassAlgebra} {R : Set Ty} (hS0 : constantCoeff S = 0)
    (hS : K.InvariantPair S R) (B : Set Sym) : K.InvariantPair (K.algebraExecution R B S) R :=
  (presented_mono (seriesLabels_algebraExecution_subset h1 h2 R B hS0)).trans hS

/-- **Proposition 5.19, the action** (Paper II at main 57d4c6bb, ALG-058), *The semilattice
action*: in a linear contraction system that satisfies (C1), (C2) and (C4), over a field of
characteristic `0`, with infinitely many positions, `((S, R)_A)_B = (S, R)_{A ∪ B}` for every
invariant pair `(S, R)` with `S ∈ zΛ[[z]]`. With `(S, R)_∅ = (S, R)` (`algebraExecution_empty`),
execution is a strict action of `(𝒫(Sym), ∪, ∅)` on the invariant pairs. -/
theorem InvariantPair.algebraExecution_algebraExecution (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {S : PowerSeries K.ClassAlgebra} {R : Set Ty} (hS0 : constantCoeff S = 0)
    (hS : K.InvariantPair S R) (A B : Set Sym) :
    K.algebraExecution R B (K.algebraExecution R A S) = K.algebraExecution R (A ∪ B) S :=
  K.algebraExecution_algebraExecution h1 h2 h4 (hS.full (A ∩ B)).covering hS0
    (mem_seriesIn_typedAlgebra_seriesLabels S)

/-- **Proposition 5.19, idempotence** (ALG-058): under (C1), (C2) and (C4),
`((S, R)_A)_A = (S, R)_A` for every invariant pair `(S, R)`. -/
theorem InvariantPair.algebraExecution_algebraExecution_self (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) {S : PowerSeries K.ClassAlgebra} {R : Set Ty} (hS0 : constantCoeff S = 0)
    (hS : K.InvariantPair S R) (A : Set Sym) :
    K.algebraExecution R A (K.algebraExecution R A S) = K.algebraExecution R A S := by
  rw [hS.algebraExecution_algebraExecution h1 h2 h4 hS0 A A, Set.union_self]

/-- **Proposition 5.19, commutation** (ALG-058): under (C1), (C2) and (C4),
`((S, R)_A)_B = ((S, R)_B)_A` for every invariant pair `(S, R)`. -/
theorem InvariantPair.algebraExecution_comm (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    {S : PowerSeries K.ClassAlgebra} {R : Set Ty} (hS0 : constantCoeff S = 0)
    (hS : K.InvariantPair S R) (A B : Set Sym) :
    K.algebraExecution R B (K.algebraExecution R A S) =
      K.algebraExecution R A (K.algebraExecution R B S) := by
  rw [hS.algebraExecution_algebraExecution h1 h2 h4 hS0 A B,
    hS.algebraExecution_algebraExecution h1 h2 h4 hS0 B A, Set.union_comm]

end LinearContractionSystem

end Contraction
