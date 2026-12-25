import TranscendentalSyntaxMathlib.ContractionSystems.ConditionalExpectation
import TranscendentalSyntaxMathlib.ContractionSystems.SemilatticeAction
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# Completeness and the semilattice action in stellar resolution

Paper II (Algebra) at main 57d4c6bb: Corollary 5.15, *Completeness is a conditional expectation*
(ALG-054), in its labelled form, and Proposition 5.19, *The semilattice action* (ALG-058), for
stellar resolution, the linear contraction system `labelledSystem k Symbol Pos` of labelled
configurations of Proposition 3.17(1) (ALG-023), whose algebra is `Λ` (`labelledAlgEquiv`), over a
field of characteristic `0`, with infinitely many positions. Its types are the labels, its
positions the occurrences, and two labels are partners when they are complementary literals.

*Completeness* is the requirement set of all literals: here, any `R` that contains every literal,
every label with a symbol, so that every occurrence on the executed symbols is required. A series
has no occurrence on `A` exactly when it has no position on `A`, that is, lies in
`noPositionAlgebra A` (`labelledSystem_noPositionOn_iff`, `LabelledStagingLaws.lean`).

* Corollary 5.15(1): `E_A[G] = G` for every `G` with no occurrence on `A`, for every requirement
  set (`labelledSystem_coefficientwise_algebraExpectation_eq_self_of_noOccurrenceOn`); under
  completeness `Img_A` is spanned by the labelled configurations with no occurrence on `A`
  (`labelledSystem_imageAlgebra_eq_noPositionAlgebra`), and `E_A[F] ∈ Img_A[[z]]`
  (`labelledSystem_coefficientwise_algebraExpectation_mem_noPositionAlgebra`).
* Corollary 5.15(2): `E_A[F G] = E_A[F] G` for every `G` with no occurrence on `A`, for every
  requirement set (`labelledSystem_coefficientwise_algebraExpectation_mul_of_noOccurrenceOn`).
* Corollary 5.15(3): under completeness, `E_B[E_A[F]] = E_{A ∪ B}[F]`
  (`labelledSystem_coefficientwise_algebraExpectation_tower_of_complete`).
* Proposition 5.19: invariant pairs are closed under sums (`InvariantPair.add`, which uses no
  axiom) and under execution (`labelledSystem_invariantPair_algebraExecution`); on them
  `((S, R)_A)_B = (S, R)_{A ∪ B}`
  (`labelledSystem_invariantPair_algebraExecution_algebraExecution`), with `(S, R)_∅ = (S, R)`
  (`labelledSystem_algebraExecution_empty`, `LabelledStagingLaws.lean`); execution is idempotent
  (`labelledSystem_invariantPair_algebraExecution_self`) and commutative
  (`labelledSystem_invariantPair_algebraExecution_comm`); and the module law holds for every `T`
  with no occurrence on `A`, invariant or not
  (`labelledSystem_algebraExecution_add_of_noOccurrenceOn`, `LabelledStagingLaws.lean`).

The package declarations used are `labelledSystem`, `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_local` and `labelledSystem_staged`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`); `Label`
and `Label.sym`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`typesOn` (`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `seriesIn`
and `imageAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`);
`algebraExpectation` (`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`coefficientwise` (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`);
`noPositionAlgebra` and `coefficientwise_algebraExpectation_mul_of_noPositionOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`); `algebraExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`);
`coefficientwise_algebraExpectation_eq_self_of_noPositionOn`, `imageAlgebra_eq_noPositionAlgebra`,
`coefficientwise_algebraExpectation_mem_noPositionAlgebra` and
`coefficientwise_algebraExpectation_tower_of_typesOn_subset`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConditionalExpectation.lean`); and
`InvariantPair`, `InvariantPair.algebraExecution`,
`InvariantPair.algebraExecution_algebraExecution`,
`InvariantPair.algebraExecution_algebraExecution_self` and `InvariantPair.algebraExecution_comm`
(`TranscendentalSyntaxMathlib/ContractionSystems/SemilatticeAction.lean`). No core declaration is
used.
-/

namespace Contraction

open PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] [CharZero k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  [Infinite Pos]

omit [CharZero k] [Infinite Pos] in
/-- Under completeness, when `R` contains every literal, every label on `A` is required. -/
theorem labelledSystem_typesOn_subset {R : Set (Label Symbol)}
    (hR : ∀ (a : Label Symbol) (f : Symbol), a.sym = some f → a ∈ R) (A : Set Symbol) :
    (labelledSystem k Symbol Pos).typesOn A ⊆ R :=
  fun a ⟨f, _, h⟩ => hR a f h

/-! ## Corollary 5.15, the labelled form -/

omit [CharZero k] in
/-- **Corollary 5.15(1), first part** (Paper II at main 57d4c6bb, ALG-054), in stellar resolution,
with infinitely many positions: `E_A[G] = G` for every series `G` over `Λ` with no occurrence on
`A`, for every requirement set, completeness included. -/
theorem labelledSystem_coefficientwise_algebraExpectation_eq_self_of_noOccurrenceOn
    (R : Set (Label Symbol)) {A : Set Symbol}
    {G : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra}
    (hG : G ∈ seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra A)) :
    coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R A) G = G :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_eq_self_of_noPositionOn R hG

omit [CharZero k] [Infinite Pos] in
/-- **Under completeness, `Img_A` is spanned by the configurations with no occurrence on `A`**
(the proof of Corollary 5.15, Paper II at main 57d4c6bb, ALG-054), in stellar resolution: when `R`
contains every literal, `Img_{A,R}` is the span of the labelled configurations with no occurrence
on `A`. -/
theorem labelledSystem_imageAlgebra_eq_noPositionAlgebra {R : Set (Label Symbol)}
    (hR : ∀ (a : Label Symbol) (f : Symbol), a.sym = some f → a ∈ R) (A : Set Symbol) :
    (labelledSystem k Symbol Pos).imageAlgebra R A =
      (labelledSystem k Symbol Pos).noPositionAlgebra A :=
  (labelledSystem k Symbol Pos).imageAlgebra_eq_noPositionAlgebra
    (labelledSystem_typesOn_subset hR A)

omit [CharZero k] in
/-- **Corollary 5.15(1), second part** (Paper II at main 57d4c6bb, ALG-054), in stellar resolution,
with infinitely many positions: under completeness, `E_A[F] ∈ Img_A[[z]]`, a series with no
occurrence on `A`, for every series `F` over `Λ`. -/
theorem labelledSystem_coefficientwise_algebraExpectation_mem_noPositionAlgebra
    {R : Set (Label Symbol)} (hR : ∀ (a : Label Symbol) (f : Symbol), a.sym = some f → a ∈ R)
    (A : Set Symbol) (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R A) F ∈
      seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra A) :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_mem_noPositionAlgebra
    (labelledSystem_typesOn_subset hR A) F

omit [CharZero k] in
/-- **Corollary 5.15(2)** (Paper II at main 57d4c6bb, ALG-054), in stellar resolution, with
infinitely many positions: `E_A[F G] = E_A[F] G` for every series `F` over `Λ` and every series `G`
with no occurrence on `A`, for every requirement set, completeness included. -/
theorem labelledSystem_coefficientwise_algebraExpectation_mul_of_noOccurrenceOn
    (R : Set (Label Symbol)) {A : Set Symbol}
    (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra)
    {G : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra}
    (hG : G ∈ seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra A)) :
    coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R A) (F * G) =
      coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R A) F * G :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_mul_of_noPositionOn
    labelledSystem_natural labelledSystem_local F hG

/-- **Corollary 5.15(3)** (Paper II at main 57d4c6bb, ALG-054), *the tower under completeness*, in
stellar resolution, with infinitely many positions: when `R` contains every literal,
`E_B[E_A[F]] = E_{A ∪ B}[F]` for every series `F` over `Λ`. -/
theorem labelledSystem_coefficientwise_algebraExpectation_tower_of_complete
    {R : Set (Label Symbol)} (hR : ∀ (a : Label Symbol) (f : Symbol), a.sym = some f → a ∈ R)
    (A B : Set Symbol) (F : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra) :
    coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B)
        (coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R A) F) =
      coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R (A ∪ B)) F :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_tower_of_typesOn_subset
    labelledSystem_typesKept labelledSystem_natural labelledSystem_staged
    (labelledSystem_typesOn_subset hR _) F

/-! ## Proposition 5.19 -/

/-- **Proposition 5.19, execution** (Paper II at main 57d4c6bb, ALG-058), in stellar resolution,
with infinitely many positions: if `(S, R)` is invariant, so is `(S, R)_B = (S_B, R)`. -/
theorem labelledSystem_invariantPair_algebraExecution {R : Set (Label Symbol)}
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : (labelledSystem k Symbol Pos).InvariantPair S R) (B : Set Symbol) :
    (labelledSystem k Symbol Pos).InvariantPair
      ((labelledSystem k Symbol Pos).algebraExecution R B S) R :=
  hS.algebraExecution labelledSystem_typesKept labelledSystem_natural hS0 B

/-- **Proposition 5.19, the action** (Paper II at main 57d4c6bb, ALG-058), *The semilattice
action*, in stellar resolution, with infinitely many positions: `((S, R)_A)_B = (S, R)_{A ∪ B}` for
every invariant pair `(S, R)` with `S ∈ zΛ[[z]]`. -/
theorem labelledSystem_invariantPair_algebraExecution_algebraExecution {R : Set (Label Symbol)}
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : (labelledSystem k Symbol Pos).InvariantPair S R) (A B : Set Symbol) :
    (labelledSystem k Symbol Pos).algebraExecution R B
        ((labelledSystem k Symbol Pos).algebraExecution R A S) =
      (labelledSystem k Symbol Pos).algebraExecution R (A ∪ B) S :=
  hS.algebraExecution_algebraExecution labelledSystem_typesKept labelledSystem_natural
    labelledSystem_staged hS0 A B

/-- **Proposition 5.19, idempotence** (Paper II at main 57d4c6bb, ALG-058), in stellar resolution,
with infinitely many positions: `((S, R)_A)_A = (S, R)_A` for every invariant pair `(S, R)`. -/
theorem labelledSystem_invariantPair_algebraExecution_self {R : Set (Label Symbol)}
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : (labelledSystem k Symbol Pos).InvariantPair S R) (A : Set Symbol) :
    (labelledSystem k Symbol Pos).algebraExecution R A
        ((labelledSystem k Symbol Pos).algebraExecution R A S) =
      (labelledSystem k Symbol Pos).algebraExecution R A S :=
  hS.algebraExecution_algebraExecution_self labelledSystem_typesKept labelledSystem_natural
    labelledSystem_staged hS0 A

/-- **Proposition 5.19, commutation** (Paper II at main 57d4c6bb, ALG-058), in stellar resolution,
with infinitely many positions: `((S, R)_A)_B = ((S, R)_B)_A` for every invariant pair `(S, R)`. -/
theorem labelledSystem_invariantPair_algebraExecution_comm {R : Set (Label Symbol)}
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : (labelledSystem k Symbol Pos).InvariantPair S R) (A B : Set Symbol) :
    (labelledSystem k Symbol Pos).algebraExecution R B
        ((labelledSystem k Symbol Pos).algebraExecution R A S) =
      (labelledSystem k Symbol Pos).algebraExecution R A
        ((labelledSystem k Symbol Pos).algebraExecution R B S) :=
  hS.algebraExecution_comm labelledSystem_typesKept labelledSystem_natural labelledSystem_staged
    hS0 A B

end Contraction
