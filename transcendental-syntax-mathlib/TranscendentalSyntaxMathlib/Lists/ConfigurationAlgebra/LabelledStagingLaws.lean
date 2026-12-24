import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLawSeries
import TranscendentalSyntaxMathlib.ContractionSystems.SeriesLaws
import TranscendentalSyntaxMathlib.ContractionSystems.StagingLaws
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# The laws of staging and the exact conditions in stellar resolution

Paper II (Algebra) at main 0e8f3800: the closing sentences of Corollary 5.9, *The laws of staging*
(ALG-049), of Theorem 5.14, *Exact conditions* (ALG-053), and of Corollary 5.16, *Staging and the
module law* (ALG-055), and Corollary 5.17(1) and (2), *Independent parts* (ALG-056), for stellar
resolution, the linear contraction system `labelledSystem k Symbol Pos` of labelled configurations
of Proposition 3.17(1) (ALG-023), over a field of characteristic `0`, with infinitely many
positions.

Stellar resolution satisfies (C1)–(C4) and (R), and its products are realised
(`labelledSystem_axioms`), so every "only then" holds there, on the series of its configuration
algebra:

* Corollary 5.9(1): `labelledSystem_coefficientwise_algebraMultiplicityExpectation_eq_iff`, and the
  isomorphism of the monoid of the operators `E_{m,R}` on `Λ_L[[z]]` with
  `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, `labelledSystem_exists_stagingEquiv`.
* Corollary 5.9(2): `labelledSystem_stagingComposite_eq_iff`, the identities between composites of
  the `E_f` that hold on `Λ_L[[z]]` are those that follow from the laws of staging.
* Corollary 5.9(3): `labelledSystem_coefficientwise_algebraExpectation_tower_iff`.
* Theorem 5.14(1): `labelledSystem_coefficientwise_algebraExpectation_eq_self_iff`.
* Theorem 5.14(2): `labelledSystem_coefficientwise_algebraExpectation_module_law_iff`.
* Corollary 5.16(3), for the executions `S_B := log E_{B,R}[e^S]`:
  `labelledSystem_algebraExecution_algebraExecution_iff` and
  `labelledSystem_algebraExecution_add_iff`.
* Corollary 5.17(1) and (2): `labelledSystem_algebraExecution_empty`,
  `labelledSystem_algebraExecution_add_of_noOccurrenceOn` and
  `labelledSystem_algebraExecution_union_add`. A labelled configuration has no occurrence on `A`,
  no label a literal on `A`, exactly when it has no position on `A` in the sense of the linear
  contraction system (`labelledSystem_noPositionOn_iff`), so the series with no occurrence on `A`
  are those of `noPositionAlgebra A`.

The package declarations used are `labelledSystem`, `labelledSystem_typesKept`,
`labelledSystem_natural`, `labelledSystem_local`, `labelledSystem_staged`, `labelledSystem_realised`
and `labelledSystem_productsRealised`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledContractionSystem.lean`); `Label`
and `Label.sym`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`FreeSymbol`, `CoveredSymbol`, `Covering` and `Full`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`); `NoPositionOn`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `seriesIn`, `typedAlgebra`,
`imageAlgebra` and `algebraMultiplicityExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassSeries.lean`); `algebraExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`);
`coefficientwise_algebraMultiplicityExpectation_eq_iff`, `stagingHom`, `StagingMonoid`,
`stagingInvariant`, `stagingEquiv_apply`, `stagingComposite`, `StagingLaw`,
`stagingComposite_eq_iff` and `coefficientwise_algebraExpectation_tower_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingLaws.lean`);
`noPositionAlgebra`, `coefficientwise_algebraExpectation_eq_self_iff` and
`coefficientwise_algebraExpectation_module_law_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLawSeries.lean`); and `algebraExecution`,
`algebraExecution_algebraExecution_iff`, `algebraExecution_add_iff`, `algebraExecution_empty`,
`algebraExecution_add_of_noPositionOn` and `algebraExecution_union_add`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`).
-/

namespace Contraction

open TranscendentalSyntax PowerSeries MultiplicityOperators

universe u v

variable {k : Type*} [Field k] [CharZero k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  [Infinite Pos]

omit [CharZero k] [Infinite Pos] in
/-- **No occurrence on `A`** (Paper II at main 0e8f3800, Definition 2.2, ALG-003): a labelled
configuration has no position on `A` in stellar resolution exactly when none of its labels is a
literal on `A`. -/
theorem labelledSystem_noPositionOn_iff {A : Set Symbol}
    {C : PlacedLabelledConfiguration Symbol Pos} :
    (labelledSystem k Symbol Pos).NoPositionOn A C ↔
      ∀ p ∈ C.positions, ∀ f ∈ A, (C.label p).sym ≠ some f := by
  refine forall₂_congr fun p _ => ?_
  rw [labelledSystem_mem_typesOn, not_exists]
  exact forall_congr' fun f => by rw [not_and]; exact Iff.rfl

/-- **Corollary 5.9(1)** (Paper II at main 0e8f3800, ALG-049), for stellar resolution, with
infinitely many positions: `E_{m,R} = E_{m',R}` on `Λ_L[[z]]` exactly when `m_f = m'_f` for every
`f ∈ Sym_free` and `|m|` and `|m'|` have the same symbols in `Sym_cov`. -/
theorem labelledSystem_coefficientwise_algebraMultiplicityExpectation_eq_iff
    {L R : Set (Label Symbol)} {m m' : Symbol → ℕ} :
    (∀ F ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m) F =
        coefficientwise ((labelledSystem k Symbol Pos).algebraMultiplicityExpectation R m') F) ↔
      (∀ f, (labelledSystem k Symbol Pos).FreeSymbol L R f → m f = m' f) ∧
        ∀ f, (labelledSystem k Symbol Pos).CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraMultiplicityExpectation_eq_iff
    labelledSystem_typesKept labelledSystem_natural labelledSystem_realised

/-- **Corollary 5.9(1), the isomorphism** (Paper II at main 0e8f3800, ALG-049), for stellar
resolution, with infinitely many positions: the monoid of the operators `E_{m,R}` on `Λ_L[[z]]`
under composition is isomorphic to `ℕ^{Sym_free} × {0, 1}^{Sym_cov}`, by
`E_{m,R} ↦ ((m_f)_{f ∈ Sym_free}, (min(m_f, 1))_{f ∈ Sym_cov})`. -/
theorem labelledSystem_exists_stagingEquiv (L R : Set (Label Symbol)) :
    ∃ e : MonoidHom.mrange ((labelledSystem k Symbol Pos).stagingHom labelledSystem_typesKept
        labelledSystem_natural labelledSystem_staged L R) ≃*
        (labelledSystem k Symbol Pos).StagingMonoid L R,
      ∀ m : Symbol → ℕ,
        e ⟨(labelledSystem k Symbol Pos).stagingHom labelledSystem_typesKept labelledSystem_natural
            labelledSystem_staged L R (Multiplicative.ofAdd m),
          MonoidHom.mem_mrange.2 ⟨Multiplicative.ofAdd m, rfl⟩⟩ =
        (labelledSystem k Symbol Pos).stagingInvariant L R (Multiplicative.ofAdd m) :=
  ⟨_, (labelledSystem k Symbol Pos).stagingEquiv_apply labelledSystem_typesKept
    labelledSystem_natural labelledSystem_staged labelledSystem_realised L R⟩

/-- **Corollary 5.9(2)** (Paper II at main 0e8f3800, ALG-049), for stellar resolution, with
infinitely many positions: an identity between two composites of the `E_f` holds on `Λ_L[[z]]`
exactly when it follows from the laws of staging. -/
theorem labelledSystem_stagingComposite_eq_iff {L R : Set (Label Symbol)}
    {w w' : FreeMonoid Symbol} :
    (labelledSystem k Symbol Pos).stagingComposite labelledSystem_typesKept L R w =
        (labelledSystem k Symbol Pos).stagingComposite labelledSystem_typesKept L R w' ↔
      conGen ((labelledSystem k Symbol Pos).StagingLaw L R) w w' :=
  (labelledSystem k Symbol Pos).stagingComposite_eq_iff labelledSystem_typesKept
    labelledSystem_natural labelledSystem_staged labelledSystem_realised

/-- **Corollary 5.9(3)** (Paper II at main 0e8f3800, ALG-049), *the tower*, for stellar resolution,
with infinitely many positions: `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L[[z]]` exactly when `L` is
in the covering regime for `B ∩ B'` and `R`. -/
theorem labelledSystem_coefficientwise_algebraExpectation_tower_iff {L R : Set (Label Symbol)}
    {B B' : Set Symbol} :
    (∀ F ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B')
          (coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) F) =
        coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R (B ∪ B')) F) ↔
      (labelledSystem k Symbol Pos).Covering L (B ∩ B') R :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_tower_iff
    labelledSystem_typesKept labelledSystem_natural labelledSystem_staged labelledSystem_realised

omit [CharZero k] in
/-- **Theorem 5.14(1)** (Paper II at main 0e8f3800, ALG-053), *exact conditions, image*, for stellar
resolution, with infinitely many positions: `E_{B,R}[G] = G` for every `G ∈ (Img_{B,R} ∩ Λ_L)[[z]]`
exactly when `L` is in the covering regime for `B` and `R`. -/
theorem labelledSystem_coefficientwise_algebraExpectation_eq_self_iff {L R : Set (Label Symbol)}
    {B : Set Symbol} :
    (∀ G ∈ seriesIn ((labelledSystem k Symbol Pos).imageAlgebra R B ⊓
        (labelledSystem k Symbol Pos).typedAlgebra L),
      coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) G = G) ↔
      (labelledSystem k Symbol Pos).Covering L B R :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_eq_self_iff
    labelledSystem_natural labelledSystem_realised

omit [CharZero k] in
/-- **Theorem 5.14(2)** (Paper II at main 0e8f3800, ALG-053), *the module law*, for stellar
resolution, with infinitely many positions: `E_{B,R}[F G] = E_{B,R}[F] G` for every `F ∈ Λ_L[[z]]`
and every `G ∈ (Img_{B,R} ∩ Λ_L)[[z]]` exactly when `L` is in the full regime for `B` and `R`. -/
theorem labelledSystem_coefficientwise_algebraExpectation_module_law_iff
    {L R : Set (Label Symbol)} {B : Set Symbol} :
    (∀ F ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L),
      ∀ G ∈ seriesIn ((labelledSystem k Symbol Pos).imageAlgebra R B ⊓
        (labelledSystem k Symbol Pos).typedAlgebra L),
        coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) (F * G) =
          coefficientwise ((labelledSystem k Symbol Pos).algebraExpectation R B) F * G) ↔
      (labelledSystem k Symbol Pos).Full L B R :=
  (labelledSystem k Symbol Pos).coefficientwise_algebraExpectation_module_law_iff
    labelledSystem_typesKept labelledSystem_natural labelledSystem_local
    labelledSystem_productsRealised

/-- **Corollary 5.16(3), staging** (Paper II at main 0e8f3800, ALG-055), for stellar resolution,
with infinitely many positions: `(S_B)_{B'} = S_{B ∪ B'}` for every `S ∈ zΛ_L[[z]]` exactly when `L`
is in the covering regime for `B ∩ B'` and `R`. -/
theorem labelledSystem_algebraExecution_algebraExecution_iff {L R : Set (Label Symbol)}
    {B B' : Set Symbol} :
    (∀ S ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L), constantCoeff S = 0 →
      (labelledSystem k Symbol Pos).algebraExecution R B'
          ((labelledSystem k Symbol Pos).algebraExecution R B S) =
        (labelledSystem k Symbol Pos).algebraExecution R (B ∪ B') S) ↔
      (labelledSystem k Symbol Pos).Covering L (B ∩ B') R :=
  (labelledSystem k Symbol Pos).algebraExecution_algebraExecution_iff labelledSystem_typesKept
    labelledSystem_natural labelledSystem_staged labelledSystem_realised

/-- **Corollary 5.16(3), the module law** (Paper II at main 0e8f3800, ALG-055), for stellar
resolution, with infinitely many positions: `(S + T)_B = S_B + T` for all `S ∈ zΛ_L[[z]]` and
`T ∈ z(Img_{B,R} ∩ Λ_L)[[z]]` exactly when `L` is in the full regime for `B` and `R`. -/
theorem labelledSystem_algebraExecution_add_iff {L R : Set (Label Symbol)} {B : Set Symbol} :
    (∀ S ∈ seriesIn ((labelledSystem k Symbol Pos).typedAlgebra L), constantCoeff S = 0 →
      ∀ T ∈ seriesIn ((labelledSystem k Symbol Pos).imageAlgebra R B ⊓
        (labelledSystem k Symbol Pos).typedAlgebra L), constantCoeff T = 0 →
        (labelledSystem k Symbol Pos).algebraExecution R B (S + T) =
          (labelledSystem k Symbol Pos).algebraExecution R B S + T) ↔
      (labelledSystem k Symbol Pos).Full L B R :=
  (labelledSystem k Symbol Pos).algebraExecution_add_iff labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local labelledSystem_productsRealised

/-- **Corollary 5.17(1), first part** (Paper II at main 0e8f3800, ALG-056), for stellar resolution,
with infinitely many positions: `S_∅ = S` for every `S ∈ zΛ[[z]]`. -/
theorem labelledSystem_algebraExecution_empty (R : Set (Label Symbol))
    {S : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS : constantCoeff S = 0) :
    (labelledSystem k Symbol Pos).algebraExecution R ∅ S = S :=
  (labelledSystem k Symbol Pos).algebraExecution_empty labelledSystem_typesKept
    labelledSystem_natural labelledSystem_staged R hS

/-- **Corollary 5.17(1), second part** (Paper II at main 0e8f3800, ALG-056), for stellar
resolution, with infinitely many positions: `(S + T)_A = S_A + T` for all `S, T ∈ zΛ[[z]]` when `T`
has no occurrence on `A` (`labelledSystem_noPositionOn_iff`). -/
theorem labelledSystem_algebraExecution_add_of_noOccurrenceOn {R : Set (Label Symbol)}
    {A : Set Symbol} {S T : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra}
    (hS : constantCoeff S = 0) (hT0 : constantCoeff T = 0)
    (hT : T ∈ seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra A)) :
    (labelledSystem k Symbol Pos).algebraExecution R A (S + T) =
      (labelledSystem k Symbol Pos).algebraExecution R A S + T :=
  (labelledSystem k Symbol Pos).algebraExecution_add_of_noPositionOn labelledSystem_natural
    labelledSystem_local hS hT0 hT

/-- **Corollary 5.17(2)** (Paper II at main 0e8f3800, ALG-056), for stellar resolution, with
infinitely many positions: if `S ∈ zΛ[[z]]` has no occurrence on `B` and `T ∈ zΛ[[z]]` none on `A`,
then `(S + T)_{A ∪ B} = S_A + T_B`; `A` and `B` need not be disjoint. -/
theorem labelledSystem_algebraExecution_union_add {R : Set (Label Symbol)} {A B : Set Symbol}
    {S T : PowerSeries (labelledSystem k Symbol Pos).ClassAlgebra} (hS0 : constantCoeff S = 0)
    (hS : S ∈ seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra B))
    (hT0 : constantCoeff T = 0)
    (hT : T ∈ seriesIn ((labelledSystem k Symbol Pos).noPositionAlgebra A)) :
    (labelledSystem k Symbol Pos).algebraExecution R (A ∪ B) (S + T) =
      (labelledSystem k Symbol Pos).algebraExecution R A S +
        (labelledSystem k Symbol Pos).algebraExecution R B T :=
  (labelledSystem k Symbol Pos).algebraExecution_union_add labelledSystem_typesKept
    labelledSystem_natural labelledSystem_local labelledSystem_staged hS0 hS hT0 hT

end Contraction
