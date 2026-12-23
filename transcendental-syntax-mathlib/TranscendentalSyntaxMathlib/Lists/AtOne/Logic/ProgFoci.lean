import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Foci
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgPolars

/-!
# The foci `F_fin`, `F_GoI` and `F_set` on the scalars of Prog at 1

Paper III (Logic) at main f3ba9872: the three foci of Definition 3.2 (LOG-015, Section 3.1) that
`Foci` reads on the series at 1, read on the scalars of Prog at 1.

On the scalars of Prog at 1, each predicate gives a focus (`scalarFocus`), and these are the foci
`Weights.finFocus`, `Weights.goiFocus` and `Weights.setFocus` of `Connections/FiveFoci.lean`, read
through the weights of a scalar on the configurations without literals (`scalarWeights`), with the
empty configuration (`LiteralFree.empty`) for their point `e` (`scalarFocus_finAccepts`,
`scalarFocus_goiAccepts`, `scalarFocus_setAccepts`). Only the values of the predicates on the
series without literals matter (`scalarFocus_congr`).

Package declarations used: `FinAccepts`, `GoIAccepts`, `SetAccepts`, `setAccepts_iff` (from
`Foci`); `Series.single` (from `AtOne.Scalars`); `Configuration.free_one` (from
`ConfigurationAlgebra.Algebra`); `SortedSeries` (from `AtOne.Prog.Rules`); `LiteralFree`,
`scalarSeries`, `scalarWeights`, `scalarWeights_apply`, `free_of_scalarSeries_ne_zero` (from
`Records`); `scalarFocus`, `scalarFocus_congr` (from `ProgPolars`); `Prog.focusOf` (from
`Connections/ProgTypes.lean`); `Weights.aug`, `Weights.finFocus`, `Weights.goiFocus`,
`Weights.setFocus` (from `Connections/FiveFoci.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open CategoryTheory MonoidalCategory Contraction.Logic
open scoped ENNReal

universe u v

/-! ## The foci on the scalars of Prog at 1 -/

section Prog

variable {Sym : Type u}

/-- The empty configuration `[ ]`, a configuration without literals. -/
def LiteralFree.empty : LiteralFree Sym :=
  ⟨1, Configuration.free_one _⟩

/-- **`F_fin` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `FinAccepts` is `Weights.finFocus` on the weights of the scalars on the
configurations without literals. -/
theorem scalarFocus_finAccepts :
    scalarFocus (FinAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym) (Weights.finFocus ∘ scalarWeights) := by
  funext s
  refine propext ?_
  have h : Function.support (scalarSeries s.series) ⊆ {E | E.Free Set.univ} :=
    fun _ hE => free_of_scalarSeries_ne_zero hE
  change (∑' E, scalarSeries s.series E) < ∞ ↔
    (∑' E : LiteralFree Sym, scalarWeights s.series E) < ∞
  rw [← tsum_subtype_eq_of_support_subset h]
  rfl

/-- **`F_GoI` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `GoIAccepts` is `Weights.goiFocus` at the empty configuration, on the
weights of the scalars on the configurations without literals. -/
theorem scalarFocus_goiAccepts :
    scalarFocus (GoIAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym)
        (Weights.goiFocus LiteralFree.empty ∘ scalarWeights) :=
  rfl

open Classical in
/-- **`F_set` on the scalars of Prog at 1** (Paper III (Logic) at main f3ba9872, Definition 3.2,
LOG-015): the focus of `SetAccepts` is `Weights.setFocus` at the empty configuration, on the
weights of the scalars on the configurations without literals. -/
theorem scalarFocus_setAccepts :
    scalarFocus (SetAccepts (Sym := Sym)) =
      Prog.focusOf (Series := SortedSeries Sym)
        (Weights.setFocus LiteralFree.empty ∘ scalarWeights) := by
  funext s
  refine propext ?_
  change SetAccepts (scalarSeries s.series) ↔
    ∃ c, 0 < c ∧ scalarWeights s.series = Pi.single LiteralFree.empty c
  rw [setAccepts_iff]
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · funext E
    rw [scalarWeights_apply, h, Pi.single_apply]
    simp [Series.single, LiteralFree.empty, Subtype.ext_iff]
  · funext E
    by_cases hE : E.Free Set.univ
    · have hw := congrFun h ⟨E, hE⟩
      rw [scalarWeights_apply, Pi.single_apply] at hw
      rw [hw]
      simp [Series.single, LiteralFree.empty, Subtype.ext_iff]
    · have h0 : scalarSeries s.series E = 0 := by
        by_contra hne
        exact hE (free_of_scalarSeries_ne_zero hne)
      have hne : E ≠ 1 := by
        rintro rfl
        exact hE (Configuration.free_one _)
      simp [h0, Series.single, hne]

end Prog

end Contraction.AtOne
