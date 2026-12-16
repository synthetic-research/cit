import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Algebra

/-!
# Series and programmes

The contraction paper at a38b294d, Section 3: Definition 3.3 (series and programmes) and the
coefficientwise part of Definition 3.6 (the augmentation of a series, and its value at `z = 1`).

* Series are `PowerSeries (ConfigurationAlgebra k Symbol)`, and `z` is `PowerSeries.X`. A
  *programme* (`IsProgramme`) is a series without constant term; its *clauses* (`clauses`) are the
  pairs `(n, C)` of a degree and a configuration with a nonzero coefficient, its *weight*. A
  *finite programme* (`finiteProgramme`) is `∑ wᵢ z Cᵢ`.
* The exponential and the logarithm of series, the rest of Definition 3.3, are in
  `Algebra/PowerSeries.lean`, for series over any commutative `ℚ`-algebra; the configuration
  algebra over a field of characteristic `0` is one.
-/

namespace Contraction

open PowerSeries

universe u

/-! ## Series of configurations and programmes -/

section Programmes

variable {Symbol : Type u} {k : Type*} [Field k]

/-- A *programme* (Definition 3.3): a series of configurations without constant term. -/
def IsProgramme (S : PowerSeries (ConfigurationAlgebra k Symbol)) : Prop := constantCoeff S = 0

/-- The *clauses* of a series (Definition 3.3): the pairs `(n, C)` of a degree and a
configuration whose coefficient, the *weight* of the clause, is not zero. -/
def clauses (S : PowerSeries (ConfigurationAlgebra k Symbol)) : Set (ℕ × Configuration Symbol) :=
  {p | (coeff p.1 S).coeff p.2 ≠ 0}

/-- The *finite programme* `∑ wᵢ z Cᵢ` of finitely many configurations with weights
(Definition 3.3). -/
noncomputable def finiteProgramme {ι : Type*} [Fintype ι] (C : ι → Configuration Symbol)
    (w : ι → k) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  ∑ i, w i • (X * PowerSeries.C (MonoidAlgebra.single (C i) 1))

theorem isProgramme_finiteProgramme {ι : Type*} [Fintype ι] (C : ι → Configuration Symbol)
    (w : ι → k) : IsProgramme (finiteProgramme C w) := by
  simp [IsProgramme, finiteProgramme]

/-- A linear map of the configuration algebra applied coefficientwise to series. -/
noncomputable def coeffwise (T : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol) :
    PowerSeries (ConfigurationAlgebra k Symbol) →ₗ[k] PowerSeries (ConfigurationAlgebra k Symbol)
    where
  toFun F := PowerSeries.mk fun n => T (coeff n F)
  map_add' F G := by ext n; simp
  map_smul' c F := by ext n; simp

@[simp] theorem coeff_coeffwise (T : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) (n : ℕ) :
    coeff n (coeffwise T F) = T (coeff n F) := by
  simp [coeffwise]

theorem coeffwise_comp (T T' : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    coeffwise T (coeffwise T' F) = coeffwise (T ∘ₗ T') F := by
  ext n
  simp

/-- The augmentation applied coefficientwise (Definition 3.6). -/
noncomputable def seriesAugmentation :
    PowerSeries (ConfigurationAlgebra k Symbol) →+* PowerSeries k :=
  map (augmentation k Symbol).toRingHom

/-- The value at `z = 1` of a series with nonnegative real coefficients (Definition 3.6):
`∑ₙ Fₙ`, in `[0, ∞]`. -/
noncomputable def valueAtOne (F : PowerSeries ℝ) : ENNReal :=
  ∑' n, ENNReal.ofReal (coeff n F)

end Programmes

end Contraction
