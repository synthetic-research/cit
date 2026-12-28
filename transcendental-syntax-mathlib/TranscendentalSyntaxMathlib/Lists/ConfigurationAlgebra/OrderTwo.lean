import TranscendentalSyntaxMathlib.ContractionSystems.ContractionFlow
import TranscendentalSyntaxMathlib.ContractionSystems.FusionDerivations
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ForgetPositions

/-!
# Contraction is of order two in the list model

Paper II (Algebra) at main c21fa109, Proposition 3.11 (ALG-019), *Contraction is of order two*,
for the list model, through the list model as a linear contraction system (`listSystem`,
Proposition 3.17(2), ALG-023).

* `classMulEquiv` and `classAlgEquiv`: with infinitely many positions, the classes of `listSystem`
  with their product are the configurations of the list model with theirs, so that its
  configuration algebra `Λ(𝕂)` (the paragraph after Lemma 3.2, ALG-014) is the configuration
  algebra of the list model, as algebras: the multiplicative form of `classEquiv` and
  `classLinearEquiv`, from `forget_mul`.
* `classAlgEquiv_classContraction`: the isomorphism carries `D_B` on `Λ(𝕂)` (Definition 3.7,
  ALG-015) to the contraction operator of the list model.
* `orderAtMostTwo_contraction_of_listSystem`: **Proposition 3.11 for the list model**, its
  contraction operator `D_B` is of order at most two, from (C2) and (C3) of `listSystem` through
  `orderAtMostTwo_classContraction`, with the positions in `ℕ`. Hence `D_B(1) = 0`
  (`contraction_one_of_listSystem`), and on the series the three-factor identity, part (1)
  (`coefficientwise_contraction_mul_mul_of_listSystem`), and the fusion bracket of Definition 3.9
  (ALG-017) is a derivation in each argument, part (2)
  (`fusionBracket_coefficientwise_contraction_mul_left_of_listSystem` for the first argument;
  `orderAtMostTwo_coefficientwise` is the second); `OrderAtMostTwo.fusionDerivation` makes it a
  Mathlib `Derivation`.

The package declarations used are `fusionBracket`, `OrderAtMostTwo`, `OrderAtMostTwo.map_one`,
`OrderAtMostTwo.apply_mul_mul`, `OrderAtMostTwo.fusionBracket_mul_left` and
`orderAtMostTwo_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`); `coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `Classes`,
`classOf`, `rep`, `classOf_rep`, `exists_classOf_eq`, `classOf_mul_classOf`, `ClassAlgebra`,
`toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classContraction` and
`orderAtMostTwo_classContraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`);
`classContraction_eq_classWeighted` and `classWeighted_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`OrderAtMostTwo.of_surjective`
(`TranscendentalSyntaxMathlib/ContractionSystems/FusionDerivations.lean`); `listSystem`,
`listSystem_natural` and `listSystem_local`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
`PlacedConfiguration`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`PlacedConfiguration.forget`, `forget_mul`, `classEquiv`, `forgetLinear`, `forgetLinear_single`
and `forgetLinear_contraction`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetPositions.lean`); `Configuration`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`);
`ConfigurationAlgebra` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Algebra.lean`);
and `contraction` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Operator.lean`). No
core declaration is used.
-/

namespace Contraction

open MultiplicityOperators PlacedConfiguration

universe u v

/-! ## The configuration algebra of the list model as a class algebra -/

section ListModel

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos] [Infinite Pos]

variable (k Symbol Pos) in
/-- With infinitely many positions, the classes of the list model as a linear contraction system,
with their product, are the configurations of the list model, with theirs. -/
noncomputable def classMulEquiv : (listSystem k Symbol Pos).Classes ≃* Configuration Symbol where
  toEquiv := classEquiv Symbol Pos
  map_mul' x y := by
    obtain ⟨C, rfl⟩ : ∃ C, (listSystem k Symbol Pos).classOf C = x :=
      ⟨_, (listSystem k Symbol Pos).classOf_rep x⟩
    obtain ⟨D, hCD, rfl⟩ := (listSystem k Symbol Pos).exists_classOf_eq C y
    exact (congrArg (classEquiv Symbol Pos)
      ((listSystem k Symbol Pos).classOf_mul_classOf hCD)).trans (forget_mul hCD)

variable (k Symbol Pos) in
/-- **The configuration algebra `Λ(𝕂)` of the list model as a linear contraction system is the
configuration algebra of the list model**, as algebras, when there are infinitely many
positions. -/
noncomputable def classAlgEquiv :
    (listSystem k Symbol Pos).ClassAlgebra ≃ₐ[k] ConfigurationAlgebra k Symbol :=
  MonoidAlgebra.domCongr k k (classMulEquiv k Symbol Pos)

theorem classAlgEquiv_single (x : (listSystem k Symbol Pos).Classes) (a : k) :
    classAlgEquiv k Symbol Pos (MonoidAlgebra.single x a) =
      MonoidAlgebra.single (classEquiv Symbol Pos x) a :=
  MonoidAlgebra.domCongr_single _ _ _

/-- The configuration of the list model of a class is that of its representative. -/
theorem classEquiv_rep (x : (listSystem k Symbol Pos).Classes) :
    classEquiv Symbol Pos x = ((listSystem k Symbol Pos).rep x).forget :=
  (congrArg (classEquiv Symbol Pos) ((listSystem k Symbol Pos).classOf_rep x)).symm

/-- Read in the list model, the class map forgets the positions. -/
theorem classAlgEquiv_toClassAlgebra (w : PlacedConfiguration Symbol Pos →₀ k) :
    classAlgEquiv k Symbol Pos ((listSystem k Symbol Pos).toClassAlgebra w) =
      forgetLinear k w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']
  | single C a =>
    rw [LinearContractionSystem.toClassAlgebra_single, classAlgEquiv_single, forgetLinear_single]
    rfl

/-- The isomorphism carries `D_B` on `Λ(𝕂)` to the contraction operator of the list model. -/
theorem classAlgEquiv_classContraction (B : Set Symbol)
    (y : (listSystem k Symbol Pos).ClassAlgebra) :
    classAlgEquiv k Symbol Pos ((listSystem k Symbol Pos).classContraction B y) =
      contraction k B (classAlgEquiv k Symbol Pos y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add y y' hy hy' => rw [map_add, map_add, map_add, map_add, hy, hy']
  | single x a =>
    rw [LinearContractionSystem.classContraction_eq_classWeighted,
      LinearContractionSystem.classWeighted_single, map_smul, classAlgEquiv_toClassAlgebra,
      classAlgEquiv_single, classEquiv_rep, ← mul_one a, ← MonoidAlgebra.smul_single', map_smul,
      mul_one]
    exact congrArg (a • ·) (forgetLinear_contraction B _)

end ListModel

/-! ## Contraction is of order two in the list model -/

section OrderTwo

variable {k : Type*} [Field k] {Symbol : Type u}

/-- **Proposition 3.11** (Paper II (Algebra) at main c21fa109, ALG-019) **for the list model**: its
contraction operator `D_B` is of order at most two, from (C2) and (C3) of the list model as a
linear contraction system, with the positions in `ℕ`. -/
theorem orderAtMostTwo_contraction_of_listSystem (B : Set Symbol) :
    OrderAtMostTwo (contraction k (Symbol := Symbol) B) :=
  ((listSystem k Symbol ℕ).orderAtMostTwo_classContraction listSystem_natural listSystem_local
    B).of_surjective (classAlgEquiv k Symbol ℕ).toRingEquiv.toRingHom
    (classAlgEquiv k Symbol ℕ).surjective (classAlgEquiv_classContraction B)

/-- `D_B(1) = 0` in the list model. -/
theorem contraction_one_of_listSystem (B : Set Symbol) :
    contraction k (Symbol := Symbol) B 1 = 0 :=
  (orderAtMostTwo_contraction_of_listSystem B).map_one

/-- **Proposition 3.11(1) for the list model** (Paper II (Algebra) at main c21fa109, ALG-019), on
the series. -/
theorem coefficientwise_contraction_mul_mul_of_listSystem (B : Set Symbol)
    (F G H : PowerSeries (ConfigurationAlgebra k Symbol)) :
    coefficientwise (contraction k B) (F * G * H) =
      coefficientwise (contraction k B) F * G * H +
        F * coefficientwise (contraction k B) G * H +
        F * G * coefficientwise (contraction k B) H +
        fusionBracket (coefficientwise (contraction k B)) F G * H +
        fusionBracket (coefficientwise (contraction k B)) F H * G +
        fusionBracket (coefficientwise (contraction k B)) G H * F :=
  (orderAtMostTwo_coefficientwise (orderAtMostTwo_contraction_of_listSystem B)).apply_mul_mul
    F G H

/-- **Proposition 3.11(2) for the list model** (Paper II (Algebra) at main c21fa109, ALG-019), on
the series: the fusion bracket is a derivation in its first argument; in its second it is one by
`orderAtMostTwo_coefficientwise`. -/
theorem fusionBracket_coefficientwise_contraction_mul_left_of_listSystem (B : Set Symbol)
    (F G H : PowerSeries (ConfigurationAlgebra k Symbol)) :
    fusionBracket (coefficientwise (contraction k B)) (F * G) H =
      fusionBracket (coefficientwise (contraction k B)) F H * G +
        F * fusionBracket (coefficientwise (contraction k B)) G H :=
  (orderAtMostTwo_coefficientwise
    (orderAtMostTwo_contraction_of_listSystem B)).fusionBracket_mul_left F G H

end OrderTwo

end Contraction
