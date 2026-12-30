import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Elimination
import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import TranscendentalSyntaxMathlib.ContractionSystems.MultiplicityOperators
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.CompletenessForgetsLabels
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LaplacianCommutators
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Wick

/-!
# The determinant and execution formula

Paper II (Algebra) at main 34894defa, Section 7.2: Theorem 7.6 (ALG-099), *Determinant and
execution formula*, for the series of edges of Definition 7.5, by a Lean proof on the ground
algebra of Proposition 7.1, from the formal Gaussian expectation of Theorem 7.2 (ALG-097), *Wick*,
other than the paper's proof through Lemma 7.7 (ALG-100), which is not formalised. It is read on
the unlabelled algebra. For locations `λ_i` listed without repetition and a matrix `Ω` of series
without constant term, the series of edges is `S = ∑_{i,j} Ω_{ij} [λ_i⁻, λ_j⁺]` (`seriesOfEdges`,
with the edges `edge`), and
`S_A = -log det(1 - Ω_AA) [] + ∑_{λ, λ' ∈ U_∂} Ω^∂_{λλ'} [λ⁻, λ'⁺]` with
`Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂` (`hide_seriesOfEdges`); a finite series has `Ω = zω`
(`hide_seriesOfEdges_X_smul`). On the classes of stellar resolution with infinitely many
positions, the same formula gives `Forget` of the execution on `A` of `ιS`, the series labelled
by itself, which is `S_A` by Corollary 4.3 (ALG-029)
(`map_forgetLabelsAlg_algebraExecution_seriesOfEdges`).

* On the ground algebra, with `φ̄_λ = [λ⁻]` and `φ_λ = [λ⁺]`, the series of edges of `K` is
  `∑_{i,j} K_{ij} φ̄_{λ_i} φ_{λ_j}` (`groundEdges`), with its partial derivatives
  (`coefficientwise_pderiv_neg_groundEdges`, `coefficientwise_pderiv_pos_groundEdges`).
* The key identity `e^{Δ_A} e^S = det(1 - P_A Ω)⁻¹ e^Q`, with `e^{Δ_A}` the exponential of the
  Laplacian in the formal Gaussian expectation of Theorem 7.2, where `P_A` is the diagonal
  projection on the locations on `A` (`onMatrix`) and `Q` is the series of edges of
  `M = Ω (1 - P_A Ω)⁻¹`
  (`coefficientwise_locExp_seriesExp_groundEdges`): both sides solve the causal equation
  `H' = ∑_{i,j} Ω'_{ij} T_i T'_j H` (`edgeField`, `eq_of_derivative_eq_of_causal`), with
  `T_i = φ̄_{λ_i} + [λ_i on A] ∂/∂φ_{λ_i}` and `T'_j = φ_{λ_j} + [λ_j on A] ∂/∂φ̄_{λ_j}`
  (`negOperator`, `posOperator`, `locExp_groundLaplacian_mul_mulLeft_edge`); the right side by
  `M' = (1 + M P_A) Ω' (1 - P_A Ω)⁻¹` (`map_derivative_mul_geometric`) and Jacobi's formula
  (`derivative_inv_det_one_sub`).
* The blocks: `det(1 - P_A Ω) = det(1 - Ω_AA)` (`det_one_sub_onMatrix_mul`) and `M_∂∂ = Ω^∂`
  (`submatrix_eq_effectiveBoundary`).
* The evaluation at `φ_λ = φ̄_λ = 0` for `λ` on `A` keeps the edges off `A`
  (`map_groundEval_groundEdges`), and Proposition 7.1 sends `φ̄_λ φ_λ'` to the edge `[λ⁻, λ'⁺]`
  (`groundAlgHom_X_mul_X`, `map_groundAlgHom_groundEdges`).
* The logarithm: `log (c e^T) = log c + T` (`seriesLog_map_mul_seriesExp`) and
  `log c⁻¹ = -log c` (`seriesLog_inv`).
* For a derivation `D`, the cases of the Leibniz rule and the chain rule of
  `MultiplicityOperators.lean` (`leibniz_of_derivation`, `coefficientwise_derivation_mul`,
  `coefficientwise_derivation_seriesExp`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`ConfigurationAlgebra` (`Algebra.lean`); `hide_eq_map_forgetLabelsAlg_algebraExecution`
(`CompletenessForgetsLabels.lean`); `Configuration.mk` (`Configuration.lean`); `hide`
(`Expectation.lean`); `labelledAlgEquiv` (`ForgetLabelledPositions.lean`); `GroundItem`,
`GroundLocation`, `GroundLocation.literal`, `GroundLocation.literal_injective`,
`GroundLocation.literal_ne_literal`, `ListGround`, `groundAlgHom`, `groundAlgHom_X`, `groundEval`,
`groundEval_X_literal`, `groundLaplacian`, `groundLaplacian_eq_laplacianOn`,
`isLiteralOn_literal`, `laplacianOn_apply`, `locallyNilpotent_groundLaplacian` and
`mk_eq_prod_of_ground` (`GroundConfigurations.lean`); `LabelledConfigurationAlgebra`,
`forgetLabelsAlg` and `labelSelfAlg` (`LabelledConfiguration.lean`); `labelledSystem`
(`LabelledContractionSystem.lean`); `locExp_groundLaplacian_mul_mulLeft_neg` and
`locExp_groundLaplacian_mul_mulLeft_pos` (`LaplacianCommutators.lean`); `Label` and `Label.sym`
(`PlacedLabelledConfiguration.lean`); and `expectation_powerSeriesMap_groundAlgHom`
(`Wick.lean`); `LinearContractionSystem.algebraExecution`
(`TranscendentalSyntaxMathlib/ContractionSystems/SeriesLaws.lean`); from
`TranscendentalSyntaxMathlib/Algebra/`: `locExp` and `locExp_apply_of_apply_eq_zero`
(`Exponential.lean`); and `seriesExp`, `seriesLog`, `constantCoeff_seriesExp`,
`constantCoeff_seriesLog`, `derivative_map`, `derivative_seriesExp`,
`eq_of_derivative_eq_of_causal`, `map_seriesExp`, `seriesExp_add`, `seriesExp_seriesLog`,
`seriesExp_zero` and `seriesLog_seriesExp` (`PowerSeries.lean`); from
`TranscendentalSyntaxMathlib/Algebra/Matrix/`, in the namespace `MatrixSeries`: `effectiveBoundary`
and `constantCoeff_effectiveBoundary` (`Boundary/Elimination.lean`), `derivative_harmonic`
(`FormalHarmonic.lean`), `constantCoeff_det_one_sub` and `derivative_det_one_sub`
(`FormalLogDet.lean`), and `geometric`, `geometric_mul_one_sub` and `one_sub_mul_geometric`
(`SeriesGeometric.lean`); `MatrixVariation.map_derivation_mul` (`TraceDerivative.lean`); and
`FormalSeries.coeff_mul_congr` (`FormalGeometric.lean`); and from
`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`: in the namespace
`MultiplicityOperators`, `coefficientwise`, `coeff_coefficientwise`, `coefficientwise_add_left`,
`coefficientwise_map_mul`, `coefficientwise_mul`, `coefficientwise_mulLeft`,
`coefficientwise_sum`, `coefficientwise_zero_left` and `constantCoeff_coefficientwise`; and
`coefficientwise_C`, `coefficientwise_derivative`, `coefficientwise_mul_of_leibniz` and
`coefficientwise_seriesExp`. The core declarations used are `Sign`, `Sign.neg` and `Sign.pos`.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators MatrixSeries MatrixVariation

universe u

/-! ## Derivations applied coefficientwise -/

section Derivations

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation, as a linear map, satisfies the Leibniz rule of `coefficientwise_seriesExp`. -/
theorem leibniz_of_derivation (D : Derivation k A A) (x y : A) :
    (D : Module.End k A) (x * y) = (D : Module.End k A) x * y + x * (D : Module.End k A) y := by
  simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

/-- A derivation applied coefficientwise is a derivation of the series. -/
theorem coefficientwise_derivation_mul (D : Derivation k A A) (F G : PowerSeries A) :
    coefficientwise (D : Module.End k A) (F * G) =
      coefficientwise (D : Module.End k A) F * G + F * coefficientwise (D : Module.End k A) G :=
  coefficientwise_mul_of_leibniz (leibniz_of_derivation D) F G

/-- The chain rule for a derivation: it takes `e^Q` to `D(Q) e^Q`, for a series `Q` without
constant term. -/
theorem coefficientwise_derivation_seriesExp [Algebra ℚ A] (D : Derivation k A A)
    {Q : PowerSeries A} (hQ : constantCoeff Q = 0) :
    coefficientwise (D : Module.End k A) (seriesExp Q) =
      coefficientwise (D : Module.End k A) Q * seriesExp Q :=
  coefficientwise_seriesExp (leibniz_of_derivation D) hQ

end Derivations

section Edges

variable {Symbol : Type u} {k : Type*} [Field k] {ι : Type*} [Fintype ι]

local notation "Pol" => MvPolynomial (GroundItem Symbol) k

/-- The ground series of edges `∑_{i,j} K_{ij} φ̄_{λ_i} φ_{λ_j}` on the locations `λ_i`. -/
noncomputable def groundEdges (loc : ι → GroundLocation Symbol) :
    Matrix ι ι (PowerSeries k) →+ PowerSeries Pol where
  toFun K := ∑ i, ∑ j, map (algebraMap k Pol) (K i j) *
    C (MvPolynomial.X ((loc i).literal .neg) * MvPolynomial.X ((loc j).literal .pos))
  map_zero' := by simp
  map_add' K K' := by simp only [Matrix.add_apply, map_add, add_mul, sum_add_distrib]

/-- The series of edges of `K` on the ground algebra is `∑_{i,j} K_{ij} φ̄_{λ_i} φ_{λ_j}`. -/
theorem groundEdges_apply (loc : ι → GroundLocation Symbol) (K : Matrix ι ι (PowerSeries k)) :
    groundEdges loc K = ∑ i, ∑ j, map (algebraMap k Pol) (K i j) *
      C (MvPolynomial.X ((loc i).literal .neg) * MvPolynomial.X ((loc j).literal .pos)) :=
  rfl

/-- The ground series `∑_i u_i φ_{λ_i}`. -/
noncomputable def groundPosForm (loc : ι → GroundLocation Symbol) :
    (ι → PowerSeries k) →+ PowerSeries Pol where
  toFun u := ∑ i, map (algebraMap k Pol) (u i) * C (MvPolynomial.X ((loc i).literal .pos))
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]

/-- The linear form `∑_i u_i φ_{λ_i}`. -/
theorem groundPosForm_apply (loc : ι → GroundLocation Symbol) (u : ι → PowerSeries k) :
    groundPosForm loc u =
      ∑ i, map (algebraMap k Pol) (u i) * C (MvPolynomial.X ((loc i).literal .pos)) :=
  rfl

/-- The ground series `∑_i u_i φ̄_{λ_i}`. -/
noncomputable def groundNegForm (loc : ι → GroundLocation Symbol) :
    (ι → PowerSeries k) →+ PowerSeries Pol where
  toFun u := ∑ i, map (algebraMap k Pol) (u i) * C (MvPolynomial.X ((loc i).literal .neg))
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]

/-- The linear form `∑_i u_i φ̄_{λ_i}`. -/
theorem groundNegForm_apply (loc : ι → GroundLocation Symbol) (u : ι → PowerSeries k) :
    groundNegForm loc u =
      ∑ i, map (algebraMap k Pol) (u i) * C (MvPolynomial.X ((loc i).literal .neg)) :=
  rfl

/-- The series of edges is linear over the series of scalars. -/
theorem groundEdges_smul (loc : ι → GroundLocation Symbol) (a : PowerSeries k)
    (K : Matrix ι ι (PowerSeries k)) :
    groundEdges loc (a • K) = map (algebraMap k Pol) a * groundEdges loc K := by
  simp only [groundEdges_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]

/-- The series of edges of `u vᵀ` is the product of the linear forms `∑_i u_i φ̄_{λ_i}` and
`∑_j v_j φ_{λ_j}`. -/
theorem groundEdges_vecMulVec (loc : ι → GroundLocation Symbol) (u v : ι → PowerSeries k) :
    groundEdges loc (Matrix.vecMulVec u v) = groundNegForm loc u * groundPosForm loc v := by
  simp only [groundEdges_apply, groundNegForm_apply, groundPosForm_apply, Matrix.vecMulVec_apply,
    sum_mul_sum, map_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The series of edges of a matrix without constant term has no constant term. -/
theorem constantCoeff_groundEdges (loc : ι → GroundLocation Symbol)
    {K : Matrix ι ι (PowerSeries k)} (hK : ∀ i j, constantCoeff (K i j) = 0) :
    constantCoeff (groundEdges loc K) = 0 := by
  rw [groundEdges_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    hK, map_zero, zero_mul]

/-- The derivative in `z` of the series of edges of `K` is the series of edges of `K'`. -/
theorem derivative_groundEdges (loc : ι → GroundLocation Symbol)
    (K : Matrix ι ι (PowerSeries k)) :
    d⁄dX (groundEdges loc K) = groundEdges loc (K.map d⁄dX) := by
  simp only [groundEdges_apply, map_sum, Matrix.map_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, derivative_C, smul_zero, zero_add, smul_eq_mul, derivative_map, mul_comm]

/-- `R K N = ∑_{i,j} K_{ij} R_{·i} N_{j·}`. -/
theorem mul_mul_eq_sum_smul_vecMulVec [DecidableEq ι] (R K N : Matrix ι ι (PowerSeries k)) :
    R * K * N = ∑ i, ∑ j, K i j • Matrix.vecMulVec (fun a => R a i) (fun b => N j b) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `∂/∂φ̄_{λ_j}` of the series of edges of `K` is `∑_b K_{jb} φ_{λ_b}`. -/
theorem coefficientwise_pderiv_neg_groundEdges {loc : ι → GroundLocation Symbol}
    (hloc : Function.Injective loc) (K : Matrix ι ι (PowerSeries k)) (j : ι) :
    coefficientwise (MvPolynomial.pderiv ((loc j).literal .neg)).toLinearMap (groundEdges loc K) =
      groundPosForm loc fun b => K j b := by
  classical
  have h : ∀ a b, MvPolynomial.pderiv ((loc j).literal .neg)
      (MvPolynomial.X ((loc a).literal .neg) * MvPolynomial.X ((loc b).literal .pos) : Pol) =
        if a = j then MvPolynomial.X ((loc b).literal .pos) else 0 := fun a b => by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne
      (GroundLocation.literal_ne_literal (s := .pos) (s' := .neg) (by decide) _ _), mul_zero,
      add_zero]
    by_cases hab : a = j
    · rw [hab, MvPolynomial.pderiv_X_self, one_mul, ite_eq_left rfl]
    · rw [MvPolynomial.pderiv_X_of_ne fun h => hab (hloc (GroundLocation.literal_injective _ h)),
        zero_mul, ite_eq_right hab]
  simp only [groundEdges_apply, groundPosForm_apply, coefficientwise_sum, coefficientwise_map_mul,
    coefficientwise_C, Derivation.coeFn_coe, h]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [apply_ite C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- `∂/∂φ_{λ_i}` of the series of edges of `K` is `∑_a K_{ai} φ̄_{λ_a}`. -/
theorem coefficientwise_pderiv_pos_groundEdges {loc : ι → GroundLocation Symbol}
    (hloc : Function.Injective loc) (K : Matrix ι ι (PowerSeries k)) (i : ι) :
    coefficientwise (MvPolynomial.pderiv ((loc i).literal .pos)).toLinearMap (groundEdges loc K) =
      groundNegForm loc fun a => K a i := by
  classical
  have h : ∀ a b, MvPolynomial.pderiv ((loc i).literal .pos)
      (MvPolynomial.X ((loc a).literal .neg) * MvPolynomial.X ((loc b).literal .pos) : Pol) =
        if b = i then MvPolynomial.X ((loc a).literal .neg) else 0 := fun a b => by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne
      (GroundLocation.literal_ne_literal (s := .neg) (s' := .pos) (by decide) _ _), zero_mul,
      zero_add]
    by_cases hab : b = i
    · rw [hab, MvPolynomial.pderiv_X_self, mul_one, ite_eq_left rfl]
    · rw [MvPolynomial.pderiv_X_of_ne fun h => hab (hloc (GroundLocation.literal_injective _ h)),
        mul_zero, ite_eq_right hab]
  simp only [groundEdges_apply, groundNegForm_apply, coefficientwise_sum, coefficientwise_map_mul,
    coefficientwise_C, Derivation.coeFn_coe, h]
  refine sum_congr rfl fun a _ => ?_
  simp only [apply_ite C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- `∂/∂φ_{λ_i} ∑_b v_b φ_{λ_b} = v_i`. -/
theorem coefficientwise_pderiv_pos_groundPosForm {loc : ι → GroundLocation Symbol}
    (hloc : Function.Injective loc) (v : ι → PowerSeries k) (i : ι) :
    coefficientwise (MvPolynomial.pderiv ((loc i).literal .pos)).toLinearMap
        (groundPosForm loc v) = map (algebraMap k Pol) (v i) := by
  classical
  have h : ∀ b, MvPolynomial.pderiv ((loc i).literal .pos)
      (MvPolynomial.X ((loc b).literal .pos) : Pol) = if b = i then 1 else 0 := fun b => by
    by_cases hb : b = i
    · rw [hb, MvPolynomial.pderiv_X_self, ite_eq_left rfl]
    · rw [MvPolynomial.pderiv_X_of_ne fun h => hb (hloc (GroundLocation.literal_injective _ h)),
        ite_eq_right hb]
  simp only [groundPosForm_apply, coefficientwise_sum, coefficientwise_map_mul, coefficientwise_C,
    Derivation.coeFn_coe, h]
  simp only [apply_ite C, map_one, map_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true]

end Edges

section Operators

variable {Symbol : Type u} {k : Type*} [Field k]

local notation "Pol" => MvPolynomial (GroundItem Symbol) k

open Classical in
/-- `φ̄_λ + [λ on A] ∂/∂φ_λ`, which `φ̄_λ` becomes past `e^{Δ_A}`. -/
noncomputable def negOperator (A : Set Symbol) (l : GroundLocation Symbol) : Module.End k Pol :=
  LinearMap.mulLeft k (MvPolynomial.X (l.literal .neg)) +
    if l.1 ∈ A then (MvPolynomial.pderiv (l.literal .pos)).toLinearMap else 0

open Classical in
/-- `φ_λ + [λ on A] ∂/∂φ̄_λ`, which `φ_λ` becomes past `e^{Δ_A}`. -/
noncomputable def posOperator (A : Set Symbol) (l : GroundLocation Symbol) : Module.End k Pol :=
  LinearMap.mulLeft k (MvPolynomial.X (l.literal .pos)) +
    if l.1 ∈ A then (MvPolynomial.pderiv (l.literal .neg)).toLinearMap else 0

/-- `e^{Δ_A} φ̄_λ φ_λ' = (φ̄_λ + [λ on A] ∂/∂φ_λ) (φ_λ' + [λ' on A] ∂/∂φ̄_λ') e^{Δ_A}`. -/
theorem locExp_groundLaplacian_mul_mulLeft_edge [CharZero k] (A : Set Symbol)
    (l l' : GroundLocation Symbol) :
    locExp (groundLaplacian A) * LinearMap.mulLeft k
        (MvPolynomial.X (l.literal .neg) * MvPolynomial.X (l'.literal .pos) : Pol) =
      negOperator A l * posOperator A l' * locExp (groundLaplacian A) := by
  rw [LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp, ← mul_assoc,
    locExp_groundLaplacian_mul_mulLeft_neg, mul_assoc, locExp_groundLaplacian_mul_mulLeft_pos,
    ← mul_assoc]
  rfl

/-- The Laplacian sends `1` to `0`. -/
theorem groundLaplacian_one (A : Set Symbol) : groundLaplacian (k := k) A 1 = 0 := by
  rw [groundLaplacian_eq_laplacianOn (U := (∅ : Finset (GroundLocation Symbol))) (p := 1)
    (fun _ h => by simp at h) fun _ _ hv => by simp at hv, laplacianOn_apply, sum_empty]

end Operators

section Gaussian

variable {Symbol : Type u} {k : Type*} [Field k] {ι : Type*} [Fintype ι]

local notation "Pol" => MvPolynomial (GroundItem Symbol) k

/-- The right side `G ↦ ∑_{i,j} Ω'_{ij} T_{ij} G` of the differential equation. -/
noncomputable def edgeField (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    (Ω : Matrix ι ι (PowerSeries k)) (G : PowerSeries Pol) : PowerSeries Pol :=
  ∑ i, ∑ j, map (algebraMap k Pol) (d⁄dX (Ω i j)) *
    coefficientwise (negOperator A (loc i) * posOperator A (loc j)) G

/-- The equation `H' = ∑_{i,j} Ω'_{ij} T_i T'_j H` is causal: the coefficient of degree `n`
of its right side depends only on those of `H` of degree at most `n`. -/
theorem coeff_edgeField_congr (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    (Ω : Matrix ι ι (PowerSeries k)) {G H : PowerSeries Pol} {n : ℕ}
    (h : ∀ m ≤ n, coeff m G = coeff m H) :
    coeff n (edgeField A loc Ω G) = coeff n (edgeField A loc Ω H) := by
  simp only [edgeField, map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    FormalSeries.coeff_mul_congr _ _ _ _ n (fun _ _ => rfl) fun m hm => ?_
  rw [coeff_coefficientwise, coeff_coefficientwise, h m hm]

/-- The left side solves the differential equation. -/
theorem derivative_coefficientwise_locExp_seriesExp [CharZero k] (A : Set Symbol)
    (loc : ι → GroundLocation Symbol) {Ω : Matrix ι ι (PowerSeries k)}
    (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    d⁄dX (coefficientwise (locExp (groundLaplacian A)) (seriesExp (groundEdges loc Ω))) =
      edgeField A loc Ω
        (coefficientwise (locExp (groundLaplacian A)) (seriesExp (groundEdges loc Ω))) := by
  rw [← coefficientwise_derivative, derivative_seriesExp (constantCoeff_groundEdges loc hΩ),
    derivative_groundEdges, groundEdges_apply loc (Ω.map d⁄dX), mul_sum, coefficientwise_sum,
    edgeField]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, coefficientwise_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, mul_left_comm, coefficientwise_map_mul, mul_comm (seriesExp _) (C _),
    ← coefficientwise_mulLeft (k := k), ← coefficientwise_mul,
    locExp_groundLaplacian_mul_mulLeft_edge, coefficientwise_mul]

/-- A product `Ω N` has no constant term when `Ω` has none. -/
theorem constantCoeff_mul_eq_zero {Ω N : Matrix ι ι (PowerSeries k)}
    (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) (i j : ι) :
    constantCoeff ((Ω * N) i j) = 0 := by
  rw [Matrix.mul_apply, map_sum]
  exact sum_eq_zero fun m _ => by rw [map_mul, hΩ, zero_mul]

variable [DecidableEq ι]

variable (k) in
open Classical in
/-- `P_A`, the diagonal matrix of the indices whose locations are on `A`. -/
noncomputable def onMatrix (A : Set Symbol) (loc : ι → GroundLocation Symbol) :
    Matrix ι ι (PowerSeries k) :=
  Matrix.diagonal fun i => if (loc i).1 ∈ A then 1 else 0

/-- `P_A Ω` has no constant term when `Ω` has none. -/
theorem constantCoeff_onMatrix_mul (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    {Ω : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) (i j : ι) :
    constantCoeff ((onMatrix k A loc * Ω) i j) = 0 := by
  rw [onMatrix, Matrix.diagonal_mul, map_mul, hΩ, mul_zero]

omit [Fintype ι] in
/-- The projection `P_A` does not depend on `z`: its derivative is `0`. -/
theorem map_derivative_onMatrix (A : Set Symbol) (loc : ι → GroundLocation Symbol) :
    (onMatrix k A loc).map d⁄dX = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, onMatrix, Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs <;> simp

/-- `(1 - B)⁻¹ = 1 + B (1 - B)⁻¹`, for `(1 - B)⁻¹ = ∑_m Bᵐ`. -/
theorem geometric_eq_one_add_mul {B : Matrix ι ι (PowerSeries k)}
    (hB : ∀ i j, constantCoeff (B i j) = 0) : geometric B = 1 + B * geometric B := by
  have h := one_sub_mul_geometric B hB
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  exact h

/-- `(Ω N)' = (1 + Ω N P) Ω' N` for `N = (1 - P Ω)⁻¹` and a constant `P`. -/
theorem map_derivative_mul_geometric {P Ω : Matrix ι ι (PowerSeries k)}
    (hP : P.map d⁄dX = 0) (hB : ∀ i j, constantCoeff ((P * Ω) i j) = 0) :
    (Ω * geometric (P * Ω)).map d⁄dX =
      (1 + Ω * geometric (P * Ω) * P) * Ω.map d⁄dX * geometric (P * Ω) := by
  have h1 := one_sub_mul_geometric (P * Ω) hB
  have h2 := geometric_mul_one_sub (P * Ω) hB
  have hd1 : (1 : Matrix ι ι (PowerSeries k)).map d⁄dX = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hdB : (P * Ω).map d⁄dX = P * Ω.map d⁄dX := by
    rw [map_derivation_mul, hP, Matrix.zero_mul, add_zero]
  have hdsub : (1 - P * Ω).map d⁄dX = -((P * Ω).map d⁄dX) := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hd1 i) j
    rw [Matrix.map_apply, Matrix.zero_apply] at h
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, h, zero_sub, Matrix.neg_apply,
      Matrix.map_apply]
  have hdN : (geometric (P * Ω)).map d⁄dX =
      geometric (P * Ω) * (P * Ω).map d⁄dX * geometric (P * Ω) := by
    have h := congrArg (fun Y => Y.map d⁄dX) h2
    rw [map_derivation_mul, hdsub, hd1, Matrix.mul_neg, neg_add_eq_zero] at h
    calc (geometric (P * Ω)).map d⁄dX
        = (geometric (P * Ω)).map d⁄dX * ((1 - P * Ω) * geometric (P * Ω)) := by
          rw [h1, Matrix.mul_one]
      _ = geometric (P * Ω) * (P * Ω).map d⁄dX * geometric (P * Ω) := by
          rw [← Matrix.mul_assoc, ← h]
  rw [map_derivation_mul, hdN, hdB]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  exact add_comm _ _

/-- Jacobi's formula for `c = det(1 - B)⁻¹`: `c' = c tr((1 - B)⁻¹ B')`. -/
theorem derivative_inv_det_one_sub [CharZero k] {B : Matrix ι ι (PowerSeries k)}
    (hB : ∀ i j, constantCoeff (B i j) = 0) :
    d⁄dX ((1 - B).det)⁻¹ = ((1 - B).det)⁻¹ * (geometric B * B.map d⁄dX).trace := by
  have hD : constantCoeff (1 - B).det = 1 := constantCoeff_det_one_sub B hB
  have hcD : ((1 - B).det)⁻¹ * (1 - B).det = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hD]; exact one_ne_zero)
  rw [derivative_inv', derivative_det_one_sub B hB, derivative_harmonic B hB]
  linear_combination ((1 - B).det)⁻¹ * (geometric B * B.map d⁄dX).trace * hcD

/-- `φ_λj + [λ_j on A] ∂/∂φ̄_λj` on `e^Q`, for `Q` the series of edges of `M`. -/
theorem coefficientwise_posOperator_seriesExp [CharZero k] (A : Set Symbol)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {M : Matrix ι ι (PowerSeries k)} (hM : ∀ i j, constantCoeff (M i j) = 0) (j : ι) :
    coefficientwise (posOperator A (loc j)) (seriesExp (groundEdges loc M)) =
      groundPosForm loc (fun b => (1 + onMatrix k A loc * M) j b) *
        seriesExp (groundEdges loc M) := by
  have hQ := constantCoeff_groundEdges loc hM
  have hone : groundPosForm loc (fun b => (1 : Matrix ι ι (PowerSeries k)) j b) =
      C (MvPolynomial.X ((loc j).literal .pos)) := by
    simp only [groundPosForm_apply, Matrix.one_apply, apply_ite (map (algebraMap k Pol)), map_one,
      map_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have hsplit : groundPosForm loc (fun b => (1 + onMatrix k A loc * M) j b) =
      groundPosForm loc (fun b => (1 : Matrix ι ι (PowerSeries k)) j b) +
        groundPosForm loc (fun b => (onMatrix k A loc * M) j b) := by
    rw [← map_add]
    rfl
  rw [hsplit, hone, add_mul, posOperator, coefficientwise_add_left, coefficientwise_mulLeft]
  congr 1
  by_cases hj : (loc j).1 ∈ A
  · have hrow : (fun b => (onMatrix k A loc * M) j b) = fun b => M j b := by
      funext b
      rw [onMatrix, Matrix.diagonal_mul, ite_eq_left hj, one_mul]
    rw [ite_eq_left hj, coefficientwise_derivation_seriesExp _ hQ,
      coefficientwise_pderiv_neg_groundEdges hloc, hrow]
  · have hrow : (fun b => (onMatrix k A loc * M) j b) = 0 := by
      funext b
      rw [onMatrix, Matrix.diagonal_mul, ite_eq_right hj, zero_mul, Pi.zero_apply]
    rw [ite_eq_right hj, coefficientwise_zero_left, hrow, map_zero, zero_mul]

/-- `φ̄_λi + [λ_i on A] ∂/∂φ_λi` on `(∑_b v_b φ_λb) e^Q`, for `Q` the series of edges of `M`. -/
theorem coefficientwise_negOperator_mul_seriesExp [CharZero k] (A : Set Symbol)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {M : Matrix ι ι (PowerSeries k)} (hM : ∀ i j, constantCoeff (M i j) = 0)
    (v : ι → PowerSeries k) (i : ι) :
    coefficientwise (negOperator A (loc i)) (groundPosForm loc v * seriesExp (groundEdges loc M)) =
      (groundNegForm loc (fun a => (1 + M * onMatrix k A loc) a i) * groundPosForm loc v +
        map (algebraMap k Pol) (onMatrix k A loc i i * v i)) * seriesExp (groundEdges loc M) := by
  have hQ := constantCoeff_groundEdges loc hM
  have hone : groundNegForm loc (fun a => (1 : Matrix ι ι (PowerSeries k)) a i) =
      C (MvPolynomial.X ((loc i).literal .neg)) := by
    simp only [groundNegForm_apply, Matrix.one_apply, apply_ite (map (algebraMap k Pol)), map_one,
      map_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hsplit : groundNegForm loc (fun a => (1 + M * onMatrix k A loc) a i) =
      groundNegForm loc (fun a => (1 : Matrix ι ι (PowerSeries k)) a i) +
        groundNegForm loc (fun a => (M * onMatrix k A loc) a i) := by
    rw [← map_add]
    rfl
  rw [hsplit, hone, negOperator, coefficientwise_add_left, coefficientwise_mulLeft]
  by_cases hi : (loc i).1 ∈ A
  · have hcol : (fun a => (M * onMatrix k A loc) a i) = fun a => M a i := by
      funext a
      rw [onMatrix, Matrix.mul_diagonal, ite_eq_left hi, mul_one]
    rw [ite_eq_left hi, coefficientwise_derivation_mul,
      coefficientwise_pderiv_pos_groundPosForm hloc, coefficientwise_derivation_seriesExp _ hQ,
      coefficientwise_pderiv_pos_groundEdges hloc, hcol, onMatrix, Matrix.diagonal_apply_eq,
      ite_eq_left hi, one_mul]
    ring
  · have hcol : (fun a => (M * onMatrix k A loc) a i) = 0 := by
      funext a
      rw [onMatrix, Matrix.mul_diagonal, ite_eq_right hi, mul_zero, Pi.zero_apply]
    rw [ite_eq_right hi, coefficientwise_zero_left, hcol, map_zero, onMatrix,
      Matrix.diagonal_apply_eq, ite_eq_right hi, zero_mul, map_zero]
    ring

/-- The right side applied to `c e^Q`, for `Q` the series of edges of `M` and `N = 1 + P_A M`. -/
theorem edgeField_map_mul_seriesExp [CharZero k] (A : Set Symbol)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {Ω M N : Matrix ι ι (PowerSeries k)} (hM : ∀ i j, constantCoeff (M i j) = 0)
    (hN : N = 1 + onMatrix k A loc * M) (c : PowerSeries k) :
    edgeField A loc Ω (map (algebraMap k Pol) c * seriesExp (groundEdges loc M)) =
      map (algebraMap k Pol) c *
        (groundEdges loc ((1 + M * onMatrix k A loc) * Ω.map d⁄dX * N) +
          map (algebraMap k Pol) (onMatrix k A loc * Ω.map d⁄dX * N).trace) *
            seriesExp (groundEdges loc M) := by
  have hterm : ∀ i j, coefficientwise (negOperator A (loc i) * posOperator A (loc j))
      (map (algebraMap k Pol) c * seriesExp (groundEdges loc M)) =
        map (algebraMap k Pol) c *
          ((groundNegForm loc (fun a => (1 + M * onMatrix k A loc) a i) *
              groundPosForm loc (fun b => N j b) +
            map (algebraMap k Pol) (onMatrix k A loc i i * N j i)) *
              seriesExp (groundEdges loc M)) := by
    intro i j
    rw [coefficientwise_map_mul, coefficientwise_mul,
      coefficientwise_posOperator_seriesExp A hloc hM, ← hN,
      coefficientwise_negOperator_mul_seriesExp A hloc hM]
  have hX : ∑ i, ∑ j, map (algebraMap k Pol) (d⁄dX (Ω i j)) *
      (groundNegForm loc (fun a => (1 + M * onMatrix k A loc) a i) *
        groundPosForm loc (fun b => N j b)) =
      groundEdges loc ((1 + M * onMatrix k A loc) * Ω.map d⁄dX * N) := by
    rw [mul_mul_eq_sum_smul_vecMulVec, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [groundEdges_smul, groundEdges_vecMulVec, Matrix.map_apply]
  have hY : ∑ i, ∑ j, map (algebraMap k Pol) (d⁄dX (Ω i j)) *
      map (algebraMap k Pol) (onMatrix k A loc i i * N j i) =
      map (algebraMap k Pol) (onMatrix k A loc * Ω.map d⁄dX * N).trace := by
    rw [Matrix.trace, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [onMatrix, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Matrix.map_apply, ← map_mul]
    congr 1
    ring
  simp only [edgeField, hterm]
  rw [← hX, ← hY, ← sum_add_distrib, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The right side `det(1 - P_A Ω)⁻¹ e^Q` solves the differential equation. -/
theorem derivative_gaussianSide [CharZero k] (A : Set Symbol)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {Ω : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    d⁄dX (map (algebraMap k Pol) ((1 - onMatrix k A loc * Ω).det)⁻¹ *
        seriesExp (groundEdges loc (Ω * geometric (onMatrix k A loc * Ω)))) =
      edgeField A loc Ω (map (algebraMap k Pol) ((1 - onMatrix k A loc * Ω).det)⁻¹ *
        seriesExp (groundEdges loc (Ω * geometric (onMatrix k A loc * Ω)))) := by
  have hB := constantCoeff_onMatrix_mul A loc hΩ
  have hM := constantCoeff_mul_eq_zero (N := geometric (onMatrix k A loc * Ω)) hΩ
  have hN : geometric (onMatrix k A loc * Ω) =
      1 + onMatrix k A loc * (Ω * geometric (onMatrix k A loc * Ω)) := by
    rw [← Matrix.mul_assoc]
    exact geometric_eq_one_add_mul hB
  rw [edgeField_map_mul_seriesExp A hloc hM hN, Derivation.leibniz,
    derivative_seriesExp (constantCoeff_groundEdges loc hM), derivative_groundEdges,
    map_derivative_mul_geometric (map_derivative_onMatrix A loc) hB, derivative_map,
    derivative_inv_det_one_sub hB, map_derivation_mul, map_derivative_onMatrix, Matrix.zero_mul,
    add_zero, Matrix.trace_mul_comm, map_mul (map (algebraMap k Pol)), smul_eq_mul, smul_eq_mul]
  ring

/-- **The key identity**: `e^{Δ_A} e^S = det(1 - P_A Ω)⁻¹ e^Q`, coefficientwise, for the series of
edges `S` of `Ω` and the series of edges `Q` of `Ω (1 - P_A Ω)⁻¹`. -/
theorem coefficientwise_locExp_seriesExp_groundEdges [CharZero k] (A : Set Symbol)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {Ω : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    coefficientwise (locExp (groundLaplacian A)) (seriesExp (groundEdges loc Ω)) =
      map (algebraMap k Pol) ((1 - onMatrix k A loc * Ω).det)⁻¹ *
        seriesExp (groundEdges loc (Ω * geometric (onMatrix k A loc * Ω))) := by
  have hB := constantCoeff_onMatrix_mul A loc hΩ
  have hM := constantCoeff_mul_eq_zero (N := geometric (onMatrix k A loc * Ω)) hΩ
  refine eq_of_derivative_eq_of_causal (L := edgeField A loc Ω)
    (fun n h => coeff_edgeField_congr A loc Ω h)
    (derivative_coefficientwise_locExp_seriesExp A loc hΩ) (derivative_gaussianSide A hloc hΩ) ?_
  rw [constantCoeff_coefficientwise, constantCoeff_seriesExp (constantCoeff_groundEdges loc hΩ),
    map_mul, constantCoeff_seriesExp (constantCoeff_groundEdges loc hM), mul_one,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv, constantCoeff_det_one_sub _ hB, inv_one,
    map_one (algebraMap k Pol),
    locExp_apply_of_apply_eq_zero (locallyNilpotent_groundLaplacian A) (groundLaplacian_one A)]

end Gaussian

section Blocks

variable {Symbol : Type u} {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows `r` of `X` times the columns `c` of `1` are the submatrix of `X` on `r` and
`c`. -/
theorem submatrix_mul_one_submatrix {α β : Type*} (X : Matrix ι ι (PowerSeries k)) (r : α → ι)
    (c : β → ι) :
    X.submatrix r id * (1 : Matrix ι ι (PowerSeries k)).submatrix id c = X.submatrix r c := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

open Classical in
/-- `Ω P_A X = Ω_{·A} X_{A·}`. -/
theorem mul_onMatrix_mul (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    (Ω X : Matrix ι ι (PowerSeries k)) :
    Ω * onMatrix k A loc * X =
      Ω.submatrix id (Subtype.val : {i // (loc i).1 ∈ A} → ι) * X.submatrix Subtype.val id := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [onMatrix, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  rw [← sum_filter]
  exact sum_subtype _ (fun i => by simp) _

open Classical in
/-- `det(1 - P_A Ω) = det(1 - Ω_AA)`. -/
theorem det_one_sub_onMatrix_mul (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    (Ω : Matrix ι ι (PowerSeries k)) :
    (1 - onMatrix k A loc * Ω).det =
      (1 - Ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι) Subtype.val).det := by
  have h := mul_onMatrix_mul A loc (1 : Matrix ι ι (PowerSeries k)) Ω
  rw [Matrix.one_mul] at h
  rw [h, Matrix.det_one_sub_mul_comm, submatrix_mul_one_submatrix]

/-- `M = Ω (1 - P_A Ω)⁻¹` solves `M = Ω + Ω P_A M`. -/
theorem mul_geometric_eq_add (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    {Ω : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    Ω * geometric (onMatrix k A loc * Ω) =
      Ω + Ω * onMatrix k A loc * (Ω * geometric (onMatrix k A loc * Ω)) := by
  conv_lhs => rw [geometric_eq_one_add_mul (constantCoeff_onMatrix_mul A loc hΩ)]
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The block on `b` of a solution of `M = Ω + Ω_{·a} M_{a·}` is the effective boundary
`Ω_bb + Ω_ba (1 - Ω_aa)⁻¹ Ω_ab`. -/
theorem submatrix_eq_effectiveBoundary_of {H B : Type*} [Fintype H] [DecidableEq H]
    (a : H → ι) (b : B → ι) {Ω M : Matrix ι ι (PowerSeries k)}
    (hΩ : ∀ i j, constantCoeff (Ω i j) = 0)
    (hM : M = Ω + Ω.submatrix id a * M.submatrix a id) :
    M.submatrix b b =
      effectiveBoundary (Ω.submatrix b b) (Ω.submatrix b a) (Ω.submatrix a b)
        (Ω.submatrix a a) := by
  have hD : ∀ i j, constantCoeff (Ω.submatrix a a i j) = 0 := fun _ _ => hΩ _ _
  have hon : M.submatrix a b = Ω.submatrix a b + Ω.submatrix a a * M.submatrix a b :=
    Matrix.ext fun x y => congrFun (congrFun hM (a x)) (b y)
  have hHB : M.submatrix a b = geometric (Ω.submatrix a a) * Ω.submatrix a b := by
    have h2 : (1 - Ω.submatrix a a) * M.submatrix a b = Ω.submatrix a b := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
      exact hon
    rw [← h2, ← Matrix.mul_assoc, geometric_mul_one_sub _ hD, Matrix.one_mul]
  have hoff : M.submatrix b b = Ω.submatrix b b + Ω.submatrix b a * M.submatrix a b :=
    Matrix.ext fun x y => congrFun (congrFun hM (b x)) (b y)
  rw [hoff, hHB, effectiveBoundary, Matrix.mul_assoc]

open Classical in
/-- The block off `A` of a solution of `M = Ω + Ω P_A M` is
`Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂`. -/
theorem submatrix_eq_effectiveBoundary (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    {Ω M : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0)
    (hM : M = Ω + Ω * onMatrix k A loc * M) :
    M.submatrix (Subtype.val : {i // (loc i).1 ∉ A} → ι) Subtype.val =
      effectiveBoundary (Ω.submatrix Subtype.val Subtype.val)
        (Ω.submatrix Subtype.val (Subtype.val : {i // (loc i).1 ∈ A} → ι))
        (Ω.submatrix Subtype.val Subtype.val) (Ω.submatrix Subtype.val Subtype.val) := by
  rw [mul_onMatrix_mul] at hM
  exact submatrix_eq_effectiveBoundary_of _ _ hΩ hM

end Blocks

section Evaluation

variable {Symbol : Type u} {k : Type*} [Field k] {ι : Type*} [Fintype ι]

local notation "Pol" => MvPolynomial (GroundItem Symbol) k

/-- The evaluation on `A` fixes the literals at the locations off `A`. -/
theorem groundEval_X_literal_of_notMem {A : Set Symbol} {l : GroundLocation Symbol}
    (hl : l.1 ∉ A) (s : TranscendentalSyntax.Sign) :
    groundEval (k := k) A (MvPolynomial.X (l.literal s)) = MvPolynomial.X (l.literal s) := by
  rw [groundEval, MvPolynomial.aeval_X, ite_eq_right (mt isLiteralOn_literal.1 hl)]

open Classical in
/-- The evaluation of an edge vanishes when an end is on `A` and keeps it otherwise. -/
theorem groundEval_X_mul_X (A : Set Symbol) (l l' : GroundLocation Symbol) :
    groundEval (k := k) A (MvPolynomial.X (l.literal .neg) * MvPolynomial.X (l'.literal .pos)) =
      if l.1 ∈ A then 0 else if l'.1 ∈ A then 0 else
        MvPolynomial.X (l.literal .neg) * MvPolynomial.X (l'.literal .pos) := by
  rw [map_mul]
  by_cases hl : l.1 ∈ A
  · rw [groundEval_X_literal hl, zero_mul, ite_eq_left hl]
  · rw [groundEval_X_literal_of_notMem hl, ite_eq_right hl]
    by_cases hl' : l'.1 ∈ A
    · rw [groundEval_X_literal hl', mul_zero, ite_eq_left hl']
    · rw [groundEval_X_literal_of_notMem hl', ite_eq_right hl']

/-- A sum whose terms vanish where `p` holds is the sum over the subtype where `p` fails. -/
theorem sum_ite_eq_sum_subtype {β : Type*} [AddCommMonoid β] (p : ι → Prop) [DecidablePred p]
    (f : ι → β) : ∑ i, (if p i then 0 else f i) = ∑ i : {i // ¬ p i}, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h1 : ∑ i : {x // p x}, (if p i then 0 else f i) = 0 :=
    sum_eq_zero fun i _ => ite_eq_left i.2
  have h2 : ∑ i : {x // ¬ p x}, (if p i then 0 else f i) = ∑ i : {x // ¬ p x}, f i :=
    sum_congr rfl fun i _ => ite_eq_right i.2
  rw [h1, h2, zero_add]

/-- An algebra map applied coefficientwise fixes the series of scalars. -/
theorem map_toRingHom_map_algebraMap {B B' : Type*} [CommRing B] [CommRing B'] [Algebra k B]
    [Algebra k B'] (φ : B →ₐ[k] B') (c : PowerSeries k) :
    map φ.toRingHom (map (algebraMap k B) c) = map (algebraMap k B') c := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_map, coeff_map, coeff_map]
  exact φ.commutes _

open Classical in
/-- The evaluation at the literals on `A` keeps the edges between the other locations. -/
theorem map_groundEval_groundEdges (A : Set Symbol) (loc : ι → GroundLocation Symbol)
    (K : Matrix ι ι (PowerSeries k)) :
    map (groundEval (k := k) A).toRingHom (groundEdges loc K) =
      groundEdges (fun i : {i // (loc i).1 ∉ A} => loc i)
        (K.submatrix Subtype.val Subtype.val) := by
  have hterm : ∀ i j, map (groundEval (k := k) A).toRingHom
      (map (algebraMap k Pol) (K i j) *
        C (MvPolynomial.X ((loc i).literal .neg) * MvPolynomial.X ((loc j).literal .pos))) =
      if (loc i).1 ∈ A then 0 else if (loc j).1 ∈ A then 0 else
        map (algebraMap k Pol) (K i j) *
          C (MvPolynomial.X ((loc i).literal .neg) * MvPolynomial.X ((loc j).literal .pos)) := by
    intro i j
    rw [map_mul, map_toRingHom_map_algebraMap, map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, groundEval_X_mul_X]
    split_ifs <;> simp
  rw [groundEdges_apply loc K,
    groundEdges_apply (fun i : {i // (loc i).1 ∉ A} => loc i) (K.submatrix Subtype.val Subtype.val),
    map_sum]
  simp only [map_sum, hterm, sum_ite_irrel, sum_const_zero]
  rw [sum_ite_eq_sum_subtype (fun i => (loc i).1 ∈ A)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq_sum_subtype (fun i => (loc i).1 ∈ A)]
  rfl

end Evaluation

section Execution

variable {Symbol : Type u} {k : Type*} [Field k] {ι : Type*} [Fintype ι]

local notation "Pol" => MvPolynomial (GroundItem Symbol) k

local notation "Alg" => ConfigurationAlgebra k Symbol

variable (k) in
/-- The edge `[λ⁻, λ'⁺]` from `λ` to `λ'` (Definition 7.5). -/
noncomputable def edge (l l' : GroundLocation Symbol) : Alg :=
  MonoidAlgebra.single (Configuration.mk [(l.literal .neg).1, (l'.literal .pos).1]) 1

/-- `[λ⁻, λ'⁺] = φ̄_λ φ_λ'` through the identification of Proposition 7.1. -/
theorem groundAlgHom_X_mul_X (l l' : GroundLocation Symbol) :
    groundAlgHom k Symbol
        (MvPolynomial.X (l.literal .neg) * MvPolynomial.X (l'.literal .pos)) = edge k l l' := by
  have hL : ListGround [(l.literal .neg).1, (l'.literal .pos).1] := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact (l.literal .neg).2
    · rw [List.mem_singleton.1 he]
      exact (l'.literal .pos).2
  rw [map_mul, groundAlgHom_X, groundAlgHom_X, MonoidAlgebra.single_mul_single, mul_one, edge,
    mk_eq_prod_of_ground hL, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]

/-- The series of edges `S = ∑_{i,j} Ω_{ij} [λ_i⁻, λ_j⁺]` on the locations `λ_i`
(Definition 7.5). -/
noncomputable def seriesOfEdges (loc : ι → GroundLocation Symbol)
    (Ω : Matrix ι ι (PowerSeries k)) : PowerSeries Alg :=
  ∑ i, ∑ j, map (algebraMap k Alg) (Ω i j) * C (edge k (loc i) (loc j))

/-- The map of Proposition 7.1 sends the series of edges of `K` on the ground algebra to the
series of edges `seriesOfEdges` of `K`. -/
theorem map_groundAlgHom_groundEdges (loc : ι → GroundLocation Symbol)
    (K : Matrix ι ι (PowerSeries k)) :
    map (groundAlgHom k Symbol).toRingHom (groundEdges loc K) = seriesOfEdges loc K := by
  rw [groundEdges_apply, seriesOfEdges, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_toRingHom_map_algebraMap, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    groundAlgHom_X_mul_X]

/-- The series of edges of a matrix without constant term has no constant term. -/
theorem constantCoeff_seriesOfEdges (loc : ι → GroundLocation Symbol)
    {K : Matrix ι ι (PowerSeries k)} (hK : ∀ i j, constantCoeff (K i j) = 0) :
    constantCoeff (seriesOfEdges loc K) = 0 := by
  rw [← map_groundAlgHom_groundEdges, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_groundEdges loc hK, map_zero]

/-- `log (ψ(c) e^T) = ψ(log c) + T`, for a series `c` with constant coefficient `1`, a series
`T` without constant term and a ring homomorphism `ψ` applied coefficientwise. -/
theorem seriesLog_map_mul_seriesExp {B B' : Type*} [CommRing B] [Algebra ℚ B] [CommRing B']
    [Algebra ℚ B'] (ψ : B →+* B') {c : PowerSeries B} (hc : constantCoeff c = 1)
    {T : PowerSeries B'} (hT : constantCoeff T = 0) :
    seriesLog (map ψ c * seriesExp T) = map ψ (seriesLog c) + T := by
  have hl := constantCoeff_seriesLog hc
  have h2 : constantCoeff (map ψ (seriesLog c)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hl,
      map_zero]
  have h1 : map ψ c = seriesExp (map ψ (seriesLog c)) := by
    rw [← map_seriesExp ψ hl, seriesExp_seriesLog hc]
  have h3 : constantCoeff (map ψ (seriesLog c) + T) = 0 := by rw [map_add, h2, hT, add_zero]
  rw [h1, ← seriesExp_add h2 hT, seriesLog_seriesExp h3]

/-- `log D⁻¹ = -log D`, for a series `D` with constant coefficient `1`. -/
theorem seriesLog_inv [CharZero k] {D : PowerSeries k} (hD : constantCoeff D = 1) :
    seriesLog D⁻¹ = -seriesLog D := by
  have hDi : constantCoeff D⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, hD, inv_one]
  have h1 := constantCoeff_seriesLog hD
  have h2 := constantCoeff_seriesLog hDi
  have h : seriesExp (seriesLog D⁻¹ + seriesLog D) = seriesExp 0 := by
    rw [seriesExp_add h2 h1, seriesExp_seriesLog hDi, seriesExp_seriesLog hD, seriesExp_zero,
      PowerSeries.inv_mul_cancel D (by rw [hD]; exact one_ne_zero)]
  have h3 : constantCoeff (seriesLog D⁻¹ + seriesLog D) = 0 := by rw [map_add, h2, h1, add_zero]
  have h' := congrArg seriesLog h
  rw [seriesLog_seriesExp h3, seriesLog_seriesExp (map_zero _)] at h'
  exact eq_neg_of_add_eq_zero_left h'

omit [Fintype ι] in
/-- A submatrix of `z ω` is `z` times the submatrix of `ω`. -/
theorem submatrix_X_smul_map {α β : Type*} (ω : Matrix ι ι k) (r : α → ι) (c : β → ι) :
    ((X : PowerSeries k) • ω.map C).submatrix r c =
      (X : PowerSeries k) • (ω.submatrix r c).map C :=
  rfl

variable [DecidableEq ι]

open Classical in
/-- **Theorem 7.6** (determinant and execution formula): for a series of edges `S` with matrix
`Ω`, `S_A = -log det(1 - Ω_AA) [] + ∑_{λ, λ' ∈ U_∂} Ω^∂_{λλ'} [λ⁻, λ'⁺]` with
`Ω^∂ = Ω_∂∂ + Ω_∂A (1 - Ω_AA)⁻¹ Ω_A∂`, the locations being listed without repetition. -/
theorem hide_seriesOfEdges [CharZero k] (A : Set Symbol) {loc : ι → GroundLocation Symbol}
    (hloc : Function.Injective loc) {Ω : Matrix ι ι (PowerSeries k)}
    (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    hide k A (seriesOfEdges loc Ω) =
      map (algebraMap k Alg)
          (-seriesLog (1 - Ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
            Subtype.val).det) +
        seriesOfEdges (fun i : {i // (loc i).1 ∉ A} => loc i)
          (effectiveBoundary (Ω.submatrix Subtype.val Subtype.val)
            (Ω.submatrix Subtype.val (Subtype.val : {i // (loc i).1 ∈ A} → ι))
            (Ω.submatrix Subtype.val Subtype.val) (Ω.submatrix Subtype.val Subtype.val)) := by
  have hM := constantCoeff_mul_eq_zero (N := geometric (onMatrix k A loc * Ω)) hΩ
  have hAA : ∀ i j : {i // (loc i).1 ∈ A},
      constantCoeff (Ω.submatrix Subtype.val Subtype.val i j) = 0 :=
    fun _ _ => hΩ _ _
  have hD := constantCoeff_det_one_sub _ hAA
  have hDi : constantCoeff
      ((1 - Ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι) Subtype.val).det)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hD, inv_one]
  have hbd := constantCoeff_effectiveBoundary (Ω.submatrix Subtype.val Subtype.val)
    (Ω.submatrix Subtype.val (Subtype.val : {i // (loc i).1 ∈ A} → ι))
    (Ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
      (Subtype.val : {i // (loc i).1 ∉ A} → ι))
    (Ω.submatrix Subtype.val Subtype.val) (fun _ _ => hΩ _ _) (fun _ _ => hΩ _ _)
  have hmk : (PowerSeries.mk fun n => groundEval A (locExp (groundLaplacian A)
      (coeff n (seriesExp (groundEdges loc Ω))))) =
      map (groundEval (k := k) A).toRingHom
        (coefficientwise (locExp (groundLaplacian A)) (seriesExp (groundEdges loc Ω))) := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mk, coeff_map, coeff_coefficientwise]
    rfl
  rw [hide, ← map_groundAlgHom_groundEdges, ← map_seriesExp _ (constantCoeff_groundEdges loc hΩ),
    expectation_powerSeriesMap_groundAlgHom, hmk,
    coefficientwise_locExp_seriesExp_groundEdges A hloc hΩ, map_mul,
    map_toRingHom_map_algebraMap, map_seriesExp _ (constantCoeff_groundEdges loc hM),
    map_groundEval_groundEdges,
    submatrix_eq_effectiveBoundary A loc hΩ (mul_geometric_eq_add A loc hΩ),
    det_one_sub_onMatrix_mul, map_mul, map_toRingHom_map_algebraMap,
    map_seriesExp _ (constantCoeff_groundEdges _ hbd), map_groundAlgHom_groundEdges,
    seriesLog_map_mul_seriesExp _ hDi (constantCoeff_seriesOfEdges _ hbd), seriesLog_inv hD]

/-- The execution formula for a finite series: `zα + z²u(1 - zd)⁻¹v`. -/
theorem effectiveBoundary_X_smul {B H : Type*} [Fintype H] [DecidableEq H] (a : Matrix B B k)
    (u : Matrix B H k) (v : Matrix H B k) (d : Matrix H H k) :
    effectiveBoundary ((X : PowerSeries k) • a.map C) ((X : PowerSeries k) • u.map C)
        ((X : PowerSeries k) • v.map C) ((X : PowerSeries k) • d.map C) =
      (X : PowerSeries k) • a.map C +
        (X : PowerSeries k) ^ 2 •
          (u.map C * geometric ((X : PowerSeries k) • d.map C) * v.map C) := by
  rw [effectiveBoundary, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

open Classical in
/-- **Theorem 7.6** for a finite series of edges `∑_{λ, λ'} ω_{λλ'} z [λ⁻, λ'⁺]`:
`Ω = zω` gives `-log det(1 - zω_AA)` and `Ω^∂ = zω_∂∂ + z² ω_∂A (1 - zω_AA)⁻¹ ω_A∂`. -/
theorem hide_seriesOfEdges_X_smul [CharZero k] (A : Set Symbol) {loc : ι → GroundLocation Symbol}
    (hloc : Function.Injective loc) (ω : Matrix ι ι k) :
    hide k A (seriesOfEdges loc ((X : PowerSeries k) • ω.map C)) =
      map (algebraMap k Alg)
          (-seriesLog (1 - (X : PowerSeries k) •
            (ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
              (Subtype.val : {i // (loc i).1 ∈ A} → ι)).map C).det) +
        seriesOfEdges (fun i : {i // (loc i).1 ∉ A} => loc i)
          ((X : PowerSeries k) • (ω.submatrix Subtype.val Subtype.val).map C +
            (X : PowerSeries k) ^ 2 •
              ((ω.submatrix (Subtype.val : {i // (loc i).1 ∉ A} → ι)
                  (Subtype.val : {i // (loc i).1 ∈ A} → ι)).map C *
                geometric ((X : PowerSeries k) •
                  (ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
                    (Subtype.val : {i // (loc i).1 ∈ A} → ι)).map C) *
                (ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
                  (Subtype.val : {i // (loc i).1 ∉ A} → ι)).map C)) := by
  have hΩ : ∀ i j,
      constantCoeff (((X : PowerSeries k) • ω.map C : Matrix ι ι (PowerSeries k)) i j) = 0 :=
    fun i j => by
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul]
  rw [hide_seriesOfEdges A hloc hΩ]
  simp only [submatrix_X_smul_map]
  rw [effectiveBoundary_X_smul]

open Classical in
/-- **Theorem 7.6 on the classes** of stellar resolution with infinitely many positions, through
Corollary 4.3 (ALG-029), *Completeness forgets labels*: `S_A` is `Forget` of the execution on `A`
of `ιS`, the series of edges labelled by itself, read on the algebra of stellar resolution,
relative to any requirement set `R` that contains every literal on `A`. -/
theorem map_forgetLabelsAlg_algebraExecution_seriesOfEdges [CharZero k] {Pos : Type*}
    [DecidableEq Pos] [Infinite Pos] (A : Set Symbol) {R : Set (Label Symbol)}
    (hR : ∀ a : Label Symbol, (∃ f ∈ A, a.sym = some f) → a ∈ R)
    {loc : ι → GroundLocation Symbol} (hloc : Function.Injective loc)
    {Ω : Matrix ι ι (PowerSeries k)} (hΩ : ∀ i j, constantCoeff (Ω i j) = 0) :
    PowerSeries.map (forgetLabelsAlg k Symbol).toRingHom
        (PowerSeries.map (labelledAlgEquiv k Symbol Pos :
          _ →+* LabelledConfigurationAlgebra k Symbol)
          ((labelledSystem k Symbol Pos).algebraExecution R A
            (PowerSeries.map (labelledAlgEquiv k Symbol Pos).symm.toAlgHom.toRingHom
              (PowerSeries.map (labelSelfAlg k Symbol).toRingHom (seriesOfEdges loc Ω))))) =
      map (algebraMap k Alg)
          (-seriesLog (1 - Ω.submatrix (Subtype.val : {i // (loc i).1 ∈ A} → ι)
            Subtype.val).det) +
        seriesOfEdges (fun i : {i // (loc i).1 ∉ A} => loc i)
          (effectiveBoundary (Ω.submatrix Subtype.val Subtype.val)
            (Ω.submatrix Subtype.val (Subtype.val : {i // (loc i).1 ∈ A} → ι))
            (Ω.submatrix Subtype.val Subtype.val) (Ω.submatrix Subtype.val Subtype.val)) :=
  (hide_eq_map_forgetLabelsAlg_algebraExecution (Pos := Pos) hR
    (constantCoeff_seriesOfEdges loc hΩ)).symm.trans (hide_seriesOfEdges A hloc hΩ)

end Execution
end Contraction
