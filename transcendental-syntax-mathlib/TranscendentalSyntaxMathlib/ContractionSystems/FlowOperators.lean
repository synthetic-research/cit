import TranscendentalSyntaxMathlib.ContractionSystems.OrderTwoOperators

/-!
# The flow at a value of the parameter, and the coefficients of the flow

Paper II (Algebra) at main c21fa109: the algebra behind Theorem 4.18, *Contraction flow*
(ALG-038), parts (1) and (3), and behind Corollary 4.19, *One pair at a time* (ALG-039), for any
linear operator on a commutative algebra. `ContractionFlow.lean` applies it to the contraction
operators of a linear contraction system.

* `flowAt T S`: the flow at a value of the parameter, `Φ_T(S) = log(e^T e^S)` with `e^T` applied
  coefficientwise; for the operator `D_τ` of a parameter vector `τ` with values in the field it is
  the paper's `Φ_τ(S)`.
* **Theorem 4.18(1)**: `flowAt_zero`, `Φ_0(S) = S`; `flowAt_flowAt`, `Φ_T(Φ_{T'}(S)) =
  Φ_{T + T'}(S)` for commuting locally nilpotent operators; `flowAt_smul_flowAt_smul`, the case
  of two multiples of one operator, which commute. Order two is not used.
* `seriesLog_map_coefficientwise_locExp`: **Theorem 4.18(3)** for a ring homomorphism `φ`:
  `log φ(e^T e^S) = φ Φ_T(S)`, since `φ` applied coefficientwise commutes with the logarithm;
  `coefficientwise_toLinearMap`: an algebra homomorphism applied coefficientwise is the ring
  homomorphism it induces on the series.
* `paramCoeff j F`: the coefficient of `τʲ` of a series in `z` whose coefficients are series in a
  formal parameter `τ`; for the flow `Φ_τ(S)` of `OrderTwoOperators.lean` it is `Φ^(j)` of
  Corollary 4.19. It is additive, and the coefficient of a product is a convolution
  (`paramCoeff_mul`).
* **Corollary 4.19**: `paramCoeff_zero_flow`, `Φ^(0) = S`; `OrderAtMostTwo.paramCoeff_succ_flow`,
  the recursion `(j + 1) Φ^(j+1) = T Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}`, from the flow
  equation by comparing the coefficients of `τʲ`; for a locally nilpotent `T`,
  `finite_support_coeff_paramCoeff_flow`, only finitely many `Φ^(j)` are nonzero in each degree in
  `z`, and `flowAt_eq_finsum`, `Φ_T(S) = ∑_j Φ^(j)`.
* `exists_polynomial_heatFlow` and `exists_polynomial_flow`: for a locally nilpotent `T`, the
  coefficients of `e^{τ T} e^S` and of `Φ_τ(S)` are polynomials in `τ`, as Theorem 4.18(2)
  states, and their values at `τ = 1` are `e^T e^S` and `Φ_T(S)`: the steps "a polynomial in
  `τ`, as noted before the theorem" and "its value at `τ = 1` is that of `Φ_{1_B}(S)`" of the
  proof of Corollary 4.19. The logarithm commutes with the two ring homomorphisms from the
  polynomials, into the series in `τ` and to the value at `1`.
* `LocallyNilpotent.smul`, `LocallyNilpotent.conj`, `linearEquiv_conj_mul`, `commute_conj`,
  `conj_pow_apply` and `locExp_conj`: multiples and conjugates of locally nilpotent operators, and
  the exponential of a conjugate.

The package declarations used are `fusionBracket`, `OrderAtMostTwo`,
`OrderAtMostTwo.flow_equation`, `coefficientwiseLinear`, `coe_coefficientwiseLinear`,
`paramDerivative`, `paramDerivative_apply`, `heatFlow`, `constantCoeff_heatFlow` and `flow`
(`TranscendentalSyntaxMathlib/ContractionSystems/OrderTwoOperators.lean`);
`MultiplicityOperators.coefficientwise` with `coeff_coefficientwise`,
`constantCoeff_coefficientwise`, `coefficientwise_mul` and `coefficientwise_one`, and `locExp_zero`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`,
`locExp`, `locExp_apply`, `locExp_apply_of_apply_eq_zero`, `locExp_add_of_commute`, `expSum` and
`pow_apply_eq_zero_of_le` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`); and
`seriesExp`, `seriesLog`, `constantCoeff_seriesExp`, `constantCoeff_seriesLog`,
`seriesExp_seriesLog`, `seriesLog_seriesExp` and `map_seriesLog`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators

/-! ## Multiples and conjugates of locally nilpotent operators -/

section Operators

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A multiple of a locally nilpotent operator is locally nilpotent. -/
theorem LocallyNilpotent.smul {T : Module.End k V} (hT : LocallyNilpotent T) (c : k) :
    LocallyNilpotent (c • T) := fun x => by
  obtain ⟨n, hn⟩ := hT x
  exact ⟨n, by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩

/-- The conjugate of a product is the product of the conjugates. -/
theorem linearEquiv_conj_mul (e : V ≃ₗ[k] W) (T T' : Module.End k V) :
    e.conj (T * T') = e.conj T * e.conj T' :=
  e.conj_comp T' T

/-- The conjugates of commuting operators commute. -/
theorem commute_conj {T T' : Module.End k V} (h : Commute T T') (e : V ≃ₗ[k] W) :
    Commute (e.conj T) (e.conj T') := by
  rw [Commute, SemiconjBy, ← linearEquiv_conj_mul, ← linearEquiv_conj_mul, h.eq]

/-- The powers of a conjugate are the conjugates of the powers. -/
theorem conj_pow_apply (e : V ≃ₗ[k] W) (T : Module.End k V) (n : ℕ) (x : W) :
    (e.conj T ^ n) x = e ((T ^ n) (e.symm x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      pow_succ, mul_apply_eq_comp]

/-- A conjugate of a locally nilpotent operator is locally nilpotent. -/
theorem LocallyNilpotent.conj {T : Module.End k V} (hT : LocallyNilpotent T) (e : V ≃ₗ[k] W) :
    LocallyNilpotent (e.conj T) := fun x => by
  obtain ⟨n, hn⟩ := hT (e.symm x)
  exact ⟨n, by rw [conj_pow_apply, hn, map_zero]⟩

/-- The exponential of a conjugate is the conjugate of the exponential. -/
theorem locExp_conj {T : Module.End k V} (hT : LocallyNilpotent T) (e : V ≃ₗ[k] W) :
    locExp (e.conj T) = e.conj (locExp T) := by
  ext x
  obtain ⟨n, hn⟩ := hT (e.symm x)
  rw [locExp_apply (hT.conj e) (n := n) (by rw [conj_pow_apply, hn, map_zero]),
    LinearEquiv.conj_apply_apply, locExp_apply hT hn, expSum, expSum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conj_pow_apply, map_smul]

end Operators

/-! ## The flow at a value of the parameter -/

section FlowAt

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Module k A] [Algebra ℚ A]

/-- **The flow at a value of the parameter** (Theorem 4.18, ALG-038): `Φ_T(S) = log(e^T e^S)`,
with `e^T` applied coefficientwise. For the operator `D_τ` of a parameter vector `τ` with values in
the field it is the paper's `Φ_τ(S)`. -/
noncomputable def flowAt (T : Module.End k A) (S : PowerSeries A) : PowerSeries A :=
  seriesLog (coefficientwise (locExp T) (seriesExp S))

variable {T T' : Module.End k A}

omit [Algebra ℚ A] in
/-- `e^T` keeps the constant coefficient `1` when `T` sends `1` to `0`. -/
theorem constantCoeff_coefficientwise_locExp (hT : LocallyNilpotent T) (h1 : T 1 = 0)
    {G : PowerSeries A} (hG : constantCoeff G = 1) :
    constantCoeff (coefficientwise (locExp T) G) = 1 := by
  rw [constantCoeff_coefficientwise, hG, locExp_apply_of_apply_eq_zero hT h1]

theorem constantCoeff_flowAt (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) : constantCoeff (flowAt T S) = 0 :=
  constantCoeff_seriesLog (constantCoeff_coefficientwise_locExp hT h1 (constantCoeff_seriesExp hS))

/-- `e^{Φ_T(S)} = e^T e^S`. -/
theorem seriesExp_flowAt (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) :
    seriesExp (flowAt T S) = coefficientwise (locExp T) (seriesExp S) :=
  seriesExp_seriesLog (constantCoeff_coefficientwise_locExp hT h1 (constantCoeff_seriesExp hS))

/-- **Theorem 4.18(1)** (Paper II at main c21fa109, ALG-038), the first identity: `Φ_0(S) = S`. -/
theorem flowAt_zero {S : PowerSeries A} (hS : constantCoeff S = 0) :
    flowAt (0 : Module.End k A) S = S := by
  rw [flowAt, locExp_zero, coefficientwise_one, seriesLog_seriesExp hS]

/-- **Theorem 4.18(1)** (Paper II at main c21fa109, ALG-038), the composition, for operators:
`Φ_T(Φ_{T'}(S)) = Φ_{T + T'}(S)` for commuting locally nilpotent operators `T` and `T'`, with
`T'(1) = 0`, since `e^T e^{T'} = e^{T + T'}`. Order two is not used. -/
theorem flowAt_flowAt [CharZero k] (hT : LocallyNilpotent T) (hT' : LocallyNilpotent T')
    (h1' : T' 1 = 0) (hc : Commute T T') {S : PowerSeries A} (hS : constantCoeff S = 0) :
    flowAt T (flowAt T' S) = flowAt (T + T') S := by
  rw [flowAt, seriesExp_flowAt hT' h1' hS, ← coefficientwise_mul,
    ← locExp_add_of_commute hT hT' hc]
  rfl

/-- **Theorem 4.18(1) along one operator** (Paper II at main c21fa109, ALG-038):
`Φ_{s T}(Φ_{t T}(S)) = Φ_{(s + t) T}(S)` for a locally nilpotent `T` with `T(1) = 0`, since `s T`
and `t T` commute; no commutation is assumed. -/
theorem flowAt_smul_flowAt_smul [CharZero k] (hT : LocallyNilpotent T) (h1 : T 1 = 0) (s t : k)
    {S : PowerSeries A} (hS : constantCoeff S = 0) :
    flowAt (s • T) (flowAt (t • T) S) = flowAt ((s + t) • T) S := by
  rw [flowAt_flowAt (hT.smul s) (hT.smul t) (by rw [LinearMap.smul_apply, h1, smul_zero])
    (((Commute.refl T).smul_left s).smul_right t) hS, add_smul]

/-- **Theorem 4.18(3)** (Paper II at main c21fa109, ALG-038), for a ring homomorphism `φ`:
`log φ(e^T e^S) = φ Φ_T(S)`, with `φ` applied coefficientwise, which commutes with the
logarithm. -/
theorem seriesLog_map_coefficientwise_locExp {A' : Type*} [CommRing A'] [Algebra ℚ A']
    (φ : A →+* A') (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) :
    seriesLog (map φ (coefficientwise (locExp T) (seriesExp S))) = map φ (flowAt T S) :=
  (map_seriesLog φ (constantCoeff_coefficientwise_locExp hT h1 (constantCoeff_seriesExp hS))).symm

end FlowAt

section AlgebraHomomorphisms

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- An algebra homomorphism applied coefficientwise is the ring homomorphism it induces on the
series. -/
theorem coefficientwise_toLinearMap (φ : A →ₐ[k] A) (F : PowerSeries A) :
    coefficientwise φ.toLinearMap F = map φ.toRingHom F := by
  ext n
  rw [coeff_coefficientwise, coeff_map]
  rfl

end AlgebraHomomorphisms

/-! ## The coefficients of the flow in the parameter -/

section Coefficients

variable {A : Type*} [CommRing A]

/-- The coefficient of `τʲ` of a series in `z` whose coefficients are series in a formal parameter
`τ`, read in each degree in `z`. For the flow `Φ_τ(S)` it is `Φ^(j)` of Corollary 4.19
(Paper II at main c21fa109, ALG-039). -/
noncomputable def paramCoeff (j : ℕ) (F : PowerSeries (PowerSeries A)) : PowerSeries A :=
  PowerSeries.mk fun n => coeff j (coeff n F)

@[simp] theorem coeff_paramCoeff (j n : ℕ) (F : PowerSeries (PowerSeries A)) :
    coeff n (paramCoeff j F) = coeff j (coeff n F) := by
  simp [paramCoeff]

theorem paramCoeff_add (j : ℕ) (F G : PowerSeries (PowerSeries A)) :
    paramCoeff j (F + G) = paramCoeff j F + paramCoeff j G := by
  ext n
  simp

theorem paramCoeff_sub (j : ℕ) (F G : PowerSeries (PowerSeries A)) :
    paramCoeff j (F - G) = paramCoeff j F - paramCoeff j G := by
  ext n
  simp

theorem paramCoeff_smul [Algebra ℚ A] (j : ℕ) (q : ℚ) (F : PowerSeries (PowerSeries A)) :
    paramCoeff j (q • F) = q • paramCoeff j F := by
  ext n
  simp

theorem paramCoeff_sum (j : ℕ) {ι : Type*} (s : Finset ι) (F : ι → PowerSeries (PowerSeries A)) :
    paramCoeff j (∑ i ∈ s, F i) = ∑ i ∈ s, paramCoeff j (F i) := by
  ext n
  simp [map_sum]

/-- The coefficient of `τʲ` of a product is `∑_{i + i' = j}` of the products of the coefficients
of `τⁱ` and `τ^{i'}`. -/
theorem paramCoeff_mul (j : ℕ) (F G : PowerSeries (PowerSeries A)) :
    paramCoeff j (F * G) = ∑ p ∈ antidiagonal j, paramCoeff p.1 F * paramCoeff p.2 G := by
  ext n
  rw [coeff_paramCoeff, coeff_mul, map_sum, map_sum]
  simp only [coeff_mul, coeff_paramCoeff]
  exact sum_comm

/-- The coefficient of `τ⁰` is the value at `τ = 0`. -/
theorem paramCoeff_zero (F : PowerSeries (PowerSeries A)) :
    paramCoeff 0 F = map (constantCoeff (R := A)) F := by
  ext n
  rw [coeff_paramCoeff, coeff_map, coeff_zero_eq_constantCoeff_apply]

end Coefficients

section FlowCoefficients

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Module k A]

theorem paramCoeff_coefficientwise_coefficientwiseLinear (T : Module.End k A) (j : ℕ)
    (F : PowerSeries (PowerSeries A)) :
    paramCoeff j (coefficientwise (coefficientwiseLinear T) F) =
      coefficientwise T (paramCoeff j F) := by
  ext n
  rw [coeff_paramCoeff, coeff_coefficientwise, coe_coefficientwiseLinear, coeff_coefficientwise,
    coeff_coefficientwise, coeff_paramCoeff]

theorem paramCoeff_coefficientwise_paramDerivative [Algebra ℚ A] (j : ℕ)
    (F : PowerSeries (PowerSeries A)) :
    paramCoeff j (coefficientwise paramDerivative F) = (j + 1) • paramCoeff (j + 1) F := by
  ext n
  rw [coeff_paramCoeff, coeff_coefficientwise, paramDerivative_apply, coeff_derivative, map_nsmul,
    coeff_paramCoeff, nsmul_eq_mul]
  push_cast
  ring

/-- The coefficient of `τʲ` of the bracket of `T`, applied to the coefficients in `τ`, is
`∑_{i + i' = j}` of the brackets of the coefficients. -/
theorem paramCoeff_fusionBracket (T : Module.End k A) (j : ℕ) (F G : PowerSeries (PowerSeries A)) :
    paramCoeff j (fusionBracket (coefficientwise (coefficientwiseLinear T)) F G) =
      ∑ p ∈ antidiagonal j, fusionBracket (coefficientwise T) (paramCoeff p.1 F)
        (paramCoeff p.2 G) := by
  have hsum : ∀ f : ℕ × ℕ → PowerSeries A, coefficientwise T (∑ p ∈ antidiagonal j, f p) =
      ∑ p ∈ antidiagonal j, coefficientwise T (f p) := fun f =>
    map_sum (coefficientwiseLinear T) f (antidiagonal j)
  simp only [fusionBracket, paramCoeff_sub, paramCoeff_mul,
    paramCoeff_coefficientwise_coefficientwiseLinear, hsum, ← sum_sub_distrib]

variable [Algebra ℚ A] {T : Module.End k A}

/-- **Corollary 4.19** (Paper II at main c21fa109, ALG-039), the start: `Φ^(0) = S`, for an
operator `T` with `T(1) = 0`: at `τ = 0` the flow is `log e^S`. -/
theorem paramCoeff_zero_flow (h1 : T 1 = 0) {S : PowerSeries A} (hS : constantCoeff S = 0) :
    paramCoeff 0 (flow T S) = S := by
  have hU : constantCoeff (heatFlow T (seriesExp S)) = 1 :=
    constantCoeff_heatFlow h1 (constantCoeff_seriesExp hS)
  have hG : map (constantCoeff (R := A)) (heatFlow T (seriesExp S)) = seriesExp S := by
    ext n
    rw [coeff_map, heatFlow, coeff_mk, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  rw [paramCoeff_zero, flow, map_seriesLog _ hU, hG, seriesLog_seriesExp hS]

/-- **Corollary 4.19** (Paper II at main c21fa109, ALG-039), the recursion, for an operator `T` of
order at most two: with `Φ_τ(S) = ∑_j τʲ Φ^(j)`,
`(j + 1) Φ^(j+1) = T Φ^(j) + ½ ∑_{i + i' = j} {Φ^(i), Φ^(i')}`. It is the flow equation of
Theorem 4.18(2) (`OrderAtMostTwo.flow_equation`), read at the coefficient of `τʲ`. -/
theorem OrderAtMostTwo.paramCoeff_succ_flow (h : OrderAtMostTwo T) {S : PowerSeries A}
    (hS : constantCoeff S = 0) (j : ℕ) :
    (j + 1) • paramCoeff (j + 1) (flow T S) =
      coefficientwise T (paramCoeff j (flow T S)) +
        (1 / 2 : ℚ) • ∑ p ∈ antidiagonal j,
          fusionBracket (coefficientwise T) (paramCoeff p.1 (flow T S))
            (paramCoeff p.2 (flow T S)) := by
  have e := congrArg (paramCoeff j) (h.flow_equation hS)
  rwa [paramCoeff_coefficientwise_paramDerivative, paramCoeff_add,
    paramCoeff_coefficientwise_coefficientwiseLinear, paramCoeff_smul,
    paramCoeff_fusionBracket] at e

end FlowCoefficients

/-! ## Polynomial coefficients and the value at one -/

section Polynomial

variable {k : Type*} [Field k] [CharZero k] {A : Type*} [CommRing A] [Module k A] [Algebra ℚ A]
  {T : Module.End k A}

/-- For a locally nilpotent `T`, the coefficients of `e^{τ T} G` are polynomials in `τ`, and their
values at `τ = 1` are the coefficients of `e^T G`. -/
theorem exists_polynomial_heatFlow (hT : LocallyNilpotent T) (G : PowerSeries A) :
    ∃ U : PowerSeries (Polynomial A),
      map Polynomial.coeToPowerSeries.ringHom U = heatFlow T G ∧
        map (Polynomial.evalRingHom 1) U = coefficientwise (locExp T) G := by
  choose N hN using fun n => hT (coeff n G)
  refine ⟨PowerSeries.mk fun n => ∑ j ∈ range (N n),
    Polynomial.monomial j ((1 / j.factorial : ℚ) • (T ^ j) (coeff n G)), ?_, ?_⟩
  · ext n j
    rw [coeff_map, coeff_mk, heatFlow, coeff_mk, coeff_mk,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [sum_ite_eq (range (N n)) j]
    split_ifs with hj
    · rfl
    · rw [mem_range, not_lt] at hj
      rw [pow_apply_eq_zero_of_le (hN n) hj, smul_zero]
  · ext n
    rw [coeff_map, coeff_mk, coeff_coefficientwise, map_sum, locExp_apply hT (hN n), expSum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
      ← Rat.cast_smul_eq_qsmul k]
    push_cast
    rw [one_div]

/-- For a locally nilpotent `T` with `T(1) = 0`, the coefficients of the flow `Φ_τ(S)` are
polynomials in `τ`, and their values at `τ = 1` are the coefficients of `Φ_T(S) = log(e^T e^S)`
(the proof of Corollary 4.19, ALG-039). The logarithm commutes with the inclusion of the
polynomials into the series in `τ` and with the value at `1`, both ring homomorphisms. -/
theorem exists_polynomial_flow (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) :
    ∃ V : PowerSeries (Polynomial A),
      map Polynomial.coeToPowerSeries.ringHom V = flow T S ∧
        map (Polynomial.evalRingHom 1) V = flowAt T S := by
  obtain ⟨U, hU₁, hU₂⟩ := exists_polynomial_heatFlow hT (seriesExp S)
  have hU : constantCoeff U = 1 := by
    apply Polynomial.coe_injective
    have h := congrArg constantCoeff hU₁
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_heatFlow h1 (constantCoeff_seriesExp hS)] at h
    rw [Polynomial.coe_one]
    exact h
  refine ⟨seriesLog U, ?_, ?_⟩
  · rw [map_seriesLog _ hU, hU₁]
    rfl
  · rw [map_seriesLog _ hU, hU₂]
    rfl

/-- **Corollary 4.19** (Paper II at main c21fa109, ALG-039), finiteness: for a locally nilpotent
`T` with `T(1) = 0`, in each degree in `z` only finitely many `Φ^(j)` are nonzero. -/
theorem finite_support_coeff_paramCoeff_flow (hT : LocallyNilpotent T) (h1 : T 1 = 0)
    {S : PowerSeries A} (hS : constantCoeff S = 0) (n : ℕ) :
    (Function.support fun j => coeff n (paramCoeff j (flow T S))).Finite := by
  obtain ⟨V, hV, -⟩ := exists_polynomial_flow hT h1 hS
  refine (coeff n V).support.finite_toSet.subset fun j hj => ?_
  rw [Function.mem_support, coeff_paramCoeff, ← hV, coeff_map,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at hj
  exact Polynomial.mem_support_iff.2 hj

/-- **Corollary 4.19** (Paper II at main c21fa109, ALG-039), the value at one: for a locally
nilpotent `T` with `T(1) = 0`, `Φ_T(S) = ∑_j Φ^(j)`, a finite sum in each degree in `z`
(`finite_support_coeff_paramCoeff_flow`). -/
theorem flowAt_eq_finsum (hT : LocallyNilpotent T) (h1 : T 1 = 0) {S : PowerSeries A}
    (hS : constantCoeff S = 0) :
    flowAt T S = PowerSeries.mk fun n => ∑ᶠ j, coeff n (paramCoeff j (flow T S)) := by
  obtain ⟨V, hV, hV'⟩ := exists_polynomial_flow hT h1 hS
  ext n
  have hc : ∀ j, coeff n (paramCoeff j (flow T S)) = (coeff n V).coeff j := fun j => by
    rw [coeff_paramCoeff, ← hV, coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe]
  rw [coeff_mk, finsum_congr hc, ← hV', coeff_map, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  exact (finsum_eq_sum_of_support_subset _ fun j hj => by simpa using hj).symm

end Polynomial

end Contraction
