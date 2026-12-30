import Mathlib.RingTheory.PowerSeries.Log

/-!
# The exponential and the logarithm of power series

The contraction paper at a38b294d, Section 3: the exponential and the logarithm of Definition 3.3,
for power series over any commutative `ℚ`-algebra `B`.

* For a series `F` without constant term, `seriesExp F = e^F` and, for `H` with constant term `1`,
  `seriesLog H = log H`, the series `log(1 + G) = ∑ (-1)^(k+1)/k Gᵏ` at `G = H - 1`. They are
  defined by substitution into Mathlib's `PowerSeries.exp` and `PowerSeries.log`, and the paper's
  formulas, in which only `k ≤ n` contribute in degree `n`, are `coeff_seriesExp` and
  `coeff_seriesLog`.
* The exponential and the logarithm are inverse bijections between series without constant term
  and series with constant term `1` (`seriesLog_seriesExp`, `seriesExp_seriesLog`), with
  `e^(F + G) = e^F e^G` (`seriesExp_add`), and they commute with every ring homomorphism applied
  coefficientwise (`map_seriesExp`, `map_seriesLog`).
* For a series `c` with constant coefficient `1` and a series `T` without constant term,
  `log (ψ(c) e^T) = ψ(log c) + T` for a ring homomorphism `ψ` applied coefficientwise
  (`seriesLog_map_mul_seriesExp`) and, over a field of characteristic zero, `log c⁻¹ = -log c`
  (`seriesLog_inv`); an algebra map applied coefficientwise fixes the series of scalars
  (`map_toRingHom_map_algebraMap`).
* `(e^F)' = e^F F'` (`derivative_seriesExp`), the derivative commutes with every ring
  homomorphism applied coefficientwise (`derivative_map`), and a causal differential equation
  `G' = L(G)`, in which the coefficient of degree `n` of `L(G)` depends only on those of `G` of
  degree at most `n`, has at most one solution with a given constant coefficient
  (`eq_of_derivative_eq_of_causal`). These two are tools for a Lean proof of Theorem 7.6 of Paper
  II at main 34894defa (ALG-099) on the ground algebra, other than the paper's proof through
  Lemma 7.7.

The series of configurations of `Lists/ConfigurationAlgebra/Series.lean` are series over such an
algebra.
-/

namespace Contraction

open PowerSeries

/-! ## The exponential and the logarithm -/

section Exp

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- `e^F` for a series `F` without constant term (Definition 3.3). -/
noncomputable def seriesExp (F : PowerSeries B) : PowerSeries B := (exp B).subst F

/-- `log H` for a series `H` with constant term `1`: the series `log(1 + G)` of Definition 3.3 at
`G = H - 1`. -/
noncomputable def seriesLog (H : PowerSeries B) : PowerSeries B := (log B).subst (H - 1)

omit [Algebra ℚ B] in
theorem hasSubst_of_constantCoeff {F : PowerSeries B} (hF : constantCoeff F = 0) : HasSubst F :=
  HasSubst.of_constantCoeff_zero' hF

omit [Algebra ℚ B] in
/-- A power of a series without constant term has no coefficient below its exponent. -/
theorem coeff_pow_eq_zero_of_lt {F : PowerSeries B} (hF : constantCoeff F = 0) {n d : ℕ}
    (h : n < d) : coeff n (F ^ d) = 0 := by
  obtain ⟨G, rfl⟩ := X_dvd_iff.2 hF
  rw [mul_pow, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

omit [Algebra ℚ B] in
private theorem coeff_subst_eq_sum {f F : PowerSeries B} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (f.subst F) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (F ^ d) := by
  rw [coeff_subst' (hasSubst_of_constantCoeff hF),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
    by_contra h
    exact hd (by rw [coeff_pow_eq_zero_of_lt hF (by omega), smul_zero])

/-- **Definition 3.3**: in degree `n`, `e^F = ∑_{k ≤ n} Fᵏ / k!`. -/
theorem coeff_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (seriesExp F) =
      ∑ j ∈ Finset.range (n + 1), algebraMap ℚ B (1 / j.factorial) * coeff n (F ^ j) := by
  rw [seriesExp, coeff_subst_eq_sum hF]
  simp

/-- **Definition 3.3**: in degree `n`, `log(1 + G) = ∑_{1 ≤ k ≤ n} (-1)^(k+1) Gᵏ / k`. -/
theorem coeff_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) (n : ℕ) :
    coeff n (seriesLog H) =
      ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then 0 else algebraMap ℚ B ((-1) ^ (j + 1) / j)) * coeff n ((H - 1) ^ j) := by
  rw [seriesLog, coeff_subst_eq_sum (by simp [hH])]
  simp

omit [Algebra ℚ B] in
theorem subst_one {F : PowerSeries B} (hF : constantCoeff F = 0) :
    (1 : PowerSeries B).subst F = 1 := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff hF), map_one]

theorem constantCoeff_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    constantCoeff (seriesExp F) = 1 := by
  rw [seriesExp, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hF]
  simp

theorem constantCoeff_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) :
    constantCoeff (seriesLog H) = 0 := by
  rw [seriesLog, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum (by simp [hH])]
  simp

@[simp] theorem seriesExp_zero : seriesExp (0 : PowerSeries B) = 1 := by
  ext n
  rw [coeff_seriesExp (map_zero _)]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      rcases j with _ | j <;> simp

/-- The logarithm undoes the exponential. -/
theorem seriesLog_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    seriesLog (seriesExp F) = F := by
  have hF' := hasSubst_of_constantCoeff hF
  have h : seriesExp F - 1 = (exp B - 1).subst F := by
    rw [subst_sub hF', subst_one hF, seriesExp]
  rw [seriesLog, h, ← subst_comp_subst_apply HasSubst.exp_sub_one hF', subst_log_exp_sub_one,
    subst_X hF']

/-- The exponential undoes the logarithm. -/
theorem seriesExp_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) :
    seriesExp (seriesLog H) = H := by
  have hH' : HasSubst (H - 1) := hasSubst_of_constantCoeff (by simp [hH])
  rw [seriesExp, seriesLog, ← subst_comp_subst_apply HasSubst.log hH', subst_exp_log,
    subst_add hH', subst_one (by simp [hH]), subst_X hH', add_sub_cancel]

/-- The exponential is determined by its derivative: `(e^F)' = e^F F'`. -/
theorem derivative_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    d⁄dX (seriesExp F) = seriesExp F * d⁄dX F := by
  rw [seriesExp, derivative_subst (hasSubst_of_constantCoeff hF), derivative_exp]

/-- **`e^(F + G) = e^F e^G`** for series without constant term. -/
theorem seriesExp_add {F G : PowerSeries B} (hF : constantCoeff F = 0)
    (hG : constantCoeff G = 0) : seriesExp (F + G) = seriesExp F * seriesExp G := by
  have : HasUniqueDiv B := .of_module_rat B
  have hFG : constantCoeff (F + G) = 0 := by simp [hF, hG]
  set V := seriesExp F * seriesExp G
  have hV : constantCoeff V = 1 := by
    simp [V, constantCoeff_seriesExp hF, constantCoeff_seriesExp hG]
  have : Invertible V := (isUnit_iff_constantCoeff.2 (by simp [hV])).invertible
  have hV' : d⁄dX V = V * (d⁄dX F + d⁄dX G) := by
    simp only [V, Derivation.leibniz, derivative_seriesExp hF, derivative_seriesExp hG,
      smul_eq_mul]
    ring
  have hU' : d⁄dX (seriesExp (F + G)) = seriesExp (F + G) * (d⁄dX F + d⁄dX G) := by
    rw [derivative_seriesExp hFG, map_add]
  have key : seriesExp (F + G) * ⅟V = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_invOf, hU', hV', derivative_one, smul_eq_mul,
        smul_eq_mul]
      have : V * ⅟V = 1 := mul_invOf_self V
      linear_combination (-(seriesExp (F + G) * (d⁄dX F + d⁄dX G) * ⅟V)) * this
    · have h₁ := congrArg constantCoeff (mul_invOf_self V)
      rw [map_mul, hV, one_mul, map_one] at h₁
      rw [map_mul, h₁, map_one, constantCoeff_seriesExp hFG, mul_one]
  calc seriesExp (F + G) = seriesExp (F + G) * ⅟V * V := by rw [mul_assoc, invOf_mul_self, mul_one]
    _ = V := by rw [key, one_mul]

/-- `e^(∑ Fᵢ) = ∏ e^Fᵢ` for finitely many series without constant term. -/
theorem seriesExp_sum {ι : Type*} (s : Finset ι) {F : ι → PowerSeries B}
    (hF : ∀ i ∈ s, constantCoeff (F i) = 0) :
    seriesExp (∑ i ∈ s, F i) = ∏ i ∈ s, seriesExp (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      seriesExp_add (hF a (Finset.mem_insert_self a s))
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- The exponential commutes with ring homomorphisms applied coefficientwise. -/
theorem map_seriesExp {B' : Type*} [CommRing B'] [Algebra ℚ B'] (φ : B →+* B')
    {F : PowerSeries B} (hF : constantCoeff F = 0) :
    map φ (seriesExp F) = seriesExp (map φ F) := by
  have h := map_subst (hasSubst_of_constantCoeff hF) (h := φ) (exp B)
  change map φ (seriesExp F) = (map φ (exp B)).subst (map φ F) at h
  rw [h, map_exp]
  rfl

/-- The logarithm commutes with ring homomorphisms applied coefficientwise. -/
theorem map_seriesLog {B' : Type*} [CommRing B'] [Algebra ℚ B'] (φ : B →+* B')
    {H : PowerSeries B} (hH : constantCoeff H = 1) :
    map φ (seriesLog H) = seriesLog (map φ H) := by
  have h := map_subst (hasSubst_of_constantCoeff (by simp [hH] : constantCoeff (H - 1) = 0))
    (h := φ) (log B)
  change map φ (seriesLog H) = (map φ (log B)).subst (map φ (H - 1)) at h
  rw [h, map_log, map_sub, map_one]
  rfl

/-- `log (ψ(c) e^T) = ψ(log c) + T`, for a series `c` with constant coefficient `1`, a series
`T` without constant term and a ring homomorphism `ψ` applied coefficientwise. -/
theorem seriesLog_map_mul_seriesExp {B' : Type*} [CommRing B'] [Algebra ℚ B'] (ψ : B →+* B')
    {c : PowerSeries B} (hc : constantCoeff c = 1) {T : PowerSeries B'}
    (hT : constantCoeff T = 0) :
    seriesLog (map ψ c * seriesExp T) = map ψ (seriesLog c) + T := by
  have hl := constantCoeff_seriesLog hc
  have h2 : constantCoeff (map ψ (seriesLog c)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hl,
      map_zero]
  have h1 : map ψ c = seriesExp (map ψ (seriesLog c)) := by
    rw [← map_seriesExp ψ hl, seriesExp_seriesLog hc]
  have h3 : constantCoeff (map ψ (seriesLog c) + T) = 0 := by rw [map_add, h2, hT, add_zero]
  rw [h1, ← seriesExp_add h2 hT, seriesLog_seriesExp h3]

end Exp

section Field

variable {k : Type*} [Field k] [CharZero k]

/-- `log D⁻¹ = -log D`, for a series `D` with constant coefficient `1`, over a field of
characteristic zero. -/
theorem seriesLog_inv {D : PowerSeries k} (hD : constantCoeff D = 1) :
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

end Field

/-- An algebra map applied coefficientwise fixes the series of scalars. -/
theorem map_toRingHom_map_algebraMap {k B B' : Type*} [CommSemiring k] [Semiring B]
    [Semiring B'] [Algebra k B] [Algebra k B'] (φ : B →ₐ[k] B') (c : PowerSeries k) :
    map φ.toRingHom (map (algebraMap k B) c) = map (algebraMap k B') c := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_map, coeff_map, coeff_map]
  exact φ.commutes _

/-! ## Differential equations -/

section Derivative

/-- The derivative commutes with ring homomorphisms applied coefficientwise. -/
theorem derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : PowerSeries R) : d⁄dX (map φ f) = map φ (d⁄dX f) := by
  ext n
  simp only [coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- **Uniqueness for a causal differential equation.** Two series `G` and `H` with the same
constant coefficient whose derivatives are their images under `L` are equal, when the coefficient
of degree `n` of `L G` and `L H` agree as soon as those of `G` and `H` of degree at most `n` do. -/
theorem eq_of_derivative_eq_of_causal {G H : PowerSeries B} {L : PowerSeries B → PowerSeries B}
    (hL : ∀ n, (∀ m ≤ n, coeff m G = coeff m H) → coeff n (L G) = coeff n (L H))
    (hG : d⁄dX G = L G) (hH : d⁄dX H = L H)
    (h0 : constantCoeff G = constantCoeff H) : G = H := by
  have key : ∀ n, ∀ m ≤ n, coeff m G = coeff m H := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rw [Nat.le_zero.1 hm, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        h0]
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hm | rfl
      · exact ih m (Nat.lt_succ_iff.1 hm)
      · have h1 : coeff n (d⁄dX G) = coeff n (d⁄dX H) := by
          rw [hG, hH]
          exact hL n ih
        rw [coeff_derivative, coeff_derivative] at h1
        have hu : IsUnit ((n : B) + 1) := by
          simpa using (Nat.cast_add_one_ne_zero n : ((n : ℚ) + 1) ≠ 0).isUnit.map
            (algebraMap ℚ B)
        exact hu.mul_left_inj.1 h1
  ext n
  exact key n n le_rfl

end Derivative

end Contraction
