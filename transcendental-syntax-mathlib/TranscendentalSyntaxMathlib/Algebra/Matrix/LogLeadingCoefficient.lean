import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet

/-!
# Leading differences of normalized formal logarithms

The logarithm preserves the first differing coefficient of two
positive-order arguments. The result is coefficientwise, and requires
no field structure or valuation on the coefficient algebra.
-/

namespace Contraction
namespace FormalSeries

universe u
variable {R : Type u} [CommRing R]

/-- Powers preserve agreement on a finite initial coefficient segment. -/
theorem coeff_pow_congr_below (a b : PowerSeries R) (m : Nat)
    (h : ∀ j < m, a.coeff j = b.coeff j) (k : Nat) :
    ∀ j < m, (a ^ k).coeff j = (b ^ k).coeff j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    apply coeff_mul_congr
    · intro d hd
      exact ih d (lt_of_le_of_lt hd hj)
    · intro d hd
      exact h d (lt_of_le_of_lt hd hj)

/-- At the first possible differing degree, every nonlinear power
still agrees: the two end terms vanish by positive order. -/
theorem coeff_pow_succ_succ_eq (a b : PowerSeries R) (m k : Nat)
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0)
    (h : ∀ j < m, a.coeff j = b.coeff j) :
    (a ^ (k + 2)).coeff m = (b ^ (k + 2)).coeff m := by
  have ha0 : a.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha]
  have hb0 : b.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hb]
  have hpa : (a ^ (k + 1)).coeff 0 = 0 :=
    coeff_pow_eq_zero_of_lt a ha (k + 1) 0 (by omega)
  have hpb : (b ^ (k + 1)).coeff 0 = 0 :=
    coeff_pow_eq_zero_of_lt b hb (k + 1) 0 (by omega)
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ a (k + 1), pow_succ b (k + 1),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · rw [h1, hpa, hpb, zero_mul, zero_mul]
  by_cases h2 : p.2 = 0
  · rw [h2, ha0, hb0, mul_zero, mul_zero]
  rw [coeff_pow_congr_below a b m h (k + 1) p.1 (by omega),
    h p.2 (by omega)]

variable [Algebra ℚ R]

/-- The first possible difference of the two logarithms is precisely
the first possible difference of their arguments. -/
theorem coeff_negLogOneSub_sub_eq (a b : PowerSeries R) (m : Nat)
    (hm : 0 < m) (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0)
    (h : ∀ j < m, a.coeff j = b.coeff j) :
    (MatrixSeries.negLogOneSub a).coeff m -
      (MatrixSeries.negLogOneSub b).coeff m = a.coeff m - b.coeff m := by
  rw [MatrixSeries.coeff_negLogOneSub, MatrixSeries.coeff_negLogOneSub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => exact (hk rfl).elim
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false]
        rw [coeff_pow_succ_succ_eq a b m k ha hb h, sub_self]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

end FormalSeries
end Contraction
