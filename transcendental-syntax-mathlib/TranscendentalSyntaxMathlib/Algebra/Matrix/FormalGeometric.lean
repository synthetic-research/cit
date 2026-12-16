import Mathlib.RingTheory.PowerSeries.Order

/-!
# Coefficientwise finite sums of formal series

The coefficient ring need not be commutative. In particular the
geometric inverse can be formed over a matrix ring. No topology,
analytic convergence or arbitrary ring inverse is used.
-/

namespace Contraction
namespace FormalSeries

universe u
variable {R : Type u}

open PowerSeries Finset

/-- The diagonal finite sum. When the kth summand has order at least
k, this is the coefficientwise sum of the entire sequence. -/
noncomputable def localSum [Semiring R] (f : Nat → PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk (fun m => ∑ k ∈ Finset.range (m + 1), (f k).coeff m)

/-- Any sufficiently long partial sum gives the same coefficient.
The vanishing hypothesis is explicit; no convergence is assumed. -/
theorem coeff_localSum_eq_partial [Semiring R] (f : Nat → PowerSeries R)
    (hf : ∀ k m, m < k → (f k).coeff m = 0) (m N : Nat) (hN : m ≤ N) :
    (localSum f).coeff m =
      (∑ k ∈ Finset.range (N + 1), f k).coeff m := by
  rw [localSum, PowerSeries.coeff_mk, map_sum]
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro k _ hk
    apply hf k m
    have hn : ¬ k < m + 1 := fun h => hk (Finset.mem_range.mpr h)
    omega

/-- Multiplication at degree m only reads coefficients up to m.
This holds without commuting any two coefficients. -/
theorem coeff_mul_congr [Semiring R] (a b c d : PowerSeries R) (m : Nat)
    (ha : ∀ j ≤ m, a.coeff j = c.coeff j)
    (hb : ∀ j ≤ m, b.coeff j = d.coeff j) :
    (a * b).coeff m = (c * d).coeff m := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.mem_antidiagonal.mp hp
  rw [ha p.1 (by omega), hb p.2 (by omega)]

/-- A power of a series with zero constant coefficient has no
coefficients below its exponent, even over a noncommutative ring. -/
theorem coeff_pow_eq_zero_of_lt [Semiring R] (a : PowerSeries R)
    (ha : a.constantCoeff = 0) (k m : Nat) (hm : m < k) :
    (a ^ k).coeff m = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hm)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k ha)

/-- Geometric sum, defined coefficientwise instead of via a
topological summation operator. -/
noncomputable def geometric [Semiring R] (a : PowerSeries R) : PowerSeries R :=
  localSum (fun k => a ^ k)

private theorem partial_mul_one_sub [Ring R] (a : PowerSeries R) (m : Nat) :
    (∑ k ∈ Finset.range (m + 1), a ^ k) * (1 - a) = 1 - a ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private theorem one_sub_mul_partial [Ring R] (a : PowerSeries R) (m : Nat) :
    (1 - a) * (∑ k ∈ Finset.range (m + 1), a ^ k) = 1 - a ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Exact right inverse of 1-a in the formal series ring. -/
theorem geometric_mul_one_sub [Ring R] (a : PowerSeries R)
    (ha : a.constantCoeff = 0) : geometric a * (1 - a) = 1 := by
  apply PowerSeries.ext
  intro m
  calc
    (geometric a * (1 - a)).coeff m =
        ((∑ k ∈ Finset.range (m + 1), a ^ k) * (1 - a)).coeff m := by
      apply coeff_mul_congr
      · intro j hj
        exact coeff_localSum_eq_partial (fun k => a ^ k)
          (coeff_pow_eq_zero_of_lt a ha) j m hj
      · intro j _
        rfl
    _ = (1 : PowerSeries R).coeff m := by
      rw [partial_mul_one_sub, map_sub,
        coeff_pow_eq_zero_of_lt a ha (m + 1) m (Nat.lt_succ_self m), sub_zero]

/-- Exact left inverse of 1-a, with no commutativity hypothesis. -/
theorem one_sub_mul_geometric [Ring R] (a : PowerSeries R)
    (ha : a.constantCoeff = 0) : (1 - a) * geometric a = 1 := by
  apply PowerSeries.ext
  intro m
  calc
    ((1 - a) * geometric a).coeff m =
        ((1 - a) * (∑ k ∈ Finset.range (m + 1), a ^ k)).coeff m := by
      apply coeff_mul_congr
      · intro j _
        rfl
      · intro j hj
        exact coeff_localSum_eq_partial (fun k => a ^ k)
          (coeff_pow_eq_zero_of_lt a ha) j m hj
    _ = (1 : PowerSeries R).coeff m := by
      rw [one_sub_mul_partial, map_sub,
        coeff_pow_eq_zero_of_lt a ha (m + 1) m (Nat.lt_succ_self m), sub_zero]

end FormalSeries
end Contraction
