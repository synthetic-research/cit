import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Analytic lemmas for harmonic trace convergence

The scalar analytic problem is independent of the interaction calculus.
The geometric mean detects repeated eigenvalues without assuming
aperiodicity, and the geometric majorant handles convergence.
-/

namespace Contraction
namespace CyclicWord
namespace Spectral

open Filter

universe u
variable {J : Type u}
open scoped Topology ENNReal

/-- A geometric average of a complex number in the closed unit disk
other than one vanishes, including unit-modulus roots of unity. -/
theorem geometric_average_tendsto_zero (q : ℂ) (hq : ‖q‖ ≤ 1) (hne : q ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, q ^ i) / (N : ℂ))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖q - 1‖))
  intro N
  rw [norm_div, Complex.norm_natCast, geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖q ^ N - 1‖ ≤ ‖q ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖q‖ ^ N + 1 := by rw [norm_pow, norm_one]
    _ ≤ 2 := by
      have hpow : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
      linarith

/-- A finite family of eigenvalues strictly inside the unit disk
has an absolutely finite harmonic power sum. Multiplicities are
represented by the finite index type rather than by a set of values. -/
theorem harmonic_powerSum_finite [Fintype J] (lam : J → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ j, ‖lam j‖ ≤ r) :
    (∑' n : ℕ, ENNReal.ofReal (‖∑ j, lam j ^ n‖ / (n : ℝ))) < ⊤ := by
  classical
  have hgeom : Summable (fun n : ℕ => (Fintype.card J : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hgeom.tsum_ofReal_lt_top
  intro n
  apply ENNReal.ofReal_le_ofReal
  cases n with
  | zero => simp
  | succ n =>
    have hnorm : ‖∑ j, lam j ^ (n + 1)‖ ≤ (Fintype.card J : ℝ) * r ^ (n + 1) := by
      calc
        ‖∑ j, lam j ^ (n + 1)‖ ≤ ∑ j, ‖lam j ^ (n + 1)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j : J, r ^ (n + 1) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hr j) _
        _ = _ := by simp [nsmul_eq_mul]
    have hpos : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_self (norm_nonneg _) hpos).trans hnorm

/-- Finite nonnegative extended harmonic mass gives real summability
of the harmonic coefficients. Degree zero is totalized division. -/
theorem harmonic_summable_of_finite (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : (∑' n : ℕ, ENNReal.ofReal (a n / (n : ℝ))) < ⊤) :
    Summable (fun n : ℕ => a n / (n : ℝ)) := by
  have hs := (ENNReal.hasSum_toReal h.ne).summable
  simpa only [ENNReal.toReal_ofReal (div_nonneg (ha _) (Nat.cast_nonneg _))] using hs

/-- Nonnegative harmonic summability forces the ordinary arithmetic
averages to vanish. A fixed finite prefix contributes O(1/N); the
remaining average is bounded by a tail of the harmonic series.
No monotonicity or pointwise convergence of a itself is assumed. -/
theorem average_tendsto_zero_of_harmonic_summable (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : Summable (fun n : ℕ => a n / (n : ℝ))) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, a i) / (N : ℝ))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n => a n / (n : ℝ)
  have hg (n : ℕ) : 0 ≤ g n := div_nonneg (ha n) (Nat.cast_nonneg n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (fun k : ℕ => ∑' i : ℕ, g (i + k)) atTop (𝓝 0) :=
    tendsto_sum_nat_add g
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (by linarith)
  let K := k + 1
  have hK : 0 < K := Nat.succ_pos k
  have htail : (∑' i : ℕ, g (i + K)) < ε / 2 := by
    have hh := hk K (Nat.le_succ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun i => hg (i + K))] at hh
    exact hh
  let C : ℝ := ∑ i ∈ Finset.range K, a i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => ha i
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp
    (tendsto_const_div_atTop_nhds_zero_nat C)) (ε / 2) (by linarith)
  refine ⟨max K L, fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  have hprefix : C / (N : ℝ) < ε / 2 := by
    have hh := hL N hLN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (Nat.cast_nonneg N))] at hh
    exact hh
  have hsplit : (∑ i ∈ Finset.range N, a i) =
      C + ∑ i ∈ Finset.range (N - K), a (K + i) := by
    calc
      _ = ∑ i ∈ Finset.range (K + (N - K)), a i := by rw [Nat.add_sub_of_le hKN]
      _ = _ := Finset.sum_range_add a K (N - K)
  have hshift : Summable (fun i : ℕ => g (i + K)) :=
    (summable_nat_add_iff K).2 hs
  have hrest : (∑ i ∈ Finset.range (N - K), a (K + i)) / (N : ℝ) ≤
      ∑' i : ℕ, g (i + K) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    calc
      _ ≤ ∑ i ∈ Finset.range (N - K), g (i + K) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiN : i + K ≤ N := by
          have hi' := Finset.mem_range.mp hi
          omega
        have hip : 0 < i + K := by omega
        change a (K + i) / (N : ℝ) ≤ a (i + K) / (↑(i + K) : ℝ)
        rw [Nat.add_comm K i]
        exact div_le_div_of_nonneg_left (ha _) (by exact_mod_cast hip) (by exact_mod_cast hiN)
      _ ≤ _ := hshift.sum_le_tsum _ (fun i _ => hg (i + K))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => ha i) (Nat.cast_nonneg N))]
  rw [hsplit, add_div]
  linarith

end Spectral
end CyclicWord
end Contraction
