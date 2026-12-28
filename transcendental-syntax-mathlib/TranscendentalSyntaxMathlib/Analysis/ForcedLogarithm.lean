import TranscendentalSyntaxMathlib.Analysis.PrimitiveWords
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over primitive words up to rotation, and the logarithm they force

The last step of the proof of Paper II (Algebra) at main c21fa109, Proposition 7.19 (ALG-111),
*The determinant is forced*, and, in place of a bound through `sup_{t ≤ y} |g(t)| / t`, of the
second proof of Corollary 7.26 (ALG-122), *Measurements of any sign*, in Appendix A.5: on `k`
edges of weight `x / k`, merging gives `m(x) = ∑_{n ≥ 1} M_k(n) m((x / k) ^ n)`, and Tannery's
theorem passes the limit `k → ∞` under the sum (`Words.eq_neg_log_smul`). The limit of the term
of `n` uses `n M_k(n) / k ^ n → 1` (`Words.tendsto_cycleCount_ratio`), from the bounds
`k ^ n - n k ^ (n / 2) ≤ n M_k(n) ≤ k ^ n` of the proof of Proposition 7.19.

The identity of merging is a sum over the primitive words up to rotation; regrouped by length
(`Words.tsum_by_length` in `[0, ∞]`, `Words.hasSum_by_length` in a Banach space), the term of
`n` is `M_k(n)` times the measurement of the common weight, and regrouped by letter counts
(`Words.hasSum_by_letterCounts`) the term of `(i, j)` is `L(i, j) m(a ^ i b ^ j)`, as in the
proof of Proposition 7.19 and the second proof of Corollary 7.26.

Uses `Words.PrimitiveCycle`, `Words.cycleCount`, `Words.binaryCycleCount`,
`Words.letterCounts`, the fibre cardinalities `Words.natCard_length_fibre` and
`Words.natCard_letterCounts_fibre`, `Words.cycleCount_zero`, `Words.mul_cycleCount_le` and
`Words.pow_le_mul_cycleCount_add` of this folder, and Mathlib's `HasSum.tsum_fiberwise`,
`tendsto_tsum_of_dominated_convergence` (Tannery's theorem) and
`Real.hasSum_pow_div_log_of_abs_lt_one`. No declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology
open scoped ENNReal

/-! ## Regrouping the sums over primitive words up to rotation -/

theorem tsum_const_of_finite {β E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Finite β]
    (c : E) : ∑' _ : β, c = Nat.card β • c := by
  have := Fintype.ofFinite β
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Regrouping a sum in `[0, ∞]` over the primitive words up to rotation by their length. -/
theorem tsum_by_length (k : ℕ) (F : ℕ → ℝ≥0∞) :
    ∑' c : PrimitiveCycle (Fin k), F c.1.length = ∑' n, (cycleCount k n : ℝ≥0∞) * F n := by
  rw [← tsum_fiberwise (fun c : PrimitiveCycle (Fin k) => F c.1.length) (fun c => c.1.length)]
  refine tsum_congr fun n => ?_
  have hF : ∀ b : ((fun c : PrimitiveCycle (Fin k) => c.1.length) ⁻¹' {n}),
      F b.1.1.length = F n := fun b => by rw [show b.1.1.length = n from b.2]
  rw [tsum_congr hF, ENNReal.tsum_const, ENat.card_eq_coe_natCard, natCard_length_fibre]
  simp

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Regrouping a sum over the primitive words up to rotation by their length. -/
theorem hasSum_by_length {k : ℕ} {F : ℕ → E} {s : E}
    (h : HasSum (fun c : PrimitiveCycle (Fin k) => F c.1.length) s) :
    HasSum (fun n => (cycleCount k n : ℝ) • F n) s := by
  convert h.tsum_fiberwise (fun c => c.1.length) using 1
  funext n
  have hF : ∀ b : ((fun c : PrimitiveCycle (Fin k) => c.1.length) ⁻¹' {n}),
      F b.1.1.length = F n := fun b => by rw [show b.1.1.length = n from b.2]
  rw [tsum_congr hF, tsum_const_of_finite, natCard_length_fibre, Nat.cast_smul_eq_nsmul]

/-- Regrouping a sum over the primitive binary words up to rotation by their letter counts. -/
theorem hasSum_by_letterCounts {F : ℕ × ℕ → E} {s : E}
    (h : HasSum (fun c : PrimitiveCycle (Fin 2) => F (letterCounts c.1)) s) :
    HasSum (fun p : ℕ × ℕ => (binaryCycleCount p.1 p.2 : ℝ) • F p) s := by
  convert h.tsum_fiberwise (fun c => letterCounts c.1) using 1
  funext p
  have hF : ∀ b : ((fun c : PrimitiveCycle (Fin 2) => letterCounts c.1) ⁻¹' {p}),
      F (letterCounts b.1.1) = F p := fun b => by rw [show letterCounts b.1.1 = p from b.2]
  rw [tsum_congr hF, tsum_const_of_finite, natCard_letterCounts_fibre, Nat.cast_smul_eq_nsmul]

end Banach

/-! ## The limit of `k` edges of equal weight -/

/-- `n M_k(n) / k ^ n → 1` as `k → ∞`. -/
theorem tendsto_cycleCount_ratio {n : ℕ} (hn : 0 < n) :
    Tendsto (fun k : ℕ => ((n * cycleCount k n : ℕ) : ℝ) / (k : ℝ) ^ n) atTop (𝓝 1) := by
  have hup : ∀ k : ℕ, 0 < k → ((n * cycleCount k n : ℕ) : ℝ) / (k : ℝ) ^ n ≤ 1 := by
    intro k hk
    have hk' : (0 : ℝ) < (k : ℝ) ^ n := by positivity
    rw [div_le_one hk']
    exact_mod_cast mul_cycleCount_le k n
  have hlow : ∀ k : ℕ, 0 < k →
      1 - (n : ℝ) / k ≤ ((n * cycleCount k n : ℕ) : ℝ) / (k : ℝ) ^ n := by
    intro k hk
    have h1 := pow_le_mul_cycleCount_add k hn
    have h2 : k ^ (n / 2) ≤ k ^ (n - 1) := Nat.pow_le_pow_right hk (by omega)
    have h3 : k ^ n ≤ n * cycleCount k n + n * k ^ (n - 1) :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n h2) _)
    have h3' : (k : ℝ) ^ n ≤ ((n * cycleCount k n : ℕ) : ℝ) + n * (k : ℝ) ^ (n - 1) := by
      exact_mod_cast h3
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn : (k : ℝ) ^ n = k * (k : ℝ) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [le_div_iff₀ (by positivity)]
    have : (1 - (n : ℝ) / k) * (k : ℝ) ^ n = (k : ℝ) ^ n - n * (k : ℝ) ^ (n - 1) := by
      rw [hkn]; field_simp
    rw [this]
    linarith
  have hlim : Tendsto (fun k : ℕ => 1 - (n : ℝ) / k) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk using hlow k hk
  · filter_upwards [eventually_gt_atTop 0] with k hk using hup k hk

/-- The series `∑_{n ≥ 1} x ^ n / n` of `-log (1 - x)`, indexed from `0`, where the term of `0`
is `1 / 0 = 0`. -/
theorem hasSum_pow_div_nat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ n / n) (-Real.log (1 - x)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [← hasSum_nat_add_iff' 1]
  simpa [Nat.cast_add_one] using h

/-- The logarithm, the last step of the proof of Paper II (Algebra) at main c21fa109,
Proposition 7.19 (ALG-111), and, in place of a bound through `sup_{t ≤ y} |g(t)| / t`, of the
second proof of Corollary 7.26 (ALG-122): Tannery's theorem passes the limit `k → ∞` under the
sum of the identity of `k` edges of weight `x / k`. Here `m` has values in a real Banach space,
the identity is assumed only for infinitely many `k`, and the bound and the derivative at `0`
only near `0`. -/
theorem eq_neg_log_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℝ → E) {v : E} {K x₁ : ℝ} (hx₁ : 0 < x₁)
    (hbound : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y)
    (hderiv : Tendsto (fun y => y⁻¹ • m y) (𝓝[>] 0) (𝓝 v))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hk : ∃ᶠ k : ℕ in atTop,
      HasSum (fun n => (cycleCount k n : ℝ) • m ((x / k) ^ n)) (m x)) :
    m x = (-Real.log (1 - x)) • v := by
  set S := {k : ℕ | HasSum (fun n => (cycleCount k n : ℝ) • m ((x / k) ^ n)) (m x)} with hS
  have hne : (atTop ⊓ 𝓟 S).NeBot := Filter.frequently_iff_neBot.mp hk
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hbound x₁ hx₁ le_rfl)
    exact nonneg_of_mul_nonneg_left this hx₁
  have hlog := hasSum_pow_div_nat hx0.le hx1
  set f : ℕ → ℕ → E := fun k n => (cycleCount k n : ℝ) • m ((x / k) ^ n) with hf
  set g : ℕ → E := fun n => (x ^ n / n) • v with hg
  have hlim : ∀ n, Tendsto (fun k => f k n) (atTop ⊓ 𝓟 S) (𝓝 (g n)) := by
    intro n
    apply Tendsto.mono_left _ inf_le_left
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, g, cycleCount_zero]
    have h1 : Tendsto (fun k : ℕ => (cycleCount k n : ℝ) * (x / k) ^ n) atTop
        (𝓝 (x ^ n / n)) := by
      have := (tendsto_cycleCount_ratio hn).mul_const (x ^ n / n)
      rw [one_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      rw [div_pow]
      field_simp
    have h2 : Tendsto (fun k : ℕ => (x / k) ^ n) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have := (tendsto_const_div_atTop_nhds_zero_nat x).pow n
        simpa [zero_pow hn.ne'] using this
      · filter_upwards [eventually_gt_atTop 0] with k hk
        exact pow_pos (div_pos hx0 (by exact_mod_cast hk)) n
    have h3 := h1.smul (hderiv.comp h2)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hy : (x / k) ^ n ≠ 0 := pow_ne_zero _ (div_pos hx0 hk').ne'
    simp only [f, Function.comp_apply]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hdom : ∀ᶠ k in atTop ⊓ 𝓟 S, ∀ n, ‖f k n‖ ≤ K * (x ^ n / n) := by
    apply Eventually.filter_mono inf_le_left
    obtain ⟨N, hN⟩ := exists_nat_gt (x / x₁)
    filter_upwards [eventually_ge_atTop (N + 1)] with k hk n
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hNk : (N : ℝ) < k := by exact_mod_cast (by omega : N < k)
    have hxk : x / k ≤ x₁ := by
      rw [div_le_iff₀ hk0]
      have := (div_lt_iff₀ hx₁).mp (hN.trans hNk)
      linarith
    have hxk1 : x / k ≤ 1 := by
      rw [div_le_one hk0]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, cycleCount_zero]
    have hy0 : 0 < (x / k) ^ n := pow_pos (div_pos hx0 hk0) n
    have hy1 : (x / k) ^ n ≤ x₁ :=
      (pow_le_of_le_one (div_nonneg hx0.le hk0.le) hxk1 hn.ne').trans hxk
    have hM : (n : ℝ) * cycleCount k n ≤ (k : ℝ) ^ n := by
      exact_mod_cast mul_cycleCount_le k n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc ‖f k n‖ = cycleCount k n * ‖m ((x / k) ^ n)‖ := by
          simp [f, norm_smul]
      _ ≤ cycleCount k n * (K * (x / k) ^ n) := by
          gcongr; exact hbound _ hy0 hy1
      _ = K * ((n * cycleCount k n) * (x ^ n / (k ^ n * n))) := by
          rw [div_pow]; field_simp
      _ ≤ K * ((k : ℝ) ^ n * (x ^ n / (k ^ n * n))) := by
          gcongr
      _ = K * (x ^ n / n) := by
          field_simp
  have hsum : Summable (fun n : ℕ => K * (x ^ n / n)) := hlog.summable.mul_left K
  have hT := tendsto_tsum_of_dominated_convergence hsum hlim hdom
  have hev : ∀ᶠ k in atTop ⊓ 𝓟 S, ∑' n, f k n = m x := by
    have : ∀ᶠ k in atTop ⊓ 𝓟 S, k ∈ S := mem_inf_of_right (mem_principal_self S)
    filter_upwards [this] with k hk
    exact hk.tsum_eq
  have hT' : Tendsto (fun _ : ℕ => m x) (atTop ⊓ 𝓟 S) (𝓝 (∑' n, g n)) := hT.congr' hev
  rw [tendsto_nhds_unique tendsto_const_nhds hT']
  exact (hlog.smul_const v).tsum_eq

end Words
end Contraction
