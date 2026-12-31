import TranscendentalSyntaxMathlib.Algebra.Matrix.HarmonicTrace
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# Nonnegative matrices: the log-determinant, the test and a rational decision

Lemma A.5 (LOG-120), "Nonnegative matrices", of Paper III (Logic) at main e351704d, and the
matrix half of Theorem 5.6 (RES-049), "Finiteness", of Paper IV (Resources). For a real square
matrix `Ω` indexed by a finite set, `c(Ω) := Σ_{k≥1} tr(Ωᵏ)/k`, and the eigenvalues of `Ω`
read as the spectrum of `Ω` taken complex:
* `hasSum_trace_pow_div`: if every eigenvalue has modulus less than `1`, then `det(1 - Ω) > 0`
  and `c(Ω) = -log det(1 - Ω)`. Over the eigenvalues `λ_j`, with multiplicities, of
  `exists_matrix_powerTrace_spectrum_family`, `tr(Ωᵏ) = Σ_j λ_jᵏ` and
  `det(1 - Ω) = Π_j (1 - λ_j)`, and `Σ_{k≥1} λᵏ/k = -Log(1 - λ)` with the principal logarithm;
* `summable_pow_of_spectralRadius_lt_one`: then `Σ_k Ωᵏ` converges, by Gelfand's formula for
  the operator norm of `Ω` taken complex;
* `inverse_nonneg_of_spectralRadius_lt_one`: with nonnegative entries, `1 - Ω` is then
  invertible, `(1 - Ω)⁻¹ = Σ_k Ωᵏ` has no negative entry, and `ψ := (1 - Ω)⁻¹ 𝟏 ≥ 𝟏`;
* `norm_lt_one_of_mulVec_lt`: with nonnegative entries, if `Ωψ < ψ`, entry by entry, for a
  vector `ψ` with positive entries, every eigenvalue has modulus less than `1`; the paper's
  argument, at an index where `|v(r)|/ψ(r)` is largest;
* `nonnegative_matrices`, Lemma A.5: `c(Ω) < ∞`, every eigenvalue of modulus less than `1`, and
  `Ωψ < ψ` for some `ψ > 0` are equivalent, and then `det(1 - Ω) = e^{-c(Ω)}`; the first
  equivalence is `real_harmonic_trace_finite_iff_spectralRadius`;
* `spectralRadius_lt_one_iff_inverse`, the test of Theorem 5.6: with nonnegative entries,
  `ρ(Ω) < 1` exactly when `1 - Ω` is invertible and `(1 - Ω)⁻¹ 𝟏` has positive entries
  (`mulVec_inverse_one`: then `Ωψ = ψ - 𝟏`);
* `finitenessTest` and `finitenessTest_iff`: with nonnegative rational entries, a computable
  test by exact rational arithmetic, `det(1 - Ω) ≠ 0` and `det(1 - Ω)⁻¹ adj(1 - Ω) 𝟏 > 0`,
  decides `ρ(Ω) < 1`. It computes the determinant and the adjugate, not Gaussian elimination.
Uses, from this package: `exists_matrix_powerTrace_spectrum_family`,
`spectralRadius_lt_one_iff_of_range`, `real_pow_nonneg`,
`real_harmonic_trace_finite_iff_spectralRadius`.
-/

namespace Contraction
namespace CyclicWord
namespace Spectral

open Matrix
open scoped ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The log-determinant series** (Lemma A.5 of Paper III, the determinant): if every
eigenvalue of `Ω`, taken complex, has modulus less than `1`, then `det(1 - Ω) > 0` and
`Σ_{k ≥ 1} tr(Ωᵏ)/k = -log det(1 - Ω)`; the term `k = 0` is `0`. -/
theorem hasSum_trace_pow_div (Ω : Matrix X X ℝ)
    (h : spectralRadius ℂ (Ω.map Complex.ofRealHom) < 1) :
    0 < (1 - Ω).det ∧ HasSum (fun k : ℕ => (Ω ^ k).trace / k) (-Real.log (1 - Ω).det) := by
  obtain ⟨d, lam, htr, hsp, hdet⟩ :=
    exists_matrix_powerTrace_spectrum_family (Ω.map Complex.ofRealHom)
  have hlam : ∀ j, ‖lam j‖ < 1 := (spectralRadius_lt_one_iff_of_range _ lam hsp).mp h
  have hterm (k : ℕ) : (((Ω ^ k).trace / k : ℝ) : ℂ) = ∑ j, lam j ^ k / k := by
    have h1 : (((Ω ^ k).trace : ℝ) : ℂ) = ∑ j, lam j ^ k := by
      rw [← htr k, ← Ω.map_pow Complex.ofRealHom k, ← AddMonoidHom.map_trace Complex.ofRealHom]
      rfl
    rw [Complex.ofReal_div, h1, Complex.ofReal_natCast, Finset.sum_div]
  have hC : HasSum (fun k : ℕ => (((Ω ^ k).trace / k : ℝ) : ℂ))
      (∑ j, -Complex.log (1 - lam j)) := by
    simp_rw [hterm]
    exact hasSum_sum fun j _ => Complex.hasSum_taylorSeries_neg_log (hlam j)
  have hR : HasSum (fun k : ℕ => (Ω ^ k).trace / k) (∑ j, -Complex.log (1 - lam j)).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hC.mapL Complex.reCLM
  have hS : ∑ j, -Complex.log (1 - lam j) = ((∑ j, -Complex.log (1 - lam j)).re : ℂ) :=
    hC.unique (Complex.hasSum_ofReal.mpr hR)
  have hne (j : Fin d) : (1 : ℂ) - lam j ≠ 0 := by
    intro h0
    have h1 := hlam j
    rw [← sub_eq_zero.mp h0, norm_one] at h1
    exact lt_irrefl _ h1
  have hdetC : (((1 - Ω).det : ℝ) : ℂ) = ∏ j, (1 - lam j) := by
    rw [← hdet, show (((1 - Ω).det : ℝ) : ℂ) = Complex.ofRealHom (1 - Ω).det from rfl,
      RingHom.map_det, map_sub, map_one, RingHom.mapMatrix_apply]
  have hexp : Complex.exp ((∑ j, -Complex.log (1 - lam j)).re : ℂ) =
      (((1 - Ω).det : ℝ) : ℂ)⁻¹ := by
    rw [← hS, Complex.exp_sum, hdetC, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.exp_neg, Complex.exp_log (hne j)]
  have hreal : Real.exp (∑ j, -Complex.log (1 - lam j)).re = ((1 - Ω).det)⁻¹ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp, hexp, Complex.ofReal_inv]
  have hpos : 0 < (1 - Ω).det := by
    have h1 := Real.exp_pos (∑ j, -Complex.log (1 - lam j)).re
    rw [hreal] at h1
    exact inv_pos.mp h1
  refine ⟨hpos, ?_⟩
  have hlog : -Real.log (1 - Ω).det = (∑ j, -Complex.log (1 - lam j)).re := by
    rw [← inv_inv (1 - Ω).det, ← hreal, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog]
  exact hR

open scoped Matrix.Norms.Operator in
/-- **The Neumann series**: if every eigenvalue of `Ω`, taken complex, has modulus less than `1`,
the powers of `Ω` have a sum. By Gelfand's formula for the operator norm of `Ω` taken complex,
`‖Ωᵏ‖ ≤ rᵏ` from some `k` on, for some `r < 1`. -/
theorem summable_pow_of_spectralRadius_lt_one (Ω : Matrix X X ℝ)
    (h : spectralRadius ℂ (Ω.map Complex.ofRealHom) < 1) : Summable (fun k : ℕ => Ω ^ k) := by
  obtain ⟨r, hr0, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hev := (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    (Ω.map Complex.ofRealHom)).eventually (gt_mem_nhds hr0)
  have hM : Summable (fun k : ℕ => Ω.map Complex.ofRealHom ^ k) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one r.2 hr) ?_
    filter_upwards [hev, Filter.eventually_gt_atTop 0] with k hk hk0
    have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hlt : (‖Ω.map Complex.ofRealHom ^ k‖₊ : ℝ≥0∞) < (r : ℝ≥0∞) ^ k := by
      calc (‖Ω.map Complex.ofRealHom ^ k‖₊ : ℝ≥0∞)
          = ((‖Ω.map Complex.ofRealHom ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ (k : ℝ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one]
        _ < (r : ℝ≥0∞) ^ (k : ℝ) := ENNReal.rpow_lt_rpow hk hpos
        _ = (r : ℝ≥0∞) ^ k := ENNReal.rpow_natCast _ _
    rw [← ENNReal.coe_pow, ENNReal.coe_lt_coe] at hlt
    exact_mod_cast hlt.le
  refine Matrix.summable_iff.mpr fun i j => ?_
  have hij : Summable (fun k : ℕ => (Ω.map Complex.ofRealHom ^ k) i j) :=
    Matrix.summable_iff.mp hM i j
  simp only [← Matrix.map_pow, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.summable_ofReal] at hij
  exact hij

/-- **The test, from left to right**: if `Ω` has nonnegative entries and every eigenvalue of
`Ω`, taken complex, has modulus less than `1`, then `1 - Ω` is invertible, its inverse is the
sum `Σ_k Ωᵏ` and has no negative entry, and `ψ := (1 - Ω)⁻¹ 𝟏` has `ψ ≥ 𝟏`, entry by entry. -/
theorem inverse_nonneg_of_spectralRadius_lt_one (Ω : Matrix X X ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
    (h : spectralRadius ℂ (Ω.map Complex.ofRealHom) < 1) :
    IsUnit (1 - Ω) ∧ (1 - Ω)⁻¹ = ∑' k : ℕ, Ω ^ k ∧ (∀ i j, 0 ≤ (1 - Ω)⁻¹ i j) ∧
      ∀ i, 1 ≤ ((1 - Ω)⁻¹ *ᵥ 1) i := by
  have hs := summable_pow_of_spectralRadius_lt_one Ω h
  have h1 : Ω * ∑' k : ℕ, Ω ^ k = ∑' k : ℕ, Ω ^ (k + 1) := by
    rw [← hs.tsum_mul_left Ω]
    simp only [pow_succ']
  have h2 : ∑' k : ℕ, Ω ^ k = 1 + ∑' k : ℕ, Ω ^ (k + 1) := by
    rw [hs.tsum_eq_zero_add, pow_zero]
  have hS : (1 - Ω) * ∑' k : ℕ, Ω ^ k = 1 := by
    rw [sub_mul, one_mul, h1, h2, add_sub_cancel_right]
  have hinv : (1 - Ω)⁻¹ = ∑' k : ℕ, Ω ^ k := Matrix.inv_eq_right_inv hS
  have hu : IsUnit (1 - Ω) := by
    have hd : (1 - Ω).det * (∑' k : ℕ, Ω ^ k).det = 1 := by
      rw [← Matrix.det_mul, hS, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hd)
  have hnn : ∀ i j, 0 ≤ (∑' k : ℕ, Ω ^ k) i j := fun i j => by
    rw [Matrix.tsum_apply hs]
    exact tsum_nonneg fun k => real_pow_nonneg Ω hΩ k i j
  refine ⟨hu, hinv, fun i j => hinv ▸ hnn i j, fun i => ?_⟩
  have hS' : ∑' k : ℕ, Ω ^ k = 1 + Ω * ∑' k : ℕ, Ω ^ k := by rw [h1, ← h2]
  have hw : 0 ≤ (Ω *ᵥ ((∑' k : ℕ, Ω ^ k) *ᵥ 1)) i := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hΩ i j)
      (Finset.sum_nonneg fun l _ => hnn j l)
  rw [hinv, hS', Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.one_apply,
    ← Matrix.mulVec_mulVec]
  linarith

/-- **Lemma A.5 of Paper III, from the third condition to the second**: if `Ω` has nonnegative
entries and `Ωψ < ψ`, entry by entry, for a vector `ψ` with positive entries, then every
eigenvalue `z` of `Ω`, taken complex, has `|z| < 1`: for an eigenvector `v` and an index `r` at
which `|v(r)|/ψ(r)` is largest, `|z| |v(r)| ≤ Σ_{r'} Ω(r, r') |v(r')| ≤
(|v(r)|/ψ(r)) (Ωψ)(r) < |v(r)|`. -/
theorem norm_lt_one_of_mulVec_lt (Ω : Matrix X X ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j) (ψ : X → ℝ)
    (hψ : ∀ i, 0 < ψ i) (hlt : ∀ i, (Ω *ᵥ ψ) i < ψ i) {z : ℂ}
    (hz : z ∈ spectrum ℂ (Ω.map Complex.ofRealHom)) : ‖z‖ < 1 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hMv (i : X) : ∑ j, (Ω i j : ℂ) * v j = z * v i := by
    have h1 := congrFun hv i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal,
      Pi.zero_apply, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / ψ i)
    ⟨i₀, Finset.mem_univ _⟩
  have ht0 : 0 < ‖v r‖ / ψ r :=
    (div_pos (norm_pos_iff.mpr hi₀) (hψ i₀)).trans_le (hr i₀ (Finset.mem_univ _))
  have hvj (j : X) : ‖v j‖ ≤ ‖v r‖ / ψ r * ψ j :=
    (div_le_iff₀ (hψ j)).mp (hr j (Finset.mem_univ _))
  have hvr0 : 0 < ‖v r‖ := by
    have h1 := mul_pos ht0 (hψ r)
    rwa [div_mul_cancel₀ _ (hψ r).ne'] at h1
  have key : ‖z‖ * ‖v r‖ < ‖v r‖ := by
    calc ‖z‖ * ‖v r‖ = ‖∑ j, (Ω r j : ℂ) * v j‖ := by rw [hMv r, norm_mul]
      _ ≤ ∑ j, ‖(Ω r j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j, Ω r j * ‖v j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_of_nonneg (hΩ r j)]
      _ ≤ ∑ j, Ω r j * (‖v r‖ / ψ r * ψ j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvj j) (hΩ r j)
      _ = ‖v r‖ / ψ r * (Ω *ᵥ ψ) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ < ‖v r‖ / ψ r * ψ r := mul_lt_mul_of_pos_left (hlt r) ht0
      _ = ‖v r‖ := div_mul_cancel₀ _ (hψ r).ne'
  exact (mul_lt_iff_lt_one_left hvr0).mp key

/-- With `1 - Ω` invertible, the vector `ψ := (1 - Ω)⁻¹ 𝟏` has `Ωψ = ψ - 𝟏`. -/
theorem mulVec_inverse_one (Ω : Matrix X X ℝ) (hu : IsUnit (1 - Ω)) :
    Ω *ᵥ ((1 - Ω)⁻¹ *ᵥ 1) = (1 - Ω)⁻¹ *ᵥ 1 - 1 := by
  have h : (1 - Ω) *ᵥ ((1 - Ω)⁻¹ *ᵥ 1) = 1 := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp h).symm

/-- **Lemma A.5 (LOG-120) of Paper III**, "Nonnegative matrices": for a real square matrix `Ω`
with nonnegative entries, indexed by a finite set, and `c(Ω) := Σ_{k≥1} tr(Ωᵏ)/k` in `[0, ∞]`,
the following are equivalent: `c(Ω) < ∞`; every eigenvalue of `Ω`, taken complex, has modulus
less than `1`; `Ωψ < ψ`, entry by entry, for some vector `ψ` with positive entries. Then
`det(1 - Ω) = e^{-c(Ω)}`. The term `k = 0` of `c(Ω)` is `0`. -/
theorem nonnegative_matrices (Ω : Matrix X X ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j) :
    List.TFAE [(∑' k : ℕ, ENNReal.ofReal ((Ω ^ k).trace / k)) < ⊤,
        ∀ z ∈ spectrum ℂ (Ω.map Complex.ofRealHom), ‖z‖ < 1,
        ∃ ψ : X → ℝ, (∀ i, 0 < ψ i) ∧ ∀ i, (Ω *ᵥ ψ) i < ψ i] ∧
      ((∑' k : ℕ, ENNReal.ofReal ((Ω ^ k).trace / k)) < ⊤ →
        (1 - Ω).det = Real.exp (-(∑' k : ℕ, ENNReal.ofReal ((Ω ^ k).trace / k)).toReal)) := by
  obtain ⟨d, lam, -, hsp, -⟩ :=
    exists_matrix_powerTrace_spectrum_family (Ω.map Complex.ofRealHom)
  have hρ : spectralRadius ℂ (Ω.map Complex.ofRealHom) < 1 ↔
      ∀ z ∈ spectrum ℂ (Ω.map Complex.ofRealHom), ‖z‖ < 1 := by
    rw [spectralRadius_lt_one_iff_of_range _ lam hsp, hsp]
    exact ⟨fun h z ⟨j, hj⟩ => hj ▸ h j, fun h j => h _ ⟨j, rfl⟩⟩
  have hab := (real_harmonic_trace_finite_iff_spectralRadius Ω hΩ).trans hρ
  refine ⟨?_, fun ha => ?_⟩
  · tfae_have 1 ↔ 2 := hab
    tfae_have 2 → 3 := fun hb => by
      obtain ⟨hu, -, -, h1⟩ := inverse_nonneg_of_spectralRadius_lt_one Ω hΩ (hρ.mpr hb)
      refine ⟨(1 - Ω)⁻¹ *ᵥ 1, fun i => zero_lt_one.trans_le (h1 i), fun i => ?_⟩
      rw [mulVec_inverse_one Ω hu, Pi.sub_apply, Pi.one_apply]
      linarith
    tfae_have 3 → 2 := fun ⟨ψ, hψ, hlt⟩ z hz => norm_lt_one_of_mulVec_lt Ω hΩ ψ hψ hlt hz
    tfae_finish
  · obtain ⟨hpos, hsum⟩ :=
      hasSum_trace_pow_div Ω ((real_harmonic_trace_finite_iff_spectralRadius Ω hΩ).mp ha)
    have hnn (k : ℕ) : 0 ≤ (Ω ^ k).trace / k :=
      div_nonneg (Finset.sum_nonneg fun i _ => real_pow_nonneg Ω hΩ k i i) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable,
      ENNReal.toReal_ofReal (tsum_nonneg hnn), hsum.tsum_eq, neg_neg, Real.exp_log hpos]

/-- **The test of Theorem 5.6 of Paper IV**: for `Ω` with nonnegative entries, every eigenvalue
of `Ω`, taken complex, has modulus less than `1` exactly when `1 - Ω` is invertible and the
vector `(1 - Ω)⁻¹ 𝟏` has positive entries. -/
theorem spectralRadius_lt_one_iff_inverse (Ω : Matrix X X ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j) :
    spectralRadius ℂ (Ω.map Complex.ofRealHom) < 1 ↔
      IsUnit (1 - Ω) ∧ ∀ i, 0 < ((1 - Ω)⁻¹ *ᵥ 1) i := by
  refine ⟨fun h => ?_, fun ⟨hu, hpos⟩ => ?_⟩
  · obtain ⟨hu, -, -, h1⟩ := inverse_nonneg_of_spectralRadius_lt_one Ω hΩ h
    exact ⟨hu, fun i => zero_lt_one.trans_le (h1 i)⟩
  · obtain ⟨d, lam, -, hsp, -⟩ :=
      exists_matrix_powerTrace_spectrum_family (Ω.map Complex.ofRealHom)
    rw [spectralRadius_lt_one_iff_of_range _ lam hsp]
    refine fun j => norm_lt_one_of_mulVec_lt Ω hΩ _ hpos (fun i => ?_)
      (hsp ▸ Set.mem_range_self j)
    rw [mulVec_inverse_one Ω hu, Pi.sub_apply, Pi.one_apply]
    linarith

/-- **The test with rational entries**, by exact rational arithmetic: `det(1 - Ω) ≠ 0`, and the
vector `det(1 - Ω)⁻¹ adj(1 - Ω) 𝟏`, which is `(1 - Ω)⁻¹ 𝟏`, has positive entries. It is
computable; it computes the determinant and the adjugate, not Gaussian elimination. -/
def finitenessTest (Ω : Matrix X X ℚ) : Bool :=
  decide ((1 - Ω).det ≠ 0 ∧ ∀ i, 0 < (((1 - Ω).det⁻¹ • (1 - Ω).adjugate) *ᵥ 1) i)

/-- **With rational weights, the test decides it**: for `Ω` with nonnegative rational entries,
`finitenessTest Ω` is `true` exactly when every eigenvalue of `Ω`, taken complex, has modulus
less than `1`. -/
theorem finitenessTest_iff (Ω : Matrix X X ℚ) (hΩ : ∀ i j, 0 ≤ Ω i j) :
    finitenessTest Ω = true ↔
      spectralRadius ℂ ((Ω.map (Rat.cast : ℚ → ℝ)).map Complex.ofRealHom) < 1 := by
  rw [spectralRadius_lt_one_iff_inverse (Ω.map (Rat.cast : ℚ → ℝ))
    fun i j => Rat.cast_nonneg.mpr (hΩ i j), finitenessTest, decide_eq_true_iff]
  have hmap : 1 - Ω.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix (1 - Ω) := by
    rw [map_sub, map_one]
    rfl
  have hdet : (1 - Ω.map (Rat.cast : ℚ → ℝ)).det = ((1 - Ω).det : ℝ) := by
    rw [hmap, ← RingHom.map_det]
    rfl
  have hunit : IsUnit (1 - Ω.map (Rat.cast : ℚ → ℝ)) ↔ (1 - Ω).det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, Rat.cast_ne_zero]
  have hvec (i : X) : ((1 - Ω.map (Rat.cast : ℚ → ℝ))⁻¹ *ᵥ 1) i =
      (((((1 - Ω).det⁻¹ • (1 - Ω).adjugate) *ᵥ (1 : X → ℚ)) i : ℚ) : ℝ) := by
    rw [Matrix.inv_def, hdet, hmap, ← RingHom.map_adjugate, Ring.inverse_eq_inv']
    simp [Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨h, hpos⟩
    exact ⟨hunit.mpr h, fun i => by rw [hvec i]; exact_mod_cast hpos i⟩
  · rintro ⟨hu, hpos⟩
    exact ⟨hunit.mp hu, fun i => by have h1 := hpos i; rw [hvec i] at h1; exact_mod_cast h1⟩

end Spectral
end CyclicWord
end Contraction
