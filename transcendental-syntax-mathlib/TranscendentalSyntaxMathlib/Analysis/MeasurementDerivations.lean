import TranscendentalSyntaxMathlib.Analysis.MeasurementClassification
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations give measurements that merging keeps

Example 7.23 (*A composite of derivations*, ALG-184) of Paper II (Algebra) at main c21fa109: for
every derivation `D` of the reals over `ℚ`, `A = D ∘ D` is additive and summable, condition
(Adm) (`Words.admissible_derivation_comp`), so by Theorem 7.20 (ALG-180) the function
`D(x)² / (1 - x)² + D(D(x)) / (1 - x)` passes the test
(`Words.mergingKeeps_derivationMeasurement`), and its generator is `D ∘ D`
(`Words.generator_derivationMeasurement`). For a nonzero `D` this measurement is not
`-c log(1 - x) + D'(x) / (1 - x)` for any `c` and any derivation `D'`
(`Words.derivationMeasurement_ne`): every derivation vanishes at `1/2`, which forces `c = 0`,
and comparing `x` with `x + 1/2` forces `D = 0`.

- (Adm): `D(w_u) = w_u ∑_j D(w_{u_j}) / w_{u_j}` (`Words.derivation_wordWeight`), so
  `|D(D(w_u))| ≤ w_u (|u| K' + |u|² K²)` (`Words.abs_derivation_comp_wordWeight_le`), and
  `∑_u w_u |u| ^ p < ∞` when the weights sum to less than one
  (`Words.summable_wordWeight_mul_length_pow`).
- The formula: `D(D(x ^ n)) / n = x ^ (n - 1) D(D(x)) + (n - 1) x ^ (n - 2) D(x)²`, summed as
  geometric series (`Words.hasSum_derivation_comp_pow`).

The statements hold for every derivation; that the reals have a nonzero derivation over `ℚ`,
through a transcendence basis, is in `RealDerivation` (`Words.exists_derivation_ne_zero`), and
the examples for such a derivation are in `DerivationExamples`.

The paper proves the summability of `D ∘ D` through Corollary 7.22 (*Polynomial generators*,
ALG-183); here it is proved directly from the bound on `|D(D(w_u))|`.

Uses `Words.Admissible`, `Words.ofGenerator`, `Words.mergingKeeps_iff_additive` and
`Words.eq_generator_of_eq_ofGenerator_additive` of `MeasurementClassification`, `Words.generator`
and `Words.sum_prod_eq_pow` of `MeasurementGenerator`, and `Words.MergingKeeps`,
`Words.wordWeight`, `Words.wordWeight_cons`, `Words.wordWeight_ofFn` and `Words.wordWeight_pos` of
`MeasurementWords`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

open Filter Topology

/-! ## Sums over words -/

theorem summable_wordWeight_mul_length_pow {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) (p : ℕ) :
    Summable fun u : List ι => wordWeight w u * (u.length : ℝ) ^ p := by
  have hS0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  have h' : Summable fun x : (Σ N, Fin N → ι) =>
      wordWeight w (List.ofFn x.2) * ((List.ofFn x.2).length : ℝ) ^ p := by
    rw [summable_sigma_of_nonneg
      (fun x => mul_nonneg (wordWeight_pos hw _).le (by positivity))]
    refine ⟨fun N => Summable.of_finite, ?_⟩
    have hg := summable_pow_mul_geometric_of_norm_lt_one p
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hS0] : ‖∑ i, w i‖ < 1)
    refine hg.congr fun N => ?_
    rw [tsum_fintype]
    simp only [wordWeight_ofFn, List.length_ofFn]
    rw [← Finset.sum_mul, sum_prod_eq_pow]
    ring
  exact List.equivSigmaTuple.symm.summable_iff.mp h'

theorem abs_list_sum_le {ι : Type*} (f : ι → ℝ) {C : ℝ} (hC : ∀ i, |f i| ≤ C) (u : List ι) :
    |(u.map f).sum| ≤ u.length * C := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |f a + (u.map f).sum| ≤ |f a| + |(u.map f).sum| := abs_add_le _ _
      _ ≤ C + u.length * C := add_le_add (hC a) ih
      _ = (u.length + 1) * C := by ring

/-! ## Derivations of the reals -/

variable (D : Derivation ℚ ℝ ℝ)

theorem derivation_half : D (1 / 2) = 0 := by
  have h := D.map_algebraMap (1 / 2 : ℚ)
  rwa [map_div₀, map_one, map_ofNat] at h

theorem derivation_list_sum {ι : Type*} (f : ι → ℝ) (u : List ι) :
    D (u.map f).sum = (u.map fun i => D (f i)).sum := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]

/-- `D(w_u) = w_u ∑_j D(w_{u_j}) / w_{u_j}`. -/
theorem derivation_wordWeight {ι : Type*} {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (u : List ι) :
    D (wordWeight w u) = wordWeight w u * (u.map fun i => D (w i) / w i).sum := by
  induction u with
  | nil => simp [wordWeight]
  | cons a u ih =>
    rw [wordWeight_cons, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, List.map_cons,
      List.sum_cons]
    field_simp [hw a]
    ring

theorem abs_derivation_comp_wordWeight_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {K K' : ℝ} (hK : ∀ i, |D (w i) / w i| ≤ K) (hK' : ∀ i, |D (D (w i) / w i)| ≤ K')
    (u : List ι) :
    |D (D (wordWeight w u))| ≤ wordWeight w u * (u.length * K' + (u.length * K) ^ 2) := by
  have hW := wordWeight_pos hw u
  have hne : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  rw [derivation_wordWeight D hne u, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivation_list_sum, derivation_wordWeight D hne u]
  have hs := abs_list_sum_le (fun i => D (w i) / w i) hK u
  have ht := abs_list_sum_le (fun i => D (D (w i) / w i)) hK' u
  have hs0 := abs_nonneg ((u.map fun i => D (w i) / w i).sum)
  calc |wordWeight w u * (u.map fun i => D (D (w i) / w i)).sum +
        (u.map fun i => D (w i) / w i).sum *
          (wordWeight w u * (u.map fun i => D (w i) / w i).sum)|
      ≤ |wordWeight w u * (u.map fun i => D (D (w i) / w i)).sum| +
        |(u.map fun i => D (w i) / w i).sum *
          (wordWeight w u * (u.map fun i => D (w i) / w i).sum)| := abs_add_le _ _
    _ = wordWeight w u * |(u.map fun i => D (D (w i) / w i)).sum| +
        wordWeight w u * |(u.map fun i => D (w i) / w i).sum| ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hW, sq]
        ring
    _ ≤ wordWeight w u * (u.length * K') + wordWeight w u * (u.length * K) ^ 2 := by
        gcongr
    _ = wordWeight w u * (u.length * K' + (u.length * K) ^ 2) := by ring

/-- **Example 7.23**, summability: `A = D ∘ D` satisfies (Adm) for every derivation `D` of the
reals. -/
theorem admissible_derivation_comp : Admissible fun y => D (D y) := by
  intro k hk w hw hS
  set K := ∑ i, |D (w i) / w i| with hKdef
  set K' := ∑ i, |D (D (w i) / w i)| with hK'def
  have hK : ∀ i, |D (w i) / w i| ≤ K := fun i =>
    Finset.single_le_sum (f := fun i => |D (w i) / w i|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hK' : ∀ i, |D (D (w i) / w i)| ≤ K' := fun i =>
    Finset.single_le_sum (f := fun i => |D (D (w i) / w i)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hK'0 : 0 ≤ K' := le_trans (abs_nonneg _) (hK' ⟨0, hk⟩)
  have h0 := summable_wordWeight_mul_length_pow hw hS 0
  have h1 := summable_wordWeight_mul_length_pow hw hS 1
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
    ((h0.mul_left K').add (h1.mul_left (K ^ 2)))
  have hW := wordWeight_pos hw u
  rcases Nat.eq_zero_or_pos u.length with hu | hu
  · rw [hu, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hu)]
    calc |D (D (wordWeight w u))|
        ≤ wordWeight w u * (u.length * K' + (u.length * K) ^ 2) :=
          abs_derivation_comp_wordWeight_le D hw hK hK' u
      _ = (K' * (wordWeight w u * (u.length : ℝ) ^ 0) +
            K ^ 2 * (wordWeight w u * (u.length : ℝ) ^ 1)) * u.length := by ring

/-- `D(D(x^(n+1))) / (n+1) = x^n D(D x) + (D x)² / x · n x^n`. -/
theorem derivation_comp_pow_succ_div {x : ℝ} (hx0 : 0 < x) (n : ℕ) :
    D (D (x ^ (n + 1))) / ((n + 1 : ℕ) : ℝ) =
      x ^ n * D (D x) + D x ^ 2 / x * (n * x ^ n) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, map_nsmul, smul_eq_mul, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **Example 7.23**, the formula:
`∑_{n ≥ 1} D(D(x^n)) / n = (D x)² / (1 - x)² + D(D x) / (1 - x)`. -/
theorem hasSum_derivation_comp_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => D (D (x ^ n)) / n) (D x ^ 2 / (1 - x) ^ 2 + D (D x) / (1 - x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Derivation.map_one_eq_zero,
    map_zero, Nat.cast_zero, div_zero, sub_zero]
  have hterm : (fun n : ℕ => D (D (x ^ (n + 1))) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => x ^ n * D (D x) + D x ^ 2 / x * (n * x ^ n) :=
    funext (derivation_comp_pow_succ_div D hx0)
  rw [hterm]
  have h1 := (hasSum_geometric_of_lt_one hx0.le hx1).mul_right (D (D x))
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_eq_abs, abs_of_pos hx0] : ‖x‖ < 1)).mul_left (D x ^ 2 / x)
  convert h1.add h2 using 1
  have hx1' : 1 - x ≠ 0 := by linarith
  field_simp
  ring

theorem ofGenerator_derivation_comp {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ofGenerator (fun y => D (D y)) x = D x ^ 2 / (1 - x) ^ 2 + D (D x) / (1 - x) :=
  (hasSum_derivation_comp_pow D hx0 hx1).tsum_eq

/-- The measurement `m_A` of **Example 7.23**: `D(x)² / (1 - x)² + D(D(x)) / (1 - x)`. -/
noncomputable def derivationMeasurement (x : ℝ) : ℝ := D x ^ 2 / (1 - x) ^ 2 + D (D x) / (1 - x)

/-- The additive map `D ∘ D`. -/
def derivationComp : ℝ →+ ℝ := AddMonoidHom.mk' (fun y => D (D y)) fun a b => by
  simp only [map_add]

/-- **Example 7.23**: for every derivation `D` of the reals,
`D(x)² / (1 - x)² + D(D(x)) / (1 - x)` passes the test. -/
theorem mergingKeeps_derivationMeasurement : MergingKeeps (derivationMeasurement D) :=
  mergingKeeps_iff_additive.mpr ⟨derivationComp D, admissible_derivation_comp D,
    fun _ hx0 hx1 => (ofGenerator_derivation_comp D hx0 hx1).symm⟩

/-- The generator of the measurement of Example 7.23 is `D ∘ D`. -/
theorem generator_derivationMeasurement {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    generator (derivationMeasurement D) y = D (D y) :=
  (eq_generator_of_eq_ofGenerator_additive (derivationComp D) (admissible_derivation_comp D)
    (fun _ hx0 hx1 => (ofGenerator_derivation_comp D hx0 hx1).symm) hy0 hy1).symm

/-- **Example 7.23**, the last claim: for a nonzero derivation `D`, its measurement is not
`-c log(1 - x) + D'(x) / (1 - x)` for any `c` and any derivation `D'`. -/
theorem derivationMeasurement_ne (hD : D ≠ 0) :
    ¬∃ (c : ℝ) (D' : Derivation ℚ ℝ ℝ), ∀ x, 0 < x → x < 1 →
      derivationMeasurement D x = -c * Real.log (1 - x) + D' x / (1 - x) := by
  rintro ⟨c, D', h⟩
  have hD12 := derivation_half D
  have hD'12 := derivation_half D'
  have hc : c = 0 := by
    have h12 := h (1 / 2) (by norm_num) (by norm_num)
    rw [derivationMeasurement, hD12, hD'12, map_zero] at h12
    have hl : Real.log (1 - 1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h0 : c * Real.log (1 - 1 / 2) = 0 := by
      norm_num at h12 ⊢
      linarith
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact h0
    · exact absurd h0 hl.ne
  have hzero : ∀ x, 0 < x → x < 1 / 2 → D x = 0 := by
    intro x hx0 hx1
    have h1 := h x hx0 (by linarith)
    have h2 := h (x + 1 / 2) (by linarith) (by linarith)
    have hDx : D (x + 1 / 2) = D x := by rw [map_add, hD12, add_zero]
    have hD'x : D' (x + 1 / 2) = D' x := by rw [map_add, hD'12, add_zero]
    rw [derivationMeasurement, hc] at h1 h2
    rw [hDx, hD'x] at h2
    have ha : (1 : ℝ) - x ≠ 0 := by linarith
    have hb : (1 : ℝ) - (x + 1 / 2) ≠ 0 := by linarith
    have e1 : D x ^ 2 = (D' x - D (D x)) * (1 - x) := by
      field_simp at h1
      linear_combination h1
    have e2 : D x ^ 2 = (D' x - D (D x)) * (1 - (x + 1 / 2)) := by
      set b := 1 - (x + 1 / 2) with hbdef
      field_simp at h2
      linear_combination h2
    have e3 : D' x - D (D x) = 0 := by linear_combination 2 * e2 - 2 * e1
    rw [e3, zero_mul] at e1
    exact pow_eq_zero_iff two_ne_zero |>.mp e1
  apply hD
  ext y
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * |y|)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hz : |y / N| < 1 / 4 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hN0]
    linarith
  have hz' := abs_lt.mp hz
  have h14 : D (1 / 4) = 0 := hzero (1 / 4) (by norm_num) (by norm_num)
  have hzq : D (y / N + 1 / 4) = 0 := hzero _ (by linarith) (by linarith)
  rw [map_add, h14, add_zero] at hzq
  have hy : y = N • (y / N) := by
    rw [nsmul_eq_mul]
    field_simp
  rw [hy, map_nsmul, hzq, smul_zero, zero_apply]

end Words
end Contraction
