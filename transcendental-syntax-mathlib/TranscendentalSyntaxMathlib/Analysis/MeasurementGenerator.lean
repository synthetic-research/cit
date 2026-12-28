import TranscendentalSyntaxMathlib.Analysis.MeasurementWords
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Algebra.BigOperators.Field

/-!
# The generator of a measurement that merging keeps

The additivity in Paper II (Algebra) at main c21fa109, Theorem 7.20(1) (*The general solution*,
ALG-180): for a measurement `m` that passes the test (`Words.MergingKeeps`), the generator
`A_m(y) = ∑_{d ≥ 1} μ(d) m(y ^ d) / d` (`Words.generator`), whose series converges absolutely on
`(0, 1)` (`Words.MergingKeeps.summable_generator_series`), is additive on positive weights:
`A_m(∑ w_j) = ∑ A_m(w_j)` for every family of at least two positive weights with a sum less than
`1` (`Words.MergingKeeps.generator_sum`, `Words.MergingKeeps.generator_add`). The generator reads
`m` on `(0, 1)` only (`Words.generator_congr`).

The steps are those of the proof of Theorem 7.20 in Appendix A.5:
- Möbius inversion of absolutely convergent series, through the divisor pairs of each `N`, at
  most `N` in number (`Words.hasSum_moebius`, `Words.hasSum_moebius_sum_d`,
  `Words.hasSum_moebius_sum_n`);
- Lemma A.19(1) (ALG-190), `m(y) = ∑_{n ≥ 1} A_m(y ^ n) / n` on `(0, 1)`
  (`Words.MergingKeeps.hasSum_generator`);
- Lemma A.19(2) with the weight `1` in place of `ρ' ^ M`, `∑_u |A_m(w_u)| < ∞` over the words on
  any finite family of positive weights with a sum less than `1`
  (`Words.MergingKeeps.summable_generator_words`): a word of length `N` is the `d`-th power of at
  most `N` words;
- the defect `Ψ(N) = A_m(S ^ N) - ∑_{|u| = N} A_m(w_u)` satisfies `∑_N Ψ(N) / N = 0`
  (`Words.MergingKeeps.hasSum_defect`): both series are `m(S)`, by Lemma A.19(1) and by the test
  through the regrouping of Appendix A.5;
- applied to the family of the words of length `d`, `∑_n Ψ(n d) / n = 0` for every `d ≥ 1`,
  and Möbius inversion gives `Ψ(1) = 0`, that is, additivity.

Additivity below one (`Words.AdditiveBelowOne`) gives finite additivity with multiplicities and
homogeneity for positive rationals (`Words.AdditiveBelowOne.finset_sum`,
`Words.AdditiveBelowOne.nat_mul`, `Words.AdditiveBelowOne.div_mul`).

Uses `Words.MergingKeeps`, `Words.MergingKeeps.cycleSummable`, `Words.MergingKeeps.summable_hasSum`,
`Words.MergingKeeps.summable_pow`, `Words.CycleSummable`, `Words.CycleSummable.summable_length_mul`,
`Words.wordWeight`, `Words.wordWeight_pos`, `Words.wordWeight_lt_one`, `Words.wordWeight_ofFn`,
`Words.wordWeight_power`, `Words.weight_eq_wordWeight`, `Words.hasSum_cycles_of_hasSum_words` and
`Words.lt_one_of_sum_lt_one` of `MeasurementWords`, and `Words.power`, `Words.length_power`,
`Words.take_power`, `Words.power_one`, `Words.exists_coe`, `Words.isPrimitiveCycle_coe`,
`Words.IsPrimitive.ne_nil`, `Words.weight` and `Words.PrimitiveCycle` of `PrimitiveWords`.
No declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {ι : Type*}

/-! ## Möbius inversion of series -/

theorem sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' : ((∑ i ∈ n.divisors, (μ i : ℤ) : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by
    rw [← h]
  push_cast at h'
  exact h'

/-- The term of the Möbius double series, read on the divisor pairs of `n`. -/
theorem moebius_term_sigma (a : ℕ → ℝ) (x : Σ n : ℕ+, Nat.divisorsAntidiagonal n) :
    (μ ((sigmaAntidiagonalEquivProd x).2 : ℕ) : ℝ) *
        a ((sigmaAntidiagonalEquivProd x).1 * (sigmaAntidiagonalEquivProd x).2) /
        (((sigmaAntidiagonalEquivProd x).1 * (sigmaAntidiagonalEquivProd x).2 : ℕ) : ℝ) =
      (μ x.2.1.2 : ℝ) * a x.1 / ((x.1 : ℕ) : ℝ) := by
  obtain ⟨n, ⟨⟨k, l⟩, h⟩⟩ := x
  have hkl := (Nat.mem_divisorsAntidiagonal.mp h).1
  simp only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
    PNat.mk_coe]
  rw [hkl]

/-- The Möbius double series converges absolutely when `∑_N |a(N)| < ∞`: the pairs `(n, d)`
with `n d = N` are at most `N` in number. -/
theorem summable_moebius_pnat {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    Summable fun p : ℕ+ × ℕ+ => |(μ (p.2 : ℕ) : ℝ) * a (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ)| := by
  rw [← sigmaAntidiagonalEquivProd.summable_iff]
  have hbound : Summable fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      |a x.1| / ((x.1 : ℕ) : ℝ) := by
    rw [summable_sigma_of_nonneg (fun x => by positivity)]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => by positivity)
      (fun n => ?_) (ha.comp_injective PNat.coe_injective)
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
    have hcard : (Nat.divisorsAntidiagonal (n : ℕ)).card ≤ (n : ℕ) := by
      rw [← Nat.map_div_right_divisors, Finset.card_map]
      exact Nat.card_divisors_le_self n
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    simp only [Function.comp_apply]
    rw [mul_div_assoc', div_le_iff₀ hn, mul_comm]
    gcongr
  refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) hbound
  simp only [Function.comp_apply]
  rw [moebius_term_sigma, abs_div, abs_mul, Nat.abs_cast]
  gcongr
  calc |(μ x.2.1.2 : ℝ)| * |a x.1| ≤ 1 * |a x.1| := by
        gcongr
        exact_mod_cast abs_moebius_le_one
    _ = |a x.1| := one_mul _

/-- Möbius inversion of series over the positive integers: when `∑_N |a(N)| < ∞`,
`∑_{n, d ≥ 1} μ(d) a(n d) / (n d) = a(1)`. -/
theorem hasSum_moebius_pnat {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    HasSum (fun p : ℕ+ × ℕ+ => (μ (p.2 : ℕ) : ℝ) * a (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ))
      (a 1) := by
  have hs := (summable_moebius_pnat ha).of_abs
  rw [← sigmaAntidiagonalEquivProd.hasSum_iff]
  refine HasSum.sigma_of_hasSum (hasSum_ite_eq (1 : ℕ+) (a 1)) (fun n => ?_)
    (sigmaAntidiagonalEquivProd.summable_iff.mpr hs)
  simp only [Function.comp_apply, moebius_term_sigma]
  convert hasSum_fintype (fun x : Nat.divisorsAntidiagonal n =>
    (μ x.1.2 : ℝ) * a n / (n : ℕ)) using 1
  rw [Finset.sum_coe_sort (Nat.divisorsAntidiagonal n)
    (fun x => (μ x.2 : ℝ) * a n / (n : ℕ))]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  symm
  rw [Nat.sum_divisorsAntidiagonal' (fun _ d => (μ d : ℝ)), sum_divisors_moebius]
  by_cases hn : n = 1
  · subst hn; simp
  · have : (n : ℕ) ≠ 1 := fun h => hn (PNat.coe_eq_one_iff.mp h)
    simp [hn, this]

theorem moebius_injective_coe :
    Function.Injective (fun p : ℕ+ × ℕ+ => ((p.1 : ℕ), (p.2 : ℕ))) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (PNat.coe_injective h.1) (PNat.coe_injective h.2)

theorem moebius_term_eq_zero (f : ℕ × ℕ → ℝ) (hf0 : ∀ d, f (0, d) = 0) (hf1 : ∀ n, f (n, 0) = 0) :
    ∀ p ∉ Set.range (fun p : ℕ+ × ℕ+ => ((p.1 : ℕ), (p.2 : ℕ))), f p = 0 := by
  rintro ⟨n, d⟩ hnd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hf0 d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hf1 n
  exact absurd ⟨(⟨n, hn⟩, ⟨d, hd⟩), rfl⟩ hnd

/-- Möbius inversion of series over `ℕ × ℕ`, where the terms with `n = 0` or `d = 0` vanish. -/
theorem hasSum_moebius {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    HasSum (fun p : ℕ × ℕ => (μ p.2 : ℝ) * a (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ)) (a 1) := by
  rw [← moebius_injective_coe.hasSum_iff (moebius_term_eq_zero _ (by simp) (by simp))]
  exact hasSum_moebius_pnat ha

theorem summable_moebius {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    Summable fun p : ℕ × ℕ => |(μ p.2 : ℝ) * a (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ)| := by
  rw [← moebius_injective_coe.summable_iff (moebius_term_eq_zero _ (by simp) (by simp))]
  exact summable_moebius_pnat ha

/-- Möbius inversion, summing over `d` first: `∑_n ∑_d μ(d) a(n d) / (n d) = a(1)`. -/
theorem hasSum_moebius_sum_d {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    HasSum (fun n : ℕ => ∑' d : ℕ, (μ d : ℝ) * a (n * d) / ((n * d : ℕ) : ℝ)) (a 1) :=
  (hasSum_moebius ha).prod_fiberwise fun n =>
    ((summable_moebius ha).of_abs.comp_injective (Prod.mk_right_injective n)).hasSum

/-- Möbius inversion, summing over `n` first: `∑_d ∑_n μ(d) a(n d) / (n d) = a(1)`. -/
theorem hasSum_moebius_sum_n {a : ℕ → ℝ} (ha : Summable fun N => |a N|) :
    HasSum (fun d : ℕ => ∑' n : ℕ, (μ d : ℝ) * a (n * d) / ((n * d : ℕ) : ℝ)) (a 1) := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_moebius ha)
  have hs := (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_moebius ha).of_abs
  refine h.prod_fiberwise fun d => ?_
  exact (hs.comp_injective (Prod.mk_right_injective d)).hasSum

/-! ## The generator -/

/-- The **generator** of `m`, the `A_m(y) = ∑_{d ≥ 1} μ(d) m(y ^ d) / d` of Paper II (Algebra) at
main c21fa109, Theorem 7.20(1) (ALG-180). The term of `d = 0` is `0`, as `μ(0) = 0`. -/
noncomputable def generator (m : ℝ → ℝ) (y : ℝ) : ℝ := ∑' d : ℕ, (μ d : ℝ) * m (y ^ d) / d

/-- On `(0, 1)`, the generator reads `m` on `(0, 1)` only. -/
theorem generator_congr {m m' : ℝ → ℝ} (h : ∀ x, 0 < x → x < 1 → m x = m' x) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : generator m y = generator m' y := by
  unfold generator
  congr 1
  funext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [h _ (pow_pos hy0 d) (pow_lt_one₀ hy0.le hy1 hd.ne')]

/-- `∑_N |m(y ^ N)| < ∞` for `0 < y < 1`. -/
theorem MergingKeeps.summable_abs_pow {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : Summable fun N : ℕ => |m (y ^ N)| := by
  refine Summable.of_norm_bounded_eventually (hm.summable_pow hy0 hy1) ?_
  filter_upwards [eventually_cofinite_ne 0] with N hN
  rw [Real.norm_eq_abs, abs_abs]
  have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  nlinarith [abs_nonneg (m (y ^ N))]

theorem abs_moebius_term_le (m : ℝ → ℝ) (y : ℝ) (d : ℕ) :
    |(μ d : ℝ) * m (y ^ d) / d| ≤ |m (y ^ d)| / d := by
  rw [abs_div, abs_mul, Nat.abs_cast]
  gcongr
  calc |(μ d : ℝ)| * |m (y ^ d)| ≤ 1 * |m (y ^ d)| := by
        gcongr
        exact_mod_cast abs_moebius_le_one
    _ = |m (y ^ d)| := one_mul _

theorem div_nat_le_self {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : x / d ≤ x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hx]
  · exact div_le_self hx (by exact_mod_cast hd)

theorem MergingKeeps.summable_abs_pow_div {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : Summable fun d : ℕ => |m (y ^ d)| / d :=
  Summable.of_nonneg_of_le (fun d => by positivity) (fun d => div_nat_le_self (abs_nonneg _) d)
    (hm.summable_abs_pow hy0 hy1)

/-- Paper II (Algebra) at main c21fa109, Theorem 7.20(1) (ALG-180) and Lemma A.19(1) (ALG-190),
their first claim: the series of the generator converges absolutely on `(0, 1)`. -/
theorem MergingKeeps.summable_generator_series {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : Summable fun d : ℕ => |(μ d : ℝ) * m (y ^ d) / d| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_moebius_term_le m y)
    (hm.summable_abs_pow_div hy0 hy1)

/-- `|A_m(y)| ≤ ∑_{d ≥ 1} |m(y ^ d)| / d` on `(0, 1)`. -/
theorem MergingKeeps.abs_generator_le {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : |generator m y| ≤ ∑' d : ℕ, |m (y ^ (d + 1))| / (d + 1) := by
  have hs := hm.summable_abs_pow_div hy0 hy1
  have habs := hm.summable_generator_series hy0 hy1
  calc |generator m y| ≤ ∑' d : ℕ, |(μ d : ℝ) * m (y ^ d) / d| := by
        rw [generator, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm habs
    _ ≤ ∑' d : ℕ, |m (y ^ d)| / d := habs.tsum_le_tsum (abs_moebius_term_le m y) hs
    _ = ∑' d : ℕ, |m (y ^ (d + 1))| / (d + 1) := by
        rw [hs.tsum_eq_zero_add]
        simp

/-- **Lemma A.19(1)** of Paper II (Algebra) at main c21fa109 (ALG-190), Möbius inversion:
`m(y) = ∑_{n ≥ 1} A_m(y ^ n) / n` on `(0, 1)`. -/
theorem MergingKeeps.hasSum_generator {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : HasSum (fun n : ℕ => generator m (y ^ n) / n) (m y) := by
  have h := hasSum_moebius_sum_d (a := fun N => m (y ^ N)) (hm.summable_abs_pow hy0 hy1)
  simp only [pow_one] at h
  convert h using 1
  funext n
  rw [generator, ← tsum_div_const]
  congr 1
  funext d
  rw [← pow_mul]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem eq_of_power_eq_power_same {u v : List ι} {k : ℕ} (hk : 0 < k)
    (h : power u k = power v k) : u = v := by
  have hl := congrArg List.length h
  rw [length_power, length_power] at hl
  have hlen : u.length = v.length := Nat.eq_of_mul_eq_mul_left hk hl
  have h1 := take_power u 1 k hk
  have h2 := take_power v 1 k hk
  rw [one_mul, power_one] at h1 h2
  rw [← h1, ← h2, h, hlen]

/-- **Lemma A.19(2)** of Paper II (Algebra) at main c21fa109 (ALG-190), with the weight `1` in
place of `ρ' ^ M`, for the bound of the generator: for every family of positive weights with a sum
less than `1`, `∑_{u ≠ []} ∑_{d ≥ 1} |g(w_u ^ d)| / d < ∞`. -/
theorem CycleSummable.summable_tsum_words {g : ℝ → ℝ} (hg : CycleSummable g) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun u : (({[]} : Set (List ι))ᶜ : Set (List ι)) =>
      ∑' d : ℕ, |g (wordWeight w u.1 ^ (d + 1))| / (d + 1) := by
  classical
  have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
  have hL := hg.summable_length_mul w hw hS
  -- weights on the divisors of the length
  set F : List ι × ℕ → ℝ := fun q =>
    if q.2 ∈ q.1.length.divisors then |g (wordWeight w q.1)| else 0 with hFdef
  have hF0 : 0 ≤ F := fun q => by simp only [hFdef]; split_ifs <;> positivity
  have hF : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun u => summable_of_ne_finset_zero (s := u.length.divisors) (fun d hd => ?_), ?_⟩
    · simp only [hFdef]; rw [ite_eq_right hd]
    · refine Summable.of_nonneg_of_le (fun u => tsum_nonneg fun d => hF0 _) (fun u => ?_) hL
      rw [tsum_eq_sum (s := u.length.divisors)
        (fun d hd => by simp only [hFdef]; rw [ite_eq_right hd])]
      rw [Finset.sum_congr rfl (fun d hd => by simp only [hFdef]; rw [ite_eq_left hd]),
        Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast Nat.card_divisors_le_self _
  -- the series of the generators, term by term
  set s : Set (List ι) := {[]} with hs
  set H : (sᶜ : Set (List ι)) × ℕ → ℝ := fun q =>
    |g (wordWeight w q.1.1 ^ (q.2 + 1))| / (q.2 + 1) with hHdef
  have hH0 : 0 ≤ H := fun q => by simp only [hHdef]; positivity
  have hne : ∀ u : (sᶜ : Set (List ι)), u.1 ≠ [] := fun u => Set.mem_compl_singleton_iff.mp u.2
  set j : (sᶜ : Set (List ι)) × ℕ → List ι × ℕ := fun q => (power q.1.1 (q.2 + 1), q.2 + 1)
  have hj : Function.Injective j := by
    rintro ⟨u, d⟩ ⟨v, e⟩ h
    simp only [j, Prod.mk.injEq] at h
    have hde : d = e := by omega
    subst hde
    exact Prod.ext (Subtype.ext (eq_of_power_eq_power_same (Nat.succ_pos d) h.1)) rfl
  have hHF : ∀ q, H q ≤ F (j q) := by
    rintro ⟨u, d⟩
    have hu : u.1 ≠ [] := hne u
    have hmem : d + 1 ∈ (power u.1 (d + 1)).length.divisors := by
      rw [length_power, Nat.mem_divisors]
      refine ⟨dvd_mul_right _ _, ?_⟩
      have : 0 < u.1.length := List.length_pos_iff.mpr hu
      positivity
    simp only [hHdef, hFdef, j]
    rw [ite_eq_left hmem, wordWeight_power]
    exact div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hHs : Summable H := Summable.of_nonneg_of_le hH0 hHF (hF.comp_injective hj)
  have hHu := ((summable_prod_of_nonneg hH0).mp hHs).2
  exact hHu

/-- **Lemma A.19(2)**, with the weight `1` in place of `ρ' ^ M`: for every family of positive
weights with a sum less than `1`, `∑_u |A_m(w_u)| < ∞`. -/
theorem MergingKeeps.summable_generator_words {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun u : List ι => |generator m (wordWeight w u)| := by
  classical
  have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
  have hHu := hm.cycleSummable.summable_tsum_words w hw hS
  rw [← (Set.finite_singleton ([] : List ι)).summable_compl_iff]
  refine Summable.of_nonneg_of_le (fun u => abs_nonneg _) (fun u => ?_) hHu
  have hu : u.1 ≠ [] := Set.mem_compl_singleton_iff.mp u.2
  have hy0 := wordWeight_pos hw u.1
  have hy1 := wordWeight_lt_one hw hw1 hu
  simp only [Function.comp_apply]
  exact_mod_cast hm.abs_generator_le hy0 hy1

/-! ## The defect of the generator, and the additivity of Theorem 7.20(1) -/

/-- The sum of `f` over the words of length `N` over a finite family, at their weights. -/
def tupleSum (f : ℝ → ℝ) [Fintype ι] (w : ι → ℝ) (N : ℕ) : ℝ :=
  ∑ u : Fin N → ι, f (∏ i, w (u i))

theorem sum_prod_eq_pow [Fintype ι] (w : ι → ℝ) (N : ℕ) :
    ∑ u : Fin N → ι, ∏ i, w (u i) = (∑ i, w i) ^ N := by
  classical
  rw [show (∑ i, w i) ^ N = ∏ _i : Fin N, ∑ j, w j by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], Finset.prod_univ_sum,
    Fintype.piFinset_univ]

/-- The words of length `N` over the words of length `d` are the words of length `N d`. -/
theorem tupleSum_blocks (f : ℝ → ℝ) [Fintype ι] (w : ι → ℝ) (d N : ℕ) :
    tupleSum f (fun v : Fin d → ι => ∏ j, w (v j)) N = tupleSum f w (N * d) := by
  classical
  unfold tupleSum
  let E : (Fin N → Fin d → ι) ≃ (Fin (N * d) → ι) :=
    (Equiv.curry (Fin N) (Fin d) ι).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [E, Equiv.arrowCongr_apply, Function.uncurry]

theorem tupleSum_one (f : ℝ → ℝ) [Fintype ι] (w : ι → ℝ) :
    tupleSum f w 1 = ∑ i, f (w i) := by
  unfold tupleSum
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp

theorem summable_tupleSum_abs (f : ℝ → ℝ) [Fintype ι] (w : ι → ℝ)
    (h : Summable fun u : List ι => |f (wordWeight w u)|) :
    Summable fun N : ℕ => ∑ u : Fin N → ι, |f (∏ i, w (u i))| := by
  have h' : Summable fun x : (Σ N, Fin N → ι) => |f (wordWeight w (List.ofFn x.2))| :=
    List.equivSigmaTuple.symm.summable_iff.mpr h
  rw [summable_sigma_of_nonneg (fun x => abs_nonneg _)] at h'
  convert h'.2 using 1
  funext N
  rw [tsum_fintype]
  simp [wordWeight_ofFn]

/-- The defect `Ψ(N) = A(S ^ N) - ∑_{|u| = N} A(w_u)` of the proof of Theorem 7.20 satisfies
`∑_N Ψ(N) / N = 0`: by the test, Lemma A.19(1) and the regrouping of Appendix A.5, both series
equal `m(S)`. -/
theorem MergingKeeps.hasSum_defect {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    HasSum (fun N : ℕ => (generator m ((∑ i, w i) ^ N) - tupleSum (generator m) w N) / N)
      0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hw1 : ∀ i, w i < 1 := lt_one_of_sum_lt_one hw hS
  set A := generator m with hA
  set S := ∑ i, w i with hSdef
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  obtain ⟨-, hT⟩ := hm.summable_hasSum hι w hw hS
  have hG := hm.summable_generator_words w hw hS
  have hW : Summable fun u : List ι => |A (wordWeight w u)| / u.length :=
    Summable.of_nonneg_of_le (fun u => by positivity)
      (fun u => div_nat_le_self (abs_nonneg _) _) hG
  have hX : HasSum (fun u : List ι => A (wordWeight w u) / u.length)
      (∑' u : List ι, A (wordWeight w u) / u.length) := by
    refine (Summable.of_abs ?_).hasSum
    convert hW using 1
    funext u
    rw [abs_div, Nat.abs_cast]
  have hFW := hasSum_cycles_of_hasSum_words w A hW hX
  have hcyc : ∀ c : PrimitiveCycle ι,
      ∑' n : ℕ, A (weight w c.1 ^ (n + 1)) / (n + 1) = m (weight w c.1) := by
    intro c
    obtain ⟨c, hc⟩ := c
    obtain ⟨l, rfl⟩ := exists_coe c
    have hl : l ≠ [] := ((isPrimitiveCycle_coe l).mp hc).ne_nil
    rw [weight_eq_wordWeight]
    have h3 := hm.hasSum_generator (wordWeight_pos hw l) (wordWeight_lt_one hw hw1 hl)
    rw [← hasSum_nat_add_iff' 1] at h3
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
      sub_zero, Nat.cast_add, Nat.cast_one] at h3
    exact h3.tsum_eq
  simp only [hcyc] at hFW
  have hXS : (∑' u : List ι, A (wordWeight w u) / u.length) = m S := hFW.unique hT
  rw [hXS] at hX
  -- regroup by length
  have hlen : HasSum (fun N : ℕ => tupleSum A w N / N) (m S) := by
    have h1 := List.equivSigmaTuple.symm.hasSum_iff.mpr hX
    refine h1.sigma (fun N => ?_)
    convert hasSum_fintype (fun u : Fin N → ι => A (∏ i, w (u i)) / N) using 1
    · funext u
      simp [wordWeight_ofFn]
    · rw [tupleSum, Finset.sum_div]
  have hpow := hm.hasSum_generator hS0 hS
  convert hpow.sub hlen using 1
  · funext N
    rw [sub_div]
  · rw [sub_self]

/-- `∑_N |Ψ(N)| < ∞`, by Lemma A.19(2) with the weight `1`, for the family and for the one-letter
family `(S)`. -/
theorem MergingKeeps.summable_defect {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun N : ℕ => |generator m ((∑ i, w i) ^ N) - tupleSum (generator m) w N| := by
  set S := ∑ i, w i with hSdef
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have h1 : Summable fun N : ℕ => |generator m (S ^ N)| := by
    have h := hm.summable_generator_words (ι := Unit) (fun _ => S) (fun _ => hS0)
      (by simpa using hS)
    have hinj : Function.Injective (fun N : ℕ => List.replicate N ()) := fun a b hab => by
      simpa using congrArg List.length hab
    convert h.comp_injective hinj using 1
    funext N
    simp [wordWeight, List.prod_replicate]
  have h2 := summable_tupleSum_abs (generator m) w (hm.summable_generator_words w hw hS)
  refine Summable.of_nonneg_of_le (fun N => abs_nonneg _) (fun N => ?_) (h1.add h2)
  calc |generator m (S ^ N) - tupleSum (generator m) w N|
      ≤ |generator m (S ^ N)| + |tupleSum (generator m) w N| := abs_sub _ _
    _ ≤ |generator m (S ^ N)| + ∑ u : Fin N → ι, |generator m (∏ i, w (u i))| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _

/-- The additivity in **Theorem 7.20(1)** of Paper II (Algebra) at main c21fa109 (ALG-180): for
every family of at least two positive weights with a sum `S < 1`, `A_m(S) = ∑_j A_m(w_j)`. -/
theorem MergingKeeps.generator_sum {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    generator m (∑ i, w i) = ∑ i, generator m (w i) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set A := generator m with hA
  set S := ∑ i, w i with hSdef
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  set Ψ : ℕ → ℝ := fun N => A (S ^ N) - tupleSum A w N with hΨ
  have hsum : Summable fun N => |Ψ N| := hm.summable_defect w hw hS
  -- the defect of the family of words of length `d`
  have hd : ∀ d : ℕ, 0 < d → HasSum (fun n : ℕ => Ψ (n * d) / n) 0 := by
    intro d hd
    set wd : (Fin d → ι) → ℝ := fun v => ∏ j, w (v j) with hwd
    have hcard : 2 ≤ Fintype.card (Fin d → ι) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact le_trans hι (Nat.le_self_pow hd.ne' _)
    have hwd0 : ∀ v, 0 < wd v := fun v => Finset.prod_pos fun j _ => hw (v j)
    have hSd : ∑ v, wd v = S ^ d := sum_prod_eq_pow w d
    have h := hm.hasSum_defect hcard wd hwd0 (by rw [hSd]; exact pow_lt_one₀ hS0.le hS hd.ne')
    convert h using 1
    funext n
    rw [hSd, tupleSum_blocks, ← pow_mul, mul_comm d n]
  have hmob := hasSum_moebius_sum_n hsum
  have hzero : ∀ d : ℕ,
      ∑' n : ℕ, (μ d : ℝ) * Ψ (n * d) / ((n * d : ℕ) : ℝ) = 0 := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    have : ∀ n : ℕ, (μ d : ℝ) * Ψ (n * d) / ((n * d : ℕ) : ℝ) = (μ d : ℝ) / d * (Ψ (n * d) / n) := by
      intro n
      push_cast
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      field_simp
    simp_rw [this]
    rw [tsum_mul_left, (hd d hdpos).tsum_eq, mul_zero]
  simp only [hzero] at hmob
  have hΨ1 : Ψ 1 = 0 := (hasSum_zero.unique hmob).symm
  simp only [hΨ, pow_one, tupleSum_one] at hΨ1
  linarith

/-- The additivity in **Theorem 7.20(1)** for two weights: `A_m(a + b) = A_m(a) + A_m(b)` for
`a, b > 0` with `a + b < 1`. -/
theorem MergingKeeps.generator_add {m : ℝ → ℝ} (hm : MergingKeeps m) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b < 1) : generator m (a + b) = generator m a + generator m b := by
  have h := hm.generator_sum (ι := Fin 2) (by simp) ![a, b]
    (fun i => by fin_cases i <;> simp [ha, hb]) (by simpa [Fin.sum_univ_two] using hab)
  simpa [Fin.sum_univ_two] using h

/-! ## Additivity below one -/

/-- Additivity on positive weights with a sum less than `1`, the additivity of Theorem 7.20(1). -/
def AdditiveBelowOne (A : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b < 1 → A (a + b) = A a + A b

/-- The additivity in **Theorem 7.20(1)**: the generator of a measurement that passes the test is
additive below one. -/
theorem MergingKeeps.additiveBelowOne {m : ℝ → ℝ} (hm : MergingKeeps m) :
    AdditiveBelowOne (generator m) :=
  fun _ _ ha hb hab => hm.generator_add ha hb hab

namespace AdditiveBelowOne

variable {A : ℝ → ℝ}

/-- Finite additivity over a nonempty finite family of positive weights with a sum less than
`1`. -/
theorem finset_sum (hA : AdditiveBelowOne A) {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (hf : ∀ j ∈ s, 0 < f j) (h1 : ∑ j ∈ s, f j < 1) :
    A (∑ j ∈ s, f j) = ∑ j ∈ s, A (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j t hj ih =>
    rw [Finset.sum_insert hj] at h1 ⊢
    rw [Finset.sum_insert hj]
    have hfj : 0 < f j := hf j (Finset.mem_insert_self j t)
    have hpos : ∀ x ∈ t, 0 < f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    have ht0 : 0 < ∑ x ∈ t, f x := Finset.sum_pos hpos ht
    rw [hA _ _ hfj ht0 h1, ih ht hpos (by linarith)]

theorem nat_mul (hA : AdditiveBelowOne A) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t)
    (hkt : k * t < 1) : A (k * t) = k * A t := by
  have h := hA.finset_sum (Finset.range k) (Finset.nonempty_range_iff.mpr hk.ne') (fun _ => t)
    (fun _ _ => ht) (by simpa using hkt)
  simpa using h

/-- Homogeneity for positive rationals. -/
theorem div_mul (hA : AdditiveBelowOne A) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hrt : r / s * t < 1) : A (r / s * t) = r / s * A t := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (r : ℝ) / s * t = r * (t / s) := by ring
  have h1 := hA.nat_mul hr (t := t / s) (by positivity) (by rwa [← e])
  have h2 := hA.nat_mul hs (t := t / s) (by positivity) (by rwa [mul_div_cancel₀ t hs'.ne'])
  rw [mul_div_cancel₀ t hs'.ne'] at h2
  rw [e, h1, h2]
  field_simp

end AdditiveBelowOne

end Words
end Contraction
