import TranscendentalSyntaxMathlib.Analysis.ForcedLogarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Measurements of any sign

Paper II (Algebra) at main c21fa109, Corollary 7.26 (*Measurements of any sign*, ALG-122), by its
second proof, in Appendix A.5: a measurement `m` with values of any sign, with a power bound
`|m(x)| ≤ C x ^ α` near `0`, that merging of parallel edges keeps with absolute convergence, is
`-c log(1 - x)` on `(0, 1)` (`Words.measurements_any_sign_real`). As the paper remarks before
that proof, the proof holds for values in a real Banach space, with the conclusion
`m(x) = -log(1 - x) v` (`Words.measurements_any_sign`). The core theorem
(`Words.eq_neg_log_smul_of_merging`) assumes
less: the identity of two edges only near `0`, written as a sum over letter counts with the
numbers `L(i, j)`; the identity of `k` edges of equal weight only for infinitely many `k` at
each point, written as a sum over lengths with the numbers `M_k(n)`; and both with unconditional
convergence only.

The steps are those of the second proof:
- the defect `m(a + b) - m(a) - m(b)` is the sum over the words with both letters, at most
  `16 K (a b) ^ β` when `‖m(y)‖ ≤ K y ^ β` near `0` (`Words.norm_defect_le`); the bound
  `L(i, j) ≤ 2 ^ (i + j)` is enough here, in place of the paper's binomial bound;
- the exponent rises by halving (`Words.exists_norm_le_rpow`), by a fixed step `α / 2`, which
  avoids the paper's case `2 β = 1`, until it passes `1 / 2`; then the linear bound
  `‖m(y)‖ ≤ K y` follows (`Words.exists_norm_le_mul`);
- the derivative at `0`: the quotients `m(y) / y` satisfy a Cauchy estimate
  (`Words.norm_quotient_sub_le`) from chains of equal steps and the defect bound, so they
  converge as `y → 0` (`Words.exists_tendsto_quotient`);
- the logarithm, by Tannery's theorem, as in the proof of Proposition 7.19 (ALG-111)
  (`Words.eq_neg_log_smul`), in place of the second proof's bound through
  `sup_{t ≤ y} |g(t)| / t`.

Uses `Words.PrimitiveCycle`, `Words.weight`, `Words.weight_const`,
`Words.weight_eq_letterCounts`, `Words.binaryCycleCount`, `Words.binaryCycleCount_left`,
`Words.binaryCycleCount_right`, `Words.binaryCycleCount_le_pow` and `Words.cycleCount` of
`PrimitiveWords`, and `Words.hasSum_by_length`, `Words.hasSum_by_letterCounts` and
`Words.eq_neg_log_smul` of `ForcedLogarithm`. No declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The defect of `m` at `a` and `b`: merging two edges of weights `a` and `b`, the words `a`
and `b` give the terms `m(a)` and `m(b)`, and the rest is the sum over the words with both
letters. If `‖m(y)‖ ≤ K y ^ β` near `0`, the defect is at most `16 K (a b) ^ β`. -/
theorem norm_defect_le (m : ℝ → E) {x₁ K β : ℝ} (hx₁ : x₁ ≤ 1) (hK : 0 ≤ K) (hβ : 0 < β)
    (hsmall : x₁ ^ β ≤ 1 / 4)
    (hm : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y ^ β)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ x₁)
    (h2 : HasSum (fun p : ℕ × ℕ => (binaryCycleCount p.1 p.2 : ℝ) • m (a ^ p.1 * b ^ p.2))
      (m (a + b))) :
    ‖m (a + b) - m a - m b‖ ≤ 16 * K * (a * b) ^ β := by
  classical
  set f : ℕ × ℕ → E := fun p => (binaryCycleCount p.1 p.2 : ℝ) • m (a ^ p.1 * b ^ p.2) with hf
  -- the terms with one letter
  set G : ℕ × ℕ → E := fun p => if p.1 = 0 ∨ p.2 = 0 then f p else 0 with hG
  have hGsum : HasSum G (m a + m b) := by
    have hsupp : ∀ p ∉ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)), G p = 0 := by
      rintro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
      simp only [G, f]
      split_ifs with h
      · rcases h with rfl | rfl
        · rw [binaryCycleCount_right]
          have : j ≠ 1 := fun h => hp.2 ⟨rfl, h⟩
          simp [this]
        · rw [binaryCycleCount_left]
          have : i ≠ 1 := fun h => hp.1 ⟨h, rfl⟩
          simp [this]
      · rfl
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional (ℕ × ℕ)) hsupp
    rw [Finset.sum_pair (by decide)] at h
    convert h using 1
    simp [G, f, binaryCycleCount_left, binaryCycleCount_right]
  -- the terms with both letters, reindexed from `0`
  set F : ℕ × ℕ → E := fun p => f (p.1 + 1, p.2 + 1) with hFdef
  have hF : HasSum F (m (a + b) - m a - m b) := by
    have h1 : HasSum (fun p => f p - G p) (m (a + b) - (m a + m b)) := h2.sub hGsum
    rw [sub_sub]
    have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) := by
      intro p q h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    rw [← hinj.hasSum_iff] at h1
    · convert h1 using 1
      funext p
      simp [G, F]
    · rintro ⟨i, j⟩ hp
      have : i = 0 ∨ j = 0 := by
        by_contra hc
        push Not at hc
        exact hp ⟨(i - 1, j - 1), by simp only [Prod.mk.injEq]; omega⟩
      simp [G, this]
  -- the bound on the terms with both letters
  set s := a ^ β with hs
  set t := b ^ β with ht
  have ha1 : a ≤ x₁ := by linarith
  have hb1 : b ≤ x₁ := by linarith
  have hs0 : 0 ≤ s := Real.rpow_nonneg ha.le β
  have ht0 : 0 ≤ t := Real.rpow_nonneg hb.le β
  have hs1 : s ≤ 1 / 4 := (Real.rpow_le_rpow ha.le ha1 hβ.le).trans hsmall
  have ht1 : t ≤ 1 / 4 := (Real.rpow_le_rpow hb.le hb1 hβ.le).trans hsmall
  have hgeo_s : HasSum (fun i : ℕ => (2 * s) ^ i) (1 - 2 * s)⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by linarith)
  have hgeo_t : HasSum (fun j : ℕ => (2 * t) ^ j) (1 - 2 * t)⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by linarith)
  have hprod : HasSum (fun p : ℕ × ℕ => (2 * s) ^ p.1 * (2 * t) ^ p.2)
      ((1 - 2 * s)⁻¹ * (1 - 2 * t)⁻¹) := by
    refine hgeo_s.mul hgeo_t (summable_mul_of_summable_norm ?_ ?_)
    · simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s)] using
        hgeo_s.summable
    · simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t)] using
        hgeo_t.summable
  have hbound : ∀ p : ℕ × ℕ, ‖F p‖ ≤ 4 * K * s * t * ((2 * s) ^ p.1 * (2 * t) ^ p.2) := by
    rintro ⟨i, j⟩
    have hy0 : 0 < a ^ (i + 1) * b ^ (j + 1) := by positivity
    have hy1 : a ^ (i + 1) * b ^ (j + 1) ≤ x₁ := by
      have h1 : a ^ (i + 1) ≤ a := pow_le_of_le_one ha.le (by linarith) (by omega)
      have h2 : b ^ (j + 1) ≤ 1 := pow_le_one₀ hb.le (by linarith)
      calc a ^ (i + 1) * b ^ (j + 1) ≤ a * 1 := by gcongr
        _ ≤ x₁ := by linarith
    have hL := binaryCycleCount_le_pow (i + 1) (j + 1)
    have hL' : (binaryCycleCount (i + 1) (j + 1) : ℝ) ≤ 2 ^ (i + 1 + (j + 1)) := by
      exact_mod_cast hL
    have hpow : (a ^ (i + 1) * b ^ (j + 1)) ^ β = s ^ (i + 1) * t ^ (j + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm ha.le,
        ← Real.rpow_pow_comm hb.le]
    calc ‖F (i, j)‖ = (binaryCycleCount (i + 1) (j + 1) : ℝ) *
          ‖m (a ^ (i + 1) * b ^ (j + 1))‖ := by
          simp [F, f, norm_smul]
      _ ≤ 2 ^ (i + 1 + (j + 1)) * (K * (s ^ (i + 1) * t ^ (j + 1))) := by
          gcongr
          rw [← hpow]
          exact hm _ hy0 hy1
      _ = 4 * K * s * t * ((2 * s) ^ i * (2 * t) ^ j) := by ring
  have hle := hF.norm_le_of_bounded (hprod.mul_left (4 * K * s * t)) hbound
  have hst : 4 * K * s * t * ((1 - 2 * s)⁻¹ * (1 - 2 * t)⁻¹) ≤ 16 * K * (s * t) := by
    have h1 : (1 - 2 * s)⁻¹ ≤ 2 := by
      calc (1 - 2 * s)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have h2 : (1 - 2 * t)⁻¹ ≤ 2 := by
      calc (1 - 2 * t)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have h3 : (1 - 2 * s)⁻¹ * (1 - 2 * t)⁻¹ ≤ 4 := by
      have := mul_le_mul h1 h2 (inv_nonneg.mpr (by linarith)) (by norm_num)
      linarith
    have h4 : 0 ≤ 4 * K * s * t := by positivity
    calc 4 * K * s * t * ((1 - 2 * s)⁻¹ * (1 - 2 * t)⁻¹) ≤ 4 * K * s * t * 4 := by gcongr
      _ = 16 * K * (s * t) := by ring
  rw [Real.mul_rpow ha.le hb.le]
  linarith


omit [NormedSpace ℝ E] in
/-- Halving: a bound on `(x₁ / 2, x₁]` that the step from `2 y` to `y` keeps holds on
`(0, x₁]`. -/
theorem norm_le_of_halving (m : ℝ → E) (B : ℝ → ℝ) {x₁ : ℝ} (hx₁ : 0 < x₁)
    (hbase : ∀ y, x₁ / 2 < y → y ≤ x₁ → ‖m y‖ ≤ B y)
    (hstep : ∀ y, 0 < y → 2 * y ≤ x₁ → ‖m (2 * y)‖ ≤ B (2 * y) → ‖m y‖ ≤ B y) :
    ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ B y := by
  have key : ∀ r : ℕ, ∀ y, 0 < y → x₁ / 2 < 2 ^ r * y → 2 ^ r * y ≤ x₁ → ‖m y‖ ≤ B y := by
    intro r
    induction r with
    | zero => intro y _ h1 h2; simp only [pow_zero, one_mul] at h1 h2; exact hbase y h1 h2
    | succ r ih =>
      intro y hy h1 h2
      have h2' : 2 * y ≤ x₁ := by
        have : 2 * y ≤ 2 ^ (r + 1) * y := by
          apply mul_le_mul_of_nonneg_right _ hy.le
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      apply hstep y hy h2'
      apply ih (2 * y) (by positivity)
      · rw [← mul_assoc, ← pow_succ]; exact h1
      · rw [← mul_assoc, ← pow_succ]; exact h2
  intro y hy hyx
  obtain ⟨r, hr1, hr2⟩ := exists_nat_pow_near (x := x₁ / y) (y := 2)
    (by rw [le_div_iff₀ hy]; linarith) (by norm_num)
  refine key r y hy ?_ ?_
  · rw [pow_succ] at hr2
    calc x₁ / 2 = x₁ / y * y / 2 := by field_simp
      _ < 2 ^ r * 2 * y / 2 := by gcongr
      _ = 2 ^ r * y := by ring
  · rw [le_div_iff₀ hy] at hr1; exact hr1

theorem norm_le_half_add (m : ℝ → E) {y D : ℝ} (h : ‖m (2 * y) - (2 : ℝ) • m y‖ ≤ D) :
    ‖m y‖ ≤ (‖m (2 * y)‖ + D) / 2 := by
  have : m y = (1 / 2 : ℝ) • (m (2 * y) - (m (2 * y) - (2 : ℝ) • m y)) := by
    rw [sub_sub_cancel, smul_smul]; norm_num
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := norm_sub_le (m (2 * y)) (m (2 * y) - (2 : ℝ) • m y)
  linarith

/-- Raising the exponent: from `‖m(y)‖ ≤ K y ^ β` and the bound `K₂ y ^ (2 β)` on the defect
`m(2y) - 2 m(y)`, a bound `K' y ^ γ` for any `γ < 1` with `γ ≤ 2 β`. -/
theorem exists_norm_le_rpow (m : ℝ → E) {x₁ K K₂ β γ : ℝ} (hx₁ : 0 < x₁) (hx₁1 : x₁ ≤ 1)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγβ : γ ≤ 2 * β)
    (hm : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y ^ β)
    (hδ : ∀ y, 0 < y → 2 * y ≤ x₁ → ‖m (2 * y) - (2 : ℝ) • m y‖ ≤ K₂ * y ^ (2 * β)) :
    ∃ K', 0 ≤ K' ∧ ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K' * y ^ γ := by
  have hq : (2 : ℝ) ^ (γ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < 1 - (2 : ℝ) ^ (γ - 1) := by linarith
  set K' := max (K / (x₁ / 2) ^ γ) (K₂ / (2 * (1 - (2 : ℝ) ^ (γ - 1)))) with hK'
  have hK'0 : 0 ≤ K' := le_max_of_le_left (div_nonneg hK (by positivity))
  refine ⟨K', hK'0, norm_le_of_halving m (fun y => K' * y ^ γ) hx₁ ?_ ?_⟩
  · intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    calc ‖m y‖ ≤ K * y ^ β := hm y hy0 hy2
      _ ≤ K * 1 := by gcongr; exact Real.rpow_le_one hy0.le (by linarith) hβ.le
      _ = K / (x₁ / 2) ^ γ * (x₁ / 2) ^ γ := by
        rw [div_mul_cancel₀ _ (by positivity)]; ring
      _ ≤ K' * y ^ γ := by
        gcongr
        exact le_max_left _ _
  · intro y hy h2y hprev
    have hy1 : y ≤ 1 := by linarith
    have h1 := norm_le_half_add m (hδ y hy h2y)
    have h2 : (2 * y) ^ γ = 2 ^ γ * y ^ γ := Real.mul_rpow (by norm_num) hy.le
    have h3 : y ^ (2 * β) ≤ y ^ γ := Real.rpow_le_rpow_of_exponent_ge hy hy1 hγβ
    have h4 : (2 : ℝ) ^ γ = 2 * 2 ^ (γ - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    have h5 : K₂ ≤ K' * (2 * (1 - (2 : ℝ) ^ (γ - 1))) := by
      rw [← div_le_iff₀ (by positivity)]; exact le_max_right _ _
    have hyγ : 0 ≤ y ^ γ := Real.rpow_nonneg hy.le γ
    calc ‖m y‖ ≤ (‖m (2 * y)‖ + K₂ * y ^ (2 * β)) / 2 := h1
      _ ≤ (K' * (2 * y) ^ γ + K₂ * y ^ γ) / 2 := by gcongr
      _ = K' * 2 ^ (γ - 1) * y ^ γ + K₂ / 2 * y ^ γ := by rw [h2, h4]; ring
      _ ≤ K' * 2 ^ (γ - 1) * y ^ γ + K' * (1 - (2 : ℝ) ^ (γ - 1)) * y ^ γ := by
        gcongr; linarith
      _ = K' * y ^ γ := by ring

/-- The linear bound: once `2 β > 1`, `‖m(y)‖ ≤ K' y` near `0`. -/
theorem exists_norm_le_mul (m : ℝ → E) {x₁ K K₂ β : ℝ} (hx₁ : 0 < x₁) (hx₁1 : x₁ ≤ 1)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hβ : 1 < 2 * β)
    (hm : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y ^ β)
    (hδ : ∀ y, 0 < y → 2 * y ≤ x₁ → ‖m (2 * y) - (2 : ℝ) • m y‖ ≤ K₂ * y ^ (2 * β)) :
    ∃ K', 0 ≤ K' ∧ ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K' * y := by
  have hq : 1 < (2 : ℝ) ^ (2 * β - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  set D := K₂ / (2 * ((2 : ℝ) ^ (2 * β - 1) - 1)) with hD
  have hD0 : 0 ≤ D := div_nonneg hK₂ (by nlinarith)
  set K' := 2 * (K + D) / x₁ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hmain := norm_le_of_halving m (fun y => K' * y - D * y ^ (2 * β)) hx₁ ?_ ?_
  · refine ⟨K', hK'0, fun y hy0 hy1 => ?_⟩
    have := hmain y hy0 hy1
    have : 0 ≤ D * y ^ (2 * β) := mul_nonneg hD0 (Real.rpow_nonneg hy0.le _)
    linarith
  · intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    have hy1' : y ≤ 1 := by linarith
    have e1 : y ^ β ≤ 1 := Real.rpow_le_one hy0.le hy1' (by linarith)
    have e2 : y ^ (2 * β) ≤ 1 := Real.rpow_le_one hy0.le hy1' (by linarith)
    have e3 : K + D ≤ K' * y := by
      rw [hK', div_mul_eq_mul_div, le_div_iff₀ hx₁]
      nlinarith
    calc ‖m y‖ ≤ K * y ^ β := hm y hy0 hy2
      _ ≤ K * 1 := by gcongr
      _ ≤ K' * y - D * y ^ (2 * β) := by nlinarith
  · intro y hy h2y hprev
    have h1 := norm_le_half_add m (hδ y hy h2y)
    have h2 : (2 * y) ^ (2 * β) = 2 ^ (2 * β) * y ^ (2 * β) := Real.mul_rpow (by norm_num) hy.le
    have h4 : (2 : ℝ) ^ (2 * β) = 2 * 2 ^ (2 * β - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    have h5 : K₂ = 2 * D * ((2 : ℝ) ^ (2 * β - 1) - 1) := by
      rw [hD]; field_simp
    calc ‖m y‖ ≤ (‖m (2 * y)‖ + K₂ * y ^ (2 * β)) / 2 := h1
      _ ≤ (K' * (2 * y) - D * (2 * y) ^ (2 * β) + K₂ * y ^ (2 * β)) / 2 := by gcongr
      _ = K' * y - D * y ^ (2 * β) := by rw [h2, h4, h5]; ring


/-- Chains of equal steps: from the bound `K₂ a b` on the defect,
`‖m((n + 1) y) - (n + 1) m(y)‖ ≤ K₂ (n (n + 1) / 2) y ^ 2`. -/
theorem norm_chain_le (m : ℝ → E) {x₁ K₂ y : ℝ} (hy : 0 < y)
    (hδ : ∀ a b, 0 < a → 0 < b → a + b ≤ x₁ → ‖m (a + b) - m a - m b‖ ≤ K₂ * (a * b)) :
    ∀ n : ℕ, ((n : ℝ) + 1) * y ≤ x₁ →
      ‖m (((n : ℝ) + 1) * y) - ((n : ℝ) + 1) • m y‖ ≤
        K₂ * ((n : ℝ) * ((n : ℝ) + 1) / 2) * y ^ 2
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have h' : ((n : ℝ) + 1) * y ≤ x₁ := by nlinarith
    have ih := norm_chain_le m hy hδ n h'
    have hd := hδ (((n : ℝ) + 1) * y) y (by positivity) hy (by nlinarith)
    have e : m (((n : ℝ) + 1 + 1) * y) - ((n : ℝ) + 1 + 1) • m y =
        (m (((n : ℝ) + 1) * y) - ((n : ℝ) + 1) • m y) +
        (m (((n : ℝ) + 1) * y + y) - m (((n : ℝ) + 1) * y) - m y) := by
      rw [show ((n : ℝ) + 1) * y + y = ((n : ℝ) + 1 + 1) * y by ring, add_smul, one_smul]
      abel
    rw [e]
    calc _ ≤ ‖m (((n : ℝ) + 1) * y) - ((n : ℝ) + 1) • m y‖ +
          ‖m (((n : ℝ) + 1) * y + y) - m (((n : ℝ) + 1) * y) - m y‖ := norm_add_le _ _
      _ ≤ K₂ * ((n : ℝ) * ((n : ℝ) + 1) / 2) * y ^ 2 + K₂ * ((((n : ℝ) + 1) * y) * y) :=
          add_le_add ih hd
      _ = K₂ * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) / 2) * y ^ 2 := by ring

/-- The estimate behind the derivative at `0`: for `0 < y' < y ≤ x₁`, the quotients
`m(y) / y` and `m(y') / y'` differ by at most `K₂ y / 2 + 2 K y' / y + K₂ y'`. -/
theorem norm_quotient_sub_le (m : ℝ → E) {x₁ K K₂ : ℝ} (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hm : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y)
    (hδ : ∀ a b, 0 < a → 0 < b → a + b ≤ x₁ → ‖m (a + b) - m a - m b‖ ≤ K₂ * (a * b))
    {y y' : ℝ} (hy' : 0 < y') (hyy : y' < y) (hy : y ≤ x₁) :
    ‖y⁻¹ • m y - y'⁻¹ • m y'‖ ≤ K₂ / 2 * y + 2 * K * (y' / y) + K₂ * y' := by
  have hy0 : 0 < y := hy'.trans hyy
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, ((j : ℝ) + 1) * y' ≤ y ∧ y < ((j : ℝ) + 1 + 1) * y' := by
    have h1 : 1 ≤ ⌊y / y'⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hy']; linarith)
    refine ⟨⌊y / y'⌋₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, ← le_div_iff₀ hy']
      exact Nat.floor_le (div_pos hy0 hy').le
    · rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, ← div_lt_iff₀ hy']
      exact Nat.lt_floor_add_one _
  set z := ((j : ℝ) + 1) * y' with hz
  have hz0 : 0 < z := by positivity
  have hzx : z ≤ x₁ := hj1.trans hy
  -- the chain from `y'` to `z`
  have ha : ‖z⁻¹ • m z - y'⁻¹ • m y'‖ ≤ K₂ / 2 * y := by
    have hc := norm_chain_le m hy' hδ j hzx
    have e : z⁻¹ • m z - y'⁻¹ • m y' = z⁻¹ • (m z - ((j : ℝ) + 1) • m y') := by
      rw [smul_sub, smul_smul, hz]
      congr 2
      field_simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0)]
    calc z⁻¹ * ‖m z - ((j : ℝ) + 1) • m y'‖
        ≤ z⁻¹ * (K₂ * ((j : ℝ) * ((j : ℝ) + 1) / 2) * y' ^ 2) := by gcongr
      _ = K₂ / 2 * ((j : ℝ) * y') := by rw [hz]; field_simp
      _ ≤ K₂ / 2 * y := by gcongr; nlinarith
  -- the remainder from `z` to `y`
  have hb : ‖m y - m z‖ ≤ K₂ * y * y' + K * y' := by
    rcases (sub_nonneg.mpr hj1).eq_or_lt with h | h
    · rw [show y = z by linarith, sub_self, norm_zero]; positivity
    · set r := y - z with hr
      have hr1 : r < y' := by rw [hr]; nlinarith
      have hd := hδ z r hz0 h (by rw [hr]; linarith)
      have hmr := hm r h (by linarith)
      rw [show z + r = y by rw [hr]; ring] at hd
      calc ‖m y - m z‖ = ‖(m y - m z - m r) + m r‖ := by congr 1; abel
        _ ≤ ‖m y - m z - m r‖ + ‖m r‖ := norm_add_le _ _
        _ ≤ K₂ * (z * r) + K * r := add_le_add hd hmr
        _ ≤ K₂ * y * y' + K * y' := by
          have : z * r ≤ y * y' := mul_le_mul hj1 hr1.le h.le hy0.le
          nlinarith
  have hc : ‖y⁻¹ • m y - z⁻¹ • m z‖ ≤ K₂ * y' + 2 * K * (y' / y) := by
    have e : y⁻¹ • m y - z⁻¹ • m z = y⁻¹ • (m y - m z) + (y⁻¹ - z⁻¹) • m z := by
      rw [smul_sub, sub_smul]; abel
    have hzy : |y⁻¹ - z⁻¹| = z⁻¹ - y⁻¹ := by
      rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hz0 hj1))]; ring
    have hmz := hm z hz0 hzx
    rw [e]
    calc ‖y⁻¹ • (m y - m z) + (y⁻¹ - z⁻¹) • m z‖
        ≤ ‖y⁻¹ • (m y - m z)‖ + ‖(y⁻¹ - z⁻¹) • m z‖ := norm_add_le _ _
      _ = y⁻¹ * ‖m y - m z‖ + (z⁻¹ - y⁻¹) * ‖m z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hzy,
            abs_of_pos (inv_pos.mpr hy0)]
      _ ≤ y⁻¹ * (K₂ * y * y' + K * y') + (z⁻¹ - y⁻¹) * (K * z) := by
          gcongr
          rw [sub_nonneg]; exact inv_anti₀ hz0 hj1
      _ = K₂ * y' + K * (y' / y) + K * ((y - z) / y) := by field_simp
      _ ≤ K₂ * y' + 2 * K * (y' / y) := by
          have : (y - z) / y ≤ y' / y := by
            gcongr; rw [hz]; nlinarith
          nlinarith
  calc ‖y⁻¹ • m y - y'⁻¹ • m y'‖ = ‖(y⁻¹ • m y - z⁻¹ • m z) + (z⁻¹ • m z - y'⁻¹ • m y')‖ := by
        congr 1; abel
    _ ≤ ‖y⁻¹ • m y - z⁻¹ • m z‖ + ‖z⁻¹ • m z - y'⁻¹ • m y'‖ := norm_add_le _ _
    _ ≤ (K₂ * y' + 2 * K * (y' / y)) + K₂ / 2 * y := add_le_add hc ha
    _ = K₂ / 2 * y + 2 * K * (y' / y) + K₂ * y' := by ring

/-- The derivative at `0`, from the linear bound and the bound `K₂ a b` on the defect. -/
theorem exists_tendsto_quotient [CompleteSpace E] (m : ℝ → E) {x₁ K K₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁1 : x₁ ≤ 1) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hm : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y)
    (hδ : ∀ a b, 0 < a → 0 < b → a + b ≤ x₁ → ‖m (a + b) - m a - m b‖ ≤ K₂ * (a * b)) :
    ∃ v : E, Tendsto (fun y => y⁻¹ • m y) (𝓝[>] 0) (𝓝 v) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  set z := min x₁ (ε / (4 * (K₂ + 1))) with hz
  have hz0 : 0 < z := lt_min hx₁ (by positivity)
  have hzx : z ≤ x₁ := min_le_left _ _
  have hz1 : z ≤ 1 := hzx.trans hx₁1
  have hzε : K₂ / 2 * z < ε / 8 := by
    have h1 : z ≤ ε / (4 * (K₂ + 1)) := min_le_right _ _
    calc K₂ / 2 * z ≤ K₂ / 2 * (ε / (4 * (K₂ + 1))) := by gcongr
      _ = ε / 8 * (K₂ / (K₂ + 1)) := by field_simp; ring
      _ < ε / 8 * 1 := by
          gcongr
          rw [div_lt_one (by linarith)]; linarith
      _ = ε / 8 := mul_one _
  set η := min (1 / 2) (ε / (16 * (2 * K + K₂ + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : (2 * K + K₂) * η < ε / 16 := by
    have h1 : η ≤ ε / (16 * (2 * K + K₂ + 1)) := min_le_right _ _
    calc (2 * K + K₂) * η ≤ (2 * K + K₂) * (ε / (16 * (2 * K + K₂ + 1))) := by gcongr
      _ = ε / 16 * ((2 * K + K₂) / (2 * K + K₂ + 1)) := by field_simp
      _ < ε / 16 * 1 := by
          gcongr
          rw [div_lt_one (by linarith)]; linarith
      _ = ε / 16 := mul_one _
  set δ := z * η with hδdef
  have hδ0 : 0 < δ := mul_pos hz0 hη0
  have hδz : δ < z := by rw [hδdef]; nlinarith
  have hclose : ∀ y', 0 < y' → y' < δ → ‖z⁻¹ • m z - y'⁻¹ • m y'‖ < 3 * ε / 16 := by
    intro y' hy'0 hy'δ
    have hest := norm_quotient_sub_le m hK hK₂ hm hδ hy'0 (hy'δ.trans hδz) hzx
    have h1 : y' / z < η := by rw [div_lt_iff₀ hz0]; linarith
    have h2 : y' < η := by nlinarith
    have h3 : 2 * K * (y' / z) + K₂ * y' ≤ (2 * K + K₂) * η := by nlinarith
    linarith
  refine ⟨(fun y => y⁻¹ • m y) '' Set.Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT hδ0), ?_⟩
  rintro _ ⟨y', ⟨hy'0, hy'δ⟩, rfl⟩ _ ⟨y'', ⟨hy''0, hy''δ⟩, rfl⟩
  rw [dist_eq_norm]
  calc ‖y'⁻¹ • m y' - y''⁻¹ • m y''‖
      = ‖(z⁻¹ • m z - y''⁻¹ • m y'') - (z⁻¹ • m z - y'⁻¹ • m y')‖ := by congr 1; abel
    _ ≤ ‖z⁻¹ • m z - y''⁻¹ • m y''‖ + ‖z⁻¹ • m z - y'⁻¹ • m y'‖ := norm_sub_le _ _
    _ < 3 * ε / 16 + 3 * ε / 16 := add_lt_add (hclose y'' hy''0 hy''δ) (hclose y' hy'0 hy'δ)
    _ < ε := by linarith


/-- **Measurements of any sign**, the core of the second proof of Paper II (Algebra) at main
c21fa109, Corollary 7.26 (ALG-122), with values in a real Banach space and with weaker
hypotheses: the identity of two edges is assumed only near `0`, the identity of `k` edges of
equal weight only for infinitely many `k` at each point, and both only with unconditional
convergence. With the power bound `‖m(y)‖ ≤ C y ^ α` near `0`, `m(x) = -log(1 - x) v` on
`(0, 1)`. -/
theorem eq_neg_log_smul_of_merging [CompleteSpace E] (m : ℝ → E) {C α x₀ : ℝ}
    (hα : 0 < α) (hx₀ : 0 < x₀)
    (hD : ∀ y, 0 < y → y ≤ x₀ → ‖m y‖ ≤ C * y ^ α)
    (h2 : ∀ a b, 0 < a → 0 < b → a + b ≤ x₀ →
      HasSum (fun p : ℕ × ℕ => (binaryCycleCount p.1 p.2 : ℝ) • m (a ^ p.1 * b ^ p.2))
        (m (a + b)))
    (hk : ∀ x, 0 < x → x < 1 →
      ∃ᶠ k : ℕ in atTop, HasSum (fun n => (cycleCount k n : ℝ) • m ((x / k) ^ n)) (m x)) :
    ∃ v : E, ∀ x, 0 < x → x < 1 → m x = (-Real.log (1 - x)) • v := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hD x₀ hx₀ le_rfl)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hx₀ α)
  -- the exponent and the scale
  set α₀ := min α (1 / 2) with hα₀
  have hα₀0 : 0 < α₀ := lt_min hα (by norm_num)
  have hα₀α : α₀ ≤ α := min_le_left _ _
  have hα₀1 : α₀ ≤ 1 / 2 := min_le_right _ _
  set x₁ := min (min x₀ (1 / 2)) ((1 / 4 : ℝ) ^ α₀⁻¹) with hx₁
  have hx₁0 : 0 < x₁ := lt_min (lt_min hx₀ (by norm_num)) (by positivity)
  have hx₁x₀ : x₁ ≤ x₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hx₁1 : x₁ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hx₁α₀ : x₁ ^ α₀ ≤ 1 / 4 := by
    calc x₁ ^ α₀ ≤ ((1 / 4 : ℝ) ^ α₀⁻¹) ^ α₀ :=
          Real.rpow_le_rpow hx₁0.le (min_le_right _ _) hα₀0.le
      _ = 1 / 4 := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα₀0.ne', Real.rpow_one]
  have hsmall : ∀ β, α₀ ≤ β → x₁ ^ β ≤ 1 / 4 := fun β hβ =>
    (Real.rpow_le_rpow_of_exponent_ge hx₁0 hx₁1 hβ).trans hx₁α₀
  -- the defect at equal weights
  have hdouble : ∀ K β, 0 ≤ K → α₀ ≤ β → (∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y ^ β) →
      ∀ y, 0 < y → 2 * y ≤ x₁ → ‖m (2 * y) - (2 : ℝ) • m y‖ ≤ 16 * K * y ^ (2 * β) := by
    intro K β hK hβ hm y hy h2y
    have h := norm_defect_le m hx₁1 hK (hα₀0.trans_le hβ) (hsmall β hβ) hm hy hy (by linarith)
      (h2 y y hy hy (by linarith))
    rw [show y + y = 2 * y by ring, sub_sub, ← two_smul ℝ (m y)] at h
    rwa [Real.mul_rpow hy.le hy.le, ← Real.rpow_add hy, ← two_mul] at h
  -- raising the exponent above `1 / 2`
  have hraise : ∀ j : ℕ, ∃ K β, 0 ≤ K ∧ α₀ ≤ β ∧ β ≤ 3 / 4 ∧
      (1 / 2 < β ∨ (1 + (j : ℝ) / 2) * α₀ ≤ β) ∧
      ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K * y ^ β := by
    intro j
    induction j with
    | zero =>
      refine ⟨C, α₀, hC, le_rfl, by linarith, Or.inr (by simp), fun y hy hy1 => ?_⟩
      calc ‖m y‖ ≤ C * y ^ α := hD y hy (hy1.trans hx₁x₀)
        _ ≤ C * y ^ α₀ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hy (hy1.trans hx₁1) hα₀α) hC
    | succ j ih =>
      obtain ⟨K, β, hK, hβ0, hβ1, hβj, hm⟩ := ih
      by_cases hhalf : 1 / 2 < β
      · exact ⟨K, β, hK, hβ0, hβ1, Or.inl hhalf, hm⟩
      push Not at hhalf
      have hβj' : (1 + (j : ℝ) / 2) * α₀ ≤ β := hβj.resolve_left (by linarith)
      obtain ⟨K', hK', hm'⟩ := exists_norm_le_rpow m (γ := β + α₀ / 2) hx₁0 hx₁1 hK
        (by linarith) (hα₀0.trans_le hβ0) (by linarith) (by linarith) (by linarith) hm
        (hdouble K β hK hβ0 hm)
      refine ⟨K', β + α₀ / 2, hK', by linarith, by linarith, Or.inr ?_, hm'⟩
      push_cast
      linarith
  obtain ⟨K, β, hK, hβ0, -, hβj, hm⟩ := hraise ⌈α₀⁻¹⌉₊
  have hβ : 1 / 2 < β := by
    rcases hβj with h | h
    · exact h
    · have h1 : α₀⁻¹ ≤ (⌈α₀⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : 1 ≤ (⌈α₀⁻¹⌉₊ : ℝ) * α₀ := by
        rw [← inv_mul_cancel₀ hα₀0.ne']; gcongr
      nlinarith
  -- the linear bound
  obtain ⟨K₁, hK₁, hlin⟩ := exists_norm_le_mul m hx₁0 hx₁1 hK (by linarith) (by linarith) hm
    (hdouble K β hK hβ0 hm)
  -- the defect is at most `16 K₁ a b`
  have hlin' : ∀ y, 0 < y → y ≤ x₁ → ‖m y‖ ≤ K₁ * y ^ (1 : ℝ) := fun y hy hy1 => by
    rw [Real.rpow_one]; exact hlin y hy hy1
  have hδ : ∀ a b, 0 < a → 0 < b → a + b ≤ x₁ → ‖m (a + b) - m a - m b‖ ≤ 16 * K₁ * (a * b) :=
    fun a b ha hb hab => by
      have h := norm_defect_le m hx₁1 hK₁ one_pos (hsmall 1 (by linarith)) hlin' ha hb hab
        (h2 a b ha hb (hab.trans hx₁x₀))
      rwa [Real.rpow_one] at h
  -- the derivative at `0` and the logarithm
  obtain ⟨v, hv⟩ := exists_tendsto_quotient m hx₁0 hx₁1 hK₁ (by linarith) hlin hδ
  exact ⟨v, fun x hx0 hx1 => eq_neg_log_smul m hx₁0 hlin hv hx0 hx1 (hk x hx0 hx1)⟩


/-- **Measurements of any sign**, Paper II (Algebra) at main c21fa109, Corollary 7.26 (ALG-122),
for values in a real Banach space, as the paper remarks before its second proof. Let
`m : (0, 1) → E` satisfy `‖m(y)‖ ≤ C y ^ α` for `0 < y ≤ x₀`, and keep the measurement when `k`
parallel edges of weights `w₁, …, w_k` in `(0, 1)` with a sum less than `1` are merged, for every
`k ≥ 2`: the sum of `m` over the primitive words up to rotation, at their weights, converges
(unconditionally) to `m(w₁ + ⋯ + w_k)`. Then `m(x) = -log(1 - x) v` on `(0, 1)` for a vector
`v`. -/
theorem measurements_any_sign [CompleteSpace E] (m : ℝ → E) {C α x₀ : ℝ} (hα : 0 < α)
    (hx₀ : 0 < x₀) (hD : ∀ y, 0 < y → y ≤ x₀ → ‖m y‖ ≤ C * y ^ α)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      HasSum (fun c : PrimitiveCycle (Fin k) => m (weight w c.1)) (m (∑ i, w i))) :
    ∃ v : E, ∀ x, 0 < x → x < 1 → m x = (-Real.log (1 - x)) • v := by
  set x₂ := min x₀ (1 / 2) with hx₂
  have hx₂0 : 0 < x₂ := lt_min hx₀ (by norm_num)
  refine eq_neg_log_smul_of_merging m hα hx₂0
    (fun y hy hy2 => hD y hy (hy2.trans (min_le_left _ _))) ?_ ?_
  · intro a b ha hb hab
    have hab1 : a + b < 1 := hab.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    have hw : ∀ i, 0 < (![a, b] : Fin 2 → ℝ) i ∧ (![a, b] : Fin 2 → ℝ) i < 1 := by
      intro i
      fin_cases i
      · exact ⟨ha, by simp; linarith⟩
      · exact ⟨hb, by simp; linarith⟩
    have hs : ∑ i, (![a, b] : Fin 2 → ℝ) i = a + b := by simp [Fin.sum_univ_two]
    have h2 := h 2 le_rfl ![a, b] hw (by rw [hs]; exact hab1)
    rw [hs] at h2
    simp_rw [weight_eq_letterCounts] at h2
    exact hasSum_by_letterCounts (F := fun p : ℕ × ℕ => m (a ^ p.1 * b ^ p.2)) h2
  · intro x hx0 hx1
    refine ((eventually_ge_atTop 2).mono fun k hk => ?_).frequently
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hw : ∀ i : Fin k, 0 < (fun _ : Fin k => x / k) i ∧ (fun _ : Fin k => x / k) i < 1 := by
      intro _
      refine ⟨div_pos hx0 hk0, ?_⟩
      rw [div_lt_one hk0]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hsum : ∑ _i : Fin k, x / k = x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hk' := h k hk (fun _ => x / k) hw (by rw [hsum]; exact hx1)
    rw [hsum] at hk'
    simp_rw [weight_const] at hk'
    exact hasSum_by_length (F := fun n => m ((x / k) ^ n)) hk'

end Banach

/-- **Measurements of any sign**, Paper II (Algebra) at main c21fa109, Corollary 7.26 (ALG-122),
as stated there. Let `m : (0, 1) → ℝ` satisfy `|m(x)| ≤ C x ^ α` for `0 < x ≤ x₀`.
Suppose that, for every `k ≥ 2` and all weights `w₁, …, w_k` in `(0, 1)` with a sum less than
`1`, the sum of `m` over the primitive words up to rotation, at their weights, converges
absolutely and equals `m(w₁ + ⋯ + w_k)`. Then `m(x) = -c log(1 - x)` on `(0, 1)` for some real
`c`. -/
theorem measurements_any_sign_real (m : ℝ → ℝ) {C α x₀ : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀)
    (hD : ∀ x, 0 < x → x ≤ x₀ → |m x| ≤ C * x ^ α)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
      Summable (fun c : PrimitiveCycle (Fin k) => |m (weight w c.1)|) ∧
        ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) = m (∑ i, w i)) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) := by
  obtain ⟨v, hv⟩ := measurements_any_sign m hα hx₀ hD fun k hk w hw hs => by
    obtain ⟨habs, heq⟩ := h k hk w hw hs
    rw [← heq]
    exact (Summable.of_abs habs).hasSum
  exact ⟨v, fun x hx0 hx1 => by rw [hv x hx0 hx1, smul_eq_mul]; ring⟩

end Words
end Contraction
