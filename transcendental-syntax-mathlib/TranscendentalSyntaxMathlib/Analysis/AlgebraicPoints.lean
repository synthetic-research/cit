import TranscendentalSyntaxMathlib.Analysis.MeasurementClassification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Module.Rat

/-!
# Measurements at algebraic points

Paper II (Algebra) at main c21fa109, Proposition 7.28 (*Algebraic points*, ALG-186): for `m`
that passes the test, let `A` be the additive extension of `A_m` (Theorem 7.20(1), ALG-180) and
`c = A(1)`; then `m(x) = -c log(1 - x)` at every real algebraic `x ∈ (0, 1)`, and
`c = m(1/2) / log 2` (`Words.MergingKeeps.eq_neg_log_of_isAlgebraic_of_eq_generator`; with `c`
written as `m(1/2) / log 2`, `Words.MergingKeeps.eq_neg_log_of_isAlgebraic`). An additive `A`
with (Adm) is `A(1)` times the identity on the real algebraic numbers
(`Words.Admissible.eq_mul_of_isAlgebraic`), so `m_A(z) = -A(1) log(1 - z)` at every real
algebraic `z ∈ (0, 1)` (`Words.Admissible.ofGenerator_eq_neg_log_of_isAlgebraic`).

The proof differs from the paper's, which writes `A` on `ℚ(x)` as a combination of the
embeddings of `ℚ(x)` into `ℂ` (Dedekind's independence of characters) and kills each coefficient
other than that of the inclusion by a generator `y` of `ℚ(x)`, found by weak approximation,
whose conjugate there is large. Here, for a rational `a` close to `x` and below it, `y = x - a`
is small and all its other conjugates are far from `0`. The sequence `t_n = A(y ^ n) - A(1) y ^ n`
satisfies the linear recurrence of the minimal polynomial of `y`, as `A` is linear over `ℚ`
(`Words.aeval_sequenceShift_apply`), and grows more slowly than `R ^ n` for every `R > y`, as
`A(z ^ n) / n` tends to `0` for each `z ∈ (0, 1)`. Dividing the recurrence by the factors
`X - ρ` of the other roots, one at a time (`Words.eq_zero_of_aeval_sequenceShift`), leaves
`t_{n + 1} = y t_n`, and `t_0 = 0`. So `A(y) = A(1) y`, and `A(x) = A(1) x`.

So only the growth of `A(z ^ n)` is used, not the merging test: an additive `A` with
`A(z ^ n) / n → 0` for each `z ∈ (0, 1)`, as when the series `∑ A(z ^ n) / n` converges at
each `z`, is `A(1)` times the identity on the real algebraic numbers
(`Words.additive_eq_mul_of_isAlgebraic`, `Words.additive_eq_mul_of_tendsto`).

Uses `Words.Admissible`, `Words.Admissible.summable_pow`, `Words.ofGenerator`,
`Words.MergingKeeps.existsUnique_additive_eq_generator`,
`Words.MergingKeeps.admissible_of_eq_generator` and
`Words.MergingKeeps.eq_ofGenerator_of_eq_generator` of `MeasurementClassification`,
`Words.generator` of `MeasurementGenerator`, `Words.MergingKeeps` of `MeasurementWords` and
`Words.hasSum_pow_div_nat` of `ForcedLogarithm`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

open Polynomial Filter Topology Asymptotics

/-! ## Linear recurrences -/

/-- The shift of complex sequences, `s ↦ (n ↦ s (n + 1))`. -/
noncomputable def sequenceShift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)

theorem sequenceShift_pow_apply (k : ℕ) (s : ℕ → ℂ) (n : ℕ) :
    (sequenceShift ^ k) s n = s (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (sequenceShift ^ k) s (n + 1) = s (n + (k + 1))
    rw [ih, add_assoc, add_comm 1 k]

/-- A polynomial in the shift: `p(E) s` at `n` is `∑_i p_i s_{n + i}`. -/
theorem aeval_sequenceShift_apply (p : ℂ[X]) (s : ℕ → ℂ) (n : ℕ) :
    aeval sequenceShift p s n =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * s (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, sequenceShift_pow_apply, smul_eq_mul]

theorem aeval_sequenceShift_X_sub_C (ρ : ℂ) (s : ℕ → ℂ) (n : ℕ) :
    aeval sequenceShift (X - C ρ) s n = s (n + 1) - ρ * s n := by
  simp [sequenceShift, LinearMap.funLeft_apply, Module.algebraMap_end_apply]

/-- `(E - ρ) s` grows as `s` does. -/
theorem isBigO_aeval_X_sub_C {s : ℕ → ℂ} {R : ℝ} (hs : s =O[atTop] fun n => R ^ n) (ρ : ℂ) :
    aeval sequenceShift (X - C ρ) s =O[atTop] fun n => R ^ n := by
  have h1 : (fun n => s (n + 1)) =O[atTop] fun n => R ^ n := by
    refine (hs.comp_tendsto (tendsto_add_atTop_nat 1)).trans ?_
    refine ((isBigO_refl (fun n : ℕ => R ^ n) atTop).const_mul_left R).congr_left fun n => ?_
    simp [pow_succ, mul_comm]
  exact (h1.sub (hs.const_mul_left ρ)).congr_left fun n =>
    (aeval_sequenceShift_X_sub_C ρ s n).symm

/-- A sequence killed by a product of factors `E - ρ`, all with `‖ρ‖ > r ≥ 0`, that grows more
slowly than `R ^ n` for every `R > r`, is zero. -/
theorem eq_zero_of_aeval_sequenceShift {r : ℝ} (hr : 0 ≤ r) (S : Multiset ℂ)
    (hS : ∀ ρ ∈ S, r < ‖ρ‖) (s : ℕ → ℂ) (hs : ∀ R, r < R → s =O[atTop] fun n => R ^ n)
    (h : aeval sequenceShift (S.map fun ρ => X - C ρ).prod s = 0) : s = 0 := by
  induction S using Multiset.induction_on generalizing s with
  | empty => simpa using h
  | cons ρ S ih =>
    have hρ : r < ‖ρ‖ := hS ρ (Multiset.mem_cons_self ρ S)
    have hv0 : aeval sequenceShift (X - C ρ) s = 0 := by
      refine ih (fun ρ' hρ' => hS ρ' (Multiset.mem_cons_of_mem hρ')) _
        (fun R hR => isBigO_aeval_X_sub_C (hs R hR) ρ) ?_
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_apply_eq_comp] at h
      exact h
    have hrec : ∀ n, s (n + 1) = ρ * s n := fun n => by
      have := congr_fun hv0 n
      rw [aeval_sequenceShift_X_sub_C] at this
      exact sub_eq_zero.mp this
    have hpow : ∀ n, s n = ρ ^ n * s 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [hrec, ihn, pow_succ]; ring
    by_contra hne
    have hs0 : s 0 ≠ 0 := fun h0 => hne (funext fun n => by rw [hpow n, h0, mul_zero]; rfl)
    obtain ⟨R, hR1, hR2⟩ := exists_between hρ
    have hO : (fun n : ℕ => ‖ρ‖ ^ n) =O[atTop] fun n => R ^ n := by
      have h2 : (fun n : ℕ => ‖ρ‖ ^ n) = fun n => ‖s 0‖⁻¹ * ‖s n‖ := by
        funext n
        rw [hpow n, norm_mul, norm_pow]
        field_simp
      rw [h2]
      exact (hs R hR1).norm_left.const_mul_left _
    have hρ0 : ‖ρ‖ ≠ 0 := (hr.trans_lt hρ).ne'
    exact isLittleO_irrefl (Eventually.frequently (Eventually.of_forall fun n => pow_ne_zero n hρ0))
      (hO.trans_isLittleO (isLittleO_pow_pow_of_lt_left (hr.trans hR1.le) hR2))

/-! ## Additive functions at algebraic points -/

/-- An additive function is linear over `ℚ`. -/
theorem additive_ratCast_mul (A : ℝ →+ ℝ) (q : ℚ) (z : ℝ) : A ((q : ℝ) * z) = (q : ℝ) * A z := by
  simpa [smul_eq_mul] using map_ratCast_smul A ℝ ℝ q z

/-- Paper II (Algebra) at main c21fa109, Proposition 7.28 (ALG-186), in the form used by its
proof and with a weaker hypothesis: an additive `A` such that `A(z ^ n)` grows more slowly than
`θ ^ n` for every `z ∈ (0, 1)` and every `θ > 1` is `A(1)` times the identity on the real
algebraic numbers. -/
theorem additive_eq_mul_of_isAlgebraic (A : ℝ →+ ℝ)
    (hA : ∀ z, 0 < z → z < 1 → ∀ θ : ℝ, 1 < θ → (fun n : ℕ => A (z ^ n)) =O[atTop] fun n => θ ^ n)
    {x : ℝ} (hx : IsAlgebraic ℚ x) : A x = A 1 * x := by
  classical
  have hxi : IsIntegral ℚ x := hx.isIntegral
  -- the roots of the minimal polynomial of `x` other than `x` keep a distance `δ` from `x`
  set Z : Set ℂ := (minpoly ℚ x).rootSet ℂ \ {(x : ℂ)} with hZ
  have hZf : Z.Finite := ((minpoly ℚ x).rootSet ℂ).toFinite.sdiff
  have hxZ : (x : ℂ) ∉ Z := fun h => h.2 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hZf.isClosed.isOpen_compl.mem_nhds hxZ)
  -- a rational `a` with `x - δ / 2 < a < x`, and `y = x - a`
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ / 2 < x by linarith)
  set y : ℝ := x - a with hy
  have hy0 : 0 < y := by linarith
  have hyδ : y < δ / 2 := by linarith
  have hyi : IsIntegral ℚ y := by
    simpa [hy] using hxi.sub (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := a))
  -- the minimal polynomial of `y`, over `ℂ`
  set p := minpoly ℚ y with hp
  set P : ℂ[X] := p.map (algebraMap ℚ ℂ) with hP
  have hPmon : P.Monic := (minpoly.monic hyi).map _
  have hPnd : P.roots.Nodup := nodup_roots ((minpoly.irreducible hyi).separable.map)
  have hPprod : (P.roots.map fun ρ => X - C ρ).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmon IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ ρ : ℂ, ρ ∈ P.roots ↔ aeval ρ p = 0 := fun ρ => by
    rw [mem_roots hPmon.ne_zero, IsRoot, hP, eval_map_algebraMap]
  have hyroot : (y : ℂ) ∈ P.roots := by
    rw [hroot, show (y : ℂ) = algebraMap ℝ ℂ y from rfl, aeval_algebraMap_apply, minpoly.aeval,
      map_zero]
  -- every other root has modulus more than `y`
  have hother : ∀ ρ ∈ P.roots.erase (y : ℂ), y < ‖ρ‖ := by
    intro ρ hρ
    obtain ⟨hρy, hρP⟩ := hPnd.mem_erase_iff.mp hρ
    have hρ0 : aeval ρ p = 0 := (hroot ρ).mp hρP
    obtain ⟨q, hq⟩ : p ∣ (minpoly ℚ x).comp (X + C a) := minpoly.dvd ℚ y (by
      rw [aeval_comp]
      simp [hy])
    have hσ : aeval (ρ + a) (minpoly ℚ x) = 0 := by
      have := congr_arg (aeval ρ) hq
      rw [map_mul, hρ0, zero_mul, aeval_comp] at this
      simpa using this
    have hσZ : ρ + (a : ℂ) ∈ Z := by
      refine ⟨mem_rootSet.mpr ⟨minpoly.ne_zero hxi, hσ⟩, fun h => hρy ?_⟩
      rw [Set.mem_singleton_iff] at h
      rw [hy]
      push_cast
      rw [← h]
      ring
    have hdist : δ ≤ ‖ρ + a - x‖ := by
      by_contra hlt
      exact hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)) hσZ
    have h1 : ‖ρ + a - x‖ ≤ ‖ρ‖ + y := by
      calc ‖ρ + a - x‖ = ‖ρ - (y : ℂ)‖ := by rw [hy]; push_cast; ring_nf
        _ ≤ ‖ρ‖ + ‖(y : ℂ)‖ := norm_sub_le _ _
        _ = ‖ρ‖ + y := by rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]
    linarith
  -- the sequence `t_n = A(y ^ n) - A(1) y ^ n`
  set t : ℕ → ℂ := fun n => ((A (y ^ n) - A 1 * y ^ n : ℝ) : ℂ) with ht
  -- it satisfies the recurrence of `p`
  have hrec : aeval sequenceShift P t = 0 := by
    funext n
    rw [aeval_sequenceShift_apply, hP, natDegree_map]
    have hpy : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * y ^ i = 0 := by
      have := minpoly.aeval ℚ y
      rw [aeval_eq_sum_range] at this
      simpa [Rat.smul_def] using this
    have hreal : ∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i : ℝ) * (A (y ^ (n + i)) - A 1 * y ^ (n + i)) = 0 := by
      have hterm : ∀ i, (p.coeff i : ℝ) * (A (y ^ (n + i)) - A 1 * y ^ (n + i)) =
          A ((p.coeff i : ℝ) * y ^ (n + i)) - A 1 * ((p.coeff i : ℝ) * y ^ (n + i)) := fun i => by
        rw [additive_ratCast_mul]
        ring
      have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * y ^ (n + i) = 0 := by
        have : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * y ^ (n + i) =
            y ^ n * ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ) * y ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]
          ring
        rw [this, hpy, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, hsum, map_zero, mul_zero, sub_zero]
    have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hreal
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast,
      Complex.ofReal_zero] at hcast
    simpa [ht, coeff_map] using hcast
  -- it grows more slowly than `R ^ n` for every `R > y`
  have htO : ∀ R, y < R → t =O[atTop] fun n => R ^ n := by
    intro R hR
    have hR0 : 0 < R := hy0.trans hR
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (one_div_lt_one_div_of_lt hy0 hR)
    have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq1
    have hz0 : 0 < (q : ℝ) * y := mul_pos hq0 hy0
    have hz1 : (q : ℝ) * y < 1 := by
      rw [lt_div_iff₀ hy0] at hq2
      linarith
    have hθ : 1 < (q : ℝ) * R := by
      rw [div_lt_iff₀ hR0] at hq1
      linarith
    have h2 : (fun n : ℕ => A (y ^ n)) =O[atTop] fun n => R ^ n := by
      have h3 : (fun n : ℕ => A (y ^ n)) = fun n => ((q : ℝ)⁻¹) ^ n * A (((q : ℝ) * y) ^ n) := by
        funext n
        rw [mul_pow, ← Rat.cast_pow, additive_ratCast_mul, Rat.cast_pow, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hq0.ne', one_pow, one_mul]
      have h4 : (fun n : ℕ => R ^ n) = fun n => ((q : ℝ)⁻¹) ^ n * ((q : ℝ) * R) ^ n := by
        funext n
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
      rw [h3, h4]
      exact (isBigO_refl _ _).mul (hA _ hz0 hz1 _ hθ)
    have h5 : (fun n : ℕ => A 1 * y ^ n) =O[atTop] fun n => R ^ n :=
      (isBigO_pow_pow_of_le_left hy0.le hR.le).const_mul_left _
    rw [← isBigO_norm_left]
    simp only [ht, Complex.norm_real]
    rw [isBigO_norm_left]
    exact h2.sub h5
  -- dividing by the other factors leaves `(E - y) t = 0`
  have hu : aeval sequenceShift (X - C (y : ℂ)) t = 0 := by
    refine eq_zero_of_aeval_sequenceShift hy0.le _ hother _
      (fun R hR => isBigO_aeval_X_sub_C (htO R hR) _) ?_
    have hfac : ((P.roots.erase (y : ℂ)).map fun ρ => X - C ρ).prod * (X - C (y : ℂ)) = P :=
      (mul_comm _ _).trans ((Multiset.prod_map_erase (f := fun ρ : ℂ => X - C ρ) hyroot).trans
        hPprod)
    have h := congr_arg (fun f => aeval sequenceShift f t) hfac
    simp only [map_mul, mul_apply_eq_comp] at h
    rw [h]
    exact hrec
  have h1 := congr_fun hu 0
  rw [aeval_sequenceShift_X_sub_C, Pi.zero_apply] at h1
  have h0 : t 0 = 0 := by simp [ht]
  rw [h0, mul_zero, sub_zero] at h1
  have h1' : ((A (y ^ (0 + 1)) - A 1 * y ^ (0 + 1) : ℝ) : ℂ) = 0 := h1
  have hAy : A y = A 1 * y := by
    rw [Complex.ofReal_eq_zero, zero_add, pow_one, sub_eq_zero] at h1'
    exact h1'
  have hxa : x = y + a := by rw [hy]; ring
  rw [hxa, map_add, hAy, ← mul_one (a : ℝ), additive_ratCast_mul]
  ring

/-- A sequence with `|f n| / n → 0` grows more slowly than `θ ^ n` for every `θ > 1`. -/
theorem isBigO_pow_of_tendsto {f : ℕ → ℝ} (hf : Tendsto (fun n => |f n| / n) atTop (𝓝 0))
    {θ : ℝ} (hθ : 1 < θ) : f =O[atTop] fun n => θ ^ n := by
  have ho : f =o[atTop] fun n => (n : ℝ) := by
    rw [← isLittleO_norm_left, isLittleO_iff_tendsto']
    · simpa [Real.norm_eq_abs] using hf
    · filter_upwards [eventually_ne_atTop 0] with n hn h
      exact absurd (Nat.cast_eq_zero.mp h) hn
  exact (ho.trans (isLittleO_coe_const_pow_of_one_lt hθ)).isBigO

/-- Proposition 7.28, for an additive `A` whose series `∑ A(z ^ n) / n` has terms that tend to
`0` at each `z ∈ (0, 1)` (as when it converges, even conditionally): `A` is `A(1)` times the
identity on the real algebraic numbers. -/
theorem additive_eq_mul_of_tendsto (A : ℝ →+ ℝ)
    (hA : ∀ z, 0 < z → z < 1 → Tendsto (fun n : ℕ => A (z ^ n) / n) atTop (𝓝 0))
    {x : ℝ} (hx : IsAlgebraic ℚ x) : A x = A 1 * x := by
  refine additive_eq_mul_of_isAlgebraic A (fun z hz0 hz1 θ hθ => isBigO_pow_of_tendsto ?_ hθ) hx
  simpa [abs_div] using (hA z hz0 hz1).abs

/-- Proposition 7.28: an additive function with (Adm), such as the additive extension of the
generator of a function that passes the test, is `A(1)` times the identity on the real algebraic
numbers. -/
theorem Admissible.eq_mul_of_isAlgebraic {A : ℝ →+ ℝ} (hadm : Admissible A) {x : ℝ}
    (hx : IsAlgebraic ℚ x) : A x = A 1 * x :=
  additive_eq_mul_of_isAlgebraic A (fun _ hz0 hz1 _ hθ =>
    isBigO_pow_of_tendsto (hadm.summable_pow hz0 hz1).tendsto_atTop_zero hθ) hx

/-- The measurement of an additive `A` with (Adm) at a real algebraic `z ∈ (0, 1)`:
`m_A(z) = -A(1) log(1 - z)`. -/
theorem Admissible.ofGenerator_eq_neg_log_of_isAlgebraic {A : ℝ →+ ℝ} (hadm : Admissible A)
    {z : ℝ} (hz : IsAlgebraic ℚ z) (hz0 : 0 < z) (hz1 : z < 1) :
    ofGenerator A z = -A 1 * Real.log (1 - z) := by
  rw [ofGenerator]
  have hterm : ∀ n : ℕ, A (z ^ n) / n = A 1 * (z ^ n / n) := fun n => by
    rw [hadm.eq_mul_of_isAlgebraic (hz.pow n)]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, (hasSum_pow_div_nat hz0.le hz1).tsum_eq]
  ring

/-- Paper II (Algebra) at main c21fa109, **Proposition 7.28** (*Algebraic points*, ALG-186), as
stated: for `m` that passes the test, the additive extension `A` of `A_m` (Theorem 7.20(1)) and
`c = A(1)`, `m(x) = -c log(1 - x)` at every real algebraic `x ∈ (0, 1)`, and
`c = m(1/2) / log 2`. -/
theorem MergingKeeps.eq_neg_log_of_isAlgebraic_of_eq_generator {m : ℝ → ℝ}
    (hm : MergingKeeps m) {A : ℝ →+ ℝ} (hA : ∀ y, 0 < y → y < 1 → A y = generator m y) :
    (∀ x, IsAlgebraic ℚ x → 0 < x → x < 1 → m x = -A 1 * Real.log (1 - x)) ∧
      A 1 = m (1 / 2) / Real.log 2 := by
  have key : ∀ z, IsAlgebraic ℚ z → 0 < z → z < 1 → m z = -A 1 * Real.log (1 - z) :=
    fun z hz hz0 hz1 => (hm.eq_ofGenerator_of_eq_generator hA hz0 hz1).trans
      ((hm.admissible_of_eq_generator hA).ofGenerator_eq_neg_log_of_isAlgebraic hz hz0 hz1)
  refine ⟨key, ?_⟩
  have h12 := key (1 / 2) (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 2 : ℚ))
    (by norm_num) (by norm_num)
  have hlog : Real.log (1 - 1 / 2) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [h12, hlog]
  field_simp

/-- **Proposition 7.28**, with `c` written as `m(1/2) / log 2`: a function that passes the test
is `-c log(1 - x)` at every real algebraic `x ∈ (0, 1)`, with `c = m(1/2) / log 2`. -/
theorem MergingKeeps.eq_neg_log_of_isAlgebraic {m : ℝ → ℝ} (hm : MergingKeeps m) {x : ℝ}
    (hx : IsAlgebraic ℚ x) (hx0 : 0 < x) (hx1 : x < 1) :
    m x = -(m (1 / 2) / Real.log 2) * Real.log (1 - x) := by
  obtain ⟨A, hA, -⟩ := hm.existsUnique_additive_eq_generator
  obtain ⟨key, hA1⟩ := hm.eq_neg_log_of_isAlgebraic_of_eq_generator hA
  rw [key x hx hx0 hx1, hA1]

end Words
end Contraction
