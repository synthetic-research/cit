import TranscendentalSyntaxMathlib.Analysis.MeasurementDerivations
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Polynomial generators

Corollary "Polynomial generators", being placed in Paper II Section 7.4 (on Paper II (Algebra) at
main 1bc4e5e9, Proposition 7.17 (ALG-122) and Remark 7.18 (ALG-123)): if, for all positive
weights `w₁, …, w_k`, the ratio `A(w_u) / w_u` is a polynomial `Q` in the letter counts
`α(u) ∈ ℕ^k` of the words `u` (`Words.PolynomialRatio`), then `A` satisfies (Adm)
(`Words.PolynomialRatio.admissible`), and for an additive `A` merging keeps `m_A`
(`Words.PolynomialRatio.mergingKeeps`). As `w_u = w^α(u)` and every `α ∈ ℕ^k` counts the
letters of some word, this is the corollary's hypothesis on `A(w^α) / w^α`. The bound is
`|Q(α)| ≤ K (1 + |α|)^r` with `r` the total degree (`Words.abs_eval_le`).

The ratio is a polynomial for the identity (`Words.polynomialRatio_id`), for sums and real
multiples (`Words.PolynomialRatio.add`, `Words.PolynomialRatio.const_mul`), and after a
derivation (`Words.PolynomialRatio.derivation_comp`): `D(w_u Q(α)) = w_u (Q(α) ∑_j α_j D(w_j) /
w_j + Q^D(α))`, where `Q^D` applies `D` to the coefficients of `Q` (`Words.derivationCoeffs`), as
`D` vanishes on the integers. So the corollary holds for every real linear combination of the
identity and of composites `D₁ ∘ ⋯ ∘ D_r` of derivations (`Words.derivationComposite`,
`Words.polynomialRatio_derivationComposite`).

Uses `Words.summable_wordWeight_mul_length_pow` and `Words.derivation_wordWeight` of
`MeasurementDerivations`; `Words.Admissible`, `Words.ofGenerator` and
`Words.mergingKeeps_iff_additive` of `MeasurementClassification`; and `Words.MergingKeeps`,
`Words.wordWeight` and `Words.wordWeight_pos` of `MeasurementWords`. No declaration of the core is
used.
-/

namespace Contraction
namespace Words

open MvPolynomial

/-- The letter counts of a word in the letters `Fin k`, as real numbers. -/
def wordCounts {k : ℕ} (u : List (Fin k)) : Fin k → ℝ := fun j => (u.count j : ℝ)

/-- A sum over the letters of a word, regrouped by letters. -/
theorem list_sum_map_eq_sum_wordCounts {k : ℕ} (f : Fin k → ℝ) (u : List (Fin k)) :
    (u.map f).sum = ∑ j, wordCounts u j * f j := by
  induction u with
  | nil => simp [wordCounts]
  | cons a u ih =>
    simp only [List.map_cons, List.sum_cons, ih, wordCounts, List.count_cons, beq_iff_eq]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring

theorem sum_wordCounts {k : ℕ} (u : List (Fin k)) : ∑ j, wordCounts u j = u.length := by
  have h := list_sum_map_eq_sum_wordCounts (fun _ => (1 : ℝ)) u
  simpa using h.symm

/-- The hypothesis of Corollary "Polynomial generators": for all positive weights `w₁, …, w_k`,
`A(w_u) = w_u Q(α(u))` for a polynomial `Q` in the letter counts `α(u)` of the words `u`. -/
def PolynomialRatio (A : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ w : Fin k → ℝ, (∀ i, 0 < w i) → ∃ Q : MvPolynomial (Fin k) ℝ,
    ∀ u : List (Fin k), A (wordWeight w u) = wordWeight w u * eval (wordCounts u) Q

/-- A polynomial is bounded by `K (1 + |x|₁) ^ r`, with `K` the sum of the absolute values of its
coefficients and `r` its total degree. -/
theorem abs_eval_le {k : ℕ} (Q : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    |eval x Q| ≤ (∑ m ∈ Q.support, |Q.coeff m|) * (1 + ∑ j, |x j|) ^ Q.totalDegree := by
  have hB : 1 ≤ 1 + ∑ j, |x j| := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j)]
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  calc |∏ j, x j ^ m j| = ∏ j, |x j| ^ m j := by
        rw [Finset.abs_prod]
        simp [abs_pow]
    _ ≤ ∏ j, (1 + ∑ i, |x i|) ^ m j := by
        gcongr with j
        have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (x i))
          (Finset.mem_univ j)
        linarith
    _ = (1 + ∑ i, |x i|) ^ (m.sum fun _ e => e) := by
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    _ ≤ (1 + ∑ i, |x i|) ^ Q.totalDegree := pow_le_pow_right₀ hB (le_totalDegree hm)

/-- Corollary "Polynomial generators", being placed in Paper II Section 7.4: a polynomial ratio
gives (Adm), as `|A(w_u)| / |u| ≤ K 2 ^ r w_u |u| ^ r` for nonempty words `u`. -/
theorem PolynomialRatio.admissible {A : ℝ → ℝ} (hA : PolynomialRatio A) : Admissible A := by
  intro k _ w hw hS
  obtain ⟨Q, hQ⟩ := hA k w hw
  set K := ∑ m ∈ Q.support, |Q.coeff m| with hKdef
  set r := Q.totalDegree with hr
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
    ((summable_wordWeight_mul_length_pow hw hS r).mul_left (K * 2 ^ r))
  rcases Nat.eq_zero_or_pos u.length with hu | hu
  · rw [hu, Nat.cast_zero, div_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_pos hw u).le (by positivity))
  have hW := wordWeight_pos hw u
  have hN : (1 : ℝ) ≤ u.length := by exact_mod_cast hu
  rw [hQ u, abs_mul, abs_of_pos hW, div_le_iff₀ (by linarith)]
  have h1 := abs_eval_le Q (wordCounts u)
  have hsum : ∑ j, |wordCounts u j| = u.length := by
    rw [← sum_wordCounts]
    exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (by simp [wordCounts])
  rw [hsum] at h1
  have h2 : (1 + (u.length : ℝ)) ^ r ≤ 2 ^ r * (u.length : ℝ) ^ r := by
    rw [← mul_pow]
    gcongr
    linarith
  calc wordWeight w u * |eval (wordCounts u) Q|
      ≤ wordWeight w u * (K * (2 ^ r * (u.length : ℝ) ^ r)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = K * 2 ^ r * (wordWeight w u * (u.length : ℝ) ^ r) * 1 := by ring
    _ ≤ K * 2 ^ r * (wordWeight w u * (u.length : ℝ) ^ r) * u.length := by gcongr

/-- Corollary "Polynomial generators", being placed in Paper II Section 7.4: for an additive
`A` with a polynomial ratio, merging keeps `m_A`. -/
theorem PolynomialRatio.mergingKeeps (A : ℝ →+ ℝ) (hA : PolynomialRatio A) :
    MergingKeeps (ofGenerator A) :=
  mergingKeeps_iff_additive.mpr ⟨A, hA.admissible, fun _ _ _ => rfl⟩

/-! ## Which generators have a polynomial ratio -/

theorem polynomialRatio_id : PolynomialRatio id := fun _ _ _ => ⟨1, fun u => by simp⟩

theorem PolynomialRatio.add {A B : ℝ → ℝ} (hA : PolynomialRatio A) (hB : PolynomialRatio B) :
    PolynomialRatio fun x => A x + B x := fun k w hw => by
  obtain ⟨Q, hQ⟩ := hA k w hw
  obtain ⟨R, hR⟩ := hB k w hw
  exact ⟨Q + R, fun u => by
    show A (wordWeight w u) + B (wordWeight w u) = _
    rw [hQ, hR, map_add]
    ring⟩

theorem PolynomialRatio.const_mul {A : ℝ → ℝ} (c : ℝ) (hA : PolynomialRatio A) :
    PolynomialRatio fun x => c * A x := fun k w hw => by
  obtain ⟨Q, hQ⟩ := hA k w hw
  exact ⟨C c * Q, fun u => by
    show c * A (wordWeight w u) = _
    rw [hQ, map_mul, eval_C]
    ring⟩

/-- The polynomial `Q^D`: the coefficients of `Q` replaced by their images under `D`. -/
noncomputable def derivationCoeffs (D : Derivation ℚ ℝ ℝ) {k : ℕ} (Q : MvPolynomial (Fin k) ℝ) :
    MvPolynomial (Fin k) ℝ :=
  ∑ m ∈ Q.support, monomial m (D (Q.coeff m))

/-- `D(Q(α)) = Q^D(α)` at letter counts, as `D` vanishes on the integers. -/
theorem derivation_eval_wordCounts (D : Derivation ℚ ℝ ℝ) {k : ℕ} (Q : MvPolynomial (Fin k) ℝ)
    (u : List (Fin k)) :
    D (eval (wordCounts u) Q) = eval (wordCounts u) (derivationCoeffs D Q) := by
  rw [eval_eq', derivationCoeffs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hn : ∏ i, wordCounts u i ^ m i = ((∏ i, u.count i ^ m i : ℕ) : ℝ) := by
    simp [wordCounts]
  rw [hn, D.leibniz, D.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- Corollary "Polynomial generators": a derivation keeps a polynomial ratio, raising its degree
by at most `1`. -/
theorem PolynomialRatio.derivation_comp (D : Derivation ℚ ℝ ℝ) {A : ℝ → ℝ}
    (hA : PolynomialRatio A) : PolynomialRatio fun x => D (A x) := fun k w hw => by
  obtain ⟨Q, hQ⟩ := hA k w hw
  refine ⟨Q * ∑ j, X j * C (D (w j) / w j) + derivationCoeffs D Q, fun u => ?_⟩
  show D (A (wordWeight w u)) = _
  rw [hQ u, D.leibniz, derivation_wordWeight D (fun i => (hw i).ne') u,
    derivation_eval_wordCounts, list_sum_map_eq_sum_wordCounts]
  simp only [map_add, map_mul, map_sum, eval_C, eval_X, smul_eq_mul]
  ring

/-- The composite `D₁ ∘ ⋯ ∘ D_r` of a list of derivations, as an additive map. -/
noncomputable def derivationComposite (Ds : List (Derivation ℚ ℝ ℝ)) : ℝ →+ ℝ :=
  Ds.foldr (fun D f => (D : ℝ →ₗ[ℚ] ℝ).toAddMonoidHom.comp f) (AddMonoidHom.id ℝ)

/-- Corollary "Polynomial generators", being placed in Paper II Section 7.4: a composite of
derivations has a polynomial ratio, so merging keeps its measurement; and so do real linear
combinations with the identity, by `Words.PolynomialRatio.add` and
`Words.PolynomialRatio.const_mul`. -/
theorem polynomialRatio_derivationComposite (Ds : List (Derivation ℚ ℝ ℝ)) :
    PolynomialRatio (derivationComposite Ds) := by
  induction Ds with
  | nil => exact polynomialRatio_id
  | cons D Ds ih => exact ih.derivation_comp D

end Words
end Contraction
