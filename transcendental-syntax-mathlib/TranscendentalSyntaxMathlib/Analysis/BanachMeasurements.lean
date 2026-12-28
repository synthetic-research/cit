import TranscendentalSyntaxMathlib.Analysis.MeasurementRegularity
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Measurements with values in a real Banach space

Theorems 7.24 and 7.25 of Paper II (Algebra) at main c21fa109 for values in a real Banach space,
as Remark 7.31 (*Values in a Banach space*, ALG-187) states them. The test in norm
(`Words.MergingKeepsIn`) is, for real values, the test of `Words.MergingKeeps`
(`Words.mergingKeepsIn_iff`), and every continuous linear functional takes a solution to a
solution (`Words.MergingKeepsIn.comp`).

- Theorem 7.24, its first sentence: `m(a + b - a b) = m(a) + m(b)` on `(0, 1)`
  (`Words.MergingKeepsIn.logarithmic_law`), from Theorem 7.24 for each functional and the
  Hahn-Banach theorem.
- Theorem 7.25 through a family of functionals that separates points: if each functional of the
  family takes `m` to some `-c log(1 - x)`, as Theorem 7.25 gives when the functional of `m` is
  bounded on one side on a set of positive measure, then `m(x) = -log(1 - x) v` on `(0, 1)`, with
  `v = m(1 - e⁻¹)` (`Words.eq_smul_neg_log_of_separating`). So a solution bounded in norm on a
  null-measurable set of positive measure, or on a non-meagre set with the Baire property, in
  `(0, 1)` is `-log(1 - x) v` (`Words.MergingKeepsIn.eq_smul_neg_log_of_measure`,
  `Words.MergingKeepsIn.eq_smul_neg_log_of_baire`). Under the remark's own hypothesis, each
  functional of the family bounded on one side on a Lebesgue measurable set of positive measure in
  `(0, 1)`, which may depend on the functional, `m(x) = -log(1 - x) v` for exactly one `v`
  (`Words.MergingKeepsIn.existsUnique_smul_neg_log_of_separating`).

Uses `Words.MergingKeeps.logarithmic_law` of `LogarithmicLaw`,
`Words.MergingKeeps.eq_neg_log_of_le_of_measure`, `Words.MergingKeeps.eq_neg_log_of_ge_of_measure`,
`Words.MergingKeeps.eq_neg_log_of_le_of_baire`,
`Words.oneSubExpNeg`, `Words.oneSubExpNeg_pos` and `Words.oneSubExpNeg_lt_one` of
`MeasurementRegularity`, `Words.MergingKeeps` of `MeasurementWords`, and `Words.PrimitiveCycle`
and `Words.weight` of `PrimitiveWords`; from Mathlib, the Hahn-Banach theorem in the form
`SeparatingDual.eq_iff_forall_dual_eq`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

open Filter Topology Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The merging test for a function with values in a real normed space: for every family of at
least two weights in `(0, 1)` with sum `S < 1`, the sum of `m` over the primitive words up to
rotation converges absolutely, in norm, and equals `m S`. -/
def MergingKeepsIn (m : ℝ → E) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    Summable (fun c : PrimitiveCycle (Fin k) => ‖m (weight w c.1)‖) ∧
      ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) = m (∑ i, w i)

/-- For real values the test in norm is the test of `MergingKeeps`. -/
theorem mergingKeepsIn_iff {m : ℝ → ℝ} : MergingKeepsIn m ↔ MergingKeeps m := by
  simp only [MergingKeepsIn, MergingKeeps, Real.norm_eq_abs]

variable {m : ℝ → E}

/-- **Theorem 7.25** through a family of functionals that separates points, as Remark 7.31
(ALG-187) of Paper II (Algebra) at main c21fa109 reads it: if every functional of the family
takes `m` to some `-c log(1 - x)` on `(0, 1)`, as Theorem 7.25 gives under a one-sided bound,
then `m(x) = -log(1 - x) v` on `(0, 1)`, with `v = m(1 - e⁻¹)`. -/
theorem eq_smul_neg_log_of_separating (F : Set (StrongDual ℝ E))
    (hF : ∀ v : E, (∀ φ ∈ F, φ v = 0) → v = 0)
    (h : ∀ φ ∈ F, ∃ c : ℝ, ∀ x, 0 < x → x < 1 → φ (m x) = -c * Real.log (1 - x)) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) : m x = (-Real.log (1 - x)) • m (oneSubExpNeg 1) := by
  rw [← sub_eq_zero]
  refine hF _ fun φ hφ => ?_
  obtain ⟨c, hc⟩ := h φ hφ
  have hlog : Real.log (1 - oneSubExpNeg 1) = -1 := by
    rw [oneSubExpNeg, sub_sub_cancel, Real.log_exp]
  rw [map_sub, map_smul, smul_eq_mul, hc x hx0 hx1,
    hc _ (oneSubExpNeg_pos one_pos) (oneSubExpNeg_lt_one 1), hlog]
  ring

theorem dual_apply_le_of_norm_le (φ : StrongDual ℝ E) {v : E} {M : ℝ} (hv : ‖v‖ ≤ M) : φ v ≤ ‖φ‖ * M :=
  (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg φ)))

theorem dual_separates_points (v : E) (hv : ∀ φ ∈ (univ : Set (StrongDual ℝ E)), φ v = 0) : v = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero fun φ => hv φ (mem_univ φ)

variable [CompleteSpace E]

/-- A continuous linear functional of a solution is a solution. -/
theorem MergingKeepsIn.comp (hm : MergingKeepsIn m) (φ : StrongDual ℝ E) :
    MergingKeeps fun x => φ (m x) := by
  intro k hk w hw hS
  obtain ⟨h1, h2⟩ := hm k hk w hw hS
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun c => ?_) (h1.mul_left ‖φ‖), ?_⟩
  · rw [← Real.norm_eq_abs]
    exact φ.le_opNorm _
  · show ∑' c : PrimitiveCycle (Fin k), φ (m (weight w c.1)) = φ (m (∑ i, w i))
    rw [← h2, φ.map_tsum h1.of_norm]

/-- **Theorem 7.24** (the logarithmic law), its first sentence, in a real Banach space, as
Remark 7.31 reads it:
`m(a + b - a b) = m(a) + m(b)` on `(0, 1)`. -/
theorem MergingKeepsIn.logarithmic_law (hm : MergingKeepsIn m) {a b : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) : m (a + b - a * b) = m a + m b := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  rw [map_add]
  exact (hm.comp φ).logarithmic_law ha0 ha1 hb0 hb1

/-- **Theorem 7.25** in a real Banach space, as Remark 7.31 reads it, on a measurable set: a
solution bounded in norm on a null-measurable set of positive measure in `(0, 1)` is
`-log(1 - x) v` on `(0, 1)`. -/
theorem MergingKeepsIn.eq_smul_neg_log_of_measure (hm : MergingKeepsIn m) {S : Set ℝ}
    (hS : NullMeasurableSet S volume) (hS01 : S ⊆ Ioo 0 1) (hpos : 0 < volume S) {M : ℝ}
    (hM : ∀ x ∈ S, ‖m x‖ ≤ M) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    m x = (-Real.log (1 - x)) • m (oneSubExpNeg 1) :=
  eq_smul_neg_log_of_separating univ dual_separates_points
    (fun φ _ => (hm.comp φ).eq_neg_log_of_le_of_measure hS hS01 hpos
      fun y hy => dual_apply_le_of_norm_le φ (hM y hy)) hx0 hx1

/-- **Theorem 7.25** in a real Banach space, on a Baire set: a solution bounded in norm on a
non-meagre set with the Baire property in `(0, 1)` is `-log(1 - x) v` on `(0, 1)`. -/
theorem MergingKeepsIn.eq_smul_neg_log_of_baire (hm : MergingKeepsIn m) {S : Set ℝ}
    (hS : BaireMeasurableSet S) (hnm : ¬IsMeagre S) (hS01 : S ⊆ Ioo 0 1) {M : ℝ}
    (hM : ∀ x ∈ S, ‖m x‖ ≤ M) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    m x = (-Real.log (1 - x)) • m (oneSubExpNeg 1) :=
  eq_smul_neg_log_of_separating univ dual_separates_points
    (fun φ _ => (hm.comp φ).eq_neg_log_of_le_of_baire hS hnm hS01
      fun y hy => dual_apply_le_of_norm_le φ (hM y hy)) hx0 hx1

/-- **Theorem 7.25 through functionals**, as Remark 7.31 (ALG-187) of Paper II (Algebra) at main
c21fa109 states it: if `m` passes the test in norm, and for each functional `φ` of a set that
separates points `φ ∘ m` is bounded on one side on a Lebesgue measurable set of positive measure
in `(0, 1)`, which may depend on `φ`, then `m(x) = -log(1 - x) v` on `(0, 1)` for exactly one
`v`. Each `φ ∘ m` passes the test (`MergingKeepsIn.comp`), so Theorem 7.25 gives its form. -/
theorem MergingKeepsIn.existsUnique_smul_neg_log_of_separating (hm : MergingKeepsIn m)
    (F : Set (StrongDual ℝ E)) (hF : ∀ v : E, (∀ φ ∈ F, φ v = 0) → v = 0)
    (h : ∀ φ ∈ F, ∃ S : Set ℝ, NullMeasurableSet S volume ∧ S ⊆ Ioo 0 1 ∧ 0 < volume S ∧
      ((∃ M, ∀ x ∈ S, φ (m x) ≤ M) ∨ ∃ M, ∀ x ∈ S, M ≤ φ (m x))) :
    ∃! v : E, ∀ x, 0 < x → x < 1 → m x = (-Real.log (1 - x)) • v := by
  have hc : ∀ φ ∈ F, ∃ c : ℝ, ∀ x, 0 < x → x < 1 → φ (m x) = -c * Real.log (1 - x) := by
    intro φ hφ
    obtain ⟨S, hS, hS01, hpos, ⟨M, hM⟩ | ⟨M, hM⟩⟩ := h φ hφ
    · exact (hm.comp φ).eq_neg_log_of_le_of_measure hS hS01 hpos hM
    · exact (hm.comp φ).eq_neg_log_of_ge_of_measure hS hS01 hpos hM
  refine ⟨m (oneSubExpNeg 1), fun x hx0 hx1 => eq_smul_neg_log_of_separating F hF hc hx0 hx1,
    fun v hv => ?_⟩
  have hlog : Real.log (1 - oneSubExpNeg 1) = -1 := by
    rw [oneSubExpNeg, sub_sub_cancel, Real.log_exp]
  have h1 := hv _ (oneSubExpNeg_pos one_pos) (oneSubExpNeg_lt_one 1)
  rw [hlog, neg_neg, one_smul] at h1
  exact h1.symm

end Words
end Contraction
