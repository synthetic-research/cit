import TranscendentalSyntaxMathlib.Algebra.Matrix.SeriesEquiv
import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalGeometric

/-!
# Geometric inverse of a matrix of formal series

Transport the coefficientwise finite geometric inverse along the
matrix-series ring equivalence. Also retain coefficientwise agreement
with finite matrix sums, including after multiplication and trace.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {n : Type u} {R : Type v} [Fintype n] [DecidableEq n] [Ring R]

/-- The geometric inverse, represented as a matrix of formal series. -/
noncomputable def geometric (A : Matrix n n (PowerSeries R)) :
    Matrix n n (PowerSeries R) :=
  coefficientEquiv (FormalSeries.geometric (pack A))

/-- Transport the left inverse without a general matrix inversion operation. -/
theorem one_sub_mul_geometric (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    (1 - A) * geometric A = 1 := by
  have h := FormalSeries.one_sub_mul_geometric (pack A)
    ((constantCoeff_pack_eq_zero_iff A).mpr hA)
  have h' := congrArg (coefficientEquiv (n := n) (R := R)) h
  change coefficientEquiv ((1 - pack A) * FormalSeries.geometric (pack A)) =
    coefficientEquiv 1 at h'
  simp only [map_mul, map_sub, map_one] at h'
  change (1 - entries (pack A)) * geometric A = 1 at h'
  simpa only [entries_pack] using h'

/-- Transport the right inverse, independently of commutativity of R. -/
theorem geometric_mul_one_sub (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0) :
    geometric A * (1 - A) = 1 := by
  have h := FormalSeries.geometric_mul_one_sub (pack A)
    ((constantCoeff_pack_eq_zero_iff A).mpr hA)
  have h' := congrArg (coefficientEquiv (n := n) (R := R)) h
  change coefficientEquiv (FormalSeries.geometric (pack A) * (1 - pack A)) =
    coefficientEquiv 1 at h'
  simp only [map_mul, map_sub, map_one] at h'
  change geometric A * (1 - entries (pack A)) = 1 at h'
  simpa only [entries_pack] using h'

/-- `(1 - A)⁻¹ = 1 + A (1 - A)⁻¹`, for `(1 - A)⁻¹ = ∑_m Aᵐ`. -/
theorem geometric_eq_one_add_mul {A : Matrix n n (PowerSeries R)}
    (hA : ∀ i j, (A i j).constantCoeff = 0) : geometric A = 1 + A * geometric A := by
  have h := one_sub_mul_geometric A hA
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  exact h

/-- A product `Ω N` has no constant term when `Ω` has none, for rectangular matrices. -/
theorem constantCoeff_mul_eq_zero {l m p : Type*} [Fintype m] {Ω : Matrix l m (PowerSeries R)}
    {N : Matrix m p (PowerSeries R)} (hΩ : ∀ i j, (Ω i j).constantCoeff = 0) (i : l) (j : p) :
    ((Ω * N) i j).constantCoeff = 0 := by
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_eq_zero fun x _ => by rw [map_mul, hΩ, zero_mul]

/-- Powers cannot contribute below their exponent. -/
theorem coeff_pow_eq_zero_of_lt (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (k m : Nat) (hm : m < k) (i j : n) :
    ((A ^ k) i j).coeff m = 0 := by
  have h := FormalSeries.coeff_pow_eq_zero_of_lt (pack A)
    ((constantCoeff_pack_eq_zero_iff A).mpr hA) k m hm
  have he : entries (pack A ^ k) = A ^ k := by
    change coefficientEquiv (pack A ^ k) = _
    rw [map_pow]
    change entries (pack A) ^ k = _
    rw [entries_pack]
  rw [← he, coeff_entries, h]
  rfl

/-- For any cutoff N at least m, every entry of the geometric inverse
has the same m-th coefficient as the finite matrix sum through N. -/
theorem coeff_geometric_eq_partial (A : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (m N : Nat) (hN : m ≤ N) (i j : n) :
    (geometric A i j).coeff m =
      ((∑ k ∈ Finset.range (N + 1), A ^ k) i j).coeff m := by
  have hf := FormalSeries.coeff_localSum_eq_partial (fun k => pack A ^ k)
    (FormalSeries.coeff_pow_eq_zero_of_lt (pack A)
      ((constantCoeff_pack_eq_zero_iff A).mpr hA)) m N hN
  have he : entries (∑ k ∈ Finset.range (N + 1), pack A ^ k) =
      ∑ k ∈ Finset.range (N + 1), A ^ k := by
    change coefficientEquiv (∑ k ∈ Finset.range (N + 1), pack A ^ k) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_pow]
    change entries (pack A) ^ k = _
    rw [entries_pack]
  change (entries (FormalSeries.geometric (pack A)) i j).coeff m = _
  rw [coeff_entries, FormalSeries.geometric, hf, ← he, coeff_entries]

/-- Multiplication and trace also only read finitely many coefficients.
This is the truncation used in differentiating the harmonic trace. -/
theorem coeff_trace_geometric_mul_eq_partial
    (A B : Matrix n n (PowerSeries R))
    (hA : ∀ i j, (A i j).constantCoeff = 0)
    (m N : Nat) (hN : m ≤ N) :
    ((geometric A * B).trace).coeff m =
      (((∑ k ∈ Finset.range (N + 1), A ^ k) * B).trace).coeff m := by
  change (∑ i, (geometric A * B) i i).coeff m =
    (∑ i, ((∑ k ∈ Finset.range (N + 1), A ^ k) * B) i i).coeff m
  simp only [map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply FormalSeries.coeff_mul_congr
  · intro d hd
    exact coeff_geometric_eq_partial A hA d N (le_trans hd hN) i j
  · intro d _
    rfl

end MatrixSeries
end Contraction
