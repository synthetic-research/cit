import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Harmonic

/-!
# One-edge determinant probes

An edge from j to i with scalar weight t measures the (i,j)
entry of the geometric response. Use rectangular determinant
exchange, so no division by a determinant is required.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {B : Type u} {R : Type v} [Fintype B] [DecidableEq B]
variable [CommRing R]

/-- A single indexed matrix edge, from source j to target i. -/
def edgeProbe (j i : B) (t : PowerSeries R) : Matrix B B (PowerSeries R) :=
  fun x y => if x = j ∧ y = i then t else 0

/-- Factor the determinant of a rank-one update using the particular
geometric inverse. The scalar response is the transposed edge entry. -/
theorem det_one_sub_add_edgeProbe (E : Matrix B B (PowerSeries R))
    (hE : ∀ i j, (E i j).constantCoeff = 0)
    (j i : B) (t : PowerSeries R) :
    (1 - (E + edgeProbe j i t)).det =
      (1 - E).det * (1 - t * geometric E i j) := by
  let C : Matrix B (Fin 1) (PowerSeries R) := fun x _ => if x = j then t else 0
  let V : Matrix (Fin 1) B (PowerSeries R) := fun _ y => if y = i then 1 else 0
  have hCV : C * V = edgeProbe j i t := by
    apply Matrix.ext
    intro x y
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    by_cases hx : x = j <;> by_cases hy : y = i <;>
      simp [C, V, edgeProbe, hx, hy]
  have hf : 1 - (E + edgeProbe j i t) =
      (1 - E) * (1 - (geometric E * C) * V) := by
    rw [← hCV, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, one_sub_mul_geometric E hE, Matrix.one_mul]
    abel
  have hGC : (geometric E * C) i 0 = geometric E i j * t := by
    rw [Matrix.mul_apply]
    simp [C, mul_ite]
  have hVGC : (V * (geometric E * C)) 0 0 = geometric E i j * t := by
    rw [Matrix.mul_apply]
    simp [V, ite_mul, hGC]
  rw [hf, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  change (1 - E).det * ((1 : Matrix (Fin 1) (Fin 1) (PowerSeries R)) 0 0 -
    (V * (geometric E * C)) 0 0) = _
  rw [Matrix.one_apply_eq, hVGC, mul_comm (geometric E i j) t]

variable [Algebra ℚ R]

/-- The increment of the harmonic measurement is a scalar formal
negative logarithm of a single entry of the geometric response. -/
theorem harmonic_add_edgeProbe (E : Matrix B B (PowerSeries R))
    (hE : ∀ i j, (E i j).constantCoeff = 0)
    (j i : B) (t : PowerSeries R) (ht : t.constantCoeff = 0) :
    harmonic (E + edgeProbe j i t) =
      harmonic E + negLogOneSub (t * geometric E i j) := by
  have hEn : ∀ x y, ((E + edgeProbe j i t) x y).constantCoeff = 0 := by
    intro x y
    change PowerSeries.constantCoeff (E x y + edgeProbe j i t x y) = 0
    rw [map_add, hE, zero_add]
    unfold edgeProbe
    split
    · exact ht
    · exact map_zero _
  have hq : (1 - t * geometric E i j).constantCoeff = 1 := by
    rw [map_sub, map_one, map_mul, ht, zero_mul, sub_zero]
  rw [harmonic_eq_negLogDet _ hEn, det_one_sub_add_edgeProbe E hE j i t,
    negLogOneSub_one_sub_mul _ _ (constantCoeff_det_one_sub E hE) hq,
    ← harmonic_eq_negLogDet E hE, sub_sub_cancel]

end MatrixSeries
end Contraction
