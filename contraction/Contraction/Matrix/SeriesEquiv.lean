import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices of formal series and formal series of matrices

Transpose the coefficient and matrix indices. This is a ring
equivalence, including for noncommutative coefficients, and is
independent of geometric inversion or differentiation.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {n : Type u} {R : Type v} [Semiring R] [Fintype n] [DecidableEq n]

/-- Read a matrix-valued series entrywise. -/
noncomputable def entries (f : PowerSeries (Matrix n n R)) : Matrix n n (PowerSeries R) :=
  fun i j => PowerSeries.mk (fun m => f.coeff m i j)

/-- Collect the coefficient matrices of a matrix of series. -/
noncomputable def pack (A : Matrix n n (PowerSeries R)) : PowerSeries (Matrix n n R) :=
  PowerSeries.mk (fun m i j => (A i j).coeff m)

@[simp] theorem coeff_entries (f : PowerSeries (Matrix n n R))
    (m : Nat) (i j : n) : (entries f i j).coeff m = f.coeff m i j :=
  PowerSeries.coeff_mk _ _

@[simp] theorem coeff_pack (A : Matrix n n (PowerSeries R))
    (m : Nat) (i j : n) : (pack A).coeff m i j = (A i j).coeff m := by
  exact congrArg (fun M : Matrix n n R => M i j)
    (PowerSeries.coeff_mk m (fun k => (fun i j => (A i j).coeff k : Matrix n n R)))

@[simp] theorem pack_entries (f : PowerSeries (Matrix n n R)) :
    pack (entries f) = f := by
  apply PowerSeries.ext
  intro m
  apply Matrix.ext
  intro i j
  rw [coeff_pack, coeff_entries]

@[simp] theorem entries_pack (A : Matrix n n (PowerSeries R)) :
    entries (pack A) = A := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro m
  rw [coeff_entries, coeff_pack]


/-- The canonical coefficient transpose preserves convolution and
matrix multiplication, not merely the additive structure. -/
noncomputable def coefficientEquiv : PowerSeries (Matrix n n R) ≃+* Matrix n n (PowerSeries R) where
  toFun := entries
  invFun := pack
  left_inv := pack_entries
  right_inv := entries_pack
  map_add' f g := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro m
    change (entries (f + g) i j).coeff m =
      (entries f i j + entries g i j).coeff m
    rw [coeff_entries, map_add, map_add, coeff_entries, coeff_entries]
    rfl
  map_mul' f g := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro m
    change (entries (f * g) i j).coeff m = ((entries f * entries g) i j).coeff m
    rw [coeff_entries, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
      Matrix.sum_apply]
    simp only [Matrix.mul_apply, PowerSeries.coeff_mul, coeff_entries]
    exact Finset.sum_comm

/-- Constant matrix coefficient zero is exactly entrywise constant
coefficient zero; no finite-support assumption on the series. -/
theorem constantCoeff_pack_eq_zero_iff (A : Matrix n n (PowerSeries R)) :
    (pack A).constantCoeff = 0 ↔ ∀ i j, (A i j).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  constructor
  · intro h i j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_pack]
    exact congrArg (fun M : Matrix n n R => M i j) h
  · intro h
    apply Matrix.ext
    intro i j
    rw [coeff_pack, PowerSeries.coeff_zero_eq_constantCoeff_apply, h i j]
    rfl

/-- Taking a trace commutes with extracting any coefficient. -/
theorem coeff_trace_entries (f : PowerSeries (Matrix n n R)) (m : Nat) :
    (entries f).trace.coeff m = (f.coeff m).trace := by
  change (∑ i, entries f i i).coeff m = ∑ i, f.coeff m i i
  simp only [map_sum, coeff_entries]

end MatrixSeries
end Contraction
