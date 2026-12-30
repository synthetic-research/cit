import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Trace of a differentiated matrix power

Entrywise derivation is not scalar differentiation of a commuting
matrix variable. Cyclic invariance of trace is what permits collecting
all terms. The strengthened identity with an extra power avoids an
explicit expansion into a sum of noncommuting matrix products.
-/

namespace Contraction
namespace MatrixVariation

universe u v w
variable {n : Type u} {R : Type v} {S : Type w}
variable [Fintype n] [CommRing R] [CommRing S] [Algebra R S]

/-- The entrywise Leibniz rule for matrix multiplication. -/
theorem map_derivation_mul (D : Derivation R S S) (A B : Matrix n n S) :
    (A * B).map D = A * B.map D + A.map D * B := by
  apply Matrix.ext
  intro i j
  change D (∑ k, A i k * B k j) =
    (∑ k, A i k * D (B k j)) + (∑ k, D (A i k) * B k j)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [D.leibniz]
  simp only [smul_eq_mul, mul_comm (B k j) (D (A i k))]

/-- A scalar derivation commutes with taking the trace of a matrix. -/
theorem derivation_trace (D : Derivation R S S) (A : Matrix n n S) :
    D A.trace = (A.map D).trace := by
  simp [Matrix.trace, map_sum]

/-- `A K N = ∑_{i,j} K_{ij} A_{·i} N_{j·}`, for rectangular matrices over a commutative
semiring. -/
theorem mul_mul_eq_sum_smul_vecMulVec {l m p q α : Type*} [Fintype m] [Fintype p]
    [CommSemiring α] (A : Matrix l m α) (K : Matrix m p α) (N : Matrix p q α) :
    A * K * N = ∑ i, ∑ j, K i j • Matrix.vecMulVec (fun a => A a i) (fun b => N j b) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq n]

omit [Fintype n] in
/-- A derivation, applied entrywise, vanishes on the identity matrix. -/
theorem map_derivation_one (D : Derivation R S S) : (1 : Matrix n n S).map D = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs
  · exact D.map_one_eq_zero
  · exact map_zero D

/-- Strengthened trace identity with an additional power of the
undifferentiated matrix. The proof uses cyclic invariance, not
commutation of a matrix with its entrywise derivative. -/
theorem trace_mul_map_derivation_pow (D : Derivation R S S) (M : Matrix n n S)
    (a b : Nat) :
    (M ^ a * (M ^ (b + 1)).map D).trace =
      (b + 1) • (M ^ (a + b) * M.map D).trace := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [pow_succ M (b + 1), map_derivation_mul, mul_add, Matrix.trace_add]
    have h₁ : (M ^ a * (M ^ (b + 1) * M.map D)).trace =
        (M ^ (a + (b + 1)) * M.map D).trace := by
      rw [← mul_assoc, ← pow_add]
    have h₂ : (M ^ a * ((M ^ (b + 1)).map D * M)).trace =
        (b + 1) • (M ^ (a + (b + 1)) * M.map D).trace := by
      rw [Matrix.trace_mul_cycle', ← mul_assoc, ← pow_succ', ih (a + 1)]
      rw [show a + 1 + b = a + (b + 1) by omega]
    rw [h₁, h₂]
    simp only [succ_nsmul]
    abel

/-- Derivative of the trace of a positive matrix power over any
commutative algebra. No division by its exponent is used here. -/
theorem derivation_trace_pow_succ (D : Derivation R S S) (M : Matrix n n S)
    (b : Nat) :
    D (M ^ (b + 1)).trace = (b + 1) • (M ^ b * M.map D).trace := by
  rw [derivation_trace]
  simpa only [pow_zero, one_mul, Nat.zero_add] using
    trace_mul_map_derivation_pow D M 0 b

end MatrixVariation
end Contraction
