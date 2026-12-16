import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# First-order determinants over commutative rings

No field or general inverse operation is needed. A perturbation
factored as A * C has a determinant variation computed by trace C.
The square-zero form yields Jacobi's identity for any derivation
when its entrywise derivative has such a factorization.
-/

namespace Contraction
namespace MatrixVariation

open Matrix Polynomial
universe u v w
variable {n : Type u} {R : Type v} {S : Type w}
variable [Fintype n] [DecidableEq n] [CommRing R]

/-- First variation for a factored perturbation, valid even for
singular A. An actual inverse is only needed to find C for arbitrary
perturbations. -/
theorem coeff_det_add_factored (A C : Matrix n n R) :
    (Matrix.det (A.map Polynomial.C +
      (Polynomial.X : R[X]) • (A * C).map Polynomial.C)).coeff 1 =
      A.det * C.trace := by
  have h : A.map Polynomial.C +
      (Polynomial.X : R[X]) • (A * C).map Polynomial.C =
      A.map Polynomial.C * (1 + (Polynomial.X : R[X]) • C.map Polynomial.C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.map_mul]
  rw [h, Matrix.det_mul]
  have hd : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (Polynomial.C.map_det A).symm
  rw [hd, Polynomial.coeff_C_mul, Matrix.coeff_det_one_add_X_smul_one]

/-- Square-zero specialization of the same first-order factorization.
This is an exact ring identity, not an approximation. -/
theorem det_add_factored_squareZero (A C : Matrix n n R) (t : R)
    (ht : t * t = 0) :
    (A + t • (A * C)).det = A.det * (1 + C.trace * t) := by
  have h : A + t • (A * C) = A * (1 + t • C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [h, Matrix.det_mul, Matrix.det_one_add_smul]
  simp only [pow_two, ht, mul_zero, add_zero]

section Derivation

variable [CommRing S] [Algebra R S]

/-- The first jet of a derivation is a ring homomorphism into the
square-zero extension. -/
def jet (D : Derivation R S S) : S →+* TrivSqZeroExt S S where
  toFun a := (a, D a)
  map_zero' := TrivSqZeroExt.ext rfl (D.map_zero)
  map_one' := TrivSqZeroExt.ext rfl (D.map_one_eq_zero)
  map_add' a b := TrivSqZeroExt.ext rfl (D.map_add a b)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change D (a * b) = a * D b + D a * b
      rw [D.leibniz]
      simp only [smul_eq_mul]
      rw [mul_comm b (D a)]

/-- Jacobi's identity in factorized form: if the entrywise derivative
is A * C, the derivative of det A is det A times trace C. No
multiplicative inverse or division on the base ring is assumed. -/
theorem derivation_det_factored (D : Derivation R S S) (A C : Matrix n n S)
    (h : A * C = A.map D) :
    D A.det = A.det * C.trace := by
  let i : S →+* TrivSqZeroExt S S := TrivSqZeroExt.inlHom S S
  let t : TrivSqZeroExt S S := TrivSqZeroExt.inr (1 : S)
  have ht : t * t = 0 := TrivSqZeroExt.inr_mul_inr S _ _
  have hj : A.map (jet D) = A.map i + t • ((A.map i) * (C.map i)) := by
    rw [← Matrix.map_mul, h]
    apply Matrix.ext
    intro a b
    apply TrivSqZeroExt.ext
    · change A a b = A a b + 0 * D (A a b)
      simp
    · change D (A a b) = 0 + (0 * 0 + 1 * D (A a b))
      simp
  have hdet := (jet D).map_det A
  change jet D A.det = (A.map (jet D)).det at hdet
  rw [hj, det_add_factored_squareZero _ _ t ht] at hdet
  have hA : (A.map i).det = i A.det := (i.map_det A).symm
  have hC : (C.map i).trace = i C.trace := by
    simp [Matrix.trace, map_sum]
  rw [hA, hC] at hdet
  have hs := congrArg TrivSqZeroExt.snd hdet
  change D A.det = A.det * (0 + (C.trace * 1 + 0 * 0)) +
    0 * (1 + C.trace * 0) at hs
  simpa using hs

end Derivation
end MatrixVariation
end Contraction
