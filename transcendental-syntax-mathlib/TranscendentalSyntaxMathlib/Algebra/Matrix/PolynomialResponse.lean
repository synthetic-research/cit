import TranscendentalSyntaxMathlib.Algebra.Matrix.FormalLogDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial numerators and denominators of geometric responses

Work over a commutative coefficient ring, including Laurent charge
algebras. The adjugate identity uses the two-sided formal geometric
inverse, not division in the coefficient ring.
-/

namespace Contraction
namespace MatrixSeries

universe u v
variable {n : Type u} {R : Type v} [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant degree is bounded by the sum of column bounds. -/
theorem natDegree_det_le_sum (A : Matrix n n (Polynomial R)) (bound : n → Nat)
    (h : ∀ i j, (A i j).natDegree ≤ bound j) :
    A.det.natDegree ≤ ∑ j, bound j := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_intCast, zero_add]
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  exact Finset.sum_le_sum (fun j _ => h (σ j) j)

/-- Uniform entry degree bound for the determinant. -/
theorem natDegree_det_le (A : Matrix n n (Polynomial R)) (ell : Nat)
    (h : ∀ i j, (A i j).natDegree ≤ ell) :
    A.det.natDegree ≤ Fintype.card n * ell := by
  simpa using natDegree_det_le_sum A (fun _ => ell) h

/-- A cofactor loses one column of positive possible degree. This
also handles the one-state case, in which the adjugate is constant. -/
theorem natDegree_adjugate_le (A : Matrix n n (Polynomial R)) (ell : Nat)
    (h : ∀ i j, (A i j).natDegree ≤ ell) (i j : n) :
    (A.adjugate i j).natDegree ≤ (Fintype.card n - 1) * ell := by
  classical
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, ← Matrix.updateCol_transpose]
  let bound : n → Nat := fun k => if k = j then 0 else ell
  have hb : ∀ x y, ((A.transpose.updateCol j (Pi.single i 1)) x y).natDegree ≤ bound y := by
    intro x y
    by_cases hy : y = j
    · subst y
      rw [Matrix.updateCol_self]
      by_cases hx : x = i <;> simp [bound, hx]
    · rw [Matrix.updateCol_ne hy]
      simpa [bound, hy] using h y x
  apply le_trans (natDegree_det_le_sum _ bound hb)
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset n)) bound (Finset.mem_univ j)
  have hj : bound j = 0 := by simp [bound]
  rw [hj, add_zero] at hs
  rw [← hs]
  apply le_of_eq
  calc
    (∑ k ∈ (Finset.univ : Finset n).erase j, bound k) =
        ∑ _k ∈ (Finset.univ : Finset n).erase j, ell := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [bound, (Finset.mem_erase.mp hk).1]
    _ = (Fintype.card n - 1) * ell := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- A polynomial matrix included in formal power series. -/
noncomputable def polynomialEntries (A : Matrix n n (Polynomial R)) :
    Matrix n n (PowerSeries R) :=
  (Polynomial.coeToPowerSeries.ringHom (R := R)).mapMatrix A

theorem polynomialEntries_zero_constant (A : Matrix n n (Polynomial R))
    (hA : ∀ i j, (A i j).coeff 0 = 0) :
    ∀ i j, (polynomialEntries A i j).constantCoeff = 0 := by
  intro i j
  exact hA i j

/-- The denominator of the polynomial response is normalized. -/
theorem polynomial_det_one_sub_constant (A : Matrix n n (Polynomial R))
    (hA : ∀ i j, (A i j).coeff 0 = 0) :
    ((1 - A).det).coeff 0 = 1 := by
  have h := constantCoeff_det_one_sub (polynomialEntries A)
    (polynomialEntries_zero_constant A hA)
  have hm := (Polynomial.coeToPowerSeries.ringHom (R := R)).map_det (1 - A)
  rw [map_sub, map_one] at hm
  change ((1 - A).det : PowerSeries R) = (1 - polynomialEntries A).det at hm
  rw [← hm, Polynomial.constantCoeff_coe] at h
  exact h

/-- The adjugate is an exact polynomial numerator for each entry
of the geometric response, with common determinant denominator. -/
theorem polynomial_geometric_numerator (A : Matrix n n (Polynomial R))
    (hA : ∀ i j, (A i j).coeff 0 = 0) (i j : n) :
    ((1 - A).det : PowerSeries R) * geometric (polynomialEntries A) i j =
      ((1 - A).adjugate i j : PowerSeries R) := by
  let M := 1 - polynomialEntries A
  let G := geometric (polynomialEntries A)
  have hG : G * M = 1 :=
    geometric_mul_one_sub _ (polynomialEntries_zero_constant A hA)
  have h : M.adjugate = M.det • G := by
    calc
      M.adjugate = (G * M) * M.adjugate := by rw [hG, one_mul]
      _ = G * (M * M.adjugate) := by rw [mul_assoc]
      _ = M.det • G := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have he := congrArg (fun T : Matrix n n (PowerSeries R) => T i j) h
  change M.adjugate i j = M.det * G i j at he
  have hd := (Polynomial.coeToPowerSeries.ringHom (R := R)).map_det (1 - A)
  have ha := (Polynomial.coeToPowerSeries.ringHom (R := R)).map_adjugate (1 - A)
  rw [map_sub, map_one] at hd ha
  change ((1 - A).det : PowerSeries R) = M.det at hd
  change polynomialEntries ((1 - A).adjugate) = M.adjugate at ha
  have haij := congrArg (fun T : Matrix n n (PowerSeries R) => T i j) ha
  change ((1 - A).adjugate i j : PowerSeries R) = M.adjugate i j at haij
  rw [hd, haij, he]

end MatrixSeries
end Contraction
