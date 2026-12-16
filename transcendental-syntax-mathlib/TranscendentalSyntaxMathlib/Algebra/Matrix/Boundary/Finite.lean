import TranscendentalSyntaxMathlib.Algebra.Matrix.PolynomialResponse
import TranscendentalSyntaxMathlib.Algebra.Matrix.RationalPrefix
import TranscendentalSyntaxMathlib.Algebra.Matrix.Boundary.Response

/-!
# Finite boundary comparison

Compare the boundary entries of the original finite polynomial
matrices, not a truncation of the eliminated adjacency. The common
cutoff is obtained from the two determinant/adjugate representations.
-/

namespace Contraction
namespace MatrixSeries

variable {R B H₁ H₂ : Type*} [CommRing R]
variable [Fintype B] [DecidableEq B]
variable [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]

/-- Effective adjacency of a polynomial block system. -/
noncomputable def polynomialEffective {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix (B ⊕ H) (B ⊕ H) (Polynomial R)) :=
  effectiveBoundary (polynomialEntries M).toBlocks₁₁
    (polynomialEntries M).toBlocks₁₂ (polynomialEntries M).toBlocks₂₁
    (polynomialEntries M).toBlocks₂₂

theorem polynomialEffective_zero_constant {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix (B ⊕ H) (B ⊕ H) (Polynomial R))
    (hM : ∀ i j, (M i j).coeff 0 = 0) (i j : B) :
    (polynomialEffective M i j).constantCoeff = 0 := by
  exact constantCoeff_effectiveBoundary _ _ _ _
    (fun x y => polynomialEntries_zero_constant M hM (Sum.inl x) (Sum.inl y))
    (fun x y => polynomialEntries_zero_constant M hM (Sum.inl x) (Sum.inr y)) i j

theorem geometric_polynomialEffective {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix (B ⊕ H) (B ⊕ H) (Polynomial R))
    (hM : ∀ i j, (M i j).coeff 0 = 0) :
    (geometric (polynomialEntries M)).toBlocks₁₁ = geometric (polynomialEffective M) := by
  have hz := polynomialEntries_zero_constant M hM
  have he := geometric_fromBlocks_toBlocks₁₁
    (polynomialEntries M).toBlocks₁₁ (polynomialEntries M).toBlocks₁₂
    (polynomialEntries M).toBlocks₂₁ (polynomialEntries M).toBlocks₂₂
    (fun i j => hz (Sum.inl i) (Sum.inl j))
    (fun i j => hz (Sum.inl i) (Sum.inr j))
    (fun i j => hz (Sum.inr i) (Sum.inl j))
    (fun i j => hz (Sum.inr i) (Sum.inr j))
  rw [Matrix.fromBlocks_toBlocks] at he
  exact he

omit [Fintype B] [DecidableEq B] [Fintype H₁] [DecidableEq H₁]
    [Fintype H₂] [DecidableEq H₂] in
theorem natDegree_one_sub_entry {n : Type*} [DecidableEq n]
    (M : Matrix n n (Polynomial R)) (ell : Nat)
    (hM : ∀ i j, (M i j).natDegree ≤ ell) (i j : n) :
    ((1 - M) i j).natDegree ≤ ell := by
  change ((1 : Matrix n n (Polynomial R)) i j - M i j).natDegree ≤ ell
  apply le_trans (Polynomial.natDegree_sub_le _ _)
  apply max_le
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · exact hM i j

/-- Finite prefix comparison of two full responses, at any selected
entries (the two finite control types need not be the same). -/
theorem polynomial_response_entry_eq_iff_prefix
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (M : Matrix n₁ n₁ (Polynomial R)) (N : Matrix n₂ n₂ (Polynomial R))
    (ell : Nat)
    (hM : ∀ i j, (M i j).coeff 0 = 0) (hN : ∀ i j, (N i j).coeff 0 = 0)
    (dM : ∀ i j, (M i j).natDegree ≤ ell) (dN : ∀ i j, (N i j).natDegree ≤ ell)
    (i j : n₁) (a b : n₂) :
    geometric (polynomialEntries M) i j = geometric (polynomialEntries N) a b ↔
      ∀ m ≤ (Fintype.card n₁ + Fintype.card n₂ - 1) * ell,
        (geometric (polynomialEntries M) i j).coeff m =
          (geometric (polynomialEntries N) a b).coeff m := by
  constructor
  · intro h m _
    rw [h]
  · intro h
    have h1 : 0 < Fintype.card n₁ := Fintype.card_pos_iff.mpr ⟨i⟩
    have h2 : 0 < Fintype.card n₂ := Fintype.card_pos_iff.mpr ⟨a⟩
    apply FormalSeries.eq_of_rational_prefix_bound _ _
      ((1 - M).adjugate i j) ((1 - N).adjugate a b)
      (1 - M).det (1 - N).det _ (polynomial_det_one_sub_constant M hM)
      (polynomial_det_one_sub_constant N hN)
      (polynomial_geometric_numerator M hM i j)
      (polynomial_geometric_numerator N hN a b) _ h
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    apply max_le
    · apply le_trans Polynomial.natDegree_mul_le
      calc
        _ ≤ Fintype.card n₂ * ell + (Fintype.card n₁ - 1) * ell :=
          Nat.add_le_add (natDegree_det_le _ ell (natDegree_one_sub_entry N ell dN))
            (natDegree_adjugate_le _ ell (natDegree_one_sub_entry M ell dM) i j)
        _ = _ := by rw [← Nat.add_mul]; congr 1; omega
    · apply le_trans Polynomial.natDegree_mul_le
      calc
        _ ≤ Fintype.card n₁ * ell + (Fintype.card n₂ - 1) * ell :=
          Nat.add_le_add (natDegree_det_le _ ell (natDegree_one_sub_entry M ell dM))
            (natDegree_adjugate_le _ ell (natDegree_one_sub_entry N ell dN) a b)
        _ = _ := by rw [← Nat.add_mul]; congr 1; omega

/-- Exact effective-boundary equality iff a bounded prefix of the
original boundary responses agrees. Empty boundaries are allowed,
in which case the entrywise condition is vacuous. -/
theorem polynomial_effective_eq_iff_prefix
    (M : Matrix (B ⊕ H₁) (B ⊕ H₁) (Polynomial R))
    (N : Matrix (B ⊕ H₂) (B ⊕ H₂) (Polynomial R)) (ell : Nat)
    (hM : ∀ i j, (M i j).coeff 0 = 0) (hN : ∀ i j, (N i j).coeff 0 = 0)
    (dM : ∀ i j, (M i j).natDegree ≤ ell) (dN : ∀ i j, (N i j).natDegree ≤ ell) :
    polynomialEffective M = polynomialEffective N ↔
      ∀ i j : B, ∀ m ≤ (Fintype.card (B ⊕ H₁) + Fintype.card (B ⊕ H₂) - 1) * ell,
        (geometric (polynomialEntries M) (Sum.inl i) (Sum.inl j)).coeff m =
          (geometric (polynomialEntries N) (Sum.inl i) (Sum.inl j)).coeff m := by
  have hEM := polynomialEffective_zero_constant M hM
  have hEN := polynomialEffective_zero_constant N hN
  have hrM := geometric_polynomialEffective M hM
  have hrN := geometric_polynomialEffective N hN
  constructor
  · intro h i j m _
    have he := congrArg geometric h
    rw [← hrM, ← hrN] at he
    exact congrArg (fun T : Matrix B B (PowerSeries R) => (T i j).coeff m) he
  · intro h
    have he : geometric (polynomialEffective M) = geometric (polynomialEffective N) := by
      rw [← hrM, ← hrN]
      apply Matrix.ext
      intro i j
      exact (polynomial_response_entry_eq_iff_prefix M N ell hM hN dM dN
        (Sum.inl i) (Sum.inl j) (Sum.inl i) (Sum.inl j)).mpr (h i j)
    have hs : 1 - polynomialEffective M = 1 - polynomialEffective N := by
      calc
        1 - polynomialEffective M = (1 - polynomialEffective M) *
            (geometric (polynomialEffective N) * (1 - polynomialEffective N)) := by
          rw [geometric_mul_one_sub _ hEN, mul_one]
        _ = 1 - polynomialEffective N := by
          rw [← he, ← mul_assoc, one_sub_mul_geometric _ hEM, one_mul]
    exact sub_right_inj.mp hs

end MatrixSeries
end Contraction
