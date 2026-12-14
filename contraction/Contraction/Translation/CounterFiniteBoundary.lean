import Contraction.Translation.CounterFullAbstraction
import Contraction.Matrix.FiniteBoundary

/-!
# Finite boundary certificates for indexed counter sources

The polynomial representation is a finite sum of the original rule
monomials, and is proved equal to the existing source adjacency.
-/

namespace Contraction
namespace CyclicWord
namespace CounterRules

variable {K X I : Type*} {d : Nat} [CommSemiring K] [Fintype I]

open MatrixSeries

/-- The finite polynomial representation of the original source data. -/
noncomputable def polynomialAdjacency (P : CounterRules K X d I) :
    Matrix X X (Polynomial (AddMonoidAlgebra K (Fin d → Int))) := by
  classical
  exact fun i j => ∑ e, if Trace.controlEdge P.src P.dst e i j then
    Polynomial.monomial (P.degree e)
      (AddMonoidAlgebra.single (counterCharge d P.rule e) (P.weight e)) else 0

theorem polynomialAdjacency_degree (P : CounterRules K X d I) (ell : Nat)
    (h : ∀ e, P.degree e ≤ ell) (i j : X) :
    (P.polynomialAdjacency i j).natDegree ≤ ell := by
  classical
  unfold polynomialAdjacency
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  by_cases he : Trace.controlEdge P.src P.dst e i j
  · rw [ite_eq_left he]
    exact le_trans Polynomial.natDegree_monomial_le (h e)
  · rw [ite_eq_right he, Polynomial.natDegree_zero]
    exact Nat.zero_le _

variable [Field K]

/-- No change of execution semantics: inclusion of the polynomial
matrix is precisely the previously defined source adjacency. -/
theorem polynomialEntries_adjacency (P : CounterRules K X d I) :
    polynomialEntries P.polynomialAdjacency = P.adjacency := by
  classical
  apply Matrix.ext
  intro i j
  change Polynomial.coeToPowerSeries.ringHom (P.polynomialAdjacency i j) =
    counterSeriesAdjacency P.src P.dst P.weight P.degree d P.rule i j
  rw [counterSeriesAdjacency_apply]
  unfold polynomialAdjacency
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : Trace.controlEdge P.src P.dst e i j
  · rw [ite_eq_left he, ite_eq_left he]
    exact Polynomial.coe_monomial _ _
  · rw [ite_eq_right he, ite_eq_right he, map_zero]

theorem polynomialAdjacency_zero_constant (P : CounterRules K X d I) (i j : X) :
    (P.polynomialAdjacency i j).coeff 0 = 0 := by
  have h := P.adjacency_zero_constant i j
  rw [← P.polynomialEntries_adjacency] at h
  exact h

end CounterRules

variable {K B H₁ H₂ I₁ I₂ : Type*} {d : Nat}
variable [Field K] [Fintype B] [DecidableEq B]
variable [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
variable [Fintype I₁] [Fintype I₂]

/-- Exact equality of effective source adjacencies is determined by
a finite prefix of the full source responses. The hidden measurement
is a separate obligation. -/
theorem source_effective_eq_iff_prefix
    (P : CounterRules K (B ⊕ H₁) d I₁) (Q : CounterRules K (B ⊕ H₂) d I₂)
    (ell : Nat) (hP : ∀ e, P.degree e ≤ ell) (hQ : ∀ e, Q.degree e ≤ ell) :
    P.effective = Q.effective ↔
      ∀ i j : B, ∀ m ≤ (Fintype.card (B ⊕ H₁) + Fintype.card (B ⊕ H₂) - 1) * ell,
        (MatrixSeries.geometric P.adjacency (Sum.inl i) (Sum.inl j)).coeff m =
          (MatrixSeries.geometric Q.adjacency (Sum.inl i) (Sum.inl j)).coeff m := by
  have h := MatrixSeries.polynomial_effective_eq_iff_prefix
    P.polynomialAdjacency Q.polynomialAdjacency ell
    P.polynomialAdjacency_zero_constant Q.polynomialAdjacency_zero_constant
    (P.polynomialAdjacency_degree ell hP) (Q.polynomialAdjacency_degree ell hQ)
  unfold MatrixSeries.polynomialEffective at h
  rw [P.polynomialEntries_adjacency, Q.polynomialEntries_adjacency] at h
  exact h

end CyclicWord
end Contraction
