import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace

/-!
# The edge matrices of a finite indexed graph

For the `0/1` matrices of the edges of the indices (`edgeMatrix`), the weighted adjacency matrix
is their weighted sum (`adjacency_eq_sum`), and each closed walk of a word counts one: the trace
of the product of the matrices of its letters is its number of closed state assignments
(`trace_edgeMatrix_prod`, from `trace_prod_ofFn`). The closed state assignments of a word over a
finite set are finitely many (`finiteWitness`). When every index has at most one edge from each
state, each of them is determined by its first state (`witness_root_injective`), so a word has
at most as many closed state assignments as there are states (`card_witness_le`).

Uses, from this package: `Trace.next`, `Trace.adjacency`, `Trace.Witness`,
`Trace.trace_prod_ofFn`.
-/

namespace Contraction
namespace CyclicWord
namespace Trace

universe u v
variable {X : Type u} {I : Type v} {k : Type*}

open Matrix

/-- The `0/1` matrix of the edges of the index `i`, with the sources as rows and the targets as
columns. -/
noncomputable def edgeMatrix [CommSemiring k] (E : I → X → X → Prop) (i : I) :
    Matrix X X k := by
  classical
  exact fun s t => if E i s t then 1 else 0

/-- The weighted adjacency matrix is the weighted sum of the `0/1` matrices of the indices. -/
theorem adjacency_eq_sum [Fintype I] [CommSemiring k] (E : I → X → X → Prop)
    (weight : I → k) : adjacency E weight = ∑ i, weight i • edgeMatrix E i := by
  classical
  ext s t
  simp only [adjacency, edgeMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- The trace of the product of the `0/1` matrices of the letters of a word is the number of
its closed state assignments. -/
theorem trace_edgeMatrix_prod [Fintype X] [DecidableEq X] [CommSemiring k]
    (E : I → X → X → Prop) {n : Nat} (w : Fin (n + 1) → I) :
    Matrix.trace (List.ofFn fun j => (edgeMatrix E (w j) : Matrix X X k)).prod =
      (Nat.card (Witness E w) : k) := by
  classical
  rw [trace_prod_ofFn]
  unfold Witness
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun q : Fin (n + 1) → X => ∀ j, E (w j) (q j) (q (next j))),
    Finset.card_filter (fun q : Fin (n + 1) → X => ∀ j, E (w j) (q j) (q (next j))),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [edgeMatrix]
  rw [Fintype.prod_boole]
  split_ifs <;> simp

/-- The closed state assignments of a word over a finite set form a finite type. -/
instance finiteWitness [Finite X] (E : I → X → X → Prop) {n : Nat} (w : Fin (n + 1) → I) :
    Finite (Witness E w) := by
  unfold Witness
  infer_instance

/-- When every index has at most one edge from each state, a closed state assignment is
determined by its first state. -/
theorem witness_root_injective (E : I → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂) {n : Nat} (w : Fin (n + 1) → I) :
    Function.Injective fun q : Witness E w => q.val 0 := by
  intro q q' h0
  have hall : ∀ k (hk : k < n + 1), q.val ⟨k, hk⟩ = q'.val ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have e0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
      rw [e0]
      exact h0
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hn : next (⟨k, hk'⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        simp [next, Nat.mod_eq_of_lt hk]
      have h₁ := q.property ⟨k, hk'⟩
      have h₂ := q'.property ⟨k, hk'⟩
      rw [hn] at h₁ h₂
      rw [ih hk'] at h₁
      exact hf _ _ _ _ h₁ h₂
  exact Subtype.ext (funext fun j => hall j.val j.isLt)

/-- **Theorem 5.5 (RES-048)** of Paper IV, the bound: when every index has at most one edge
from each state, a word has at most as many closed state assignments as there are states. -/
theorem card_witness_le [Finite X] (E : I → X → X → Prop)
    (hf : ∀ i g g₁ g₂, E i g g₁ → E i g g₂ → g₁ = g₂) {n : Nat} (w : Fin (n + 1) → I) :
    Nat.card (Witness E w) ≤ Nat.card X :=
  Nat.card_le_card_of_injective _ (witness_root_injective E hf w)

end Trace
end CyclicWord
end Contraction
