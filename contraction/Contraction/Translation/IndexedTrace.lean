import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted trace expansion of finite indexed graphs

The trace counts rooted closed state paths with indexed edge labels.
An edge is a proposition, not a set of witnesses. This algebraic
identity is independent of the term syntax and of spectral theory.
-/

namespace Contraction
namespace CyclicWord
namespace Trace

universe u v
variable {X : Type u} {I : Type v} {k : Type*}

open Matrix

/-- The successor on a nonempty finite cyclic position domain. -/
def next {n : Nat} (j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Product along a walk with fixed endpoints and n interior states. -/
def walkProduct [CommSemiring k] (A : Matrix X X k) {n : Nat}
    (s t : X) (q : Fin n → X) : k :=
  ∏ j : Fin (n + 1), A (Fin.cons s q j) (Fin.snoc q t j)

private theorem walkProduct_cons [CommSemiring k] (A : Matrix X X k)
    {n : Nat} (s t u : X) (q : Fin n → X) :
    walkProduct A s t (Fin.cons u q) = A s u * walkProduct A u t q := by
  unfold walkProduct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_apply_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have he : Fin.snoc (Fin.cons u q) t j.succ = Fin.snoc q t j := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl,
        Fin.snoc_last, Fin.snoc_last]
    · rw [show a.castSucc.succ = a.succ.castSucc from rfl,
        Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  rw [he]

/-- Expand a positive matrix power by its interior-state tuples. -/
theorem pow_succ_apply [Fintype X] [DecidableEq X] [CommSemiring k]
    (A : Matrix X X k) (n : Nat) (s t : X) :
    (A ^ (n + 1)) s t = ∑ q : Fin n → X, walkProduct A s t q := by
  classical
  induction n generalizing s t with
  | zero => simp [walkProduct, Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)) _ _ ?_
    intro x
    exact (walkProduct_cons A s t x.1 x.2).symm

/-- Closing the final endpoint at the root expands the trace by state
assignments on the finite cyclic position domain. -/
theorem trace_pow_succ [Fintype X] [DecidableEq X] [CommSemiring k]
    (A : Matrix X X k) (n : Nat) :
    Matrix.trace (A ^ (n + 1)) =
      ∑ q : Fin (n + 1) → X, ∏ j : Fin (n + 1), A (q j) (q (next j)) := by
  classical
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, pow_succ_apply]
  rw [← Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)) _ _ ?_
  intro x
  unfold walkProduct
  apply Finset.prod_congr rfl
  intro j _
  change A (Fin.cons x.1 x.2 j) (Fin.snoc x.2 x.1 j) =
    A (Fin.cons x.1 x.2 j) (Fin.cons x.1 x.2 (next j))
  have he : Fin.snoc x.2 x.1 j = Fin.cons x.1 x.2 (next j) := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · have hj : next (Fin.last n) = 0 := by
        apply Fin.ext
        simp [next]
      rw [hj, Fin.snoc_last, Fin.cons_zero]
    · have hj : next a.castSucc = a.succ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
      rw [hj, Fin.snoc_castSucc, Fin.cons_succ]
  rw [he]

/-- Each distinct index contributes its own weight, even if its edge
predicate is identical to the predicate of another index. -/
noncomputable def adjacency [Fintype I] [CommSemiring k]
    (E : I → X → X → Prop) (weight : I → k) : Matrix X X k := by
  classical
  exact fun s t => ∑ i, if E i s t then weight i else 0

open scoped Classical in
/-- Expand the trace by all indexed words and all state assignments.
Only actual edges contribute; different witnesses of E do not. -/
theorem trace_indexed [Fintype X] [DecidableEq X] [Fintype I] [CommSemiring k]
    (E : I → X → X → Prop) (weight : I → k) (n : Nat) :
    Matrix.trace (adjacency E weight ^ (n + 1)) =
      ∑ w : Fin (n + 1) → I, ∑ q : Fin (n + 1) → X,
        ∏ j : Fin (n + 1), if E (w j) (q j) (q (next j)) then weight (w j) else 0 := by
  classical
  rw [trace_pow_succ]
  unfold adjacency
  simp_rw [Fintype.prod_sum]
  exact Finset.sum_comm

end Trace
end CyclicWord
end Contraction
