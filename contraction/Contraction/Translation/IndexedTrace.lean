import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.NatCard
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
  ∏ j : Fin (n + 1), A (Fin.cons (α := fun _ => X) s q j) (Fin.snoc (α := fun _ => X) q t j)

private theorem walkProduct_cons [CommSemiring k] (A : Matrix X X k)
    {n : Nat} (s t u : X) (q : Fin n → X) :
    walkProduct A s t (Fin.cons (α := fun _ => X) u q) = A s u * walkProduct A u t q := by
  unfold walkProduct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_apply_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have he : Fin.snoc (α := fun _ => X) (Fin.cons (α := fun _ => X) u q) t j.succ = Fin.snoc (α := fun _ => X) q t j := by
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
  | zero =>
    simp [walkProduct, Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    calc
      _ = ∑ x : X × (Fin n → X), A s x.1 * walkProduct A x.1 t x.2 :=
        (Fintype.sum_prod_type _).symm
      _ = _ := ?_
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
  calc
    _ = ∑ x : X × (Fin n → X), walkProduct A x.1 x.1 x.2 :=
      (Fintype.sum_prod_type _).symm
    _ = _ := ?_
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)) _ _ ?_
  intro x
  unfold walkProduct
  apply Finset.prod_congr rfl
  intro j _
  change A (Fin.cons (α := fun _ => X) x.1 x.2 j) (Fin.snoc (α := fun _ => X) x.2 x.1 j) =
    A (Fin.cons (α := fun _ => X) x.1 x.2 j) (Fin.cons (α := fun _ => X) x.1 x.2 (next j))
  have he : Fin.snoc (α := fun _ => X) x.2 x.1 j = Fin.cons (α := fun _ => X) x.1 x.2 (next j) := by
    refine Fin.lastCases ?_ (fun a => ?_) j
    · have hj : next (Fin.last n) = 0 := by
        apply Fin.ext
        simp [next]
      rw [hj, Fin.snoc_last, Fin.cons_zero]
    · have hj : next a.castSucc = a.succ := by
        apply Fin.ext
        change (a.val + 1) % (n + 1) = a.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ a.isLt)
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

/-- A finite closed state assignment for a fixed indexed tuple. -/
def Witness (E : I → X → X → Prop) {n : Nat} (w : Fin (n + 1) → I) :=
  {q : Fin (n + 1) → X // ∀ j, E (w j) (q j) (q (next j))}

open scoped Classical in
private theorem pathProduct_eq [CommSemiring k]
    (E : I → X → X → Prop) (weight : I → k) {n : Nat}
    (w : Fin (n + 1) → I) (q : Fin (n + 1) → X) :
    (∏ j : Fin (n + 1), if E (w j) (q j) (q (next j)) then weight (w j) else 0) =
      if ∀ j, E (w j) (q j) (q (next j)) then ∏ j, weight (w j) else 0 := by
  classical
  by_cases h : ∀ j, E (w j) (q j) (q (next j))
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun j _ => ite_eq_left (h j)
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- The trace is the sum of word weights times closed state-witness
cardinalities. It is valid for general finite indexed graphs, without
determinism or any assumption on the signs of weights. -/
theorem trace_indexed_card [Fintype X] [DecidableEq X] [Fintype I] [CommSemiring k]
    (E : I → X → X → Prop) (weight : I → k) (n : Nat) :
    Matrix.trace (adjacency E weight ^ (n + 1)) =
      ∑ w : Fin (n + 1) → I,
        (Nat.card (Witness E w) : k) * ∏ j, weight (w j) := by
  classical
  rw [trace_indexed]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [pathProduct_eq E weight]
  let s := Finset.univ.filter fun q : Fin (n + 1) → X =>
    ∀ j, E (w j) (q j) (q (next j))
  have hcard : s.card = Nat.card (Witness E w) := by
    let e : ↥s ≃ Witness E w :=
      { toFun := fun q => ⟨q.val, (Finset.mem_filter.mp q.property).2⟩
        invFun := fun q => ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (s.card : k) * (∏ j, weight (w j)) = _
  rw [hcard]

end Trace
end CyclicWord
end Contraction
