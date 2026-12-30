import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted trace expansion of finite indexed graphs

The trace counts rooted closed state paths with indexed edge labels.
An edge is a proposition, not a set of witnesses. This algebraic
identity is independent of the term syntax and of spectral theory.

An entry of the product `A₀ A₁ ⋯ Aₙ` of square matrices over a finite type is the sum, over the
walks of `n + 1` steps between its two states, of the products of the entries along the walk, the
step `j` read in `Aⱼ` (`prod_ofFn_apply`). Its trace is the sum over the closed walks, read on the
cyclic positions (`trace_prod_ofFn`). A power is the product of a constant family
(`List.ofFn_const`, `List.prod_replicate`), which gives `pow_succ_apply` and `trace_pow_succ`.
Mathlib has no lemma for the entries or the trace of a list product of matrices: its
`Pi.list_prod_apply` is for pointwise products of functions, and its `Algebra.trace_prod` for the
trace on a product of two algebras. Its closest result is
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`, for the powers of the adjacency matrix of a
simple graph.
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

/-- An entry of the product `A₀ A₁ ⋯ Aₙ` is the sum, over the `n` interior states `q` of a walk
from `s` to `t`, of the products of the entries along the walk, the step `j` read in `Aⱼ`. -/
theorem prod_ofFn_apply [Fintype X] [DecidableEq X] [CommSemiring k] :
    ∀ {n : Nat} (A : Fin (n + 1) → Matrix X X k) (s t : X),
      (List.ofFn A).prod s t = ∑ q : Fin n → X, ∏ j : Fin (n + 1),
        A j (Fin.cons (α := fun _ => X) s q j) (Fin.snoc (α := fun _ => X) q t j)
  | 0, A, s, t => by
    simp [List.ofFn_succ, Fin.snoc_zero]
  | n + 1, A, s, t => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [prod_ofFn_apply (fun j => A j.succ), Finset.mul_sum]
    calc
      _ = ∑ x : X × (Fin n → X), A 0 s x.1 * ∏ j : Fin (n + 1),
            A j.succ (Fin.cons (α := fun _ => X) x.1 x.2 j)
              (Fin.snoc (α := fun _ => X) x.2 t j) :=
        (Fintype.sum_prod_type _).symm
      _ = _ := ?_
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)) _ _ fun x => ?_
    change _ = ∏ j : Fin (n + 1 + 1), A j
      (Fin.cons (α := fun _ => X) s (Fin.cons (α := fun _ => X) x.1 x.2) j)
      (Fin.snoc (α := fun _ => X) (Fin.cons (α := fun _ => X) x.1 x.2) t j)
    rw [Fin.prod_univ_succ (n := n + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_apply_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have he : Fin.snoc (α := fun _ => X) (Fin.cons (α := fun _ => X) x.1 x.2) t j.succ =
        Fin.snoc (α := fun _ => X) x.2 t j := by
      refine Fin.lastCases ?_ (fun a => ?_) j
      · rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.snoc_last, Fin.snoc_last]
      · rw [show a.castSucc.succ = a.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.cons_succ,
          Fin.snoc_castSucc]
    rw [he]

/-- The trace of the product `A₀ A₁ ⋯ Aₙ` is the sum, over the closed walks `q` on the cyclic
positions, of the products of the entries `Aⱼ (q j) (q (j + 1))`. -/
theorem trace_prod_ofFn [Fintype X] [DecidableEq X] [CommSemiring k] {n : Nat}
    (A : Fin (n + 1) → Matrix X X k) :
    Matrix.trace (List.ofFn A).prod =
      ∑ q : Fin (n + 1) → X, ∏ j : Fin (n + 1), A j (q j) (q (next j)) := by
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, prod_ofFn_apply]
  calc
    _ = ∑ x : X × (Fin n → X), ∏ j : Fin (n + 1),
          A j (Fin.cons (α := fun _ => X) x.1 x.2 j) (Fin.snoc (α := fun _ => X) x.2 x.1 j) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := ?_
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)) _ _ fun x => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  change A j (Fin.cons (α := fun _ => X) x.1 x.2 j) (Fin.snoc (α := fun _ => X) x.2 x.1 j) =
    A j (Fin.cons (α := fun _ => X) x.1 x.2 j) (Fin.cons (α := fun _ => X) x.1 x.2 (next j))
  have he : Fin.snoc (α := fun _ => X) x.2 x.1 j =
      Fin.cons (α := fun _ => X) x.1 x.2 (next j) := by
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

/-- Expand a positive matrix power by its interior-state tuples. -/
theorem pow_succ_apply [Fintype X] [DecidableEq X] [CommSemiring k]
    (A : Matrix X X k) (n : Nat) (s t : X) :
    (A ^ (n + 1)) s t = ∑ q : Fin n → X, walkProduct A s t q := by
  rw [← List.prod_replicate, ← List.ofFn_const]
  exact prod_ofFn_apply (n := n) (fun _ => A) s t

/-- Closing the final endpoint at the root expands the trace by state
assignments on the finite cyclic position domain. -/
theorem trace_pow_succ [Fintype X] [DecidableEq X] [CommSemiring k]
    (A : Matrix X X k) (n : Nat) :
    Matrix.trace (A ^ (n + 1)) =
      ∑ q : Fin (n + 1) → X, ∏ j : Fin (n + 1), A (q j) (q (next j)) := by
  rw [← List.prod_replicate, ← List.ofFn_const]
  exact trace_prod_ofFn fun _ => A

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
  unfold Witness
  rw [Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun q : Fin (n + 1) → X => ∀ j, E (w j) (q j) (q (next j))),
    Finset.card_filter (fun q : Fin (n + 1) → X => ∀ j, E (w j) (q j) (q (next j))),
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.prod_ite_zero]
  split_ifs <;> simp

end Trace
end CyclicWord
end Contraction
