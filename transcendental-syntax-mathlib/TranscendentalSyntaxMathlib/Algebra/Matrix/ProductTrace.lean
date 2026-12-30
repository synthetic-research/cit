import TranscendentalSyntaxMathlib.Algebra.Matrix.IndexedTrace

/-!
# The trace of a product of matrices along a word

An entry of the product `A₀ A₁ ⋯ Aₙ` of square matrices over a finite type is the sum, over the
walks of `n + 1` steps between its two states, of the products of the entries along the walk,
the step `j` read in `Aⱼ` (`prod_ofFn_apply`). Its trace is the sum over the closed walks, read
on the cyclic positions (`trace_prod_ofFn`); for a constant family this is
`Trace.trace_pow_succ`. Mathlib has no lemma for the entries or the trace of a list product of
matrices: its `Pi.list_prod_apply` is for pointwise products of functions, and its
`Algebra.trace_prod` for the trace on a product of two algebras.

For the `0/1` matrices of the edges of the indices (`edgeMatrix`), the weighted adjacency matrix
is their weighted sum (`adjacency_eq_sum`), and each closed walk of a word counts one: the trace
of the product of the matrices of its letters is its number of closed state assignments
(`trace_edgeMatrix_prod`).

Uses, from this package: `Trace.next`, `Trace.adjacency`, `Trace.Witness`.
-/

namespace Contraction
namespace CyclicWord
namespace Trace

universe u v
variable {X : Type u} {I : Type v} {k : Type*}

open Matrix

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
  have hq : ∀ q : Fin (n + 1) → X,
      (∏ j : Fin (n + 1), (edgeMatrix E (w j) : Matrix X X k) (q j) (q (next j))) =
        if ∀ j, E (w j) (q j) (q (next j)) then 1 else 0 := by
    intro q
    by_cases h : ∀ j, E (w j) (q j) (q (next j))
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun j _ => ite_eq_left (h j)
    · rw [ite_eq_right h]
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  simp_rw [hq]
  rw [Finset.sum_boole]
  let s := Finset.univ.filter fun q : Fin (n + 1) → X => ∀ j, E (w j) (q j) (q (next j))
  have hcard : s.card = Nat.card (Witness E w) := by
    let e : ↥s ≃ Witness E w :=
      { toFun := fun q => ⟨q.val, (Finset.mem_filter.mp q.property).2⟩
        invFun := fun q => ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (s.card : k) = _
  rw [hcard]

end Trace
end CyclicWord
end Contraction
