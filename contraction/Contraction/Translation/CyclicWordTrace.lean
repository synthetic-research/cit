import Contraction.Translation.IndexedTrace
import Mathlib.Data.Real.Basic
import Contraction.Translation.CyclicWordMultiplicity

/-!
# Specialization of indexed traces to ground terms

A finite tuple of source indices represents the original list obtained
by List.ofFn. Transporting finite positions along its length equality
identifies the generic trace witness with the existing PathWitness.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord.Truncation

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- Generic trace witnesses and the original bounded ground paths
are the same finite state assignments up to the length equality. -/
def traceWitnessEquiv (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H n : Nat) (w : Fin (n + 1) → ι) :
    Trace.Witness (Step R S H) w ≃ PathWitness R S H (List.ofFn w) where
  toFun q := ⟨fun j => q.val (Fin.cast List.length_ofFn j), by
    intro j i hi
    have hj : j.val < n + 1 := by simpa using j.isLt
    rw [List.getElem?_ofFn, dite_eq_left hj] at hi
    have he : w ⟨j.val, hj⟩ = i := Option.some.inj hi
    subst i
    have hs := q.property (Fin.cast List.length_ofFn j)
    have hk : Fin.cast List.length_ofFn
        ⟨(j.val + 1) % (List.ofFn w).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
        Trace.next (Fin.cast List.length_ofFn j) := by
      apply Fin.ext
      simp [Trace.next, List.length_ofFn]
    change Step R S H (w ⟨j.val, hj⟩) (q.val (Fin.cast List.length_ofFn j))
      (q.val (Fin.cast List.length_ofFn _))
    rw [hk]
    exact hs⟩
  invFun q := ⟨fun j => q.val (Fin.cast List.length_ofFn.symm j), by
    intro j
    let a : Fin (List.ofFn w).length := Fin.cast List.length_ofFn.symm j
    have hi : (List.ofFn w)[a.val]? = some (w j) := by
      rw [List.getElem?_ofFn, dite_eq_left j.isLt]
      rfl
    have hs := q.property a (w j) hi
    have hk : (⟨(a.val + 1) % (List.ofFn w).length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin (List.ofFn w).length) =
        Fin.cast List.length_ofFn.symm (Trace.next j) := by
      apply Fin.ext
      simp [a, Trace.next, List.length_ofFn]
    rw [hk] at hs
    exact hs⟩
  left_inv q := by
    apply Subtype.ext
    funext j
    change q.val (Fin.cast List.length_ofFn (Fin.cast List.length_ofFn.symm j)) = q.val j
    congr 1
  right_inv q := by
    apply Subtype.ext
    funext j
    change q.val (Fin.cast List.length_ofFn.symm (Fin.cast List.length_ofFn j)) = q.val j
    congr 1

theorem card_traceWitness (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H n : Nat) (w : Fin (n + 1) → ι) :
    Nat.card (Trace.Witness (Step R S H) w) =
      Nat.card (PathWitness R S H (List.ofFn w)) :=
  Nat.card_congr (traceWitnessEquiv R S H n w)

/-- The generic matrix trace expansion uses precisely the existing
bounded ground-path multiplicities of the original indexed words. -/
theorem trace_groundPaths [Fintype ι] {k : Type*} [CommSemiring k]
    (R : ι → Term Symbol × Term Symbol) (alphabet : List Symbol)
    (H : Nat) (weight : ι → k) (n : Nat)
    [Fintype (State (· ∈ alphabet) H)] [DecidableEq (State (· ∈ alphabet) H)] :
    Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) =
      ∑ w : Fin (n + 1) → ι,
        (Nat.card (PathWitness R (· ∈ alphabet) H (List.ofFn w)) : k) *
          ∏ j, weight (w j) := by
  rw [Trace.trace_indexed_card]
  simp only [card_traceWitness]

/-- Weighted mass of the solvable indexed tuples, counted once per
word, not once per bounded ground-state realization. -/
noncomputable def tupleMass [Fintype ι] (R : ι → Term Symbol × Term Symbol)
    (weight : ι → ℝ) (n : Nat) : ℝ := by
  classical
  exact ∑ w : Fin (n + 1) → ι,
    (if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
      then 1 else 0 : ℝ) * ∏ j, weight (w j)

/-- The uniform bounded-multiplicity estimate transfers to the
weighted trace at each positive length. No spectral assertion is used. -/
theorem tupleMass_trace_bounds [Fintype ι]
    (R : ι → Term Symbol × Term Symbol) (alphabet : List Symbol)
    (H : Nat) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (n : Nat)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    [Fintype (State (· ∈ alphabet) H)] [DecidableEq (State (· ∈ alphabet) H)] :
    tupleMass R weight n ≤
      Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) ∧
    Matrix.trace (Trace.adjacency (Step R (· ∈ alphabet) H) weight ^ (n + 1)) ≤
      (Nat.card (State (· ∈ alphabet) H) : ℝ) * tupleMass R weight n := by
  classical
  rw [trace_groundPaths]
  unfold tupleMass
  rw [Finset.mul_sum]
  have hbounds (w : Fin (n + 1) → ι) :
      let a : ℝ := if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
        then 1 else 0
      a ≤ (Nat.card (PathWitness R (· ∈ alphabet) H (List.ofFn w)) : ℝ) ∧
        (Nat.card (PathWitness R (· ∈ alphabet) H (List.ofFn w)) : ℝ) ≤
          (Nat.card (State (· ∈ alphabet) H) : ℝ) * a := by
    have h := bounded_multiplicity R alphabet H (List.ofFn w)
      (by simp) f c hc hf b hfit hr
    dsimp only at h ⊢
    by_cases hs : ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R (List.ofFn w) σ
    · simp only [ite_eq_left hs, Nat.mul_one, mul_one] at h ⊢
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · simp only [ite_eq_right hs, Nat.mul_zero, mul_zero] at h ⊢
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  constructor
  · refine Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_right (hbounds w).1
      (Finset.prod_nonneg fun j _ => hw (w j))
  · refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbounds w).2
      (Finset.prod_nonneg fun j _ => hw (w j))

end CyclicWord
end Contraction
