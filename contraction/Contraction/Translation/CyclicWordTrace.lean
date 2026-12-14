import Contraction.Translation.IndexedTrace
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

end CyclicWord
end Contraction
