import TranscendentalSyntax.Terms.CounterTuple
import TranscendentalSyntax.Execution.CyclicWord

/-!
# Accepted cyclic interactions of independent counters

This adapter combines the indexed cyclic-word classification with the
counter tuple adequacy theorem. It does not introduce another execution
relation. Control states are represented by their rigid symbols.
-/

namespace TranscendentalSyntax
namespace CounterTuple

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- Exactly the nonempty, control-compatible, zero-charge words give
accepted canonical closed counter interactions. -/
theorem accepted_iff_control_and_charge (p c nil base : Symbol) (d : Nat)
    (src dst : ι → Symbol) (r : ι → Nat → UnaryCounter.Rule)
    (w : List ι) (A : Symbol → Prop) (hp : A p) :
    (CyclicWord.interaction w).Accepted
      (CyclicWord.programme p (patterns c nil d src dst r)) A .closed ↔
      w ≠ [] ∧ ControlCompatible src dst w ∧
        ∀ k < d, UnaryCounter.charge (w.map fun i => r i k) = 0 := by
  rw [CyclicWord.accepted_iff_local p (patterns c nil d src dst r) w A hp]
  constructor
  · rintro ⟨hw, hs⟩
    exact ⟨hw, (indexed_local_iff_control_and_charge c nil base d src dst r w hw).mp hs⟩
  · rintro ⟨hw, hs⟩
    exact ⟨hw, (indexed_local_iff_control_and_charge c nil base d src dst r w hw).mpr hs⟩

/-- Every accepted closed interaction of this programme has a balanced
indexed-word representative of the same size. Original source indices
are preserved by the isomorphism. -/
theorem classified_control_and_charge (p c nil base : Symbol) (d : Nat)
    (src dst : ι → Symbol) (r : ι → Nat → UnaryCounter.Rule)
    {δ : Interaction ι} {A : Symbol → Prop} (hp : A p)
    (h : δ.Accepted (CyclicWord.programme p (patterns c nil d src dst r)) A .closed) :
    ∃ w : List ι, w.length = δ.instances.length ∧ w ≠ [] ∧
      ControlCompatible src dst w ∧
      (∀ k < d, UnaryCounter.charge (w.map fun i => r i k) = 0) ∧
      Interaction.Isomorphic (CyclicWord.interaction w) δ := by
  obtain ⟨w, hlen, hw, hs, he⟩ :=
    CyclicWord.classified_local p (patterns c nil d src dst r) hp h
  obtain ⟨hc, hb⟩ :=
    (indexed_local_iff_control_and_charge c nil base d src dst r w hw).mp hs
  exact ⟨w, hlen, hw, hc, hb, he⟩

end CounterTuple
end TranscendentalSyntax
