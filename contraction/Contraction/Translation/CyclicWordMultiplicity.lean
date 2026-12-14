import TranscendentalSyntax.Execution.CyclicWordStates
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Finset.Basic

/-!
# Bounded multiplicity of rooted ground paths

For a finite alphabet, bounded ground states form a finite type.
In the range-restricted fragment each indexed edge is functional, so
evaluation at position zero injects nonempty closed paths into states.
The count is of assignments to actual word positions, not substitutions.
-/

namespace Contraction
namespace CyclicWord

open TranscendentalSyntax
open TranscendentalSyntax.CyclicWord.Truncation

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- The semantic state subtype is finite even when its list enumeration
contains duplicates. -/
instance finiteState (alphabet : List Symbol) (H : Nat) :
    Finite (State (· ∈ alphabet) H) := by
  classical
  let s := (enumerate alphabet H).toFinset
  let f : State (· ∈ alphabet) H → ↥s := fun t =>
    ⟨t.val, List.mem_toFinset.mpr ((mem_enumerate alphabet H t.val).mpr t.property)⟩
  exact Finite.of_injective f fun x y he => Subtype.ext (congrArg (fun z : ↥s => z.val) he)

/-- The finite witness type of a fixed indexed word. -/
def PathWitness (R : ι → Term Symbol × Term Symbol) (S : Symbol → Prop)
    (H : Nat) (w : List ι) :=
  {q : Fin w.length → State S H // FiniteClosedPath R S H w q}

instance finitePathWitness (R : ι → Term Symbol × Term Symbol)
    (alphabet : List Symbol) (H : Nat) (w : List ι) :
    Finite (PathWitness R (· ∈ alphabet) H w) := by
  unfold PathWitness
  infer_instance

/-- Root evaluation is an injection on actual path witnesses. -/
theorem root_injective (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (w : List ι) (hn : 0 < w.length)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars) :
    Function.Injective (fun q : PathWitness R S H w => q.val ⟨0, hn⟩) := by
  intro q q' he
  exact Subtype.ext (finitePath_eq_of_root R S H w hn hr q.property q'.property he)

/-- The number of closed ground paths of a nonempty word is at most
the number of states. -/
theorem card_pathWitness_le (R : ι → Term Symbol × Term Symbol)
    (alphabet : List Symbol) (H : Nat) (w : List ι) (hn : 0 < w.length)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars) :
    Nat.card (PathWitness R (· ∈ alphabet) H w) ≤
      Nat.card (State (· ∈ alphabet) H) :=
  Nat.card_le_card_of_injective _ (root_injective R (· ∈ alphabet) H w hn hr)

/-- Positive finite witness multiplicity is exactly local solvability
under the common-depth budget hypotheses. -/
theorem card_pathWitness_pos_iff (R : ι → Term Symbol × Term Symbol)
    (alphabet : List Symbol) (H : Nat) (w : List ι)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2) :
    0 < Nat.card (PathWitness R (· ∈ alphabet) H w) ↔
      ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R w σ := by
  constructor
  · intro h
    have hn : Nonempty (PathWitness R (· ∈ alphabet) H w) :=
      Nat.card_pos_iff.mp h |>.1
    obtain ⟨⟨q, hq⟩⟩ := hn
    exact (localSolves_iff_finitePath R w H f c (· ∈ alphabet) hc hf b hfit).mpr ⟨q, hq⟩
  · intro h
    obtain ⟨q, hq⟩ :=
      (localSolves_iff_finitePath R w H f c (· ∈ alphabet) hc hf b hfit).mp h
    let : Nonempty (PathWitness R (· ∈ alphabet) H w) := ⟨⟨q, hq⟩⟩
    exact Nat.card_pos

open scoped Classical in
/-- The bounded-multiplicity estimate, expressed without counting
substitutions or assigning mass to nonexistent paths. -/
theorem bounded_multiplicity (R : ι → Term Symbol × Term Symbol)
    (alphabet : List Symbol) (H : Nat) (w : List ι) (hn : 0 < w.length)
    (f : Symbol → Symbol) (c : Symbol) (hc : c ∈ alphabet)
    (hf : ∀ a, f a ∈ alphabet) (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars) :
    let a : Nat := if ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R w σ then 1 else 0
    a ≤ Nat.card (PathWitness R (· ∈ alphabet) H w) ∧
      Nat.card (PathWitness R (· ∈ alphabet) H w) ≤ Nat.card (State (· ∈ alphabet) H) * a := by
  classical
  dsimp only
  by_cases hs : ∃ σ, TranscendentalSyntax.CyclicWord.LocalSolves R w σ
  · rw [ite_eq_left hs, Nat.mul_one]
    exact ⟨(card_pathWitness_pos_iff R alphabet H w f c hc hf b hfit).mpr hs,
      card_pathWitness_le R alphabet H w hn hr⟩
  · rw [ite_eq_right hs, Nat.mul_zero]
    have hz : Nat.card (PathWitness R (· ∈ alphabet) H w) = 0 := by
      have h := mt (card_pathWitness_pos_iff R alphabet H w f c hc hf b hfit).mp hs
      omega
    simp [hz]

end CyclicWord
end Contraction
