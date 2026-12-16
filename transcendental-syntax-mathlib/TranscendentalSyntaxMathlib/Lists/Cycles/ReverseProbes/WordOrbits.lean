import TranscendentalSyntaxMathlib.Lists.Cycles.ReverseProbes.Cycle
import TranscendentalSyntax.Cycles.ReverseProbes.Words
import TranscendentalSyntax.Cycles.ReverseProbes.WordRotation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Rotation orbits of forward words

The cyclic group acts on the finite set of words. Its stabilizer
is identified with the actual automorphisms of the alternating
interaction, not with the full cyclic group of order 2n.
-/
namespace Contraction
namespace QuantitativeCycle

open TranscendentalSyntax
open TranscendentalSyntax.QuantitativeCycle
open scoped BigOperators

universe u v
variable {X : Type u} {Y : Type v} {ι : Type*} {n : ℕ} [NeZero n]

local instance wordAction : AddAction (Fin n) (Fin n → X) where
  vadd k f := shift f k
  zero_vadd f := by
    funext j
    change f (j+0) = f j
    rw [add_zero]
  add_vadd k l f := by
    funext j
    change f (j+(k+l)) = f ((j+k)+l)
    rw [add_assoc]

theorem word_vadd (f : Fin n → X) (k : Fin n) :
    k +ᵥ f = shift f k := rfl

def doubledStabilizer (label : X → ι) (f : Fin n → X) :
    AddAction.stabilizer (Fin n) f → Stabilizer (word (label ∘ f)) :=
  fun k => ⟨⟨2*k.val.val,by rw [word_length]; omega⟩,
    (word_rotation (label ∘ f) (label ∘ f) k.val).mpr (fun j => congrArg label (congrFun k.property j))⟩

theorem doubledStabilizer_bijective (label : X → ι) (hinj : Function.Injective label) (f : Fin n → X) :
    Function.Bijective (doubledStabilizer label f) := by
  constructor
  · intro k l h
    have he := congrArg (fun z : Stabilizer (word (label ∘ f)) => z.val.val) h
    change 2*k.val.val = 2*l.val.val at he
    exact Subtype.ext (Fin.ext (by omega))
  · intro k
    have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hk : k.val.val < 2*n := by simpa using k.val.isLt
    have he := word_preserves_even (label ∘ f) (label ∘ f) hn hk k.property
    let j : Fin n := ⟨k.val.val/2,by omega⟩
    have hj : 2*j.val=k.val.val := by dsimp [j]; omega
    have hp : preserves (word (label ∘ f)) (word (label ∘ f)) (2*j.val) := hj ▸ k.property
    have hs : j +ᵥ f = f := funext (fun k => hinj ((word_rotation (label ∘ f) (label ∘ f) j).mp hp k))
    exact ⟨⟨j,hs⟩,Subtype.ext (Fin.ext hj)⟩

theorem card_word_stabilizer (label : X → ι) (hinj : Function.Injective label) (f : Fin n → X) :
    Nat.card (AddAction.stabilizer (Fin n) f) = InstanceIso.autCard (cycle (word (label ∘ f))) := by
  rw [autCard_stabilizer _ (by rw [word_length]; have := NeZero.ne n; omega)]
  exact Nat.card_congr (Equiv.ofBijective _ (doubledStabilizer_bijective label hinj f))

/-- A map that identifies exactly rotations has fibres of the
correct cardinality for actual groupoid counting. -/
theorem word_fibre_card [Fintype X] [DecidableEq Y] (c : (Fin n → X) → Y)
    (hc : ∀ f g, c f = c g ↔ ∃ k : Fin n, ∀ j : Fin n, g (j+k)=f j)
    (label : X → ι) (hinj : Function.Injective label) (f : Fin n → X) :
    (Finset.univ.filter fun g => c g=c f).card *
      InstanceIso.autCard (cycle (word (label ∘ f))) = n := by
  classical
  have he : (↑(Finset.univ.filter fun g => c g=c f) : Set (Fin n → X)) =
      AddAction.orbit (Fin n) f := by
    ext g
    change g ∈ Finset.univ.filter (fun x => c x=c f) ↔ _
    rw [Finset.mem_filter,AddAction.mem_orbit_iff]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨k,hk⟩ := (hc g f).mp h
      exact ⟨k,funext hk⟩
    · rintro ⟨k,h⟩
      exact ⟨Finset.mem_univ _,(hc g f).mpr ⟨k,congrFun h⟩⟩
  rw [← card_word_stabilizer label hinj f,← Set.ncard_coe_finset,he,← Nat.card_coe_set_eq,
    ← Nat.card_prod, Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (Fin n) f)]
  simp

end QuantitativeCycle
end Contraction
