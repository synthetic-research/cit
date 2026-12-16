import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Weights
import TranscendentalSyntax.Cycles.ReverseProbes.Cycle

/-!
# Actual groupoid denominator for an indexed cyclic word

The finite automorphism group already defined by Contraction is in
bijection with precisely the rotations preserving source indices.
No arbitrary extensions of the core Nat maps are counted.
-/
namespace Contraction
namespace QuantitativeCycle

open TranscendentalSyntax
open scoped ENNReal
open TranscendentalSyntax.QuantitativeCycle

universe u
variable {ι : Type u}

theorem linksAtInstances_cycle (w : List ι) : LinksAtInstances (cycle w) := by
  intro l hl
  change l ∈ (Examples.Loop.cycle w.length).links at hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  have h := List.mem_range.mp hc
  exact ⟨h,Nat.mod_lt _ (by omega)⟩

def Stabilizer (w : List ι) := {k : Fin w.length // preserves w w k.val}

noncomputable def rotationIso (w : List ι) (k : Stabilizer w) :
    InstanceIso (cycle w) (cycle w) :=
  InstanceIso.ofIso (liftRotation rfl k.val.val k.property)

theorem rotationIso_bijective (w : List ι) (hn : 0 < w.length) :
    Function.Bijective (rotationIso w) := by
  constructor
  · intro j k h
    have he := InstanceIso.ofIso_eq_ofIso_iff.mp h 0 hn
    change (0+j.val.val)%w.length = (0+k.val.val)%w.length at he
    rw [Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt j.val.isLt,Nat.mod_eq_of_lt k.val.isLt] at he
    exact Subtype.ext (Fin.ext he)
  · intro e
    let h := linksAtInstances_cycle w
    let e' := e.toIso h h
    obtain ⟨k,hk,hpres,he,_⟩ := automorphism_rotation w hn e'
    refine ⟨⟨⟨k,hk⟩,hpres⟩,?_⟩
    rw [← InstanceIso.ofIso_toIso e h h]
    apply InstanceIso.ofIso_eq_ofIso_iff.mpr
    intro m hm
    exact (he m hm).symm

noncomputable def rotationEquiv (w : List ι) (hn : 0 < w.length) :
    Stabilizer w ≃ InstanceIso (cycle w) (cycle w) :=
  Equiv.ofBijective (rotationIso w) (rotationIso_bijective w hn)

theorem autCard_stabilizer (w : List ι) (hn : 0 < w.length) :
    InstanceIso.autCard (cycle w) = Nat.card (Stabilizer w) :=
  (Nat.card_congr (rotationEquiv w hn)).symm

/-- This is the actual extended-real groupoid weight used in
weighted hiding, not an independently defined cycle coefficient. -/
theorem groupoidWeight_cycle (w : List ι) (hn : 0 < w.length) (weight : ι → ℝ≥0∞) :
    groupoidWeight weight (cycle w) =
      (w.map weight).prod / Nat.card (Stabilizer w) := by
  rw [groupoidWeight,autCard_stabilizer w hn]
  rfl

end QuantitativeCycle
end Contraction
