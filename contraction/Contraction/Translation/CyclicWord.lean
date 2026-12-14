import Contraction.Translation.Automorphisms
import TranscendentalSyntax.Execution.CyclicWord

/-!
# Automorphisms of indexed cyclic words

Restrict the cyclic-word rotation theorem to the existing finite-domain
isomorphisms of the contraction package. Only shifts preserving the
original source indices contribute to the automorphism cardinality.
No new interaction quotient or weighted execution is defined here.
-/
namespace Contraction

namespace CyclicWord

open TranscendentalSyntax

universe u
variable {ι : Type u}

open TranscendentalSyntax.CyclicWord

/-- All links of a canonical word name existing instances. -/
theorem linksAtInstances (w : List ι) :
    LinksAtInstances (interaction w) := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  have hj' : j < w.length := List.mem_range.mp hj
  exact ⟨hj', Nat.mod_lt _ (by omega)⟩

/-- The finite set of shifts fixing the indexed word. -/
def Stabilizer (w : List ι) := {k : Fin w.length // Preserves w w k.val}

/-- Restrict the lifted rotation to the actual instance numbers. -/
def stabilizerIso (w : List ι) (k : Stabilizer w) :
    InstanceIso (interaction w) (interaction w) :=
  InstanceIso.ofIso (liftRotation rfl k.val.val k.property)

theorem stabilizerIso_injective (w : List ι) (hn : 0 < w.length) :
    Function.Injective (stabilizerIso w) := by
  intro k l h
  have he := (InstanceIso.ofIso_eq_ofIso_iff.mp h) 0 hn
  apply Subtype.ext
  apply Fin.ext
  simpa only [liftRotation_toFun, Nat.zero_add, Nat.mod_eq_of_lt k.val.isLt,
    Nat.mod_eq_of_lt l.val.isLt] using he

theorem stabilizerIso_surjective (w : List ι) (hn : 0 < w.length) :
    Function.Surjective (stabilizerIso w) := by
  intro f
  let e := f.toIso (linksAtInstances w) (linksAtInstances w)
  obtain ⟨k, hk, hlabel, hrot, _⟩ := automorphism_rotation w hn e
  refine ⟨⟨⟨k, hk⟩, hlabel⟩, ?_⟩
  rw [← InstanceIso.ofIso_toIso f (linksAtInstances w) (linksAtInstances w)]
  apply InstanceIso.ofIso_eq_ofIso_iff.mpr
  intro j hj
  exact (liftRotation_toFun rfl k hlabel j).trans (hrot j hj).symm

/-- The finite-domain automorphisms are exactly the label-preserving shifts. -/
noncomputable def stabilizerEquiv (w : List ι) (hn : 0 < w.length) :
    Stabilizer w ≃ InstanceIso (interaction w) (interaction w) :=
  Equiv.ofBijective (stabilizerIso w)
    ⟨stabilizerIso_injective w hn, stabilizerIso_surjective w hn⟩

/-- The existing contraction symmetry weight uses the order of the
stabilizer of the original indexed word. -/
theorem autCard_eq (w : List ι) (hn : 0 < w.length) :
    InstanceIso.autCard (interaction w) = Nat.card (Stabilizer w) :=
  Nat.card_congr (stabilizerEquiv w hn).symm

end CyclicWord
end Contraction
