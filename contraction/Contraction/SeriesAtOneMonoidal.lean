import Contraction.SeriesAtOneStructuralNaturality
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal programme category

All data and laws are obtained from native weighted execution.
The disjoint port encoding is explicit: different choices of
TensorPorts are not silently installed as competing instances.
-/

namespace Contraction
namespace SeriesAtOne
namespace TensorPorts

universe v
variable {B : Type v} [DecidableEq B]

open CategoryTheory

/-- The structural data, for a specified disjoint port encoding. -/
noncomputable def monoidalStruct (T : TensorPorts B) :
    MonoidalCategoryStruct (Prog B) where
  tensorObj := T.tensorObj
  tensorHom F G := T.tensorArrow F G
  whiskerLeft X F := T.tensorArrow (Tagged.identity X) F
  whiskerRight F Y := T.tensorArrow F (Tagged.identity Y)
  tensorUnit := SignedInterface.empty
  associator := T.associatorIso
  leftUnitor := T.leftUnitorIso
  rightUnitor := T.rightUnitorIso

/-- Every explicit disjoint encoding yields a monoidal structure. -/
noncomputable def monoidal (T : TensorPorts B) : MonoidalCategory (Prog B) := by
  letI := T.monoidalStruct
  apply MonoidalCategory.ofTensorHom
  · exact T.tensor_identity
  · intros
    rfl
  · intros
    rfl
  · intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ F H G K
    exact T.tensor_compose F G H K
  · intro X₁ X₂ X₃ Y₁ Y₂ Y₃ F G H
    exact T.associator_naturality F G H
  · intro X Y F
    exact T.leftUnitor_naturality F
  · intro X Y F
    exact T.rightUnitor_naturality F
  · intro A C D E
    exact (Tagged.compose_assoc _ _ _).symm.trans (T.pentagon_arrow A C D E)
  · exact T.triangle_arrow

/-- Symmetry for the very same monoidal structure. Both hexagons
and naturality are inherited from the exact structural wire laws. -/
noncomputable def symmetric (T : TensorPorts B) :
    letI := T.monoidal
    SymmetricCategory (Prog B) := by
  letI := T.monoidal
  exact {
    braiding := T.symmetryIso
    braiding_naturality_right := fun X _ _ F =>
      T.symmetry_naturality (Tagged.identity X) F
    braiding_naturality_left := fun _ _ F Z =>
      T.symmetry_naturality F (Tagged.identity Z)
    hexagon_forward := fun X Y Z =>
      (Tagged.compose_assoc _ _ _).symm.trans
        ((T.hexagon_arrow X Y Z).trans (Tagged.compose_assoc _ _ _))
    hexagon_reverse := fun X Y Z =>
      (Tagged.compose_assoc _ _ _).symm.trans
        ((T.hexagonReverse_arrow X Y Z).trans (Tagged.compose_assoc _ _ _))
    symmetry := T.symmetry_arrow_involutive
  }

/-- Canonical even/odd encoding on an infinite tagged base.
Only this concrete choice is installed globally. -/
noncomputable instance evenOddMonoidal :
    MonoidalCategory (Prog (ℕ × B)) :=
  (evenOdd : TensorPorts (ℕ × B)).monoidal

noncomputable instance evenOddSymmetric :
    SymmetricCategory (Prog (ℕ × B)) :=
  (evenOdd : TensorPorts (ℕ × B)).symmetric

end TensorPorts
end SeriesAtOne
end Contraction
