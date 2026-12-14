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
@[instance_reducible]
noncomputable def monoidalStruct (T : TensorPorts B) :
    MonoidalCategoryStruct (Prog B) where
  tensorObj := T.tensorObj
  tensorHom {_ _ _ _} F G := T.tensorArrow F G
  whiskerLeft X {_ _} F := T.tensorArrow (Tagged.identity X) F
  whiskerRight {_ _} F Y := T.tensorArrow F (Tagged.identity Y)
  tensorUnit := SignedInterface.empty
  associator := T.associatorIso
  leftUnitor := T.leftUnitorIso
  rightUnitor := T.rightUnitorIso

/-- Every explicit disjoint encoding yields a monoidal structure. -/
@[instance_reducible]
noncomputable def monoidal (T : TensorPorts B) : MonoidalCategory (Prog B) := by
  letI := T.monoidalStruct
  exact MonoidalCategory.ofTensorHom
    (id_tensorHom_id := T.tensor_identity)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} F H G K => T.tensor_compose F G H K)
    (associator_naturality := fun {_ _ _ _ _ _} F G H => T.associator_naturality F G H)
    (leftUnitor_naturality := fun {_ _} F => T.leftUnitor_naturality F)
    (rightUnitor_naturality := fun {_ _} F => T.rightUnitor_naturality F)
    (pentagon := fun A C D E =>
      (Tagged.compose_assoc _ _ _).symm.trans (T.pentagon_arrow A C D E))
    (triangle := T.triangle_arrow)

/-- Symmetry for the very same monoidal structure. Both hexagons
and naturality are inherited from the exact structural wire laws. -/
@[instance_reducible]
noncomputable def symmetric (T : TensorPorts B) :
    letI := T.monoidal
    SymmetricCategory (Prog B) := by
  letI := T.monoidal
  exact {
    braiding := T.symmetryIso
    braiding_naturality_right := fun X {_ _} F =>
      T.symmetry_naturality (Tagged.identity X) F
    braiding_naturality_left := fun {_ _} F Z =>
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
