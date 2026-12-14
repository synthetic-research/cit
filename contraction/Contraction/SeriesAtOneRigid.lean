import Contraction.SeriesAtOneMonoidal
import Contraction.SeriesAtOneSnakeReverse
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Compact duality of programmes

Mathlib represents the two snake equations by ExactPairing,
with outer unitors moved to the right-hand sides. Use the
native middle-arrow theorems directly, with associativity only.
A symmetric monoidal rigid category is compact closed.
-/

namespace Contraction
namespace SeriesAtOne
namespace TensorPorts

universe v
variable {B : Type v} [DecidableEq B]

open CategoryTheory

@[instance_reducible]
noncomputable def exactPairing (T : TensorPorts B) (X : Prog B) :
    letI := T.monoidal
    ExactPairing (C := Prog B) X X.dual := by
  letI := T.monoidal
  exact {
    coevaluation' := T.coevaluation X
    evaluation' := T.evaluation X
    coevaluation_evaluation' := by
      exact (Tagged.compose_assoc _ _ _).symm.trans
        ((T.snakeReverse_middle_arrow X).trans (PortIso.arrow_trans _ _).symm)
    evaluation_coevaluation' := by
      exact (Tagged.compose_assoc _ _ _).symm.trans
        ((T.snake_middle_arrow X).trans (PortIso.arrow_trans _ _).symm)
  }

@[instance_reducible]
noncomputable def rightDual (T : TensorPorts B) (X : Prog B) :
    letI := T.monoidal
    HasRightDual (C := Prog B) X := by
  letI := T.monoidal
  exact { rightDual := X.dual, exact := T.exactPairing X }

@[instance_reducible]
noncomputable def leftDual (T : TensorPorts B) (X : Prog B) :
    letI := T.monoidal
    HasLeftDual (C := Prog B) X := by
  letI := T.monoidal
  refine { leftDual := X.dual, exact := ?_ }
  have h : ExactPairing (C := Prog B) X.dual X.dual.dual :=
    T.exactPairing X.dual
  exact (congrArg (fun Y : Prog B => ExactPairing (C := Prog B) X.dual Y)
    (SignedInterface.dual_dual X)).mp h

@[instance_reducible]
noncomputable def rigid (T : TensorPorts B) :
    letI := T.monoidal
    RigidCategory (Prog B) := by
  letI := T.monoidal
  exact { rightDual := T.rightDual, leftDual := T.leftDual }

noncomputable instance evenOddRigid :
    RigidCategory (Prog (ℕ × B)) :=
  (evenOdd : TensorPorts (ℕ × B)).rigid

end TensorPorts
end SeriesAtOne
end Contraction
