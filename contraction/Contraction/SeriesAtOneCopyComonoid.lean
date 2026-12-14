import Contraction.SeriesAtOneConstantProbes
import Contraction.SeriesAtOneStructuralNaturality
import Contraction.SeriesAtOneStructuralNaturality

/-!
# Ordinary copying comonoid

The structural part of cocommutativity is simply the exchange of
two literal occurrences. The counit and coassociativity laws
require separate native execution calculations.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne
namespace ConstantProbes

universe v
variable {B : Type v} [DecidableEq B]

/-- Copying is cocommutative in the actual non-strict tensor:
the structural wire exchanges the two positive output heads,
and the resulting clause differs only in occurrence order. -/
theorem delta_cocomm (T : TensorPorts B) (y : B) :
    Tagged.compose (delta T y) (T.symmetryPorts (Y y) (Y y)).arrow =
      delta T y := by
  obtain ⟨p,hout,hfix,h⟩ := PortIso.compose_right_transport
    (delta T y) (T.symmetryPorts (Y y) (Y y))
  let b : (Y y).Port := ⟨y,Finset.mem_singleton_self y⟩
  have hl : p (1,T.left y) = (1,T.right y) := by
    have hh := hout (T.tensorPortEquiv (Y y) (Y y) (.inl b))
    rw [T.symmetryPorts_inl] at hh
    exact hh
  have hr : p (1,T.right y) = (1,T.left y) := by
    have hh := hout (T.tensorPortEquiv (Y y) (Y y) (.inr b))
    rw [T.symmetryPorts_inr] at hh
    exact hh
  apply Subtype.ext
  rw [h]
  change portSeries p (oneClause (copyClause T y 0 1)) =
    oneClause (copyClause T y 0 1)
  rw [oneClause_transport]
  unfold oneClause
  apply present_congr_of_ne_zero
  intro i _
  change Configuration.mk
    [Item.literal ⟨.neg,p (0,y),.var 0⟩,
     Item.literal ⟨.pos,p (1,T.left y),.var 0⟩,
     Item.literal ⟨.pos,p (1,T.right y),.var 0⟩] =
    Configuration.mk (copyClause T y 0 1)
  rw [hfix,hl,hr]
  apply Configuration.mk_perm
  exact List.Perm.cons _ (List.Perm.swap _ _ [])

end ConstantProbes
end SeriesAtOne
end Contraction
