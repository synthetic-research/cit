import Contraction.SeriesAtOneFanExecution

/-!
# Counit and coassociativity of the ordinary copy

Apply the native finite fan theorem to the two tensors. All
remaining equalities are literal-head transport along the
structural port bijections.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne
namespace ConstantProbes

universe v
variable {B : Type v} [DecidableEq B]

/-- A singleton identity clause, with exactly the expected type. -/
theorem singleton_identity_bound (y : B) :
    ∀ a, Item.literal a ∈
      ([Item.literal ⟨.neg,(0,y),.var 0⟩,Item.literal ⟨.pos,(1,y),.var 0⟩] :
        Clause (ℕ × B)) →
      SignedInterface.HomBound ((Y y).tagged 0) ((Y y).tagged 1) a.symbol a.sign := by
  exact Tagged.wireClause_bound (Y y) 0 1 ⟨y,Finset.mem_singleton_self y⟩


/-- The left counit, with its actual outer unitor. -/
theorem delta_left_counit (T : TensorPorts B) (y : B) :
    Tagged.compose (Tagged.compose (delta T y) (T.tensorArrow (d y) (Tagged.identity (Y y))))
      (T.leftUnitorPorts (Y y)).arrow = Tagged.identity (Y y) := by
  let F := T.tensorArrow (d y) (Tagged.identity (Y y))
  have hshift : (Tagged.shiftRight F).1 =
      present (fanLeaves T y .drop (.wire (T.right y))) (fun _ => 1) := by
    change (Tagged.shiftRight (T.tensorArrow (d y) (Tagged.identity (Y y)))).1 = _
    rw [shifted_tensor_oneClauses T (d y) (Tagged.identity (Y y))
      (dropClause y 0 (.var 0)) [Item.literal ⟨.neg,(0,y),.var 0⟩,Item.literal ⟨.pos,(1,y),.var 0⟩]
      rfl (singleton_identity y)
      (drop_bound y 0 1 (.var 0)) (singleton_identity_bound y),
      present_bool_unit]
    rfl
  have hm := delta_fan_series T y F .drop (.wire (T.right y)) hshift
  obtain ⟨p,hout,hfix,h⟩ := PortIso.compose_right_transport
    (Tagged.compose (delta T y) F) (T.leftUnitorPorts (Y y))
  let b : (Y y).Port := ⟨y,Finset.mem_singleton_self y⟩
  have hy : p (1,T.right y) = (1,y) := by
    have hh := hout (T.tensorPortEquiv SignedInterface.empty (Y y) (.inr b))
    rw [T.leftUnitorPorts_inr] at hh
    exact hh
  apply Subtype.ext
  change (Tagged.compose (Tagged.compose (delta T y) F) (T.leftUnitorPorts (Y y)).arrow).1 = _
  rw [h,hm,oneClause_transport,singleton_identity]
  unfold oneClause
  apply present_congr_of_ne_zero
  intro i _
  change Configuration.mk
    [Item.literal ⟨.neg,p (0,y),.var 0⟩,
     Item.literal ⟨.pos,p (1,T.right y),.var 0⟩] = _
  rw [hfix,hy]
  rfl

/-- The right counit, with its actual outer unitor. -/
theorem delta_right_counit (T : TensorPorts B) (y : B) :
    Tagged.compose (Tagged.compose (delta T y) (T.tensorArrow (Tagged.identity (Y y)) (d y)))
      (T.rightUnitorPorts (Y y)).arrow = Tagged.identity (Y y) := by
  let F := T.tensorArrow (Tagged.identity (Y y)) (d y)
  have hshift : (Tagged.shiftRight F).1 =
      present (fanLeaves T y (.wire (T.left y)) .drop) (fun _ => 1) := by
    change (Tagged.shiftRight (T.tensorArrow (Tagged.identity (Y y)) (d y))).1 = _
    rw [shifted_tensor_oneClauses T (Tagged.identity (Y y)) (d y)
      [Item.literal ⟨.neg,(0,y),.var 0⟩,Item.literal ⟨.pos,(1,y),.var 0⟩] (dropClause y 0 (.var 0))
      (singleton_identity y) rfl
      (singleton_identity_bound y) (drop_bound y 0 1 (.var 0)),
      present_bool_unit]
    rfl
  have hm := delta_fan_series T y F (.wire (T.left y)) .drop hshift
  obtain ⟨p,hout,hfix,h⟩ := PortIso.compose_right_transport
    (Tagged.compose (delta T y) F) (T.rightUnitorPorts (Y y))
  let b : (Y y).Port := ⟨y,Finset.mem_singleton_self y⟩
  have hy : p (1,T.left y) = (1,y) := by
    have hh := hout (T.tensorPortEquiv (Y y) SignedInterface.empty (.inl b))
    rw [T.rightUnitorPorts_inl] at hh
    exact hh
  apply Subtype.ext
  change (Tagged.compose (Tagged.compose (delta T y) F) (T.rightUnitorPorts (Y y)).arrow).1 = _
  rw [h,hm,oneClause_transport,singleton_identity]
  unfold oneClause
  apply present_congr_of_ne_zero
  intro i _
  change Configuration.mk
    [Item.literal ⟨.neg,p (0,y),.var 0⟩,
     Item.literal ⟨.pos,p (1,T.left y),.var 0⟩] = _
  rw [hfix,hy]
  rfl

end ConstantProbes
end SeriesAtOne
end Contraction
