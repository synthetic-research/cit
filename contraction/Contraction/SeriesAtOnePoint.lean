import Contraction.SeriesAtOneProbeExecution

/-!
# A point of every raw programme interface

The point is the zero series, not a nonzero scalar. Composition
with it over the empty interface preserves a drop exactly.
For the other lift, positivity is enough and follows from
native coefficient survival for any subsequent arrow.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne
namespace ConstantProbes

universe v
variable {B : Type v}

/-- Every raw signed interface admits the zero-series point. -/
def zeroPoint (Z : SignedInterface B) : Tagged.Arrow SignedInterface.empty Z :=
  ⟨0,by intro C hC; exact False.elim (hC rfl)⟩

/-- Composition with the zero point over the actual empty
interface preserves the drop configuration and its weight. -/
theorem drop_then_zeroPoint [DecidableEq B] (y : B) (Z : SignedInterface B)
    (t : Term (ℕ × B)) :
    (Tagged.compose (drop y t) (zeroPoint Z)).1 =
      oneClause (dropClause y 0 t) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (dropClause y 0 t) +
      portSeries (Tagged.tagPerm Tagged.stepPerm) 0)
      (fun s => s ∈ ((SignedInterface.empty : SignedInterface B).tagged 1).ports)) = _
  have hz : portSeries (Tagged.tagPerm (Base := B) Tagged.stepPerm) 0 = 0 := rfl
  have hcut : (fun s => s ∈ ((SignedInterface.empty : SignedInterface B).tagged 1).ports) =
      (fun _ => False) := by
    funext s
    apply propext
    rw [SignedInterface.mem_tagged_ports]
    change s.1 = 1 ∧ s.2 ∈ (∅ : Finset B) ↔ False
    simp
  rw [hz,add_zero,hcut,execute_empty,oneClause_transport]
  rfl

theorem specialized_point_zero [DecidableEq B] (y : B) (Z : SignedInterface B) :
    (Tagged.compose (db y) (zeroPoint Z)).1 (dropConfig y 0) = 0 := by
  change (Tagged.compose (drop y (ground y)) (zeroPoint Z)).1 (dropConfig y 0) = 0
  rw [drop_then_zeroPoint]
  exact specialized_zero_generic y

/-- Any lift of the unit point retains the generic drop when
precomposed with it. No property of the lift other than typing
is needed for this nonvanishing result. -/
theorem generic_before_point_nonzero [DecidableEq B] (y : B) {Q : SignedInterface B}
    (u : Tagged.Arrow SignedInterface.empty Q) :
    (Tagged.compose (d y) u).1 (dropConfig y 0) ≠ 0 :=
  drop_survives_compose y (d y) u (by rw [generic_coefficient_one]; exact one_ne_zero)


/-- The exact local contradiction needs only a compatible pair
of lifts, not uniqueness, a category of comonoids, or a choice
of lifts on any additional source. -/
theorem incompatible_lift_pair [DecidableEq B] (y : B) {Q Z : SignedInterface B}
    (u : Tagged.Arrow SignedInterface.empty Q) (h : Tagged.Arrow (Y y) Q)
    (omega : Tagged.Arrow Q SignedInterface.empty) (c : Tagged.Arrow Q Z)
    (hc : Tagged.compose h omega = d y)
    (hk : Tagged.compose (k y) h = Tagged.compose (d y) u) :
    Tagged.compose h c ≠ Tagged.compose (db y) (zeroPoint Z) := by
  have hp : (Tagged.compose (k y) h).1 (dropConfig y 0) ≠ 0 := by
    rw [hk]
    exact generic_before_point_nonzero y u
  have hd := constant_reflect_drop y h omega hc hp
  have hs := drop_survives_compose y h c hd
  intro he
  rw [he,specialized_point_zero] at hs
  exact hs rfl


end ConstantProbes
end SeriesAtOne
end Contraction
