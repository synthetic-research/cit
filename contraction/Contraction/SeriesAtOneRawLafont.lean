import Contraction.SeriesAtOneCopyLaws
import Contraction.SeriesAtOneCopyComonoid
import Contraction.SeriesAtOnePoint
import Contraction.SeriesAtOneMonoidal
import Contraction.LiftingObstruction
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# The constant-wire obstruction in the raw programme category

Use the canonical even/odd tensor encoding. The lifting theorem
requires universality only at the unit and the one-port copying
comonoid. Both sources are commutative. In particular this
does not postulate a promotion law or rule out arbitrary
linear exponential comonads.
-/

namespace Contraction
namespace SeriesAtOne
namespace ConstantProbes

open CategoryTheory MonoidalCategory

universe v
variable {B : Type v} [DecidableEq B]

/-- Cancel a structural isomorphism on the right of a native
programme equation. -/
theorem cancel_structure {X Y : SignedInterface B}
    (F : Tagged.Arrow X Y) (e : PortIso Y X)
    (h : Tagged.compose F e.arrow = Tagged.identity X) :
    F = e.symm.arrow := by
  calc
    F = Tagged.compose F (Tagged.identity Y) := (Tagged.compose_identity F).symm
    _ = Tagged.compose F (Tagged.compose e.arrow e.symm.arrow) := by
      rw [PortIso.arrow_trans_symm]
    _ = Tagged.compose (Tagged.compose F e.arrow) e.symm.arrow :=
      (Tagged.compose_assoc _ _ _).symm
    _ = _ := by rw [h,Tagged.identity_compose]

namespace RawLafont

local notation "P" => Prog (ℕ × B)
local notation "T" => (TensorPorts.evenOdd : TensorPorts (ℕ × B))

/-- Native ordinary copying, as a Mathlib comonoid. -/
@[instance_reducible]
noncomputable def copying (y : ℕ × B) : Comon P where
  X := Y y
  comon := {
    counit := d y
    comul := delta T y
    counit_comul := cancel_structure _ _ (delta_left_counit T y)
    comul_counit := cancel_structure _ _ (delta_right_counit T y)
    comul_assoc := (delta_coassoc T y).symm.trans (Tagged.compose_assoc _ _ _)
  }

/-- This source is commutative, not merely coassociative. -/
theorem copying_comm (y : ℕ × B) :
    letI := (copying y).comon
    IsCommComonObj (copying y).X :=
  ⟨delta_cocomm T y⟩

/-- The unit source is commutative as well. -/
theorem unit_comm :
    letI := (Comon.trivial P).comon
    IsCommComonObj (Comon.trivial P).X := by
  letI := (Comon.trivial P).comon
  constructor
  change (λ_ (𝟙_ P)).inv ≫ (β_ (𝟙_ P) (𝟙_ P)).hom = (λ_ (𝟙_ P)).inv
  rw [braiding_tensorUnit_left, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, unitors_inv_equal]

/-- The canonical counit is a map to the terminal comonoid. -/
noncomputable def dropHom (y : ℕ × B) : copying y ⟶ Comon.trivial P :=
  default

theorem dropHom_underlying (y : ℕ × B) :
    (dropHom y).hom = d y := rfl

/-- Constant specialization preserves the native comonoid. -/
noncomputable def constantHom (y : ℕ × B) : copying y ⟶ copying y :=
  Comon.Hom.mk' (k y) (k_then_d y) (constant_copy_equation T y)

theorem constantHom_underlying (y : ℕ × B) :
    (constantHom y).hom = k y := rfl

/-- No candidate couniversal arrow can lift at the unit and
lift uniquely at the ordinary copying comonoid. The target
comonoid need not itself be commutative. Thus the statement
in particular applies when only commutative sources are allowed. -/
theorem no_copying_lifts (y : ℕ × B) (Q : Comon P) (A : P)
    (c : Q.X ⟶ A) :
    ¬ ((∃ u : Comon.trivial P ⟶ Q,
          (Comon.forget P).map u ≫ c = zeroPoint A) ∧
      (∀ s : (copying y).X ⟶ A,
          ∃! h : copying y ⟶ Q, (Comon.forget P).map h ≫ c = s)) := by
  let U := Comon.forget P
  let a : (Comon.trivial P).X ⟶ A := zeroPoint A
  let f : (copying y).X ⟶ A := Tagged.compose (db y) (zeroPoint A)
  apply LiftingObstruction.no_universal_lifts U c (dropHom y) (constantHom y) a f
  · change Tagged.compose (k y) (Tagged.compose (db y) (zeroPoint A)) =
      Tagged.compose (d y) (zeroPoint A)
    calc
      Tagged.compose (k y) (Tagged.compose (db y) (zeroPoint A)) =
          Tagged.compose (Tagged.compose (k y) (db y)) (zeroPoint A) :=
        (Tagged.compose_assoc (k y) (db y) (zeroPoint A)).symm
      _ = Tagged.compose (d y) (zeroPoint A) :=
        congrArg (fun v => Tagged.compose v (zeroPoint A)) (k_then_db y)
  · intro u h heq he
    have hh : Tagged.compose (k y) h.hom = Tagged.compose (d y) u.hom :=
      congrArg Comon.Hom.hom heq
    have hc : Tagged.compose h.hom Q.comon.counit = d y :=
      IsComonHom.hom_counit h.hom
    exact incompatible_lift_pair y u.hom h.hom Q.comon.counit c hc hh he


/-- Even a pair of nonunique lifts cannot satisfy the coherence
equation forced by naturality along the two source maps. This
form requires no choice on other comonoids. -/
theorem no_coherent_copying_pair (y : ℕ × B) (Q : Comon P) (A : P)
    (c : Q.X ⟶ A) :
    ¬ ∃ (u : Comon.trivial P ⟶ Q) (h : copying y ⟶ Q),
      u.hom ≫ c = zeroPoint A ∧
      h.hom ≫ c = Tagged.compose (db y) (zeroPoint A) ∧
      constantHom y ≫ h = dropHom y ≫ u := by
  rintro ⟨u,h,_,he,hk⟩
  have hh : Tagged.compose (k y) h.hom = Tagged.compose (d y) u.hom :=
    congrArg Comon.Hom.hom hk
  have hc : Tagged.compose h.hom Q.comon.counit = d y :=
    IsComonHom.hom_counit h.hom
  exact incompatible_lift_pair y u.hom h.hom Q.comon.counit c hc hh he


end RawLafont
end ConstantProbes
end SeriesAtOne
end Contraction
