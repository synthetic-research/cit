import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Star-autonomous categories

Paper III (Logic) at main 0e8f3800, the paragraph before Definition 4.9: a *star-autonomous*
category models multiplicative linear logic. Mathlib has no class for it; this module gives a
minimal one, used for Proposition 4.10(4) and Theorem 4.11(3) (LOG-037, LOG-038).

Paper III states star-autonomy with an involution `A ↦ A*` and natural bijections between the
maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`. This module uses Barr's original formulation, an
equivalent one: a symmetric monoidal closed category with a *dualising object* `⊥`, an object for
which every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism. It is chosen because Mathlib has
symmetric monoidal categories and monoidal closed categories, so that only the dualising condition
is new. The dual is then `A* := A ⊸ ⊥`, the involution is the canonical isomorphism, and the
natural bijections are currying and the symmetry:
`C(A ⊗ B, C ⊸ ⊥) = C(C ⊗ (A ⊗ B), ⊥) = C((B ⊗ C) ⊗ A, ⊥) = C(A, (B ⊗ C) ⊸ ⊥)`.

* `toDoubleDual D A`: the canonical map `A ⟶ (A ⊸ D) ⊸ D`, the transpose of the evaluation
  `(A ⊸ D) ⊗ A ⟶ D` read through the braiding; `IsDualising D`: every such map is an
  isomorphism.
* `StarAutonomous C`: a dualising object of a symmetric monoidal closed category.
* `isDualising_unit_of_leftRigid`: in a braided category with left duals, made closed by them
  (Mathlib's `monoidalClosedOfLeftRigidCategory`, with `R ⊸ S = ᘁR ⊗ S`), the unit is
  dualising. So a symmetric compact closed category, such as Paper III's `Prog`, is
  star-autonomous with `⊥ = I`.

It uses Mathlib only.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Dualising

variable [BraidedCategory C] [MonoidalClosed C]

/-- The canonical map `A ⟶ (A ⊸ D) ⊸ D`: the transpose of the evaluation `A ⊗ (A ⊸ D) ⟶ D`,
read through the braiding as a morphism `(A ⊸ D) ⊗ A ⟶ D`. -/
def toDoubleDual (D A : C) : A ⟶ (ihom ((ihom A).obj D)).obj D :=
  curry ((β_ ((ihom A).obj D) A).hom ≫ (ihom.ev A).app D)

/-- An object `D` is *dualising* when every canonical map `A ⟶ (A ⊸ D) ⊸ D` is an
isomorphism (Barr). -/
def IsDualising (D : C) : Prop :=
  ∀ A : C, IsIso (toDoubleDual D A)

end Dualising

/-- A *star-autonomous category*, in Barr's formulation: a symmetric monoidal closed category with
a *dualising object* `⊥`, one for which every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism.
The dual of `A` is `A ⊸ ⊥`. Paper III's formulation, with an involution `A ↦ A*` and natural
bijections between the maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`, follows with
`A* := A ⊸ ⊥`: the bijections are currying and the symmetry, and the involution is the canonical
isomorphism. Mathlib has no such class. -/
class StarAutonomous (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] where
  /-- The dualising object `⊥`. -/
  dualising : C
  /-- Every canonical map `A ⟶ (A ⊸ ⊥) ⊸ ⊥` is an isomorphism. -/
  isDualising : IsDualising dualising

section Rigid

variable [BraidedCategory C] [LeftRigidCategory C]

attribute [local instance] monoidalClosedOfLeftRigidCategory

omit [BraidedCategory C] in
/-- The evaluation of the closed structure given by the left duals, at the unit, after `f ▷ -`:
the bijection `tensorRightHomEquiv` of the exact pairing of `ᘁR` and `R`, up to unitors. -/
theorem whiskerRight_ev_of_leftRigid {T R : C} (f : T ⟶ R) :
    f ▷ (ihom R).obj (𝟙_ C) ≫ (ihom.ev R).app (𝟙_ C) =
      T ◁ (ρ_ (ᘁR)).hom ≫ (tensorRightHomEquiv T (ᘁR) R (𝟙_ C)).symm (f ≫ (λ_ R).inv) := by
  change f ▷ ((ᘁR) ⊗ 𝟙_ C) ≫
    (tensorLeftHomEquiv ((ᘁR) ⊗ 𝟙_ C) (ᘁR) R (𝟙_ C)).symm (𝟙 _) = _
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- **The unit of a category closed by its left duals is dualising**: in a braided category with
left duals, with the internal hom `R ⊸ S := ᘁR ⊗ S` of `monoidalClosedOfLeftRigidCategory`, every
canonical map `R ⟶ (R ⊸ I) ⊸ I` is an isomorphism. By Yoneda: composing with it is, up to
currying and the braiding, the bijection `tensorRightHomEquiv` of the exact pairing of `ᘁR` and
`R`. -/
theorem isDualising_unit_of_leftRigid : IsDualising (𝟙_ C) := by
  intro R
  refine isIso_of_yoneda_map_bijective _ fun T => ?_
  let e : (T ⟶ R) ≃ (T ⊗ (ᘁR) ⟶ 𝟙_ C) :=
    ((Iso.refl T).homCongr (λ_ R).symm).trans (tensorRightHomEquiv T (ᘁR) R (𝟙_ C)).symm
  let X := (ihom R).obj (𝟙_ C)
  let e' : (T ⊗ (ᘁR) ⟶ 𝟙_ C) ≃ (X ⊗ T ⟶ 𝟙_ C) :=
    Iso.homCongr (β_ X T ≪≫ whiskerLeftIso T (ρ_ (ᘁR))).symm (Iso.refl _)
  have h : (fun f : T ⟶ R => f ≫ toDoubleDual (𝟙_ C) R) =
      (e.trans e').trans ((ihom.adjunction X).homEquiv T (𝟙_ C)) := by
    funext f
    rw [Equiv.trans_apply, homEquiv_apply_eq, toDoubleDual, ← curry_natural_left]
    congr 1
    rw [braiding_naturality_right_assoc, whiskerRight_ev_of_leftRigid]
    simp only [e, e', Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.trans_hom,
      Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc]
    rfl
  rw [h]
  exact Equiv.bijective _

end Rigid

end Contraction.Logic
