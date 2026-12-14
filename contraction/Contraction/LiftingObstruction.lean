import Mathlib.CategoryTheory.Functor.Basic

/-!
# A lifting obstruction

The categorical part of the constant-wire obstruction. This theorem
does not define the programme category or postulate axioms for it.
The support reflection hypothesis is explicit and must be proved for
a concrete application.
-/

namespace Contraction

namespace LiftingObstruction

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Two sources and two source arrows suffice to obstruct universal
lifts. The reflection hypothesis expresses the concrete obstruction
when the chosen lifts agree after precomposition. -/
theorem no_universal_lifts (U : C ⥤ D) {I Y Q : C} {A : D}
    (c : U.obj Q ⟶ A) (d : Y ⟶ I) (k : Y ⟶ Y)
    (a : U.obj I ⟶ A) (f : U.obj Y ⟶ A)
    (heq : U.map k ≫ f = U.map d ≫ a)
    (hreflect : ∀ (u : I ⟶ Q) (h : Y ⟶ Q),
      k ≫ h = d ≫ u → U.map h ≫ c ≠ f) :
    ¬ ((∃ u : I ⟶ Q, U.map u ≫ c = a) ∧
      (∀ s : U.obj Y ⟶ A, ∃! g : Y ⟶ Q, U.map g ≫ c = s)) := by
  rintro ⟨⟨u, hu⟩, lifts⟩
  obtain ⟨h, hh, _⟩ := lifts f
  obtain ⟨g, _, hg⟩ := lifts (U.map d ≫ a)
  have hkh : U.map (k ≫ h) ≫ c = U.map d ≫ a := by
    rw [U.map_comp, Category.assoc, hh, heq]
  have hdu : U.map (d ≫ u) ≫ c = U.map d ≫ a := by
    rw [U.map_comp, Category.assoc, hu]
  exact hreflect u h ((hg _ hkh).trans (hg _ hdu).symm) hh

/-- Even nonunique lifts cannot be chosen naturally under the same
reflection hypothesis. -/
theorem no_natural_lifts (U : C ⥤ D) {I Y Q : C} {A : D}
    (c : U.obj Q ⟶ A) (d : Y ⟶ I) (k : Y ⟶ Y)
    (a : U.obj I ⟶ A) (f : U.obj Y ⟶ A)
    (heq : U.map k ≫ f = U.map d ≫ a)
    (hreflect : ∀ (u : I ⟶ Q) (h : Y ⟶ Q),
      k ≫ h = d ≫ u → U.map h ≫ c ≠ f) :
    ¬ ∃ lift : ∀ X : C, (U.obj X ⟶ A) → (X ⟶ Q),
      (∀ (X : C) (s : U.obj X ⟶ A), U.map (lift X s) ≫ c = s) ∧
      (∀ (X Z : C) (j : X ⟶ Z) (s : U.obj Z ⟶ A),
        lift X (U.map j ≫ s) = j ≫ lift Z s) := by
  rintro ⟨lift, hs, hn⟩
  have h : k ≫ lift Y f = d ≫ lift I a := by
    rw [← hn Y Y k f, heq, hn Y I d a]
  exact hreflect (lift I a) (lift Y f) h (hs Y f)

end LiftingObstruction
end Contraction
