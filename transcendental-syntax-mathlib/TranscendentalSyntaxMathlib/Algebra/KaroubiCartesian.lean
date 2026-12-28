import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import TranscendentalSyntaxMathlib.Algebra.KaroubiMonoidal

/-!
# The Karoubi envelope of a cartesian category

Paper III (Logic) at main c21fa109, Lemma 7.7 (2) (LOG-093), the parts of the lemma that hold for
every cartesian monoidal category and every wide subcategory of a monoidal category.

* **The envelope of a cartesian category is cartesian**
  (`KaroubiCartesian.cartesianMonoidalCategory`), with the monoidal structure of
  `Algebra/KaroubiMonoidal.lean`: the terminal object is the unit `(I, id_I)`, the morphism to it
  is the morphism of `C` to `I` (`KaroubiCartesian.toUnitHom`), the product of `(R, φ)` and
  `(S, ψ)` is `(R ⊗ S, φ ⊗ ψ)`, its projections are those of `C` followed by `φ` and `ψ`
  (`KaroubiCartesian.fstHom_f`, `KaroubiCartesian.sndHom_f`), and the pairing is that of `C`
  (`KaroubiCartesian.lift_f`).
* **The inclusion of the envelope of a wide subcategory** (`KaroubiCartesian.karoubiInclusion`):
  for a wide subcategory `D` of a monoidal category `C`, stable under the tensor product and
  containing the structure isomorphisms, the extension `Kar(D) → Kar(C)` of the inclusion is
  monoidal with identities as structure maps (`KaroubiCartesian.karoubiInclusionCoreMonoidal`,
  `KaroubiCartesian.karoubiInclusion_ε`, `KaroubiCartesian.karoubiInclusion_μ`), and braided
  when `C` is braided and `D` contains the braiding (`KaroubiCartesian.karoubiInclusionBraided`).

Package declarations used: `KaroubiMonoidal.monoidalCategory`, `KaroubiMonoidal.tensor_p` (from
`Algebra/KaroubiMonoidal.lean`).

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.KaroubiCartesian

open CategoryTheory MonoidalCategory Idempotents Limits

universe v u

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open CartesianMonoidalCategory

/-- **The morphism of the envelope to `(I, id_I)`**: the morphism of `C` to `I`. -/
def toUnitHom (P : Karoubi C) : P ⟶ 𝟙_ (Karoubi C) where
  f := toUnit P.X
  comm := by simp

/-- Every morphism of the envelope to `(I, id_I)` is `toUnitHom`: `I` is terminal in `C`. -/
theorem eq_toUnitHom {P : Karoubi C} (t : P ⟶ 𝟙_ (Karoubi C)) : t = toUnitHom P :=
  Karoubi.hom_ext _ _ (toUnit_unique _ _)

/-- **The pairing of the envelope** is that of `C`: `f` and `g` agree with the idempotents. -/
def lift {T P Q : Karoubi C} (f : T ⟶ P) (g : T ⟶ Q) : T ⟶ P ⊗ Q where
  f := CartesianMonoidalCategory.lift f.f g.f
  comm := by
    rw [KaroubiMonoidal.tensor_p, lift_map, Karoubi.comp_p, Karoubi.comp_p, comp_lift,
      Karoubi.p_comp, Karoubi.p_comp]

/-- The morphism of `C` of the pairing. -/
theorem lift_f {T P Q : Karoubi C} (f : T ⟶ P) (g : T ⟶ Q) :
    (lift f g).f = CartesianMonoidalCategory.lift f.f g.f :=
  rfl

/-- **The first projection of the envelope**: `P ◁ (P → I)` followed by the right unitor. -/
def fstHom (P Q : Karoubi C) : P ⊗ Q ⟶ P :=
  P ◁ toUnitHom Q ≫ (ρ_ P).hom

/-- **The second projection of the envelope**: `(P → I) ▷ Q` followed by the left unitor. -/
def sndHom (P Q : Karoubi C) : P ⊗ Q ⟶ Q :=
  toUnitHom P ▷ Q ≫ (λ_ Q).hom

/-- The first projection of `(R ⊗ S, φ ⊗ ψ)` is that of `C` followed by `φ`. -/
theorem fstHom_f (P Q : Karoubi C) : (fstHom P Q).f = fst P.X Q.X ≫ P.p := by
  simp [fstHom, toUnitHom, CartesianMonoidalCategory.rightUnitor_hom]

/-- The second projection of `(R ⊗ S, φ ⊗ ψ)` is that of `C` followed by `ψ`. -/
theorem sndHom_f (P Q : Karoubi C) : (sndHom P Q).f = snd P.X Q.X ≫ Q.p := by
  simp [sndHom, toUnitHom, CartesianMonoidalCategory.leftUnitor_hom]

/-- The pairing followed by the first projection is the first morphism. -/
theorem lift_fstHom {T P Q : Karoubi C} (f : T ⟶ P) (g : T ⟶ Q) : lift f g ≫ fstHom P Q = f :=
  Karoubi.hom_ext _ _ (by rw [Karoubi.comp_f, lift_f, fstHom_f, lift_fst_assoc, Karoubi.comp_p])

/-- The pairing followed by the second projection is the second morphism. -/
theorem lift_sndHom {T P Q : Karoubi C} (f : T ⟶ P) (g : T ⟶ Q) : lift f g ≫ sndHom P Q = g :=
  Karoubi.hom_ext _ _ (by rw [Karoubi.comp_f, lift_f, sndHom_f, lift_snd_assoc, Karoubi.comp_p])

/-- A morphism into `(R ⊗ S, φ ⊗ ψ)` followed by the first projection of `C`: its first
projection in the envelope. -/
theorem f_comp_fst {T P Q : Karoubi C} (m : T ⟶ P ⊗ Q) :
    m.f ≫ fst P.X Q.X = (m ≫ fstHom P Q).f := by
  calc m.f ≫ fst P.X Q.X = (m.f ≫ (P.p ⊗ₘ Q.p)) ≫ fst P.X Q.X := by
        rw [← KaroubiMonoidal.tensor_p, Karoubi.comp_p]
    _ = (m ≫ fstHom P Q).f := by
        rw [Category.assoc, tensorHom_fst, Karoubi.comp_f, fstHom_f]

/-- A morphism into `(R ⊗ S, φ ⊗ ψ)` followed by the second projection of `C`: its second
projection in the envelope. -/
theorem f_comp_snd {T P Q : Karoubi C} (m : T ⟶ P ⊗ Q) :
    m.f ≫ snd P.X Q.X = (m ≫ sndHom P Q).f := by
  calc m.f ≫ snd P.X Q.X = (m.f ≫ (P.p ⊗ₘ Q.p)) ≫ snd P.X Q.X := by
        rw [← KaroubiMonoidal.tensor_p, Karoubi.comp_p]
    _ = (m ≫ sndHom P Q).f := by
        rw [Category.assoc, tensorHom_snd, Karoubi.comp_f, sndHom_f]

/-- **The pairing is unique**: a morphism into `(R ⊗ S, φ ⊗ ψ)` is the pairing of its two
projections. -/
theorem eq_lift {T P Q : Karoubi C} (m : T ⟶ P ⊗ Q) :
    m = lift (m ≫ fstHom P Q) (m ≫ sndHom P Q) :=
  Karoubi.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_f, lift_fst, f_comp_fst]) (by rw [lift_f, lift_snd, f_comp_snd]))

/-- **The envelope of a cartesian category is cartesian** (Paper III, Lemma 7.7 (2), LOG-093),
with the monoidal structure of `Algebra/KaroubiMonoidal.lean`: `(I, id_I)` is terminal, and
`(R ⊗ S, φ ⊗ ψ)` is a product of `(R, φ)` and `(S, ψ)`, with the projections of `C` followed by
the idempotents and the pairing of `C`. -/
instance cartesianMonoidalCategory : CartesianMonoidalCategory (Karoubi C) where
  toMonoidalCategory := KaroubiMonoidal.monoidalCategory
  isTerminalTensorUnit := IsTerminal.ofUniqueHom toUnitHom fun _ t => eq_toUnitHom t
  fst := fstHom
  snd := sndHom
  fst_def _ _ := rfl
  snd_def _ _ := rfl
  tensorProductIsBinaryProduct _ _ :=
    BinaryFan.IsLimit.mk _ lift lift_fstHom lift_sndHom fun f g m h₁ h₂ => by
      rw [eq_lift m]
      exact congrArg₂ lift h₁ h₂

end Cartesian

section WideSubcategory

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)

/-- **The inclusion of the envelope of a wide subcategory** `D` of `C` in the envelope of `C`:
Mathlib's extension of the inclusion `D → C` to the envelopes, `(R, φ) ↦ (R, φ)`. -/
abbrev karoubiInclusion [P.IsMultiplicative] : Karoubi (WideSubcategory P) ⥤ Karoubi C :=
  (functorExtension₂ _ C).obj (wideSubcategoryInclusion P)

section Monoidal

variable [MonoidalCategory C] [P.IsMonoidalStable]

/-- **The inclusion of the envelopes is strict monoidal**, for a wide subcategory stable under the
tensor product and containing the structure isomorphisms: its structure maps are identities. -/
@[implicit_reducible]
def karoubiInclusionCoreMonoidal : (karoubiInclusion P).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  left_unitality X := by
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality X := by
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

/-- The inclusion of the envelopes as a monoidal functor, with identities as structure maps. -/
instance karoubiInclusionMonoidal : (karoubiInclusion P).Monoidal :=
  (karoubiInclusionCoreMonoidal P).toMonoidal

/-- The unit map of the inclusion of the envelopes is the identity. -/
theorem karoubiInclusion_ε :
    Functor.LaxMonoidal.ε (karoubiInclusion P) = 𝟙 (𝟙_ (Karoubi C)) :=
  rfl

/-- The tensor map of the inclusion of the envelopes is the identity. -/
theorem karoubiInclusion_μ (X Y : Karoubi (WideSubcategory P)) :
    Functor.LaxMonoidal.μ (karoubiInclusion P) X Y =
      𝟙 ((karoubiInclusion P).obj X ⊗ (karoubiInclusion P).obj Y) :=
  rfl

end Monoidal

section Braided

variable [MonoidalCategory C] [BraidedCategory C] [P.IsStableUnderBraiding]

/-- **The inclusion of the envelopes is braided**, for a wide subcategory that also contains the
braiding. -/
instance karoubiInclusionBraided : (karoubiInclusion P).Braided where
  __ := karoubiInclusionMonoidal P
  braided X Y := by
    erw [Category.id_comp, Category.comp_id]
    rfl

end Braided

end WideSubcategory

end Contraction.KaroubiCartesian
