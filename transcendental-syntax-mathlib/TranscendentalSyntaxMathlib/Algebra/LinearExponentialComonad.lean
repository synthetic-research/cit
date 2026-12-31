import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Linear exponential comonads, and Benton's construction out of a cartesian category

Paper III (Logic) at main e351704d describes, before Theorem 7.11 (LOG-097), the structure of
Hyland and Schalk's Definition 2, a *linear exponential comonad* on a symmetric monoidal
category, and the appendix proof of Theorem 7.11 (2) builds one from an adjunction out of a
category with finite products, a construction of Benton's. This module defines the structure and
proves the construction for every symmetric monoidal adjunction out of a cartesian monoidal
category. Composition is in diagrammatic order: `f ≫ g` is `g ∘ f`.

* **The definition.** `LinearExponentialComonad C` is a comonad `(!, der, dig)` with a lax
  braided (that is, symmetric) monoidal structure `(m_I, m)` for which `der` and `dig` are
  monoidal natural transformations, with monoidal natural transformations `weak : ! → I` and
  `dup : ! → ! ⊗ !` such that each `(!Φ, weak_Φ, dup_Φ)` is a commutative comonoid, `weak_Φ` and
  `dup_Φ` are morphisms of coalgebras, and every morphism of coalgebras between free coalgebras is
  a morphism of comonoids. The constant functor at `I` is lax monoidal (`constUnitLaxMonoidal`).
  As `der` and `weak` are monoidal, `der_I ∘ m_I = id_I` and `weak_I ∘ m_I = id_I`
  (`LinearExponentialComonad.der_unit`, `LinearExponentialComonad.weak_unit`).
* **Coalgebras.** In Mathlib's coalgebras of the comonad, `(I, m_I)` and the tensor product
  `(Φ ⊗ Ψ, m ∘ (ρ ⊗ ρ'))` of coalgebras are coalgebras (`LinearExponentialComonad.unitCoalgebra`,
  `LinearExponentialComonad.tensorCoalgebra`); `weak_Φ` and `dup_Φ` are morphisms of coalgebras
  out of the free coalgebra `(!Φ, dig_Φ)` (`LinearExponentialComonad.weakHom`,
  `LinearExponentialComonad.dupHom`); and every morphism of coalgebras between free coalgebras is a
  morphism of comonoids (`LinearExponentialComonad.isComonHom_hom`).
* **Braided functors.** A braided strong monoidal functor commutes with the braiding through `δ`
  (`δ_braiding`), and the right adjoint of a braided strong monoidal functor, with Mathlib's lax
  monoidal structure of Kelly's doctrinal adjunction, is lax braided (`rightAdjoint_braided`,
  `rightAdjointLaxBraided`).
* **Benton's construction.** For a symmetric monoidal adjunction `F ⊣ G` from a cartesian
  monoidal category `D`, with its braiding, which is necessarily the swap
  (`CartesianMonoidalCategory.braiding_hom_fst`, `CartesianMonoidalCategory.braiding_hom_snd`),
  to a symmetric monoidal category `C`, with `F` braided strong monoidal, the comonad `FG`
  (Mathlib's `G ⋙ F`), with `weak := η_F ∘ F(ω_G)` and `dup := δ_F ∘ F(Δ_G)`, the images of the
  morphisms to the terminal object and of the diagonals followed by the structure maps
  `η_F : F(I) → I` and `δ_F : F(A ⊗ B) → FA ⊗ FB` of `F`, is a linear exponential comonad
  (`LinearExponentialComonad.ofAdjunction`). The proof follows the appendix proof of Theorem 7.11
  (2), which uses only that the category has finite products: `der` and `dig = F η G` are monoidal
  as the counit and the unit are (`LinearExponentialComonad.dig_unit`,
  `LinearExponentialComonad.dig_tensor`); `weak` and `dup` are monoidal by the facts about `ω` and
  `Δ` in a cartesian category (`LinearExponentialComonad.isMonoidal_adjWeak`,
  `LinearExponentialComonad.isMonoidal_adjDup`); each `(FGΨ, weak, dup)` is the image under `F` of
  the cartesian comonoid of `GΨ`, commutative as `F` is braided; `weak` and `dup` are morphisms of
  coalgebras by the naturality and the monoidality of the unit
  (`LinearExponentialComonad.weak_coalgebra_of`, `LinearExponentialComonad.dup_coalgebra_of`);
  and a morphism of coalgebras `h` between free coalgebras is `F(G(der ∘ h) ∘ η)`, the image of a
  morphism of `D`, so a morphism of comonoids (`LinearExponentialComonad.free_of`).

No package or core declaration is used.
-/

universe v₁ v₂ u₁ u₂

namespace Contraction

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section ConstUnit

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- The constant functor at the unit `I` is lax monoidal, with the identity of `I` as unit and
the unitor `λ_I : I ⊗ I → I` as multiplication. -/
instance constUnitLaxMonoidal : ((Functor.const C).obj (𝟙_ C)).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ C)).hom
  μ_natural_left _ _ := by dsimp; monoidal
  μ_natural_right _ _ := by dsimp; monoidal
  associativity _ _ _ := by dsimp; monoidal
  left_unitality _ := by dsimp; monoidal
  right_unitality _ := by dsimp; monoidal

/-- The unit of the lax monoidal structure of the constant functor at `I` is the identity. -/
@[simp]
theorem constUnit_ε : ε ((Functor.const C).obj (𝟙_ C)) = 𝟙 (𝟙_ C) :=
  rfl

/-- The multiplication of the lax monoidal structure of the constant functor at `I` is the unitor
`λ_I`. -/
@[simp]
theorem constUnit_μ (X Y : C) : μ ((Functor.const C).obj (𝟙_ C)) X Y = (λ_ (𝟙_ C)).hom :=
  rfl

end ConstUnit

section Definition

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- **A linear exponential comonad** on a symmetric monoidal category, in the sense of Hyland and
Schalk's Definition 2 as Paper III at main e351704d describes it before Theorem 7.11 (LOG-097): a
symmetric monoidal comonad `(!, der, dig, m)`, that is, a comonad `(!, der, dig)` with a symmetric
monoidal structure `m_I : I → !I`, `m_{Φ, Ψ} : !Φ ⊗ !Ψ → !(Φ ⊗ Ψ)` on `!` for which `der` and `dig`
are monoidal natural transformations, with monoidal natural transformations `weak_Φ : !Φ → I` and
`dup_Φ : !Φ → !Φ ⊗ !Φ`, such that each `(!Φ, weak_Φ, dup_Φ)` is a commutative comonoid, `weak_Φ`
and `dup_Φ` are morphisms of coalgebras, and every morphism of coalgebras between free coalgebras
is a morphism of comonoids. A coalgebra `(Φ, ρ)` has `der_Φ ∘ ρ = id` and `dig_Φ ∘ ρ = !ρ ∘ ρ`; a
morphism of coalgebras `f : (Φ, ρ) → (Ψ, ρ')` has `ρ' ∘ f = !f ∘ ρ`; the free coalgebra on `Φ` is
`(!Φ, dig_Φ)`; and the tensor product of `(Φ, ρ)` and `(Ψ, ρ')` is `(Φ ⊗ Ψ, m ∘ (ρ ⊗ ρ'))`, with
the unit `(I, m_I)`. The fields state these conditions as equations, in diagrammatic order;
`LinearExponentialComonad.weakHom`, `LinearExponentialComonad.dupHom` and
`LinearExponentialComonad.isComonHom_hom` read them in Mathlib's coalgebras of the comonad. -/
structure LinearExponentialComonad where
  /-- The comonad `(!, der, dig)`: `der` is its counit `ε` and `dig` its comultiplication `δ`. -/
  toComonad : Comonad C
  /-- `(!, m)` is a symmetric monoidal functor, with `m_I` its unit `ε` and `m` its `μ`. -/
  [laxBraided : toComonad.toFunctor.LaxBraided]
  /-- `der` is a monoidal natural transformation. -/
  isMonoidal_der : NatTrans.IsMonoidal toComonad.ε
  /-- `dig` is a monoidal natural transformation. -/
  isMonoidal_dig : NatTrans.IsMonoidal toComonad.δ
  /-- Discarding, `weak_Φ : !Φ → I`, natural in `Φ`. -/
  weak : toComonad.toFunctor ⟶ (Functor.const C).obj (𝟙_ C)
  /-- Duplication, `dup_Φ : !Φ → !Φ ⊗ !Φ`, natural in `Φ`. -/
  dup : toComonad.toFunctor ⟶ Functor.prod' toComonad.toFunctor toComonad.toFunctor ⋙ tensor C
  /-- `weak` is a monoidal natural transformation. -/
  isMonoidal_weak : NatTrans.IsMonoidal weak
  /-- `dup` is a monoidal natural transformation. -/
  isMonoidal_dup : NatTrans.IsMonoidal dup
  /-- The comonoid `(!Φ, weak_Φ, dup_Φ)` has `weak_Φ` as a left counit. -/
  counit_comul (X : C) : dup.app X ≫ weak.app X ▷ toComonad.obj X = (λ_ (toComonad.obj X)).inv
  /-- The comonoid `(!Φ, weak_Φ, dup_Φ)` has `weak_Φ` as a right counit. -/
  comul_counit (X : C) : dup.app X ≫ toComonad.obj X ◁ weak.app X = (ρ_ (toComonad.obj X)).inv
  /-- The comonoid `(!Φ, weak_Φ, dup_Φ)` is coassociative. -/
  comul_assoc (X : C) : dup.app X ≫ toComonad.obj X ◁ dup.app X =
    dup.app X ≫ dup.app X ▷ toComonad.obj X ≫
      (α_ (toComonad.obj X) (toComonad.obj X) (toComonad.obj X)).hom
  /-- The comonoid `(!Φ, weak_Φ, dup_Φ)` is commutative. -/
  comul_comm (X : C) : dup.app X ≫ (β_ (toComonad.obj X) (toComonad.obj X)).hom = dup.app X
  /-- `weak_Φ` is a morphism of coalgebras from `(!Φ, dig_Φ)` to `(I, m_I)`:
  `m_I ∘ weak_Φ = !weak_Φ ∘ dig_Φ`. -/
  weak_coalgebra (X : C) :
    toComonad.δ.app X ≫ toComonad.map (weak.app X) = weak.app X ≫ ε toComonad.toFunctor
  /-- `dup_Φ` is a morphism of coalgebras from `(!Φ, dig_Φ)` to the tensor product of `(!Φ, dig_Φ)`
  with itself: `m_{!Φ, !Φ} ∘ (dig_Φ ⊗ dig_Φ) ∘ dup_Φ = !dup_Φ ∘ dig_Φ`. -/
  dup_coalgebra (X : C) : toComonad.δ.app X ≫ toComonad.map (dup.app X) =
    dup.app X ≫ (toComonad.δ.app X ⊗ₘ toComonad.δ.app X) ≫
      μ toComonad.toFunctor (toComonad.obj X) (toComonad.obj X)
  /-- Every morphism of coalgebras `h : (!Φ, dig_Φ) → (!Ψ, dig_Ψ)` between free coalgebras is a
  morphism of comonoids. -/
  free {X Y : C} (h : toComonad.obj X ⟶ toComonad.obj Y)
    (hh : toComonad.δ.app X ≫ toComonad.map h = h ≫ toComonad.δ.app Y) :
    h ≫ weak.app Y = weak.app X ∧ h ≫ dup.app Y = dup.app X ≫ (h ⊗ₘ h)

end Definition

namespace LinearExponentialComonad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  (L : LinearExponentialComonad C)

attribute [instance] laxBraided

/-- **Each `(!Φ, weak_Φ, dup_Φ)` is a comonoid.** -/
instance comonObj (X : C) : ComonObj (L.toComonad.obj X) where
  counit := L.weak.app X
  comul := L.dup.app X
  counit_comul := L.counit_comul X
  comul_counit := L.comul_counit X
  comul_assoc := L.comul_assoc X

/-- **Each `(!Φ, weak_Φ, dup_Φ)` is commutative.** -/
instance isCommComonObj (X : C) : IsCommComonObj (L.toComonad.obj X) where
  comul_comm := L.comul_comm X

/-- **As `der` is monoidal, `der_I ∘ m_I = id_I`.** -/
theorem der_unit : ε L.toComonad.toFunctor ≫ L.toComonad.ε.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa using L.isMonoidal_der.unit

/-- **As `weak` is monoidal, `weak_I ∘ m_I = id_I`.** -/
theorem weak_unit : ε L.toComonad.toFunctor ≫ L.weak.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa using L.isMonoidal_weak.unit

/-- **The unit coalgebra `(I, m_I)`**: `der_I ∘ m_I = id_I` (`der_unit`) and
`dig_I ∘ m_I = !m_I ∘ m_I`, as `dig` is monoidal. -/
@[simps]
def unitCoalgebra : Comonad.Coalgebra L.toComonad where
  A := 𝟙_ C
  a := ε L.toComonad.toFunctor
  counit := L.der_unit
  coassoc := by simpa using L.isMonoidal_dig.unit

/-- **The tensor product of coalgebras** `(Φ, ρ)` and `(Ψ, ρ')`, `(Φ ⊗ Ψ, m_{Φ, Ψ} ∘ (ρ ⊗ ρ'))`, is
a coalgebra, as `der` and `dig` are monoidal. -/
@[simps]
def tensorCoalgebra (A B : Comonad.Coalgebra L.toComonad) : Comonad.Coalgebra L.toComonad where
  A := A.A ⊗ B.A
  a := (A.a ⊗ₘ B.a) ≫ μ L.toComonad.toFunctor A.A B.A
  counit := by
    have h := L.isMonoidal_der.tensor A.A B.A
    simp only [Functor.LaxMonoidal.id_μ, Category.comp_id] at h
    rw [Category.assoc, h, tensorHom_comp_tensorHom, A.counit, B.counit, id_tensorHom_id]
  coassoc := by
    have h := L.isMonoidal_dig.tensor A.A B.A
    simp only [Functor.LaxMonoidal.comp_μ] at h
    rw [Category.assoc, h, ← Category.assoc, tensorHom_comp_tensorHom, A.coassoc, B.coassoc,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, Functor.map_comp]
    simp only [Category.assoc]

/-- **`weak_Φ` is a morphism of coalgebras** from the free coalgebra `(!Φ, dig_Φ)` to `(I, m_I)`. -/
@[simps]
def weakHom (X : C) : (Comonad.cofree L.toComonad).obj X ⟶ L.unitCoalgebra where
  f := L.weak.app X
  h := L.weak_coalgebra X

/-- **`dup_Φ` is a morphism of coalgebras** from the free coalgebra `(!Φ, dig_Φ)` to its tensor
product with itself. -/
@[simps]
def dupHom (X : C) :
    (Comonad.cofree L.toComonad).obj X ⟶
      L.tensorCoalgebra ((Comonad.cofree L.toComonad).obj X)
        ((Comonad.cofree L.toComonad).obj X) where
  f := L.dup.app X
  h := L.dup_coalgebra X

/-- **Every morphism of coalgebras between free coalgebras is a morphism of comonoids.** -/
theorem isComonHom_hom {X Y : C}
    (f : (Comonad.cofree L.toComonad).obj X ⟶ (Comonad.cofree L.toComonad).obj Y) :
    IsComonHom (M := L.toComonad.obj X) (N := L.toComonad.obj Y) f.f where
  hom_counit := (L.free f.f f.h).1
  hom_comul := (L.free f.f f.h).2

end LinearExponentialComonad

section Braided

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided strong monoidal functor commutes with the braiding through `δ`:
`β ∘ δ_{X, Y} = δ_{Y, X} ∘ F(β_{X, Y})`. -/
@[reassoc]
theorem δ_braiding (F : D ⥤ C) [F.Braided] (X Y : D) :
    δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom = F.map (β_ X Y).hom ≫ δ F Y X := by
  rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id]

/-- **The right adjoint of a braided strong monoidal functor is lax braided**, with Mathlib's lax
monoidal structure of Kelly's doctrinal adjunction (`Adjunction.rightAdjointLaxMonoidal`):
`G(β) ∘ μ_{X, Y} = μ_{Y, X} ∘ β`, by the bijection of the adjunction and `δ_braiding`. -/
theorem rightAdjoint_braided {F : D ⥤ C} [F.Braided] {G : C ⥤ D} (adj : F ⊣ G) (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm]
  simp only [Adjunction.rightAdjointLaxMonoidal_μ, Equiv.symm_apply_apply, Category.assoc]
  rw [← δ_braiding_assoc]
  exact congrArg (δ F (G.obj X) (G.obj Y) ≫ ·) (BraidedCategory.braiding_naturality _ _)

/-- The right adjoint of a braided strong monoidal functor as a lax braided functor, with Mathlib's
lax monoidal structure of the doctrinal adjunction (`rightAdjoint_braided`). -/
@[instance_reducible]
def rightAdjointLaxBraided {F : D ⥤ C} [F.Braided] {G : C ⥤ D} (adj : F ⊣ G) :
    G.LaxBraided where
  toLaxMonoidal := adj.rightAdjointLaxMonoidal
  braided := rightAdjoint_braided adj

end Braided

section Cartesian

variable {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

open CartesianMonoidalCategory

namespace LinearExponentialComonad

/-- `δ ∘ F(Δ_A)` commutes with the image of every morphism `g : A → B` of `D`:
`(F(g) ⊗ F(g)) ∘ δ ∘ F(Δ_A) = δ ∘ F(Δ_B) ∘ F(g)`. -/
theorem map_comp_map_lift_comp_δ (F : D ⥤ C) [F.OplaxMonoidal] {A B : D} (g : A ⟶ B) :
    F.map g ≫ F.map (lift (𝟙 B) (𝟙 B)) ≫ δ F B B =
      (F.map (lift (𝟙 A) (𝟙 A)) ≫ δ F A A) ≫ (F.map g ⊗ₘ F.map g) := by
  rw [← F.map_comp_assoc, Category.assoc, δ_natural, ← F.map_comp_assoc, comp_lift, lift_map,
    Category.comp_id, Category.id_comp]

/-- **Discarding** for an adjunction out of a cartesian category: `weak_Ψ := η ∘ F(ω_{GΨ})`, the
image under `F` of the morphism `ω` to the terminal object followed by `η : F(I) → I`. -/
@[simps]
def adjWeak (F : D ⥤ C) [F.OplaxMonoidal] (G : C ⥤ D) :
    G ⋙ F ⟶ (Functor.const C).obj (𝟙_ C) where
  app X := F.map (toUnit (G.obj X)) ≫ η F
  naturality X Y f := by
    dsimp
    rw [← F.map_comp_assoc, comp_toUnit, Category.comp_id]

/-- **Duplication** for an adjunction out of a cartesian category: `dup_Ψ := δ ∘ F(Δ_{GΨ})`, the
image under `F` of the diagonal followed by `δ : F(GΨ ⊗ GΨ) → FGΨ ⊗ FGΨ`. -/
@[simps]
def adjDup (F : D ⥤ C) [F.OplaxMonoidal] (G : C ⥤ D) :
    G ⋙ F ⟶ Functor.prod' (G ⋙ F) (G ⋙ F) ⋙ tensor C where
  app X := F.map (lift (𝟙 (G.obj X)) (𝟙 (G.obj X))) ≫ δ F (G.obj X) (G.obj X)
  naturality _ _ f := map_comp_map_lift_comp_δ F (G.map f)

/-- `η` and the unitors: `λ_I ∘ (η ⊗ η) = η ∘ F(λ_I) ∘ μ_{I, I}` for a strong monoidal `F`. -/
theorem μ_comp_map_leftUnitor_comp_η (F : D ⥤ C) [F.Monoidal] :
    μ F (𝟙_ D) (𝟙_ D) ≫ F.map (λ_ (𝟙_ D)).hom ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C)).hom := by
  rw [Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← leftUnitor_naturality, tensorHom_def, Category.assoc]

/-- In a cartesian category the diagonal of the unit is the inverse of its left unitor. -/
theorem lift_id_id_unit : lift (𝟙 (𝟙_ D)) (𝟙 (𝟙_ D)) = (λ_ (𝟙_ D)).inv :=
  hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _)

/-- `ε` and the diagonal of the unit: `δ ∘ F(Δ_I) ∘ ε = (ε ⊗ ε) ∘ λ_I⁻¹` for a strong monoidal
`F`. -/
theorem ε_comp_map_lift_comp_δ (F : D ⥤ C) [F.Monoidal] :
    ε F ≫ F.map (lift (𝟙 (𝟙_ D)) (𝟙 (𝟙_ D))) ≫ δ F (𝟙_ D) (𝟙_ D) =
      (λ_ (𝟙_ C)).inv ≫ (ε F ⊗ₘ ε F) := by
  rw [lift_id_id_unit, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def']

/-- In a cartesian category the diagonal of `A ⊗ B` is the tensor product of the diagonals of `A`
and `B` followed by the shuffle `tensorμ`. -/
theorem lift_id_id_tensor [BraidedCategory D] (A B : D) :
    lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) = (lift (𝟙 A) (𝟙 A) ⊗ₘ lift (𝟙 B) (𝟙 B)) ≫ tensorμ A A B B := by
  ext <;> simp

/-- `μ` and the diagonals, for a braided strong monoidal `F`:
`δ ∘ F(Δ_{A ⊗ B}) ∘ μ_{A, B} = (μ_{A, B} ⊗ μ_{A, B}) ∘ tensorμ ∘ (δ ∘ F(Δ_A) ⊗ δ ∘ F(Δ_B))`. -/
theorem μ_comp_map_lift_comp_δ [BraidedCategory D] [BraidedCategory C] (F : D ⥤ C) [F.Braided]
    (A B : D) :
    μ F A B ≫ F.map (lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B))) ≫ δ F (A ⊗ B) (A ⊗ B) =
      ((F.map (lift (𝟙 A) (𝟙 A)) ≫ δ F A A) ⊗ₘ (F.map (lift (𝟙 B) (𝟙 B)) ≫ δ F B B)) ≫
        tensorμ (F.obj A) (F.obj A) (F.obj B) (F.obj B) ≫ (μ F A B ⊗ₘ μ F A B) := by
  rw [← cancel_mono (μ F (A ⊗ B) (A ⊗ B))]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.assoc, Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ, Category.comp_id,
    Category.comp_id, μ_natural_assoc, ← F.map_comp, lift_id_id_tensor]

/-- **`weak` is a monoidal natural transformation**, for a strong monoidal `F` and a lax monoidal
`G`: `weak_I ∘ m_I = id_I` and `weak_{X ⊗ Y} ∘ m_{X, Y} = λ_I ∘ (weak_X ⊗ weak_Y)`. -/
instance isMonoidal_adjWeak (F : D ⥤ C) [F.Monoidal] (G : C ⥤ D) [G.LaxMonoidal] :
    NatTrans.IsMonoidal (adjWeak F G) where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, adjWeak_app, constUnit_ε, Category.assoc,
      ← F.map_comp_assoc, comp_toUnit, toUnit_unit, F.map_id, Category.id_comp,
      Functor.Monoidal.ε_η]
  tensor X Y := by
    simp only [Functor.LaxMonoidal.comp_μ, adjWeak_app, constUnit_μ]
    rw [Category.assoc, ← F.map_comp_assoc, comp_toUnit,
      toUnit_unique (toUnit (G.obj X ⊗ G.obj Y))
        ((toUnit (G.obj X) ⊗ₘ toUnit (G.obj Y)) ≫ (λ_ (𝟙_ D)).hom),
      F.map_comp, Category.assoc, ← μ_natural_assoc, μ_comp_map_leftUnitor_comp_η,
      tensorHom_comp_tensorHom_assoc]

/-- **`dup` is a monoidal natural transformation**, for a braided strong monoidal `F` and a lax
monoidal `G`: `dup_I ∘ m_I = (m_I ⊗ m_I) ∘ λ_I⁻¹` and
`dup_{X ⊗ Y} ∘ m_{X, Y} = (m_{X, Y} ⊗ m_{X, Y}) ∘ tensorμ ∘ (dup_X ⊗ dup_Y)`. -/
instance isMonoidal_adjDup [BraidedCategory D] [BraidedCategory C] (F : D ⥤ C) [F.Braided]
    (G : C ⥤ D) [G.LaxMonoidal] : NatTrans.IsMonoidal (adjDup F G) where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, adjDup_app, tensor_ε, tensor_map,
      Functor.prod'_ε_fst, Functor.prod'_ε_snd]
    rw [Category.assoc, map_comp_map_lift_comp_δ, ← Category.assoc, ε_comp_map_lift_comp_δ,
      Category.assoc, tensorHom_comp_tensorHom]
  tensor X Y := by
    simp only [Functor.LaxMonoidal.comp_μ, adjDup_app, tensor_μ, tensor_map,
      Functor.prod'_μ_fst, Functor.prod'_μ_snd, Functor.prod'_obj, Functor.comp_obj,
      Category.assoc]
    rw [map_comp_map_lift_comp_δ, ← Category.assoc, μ_comp_map_lift_comp_δ]
    simp only [Category.assoc, tensorHom_comp_tensorHom]

/-- **The comonoid `(FGΨ, weak, dup)` is commutative**, for a braided strong monoidal `F`: it is the
image under `F` of the cartesian comonoid of `GΨ`, which is commutative. -/
theorem comul_comm_of [BraidedCategory D] [BraidedCategory C] (F : D ⥤ C) [F.Braided]
    (G : C ⥤ D) (X : C) :
    (adjDup F G).app X ≫ (β_ (F.obj (G.obj X)) (F.obj (G.obj X))).hom = (adjDup F G).app X := by
  let := CartesianCopyDiscard.instComonObjOfCartesian (G.obj X)
  show (F.map ComonObj.comul ≫ δ F (G.obj X) (G.obj X)) ≫ (β_ _ _).hom =
    F.map ComonObj.comul ≫ δ F (G.obj X) (G.obj X)
  rw [Category.assoc, δ_braiding, ← Category.assoc, ← Functor.map_comp,
    IsCommComonObj.comul_comm]

/-- **A morphism of coalgebras between free coalgebras is a morphism of comonoids**: if
`h : FGX → FGY` has `F(η_{GY}) ∘ h = FG(h) ∘ F(η_{GX})`, then `h = F(G(der ∘ h) ∘ η)` is the
image of a morphism of `D`, and so commutes with `weak` and `dup`. -/
theorem free_of {F : D ⥤ C} [F.OplaxMonoidal] {G : C ⥤ D} (adj : F ⊣ G) {X Y : C}
    (h : F.obj (G.obj X) ⟶ F.obj (G.obj Y))
    (hh : F.map (adj.unit.app (G.obj X)) ≫ F.map (G.map h) = h ≫ F.map (adj.unit.app (G.obj Y))) :
    h ≫ (adjWeak F G).app Y = (adjWeak F G).app X ∧
      h ≫ (adjDup F G).app Y = (adjDup F G).app X ≫ (h ⊗ₘ h) := by
  obtain ⟨k, rfl⟩ : ∃ k : G.obj X ⟶ G.obj Y, F.map k = h := by
    refine ⟨adj.unit.app (G.obj X) ≫ G.map (h ≫ adj.counit.app Y), ?_⟩
    rw [F.map_comp, G.map_comp, F.map_comp, ← Category.assoc, hh, Category.assoc, ← F.map_comp,
      adj.right_triangle_components, F.map_id, Category.comp_id]
  refine ⟨?_, map_comp_map_lift_comp_δ F k⟩
  rw [adjWeak_app, adjWeak_app, ← F.map_comp_assoc, comp_toUnit]

end LinearExponentialComonad

section Adjunction

variable [BraidedCategory D] [SymmetricCategory C] {F : D ⥤ C} [F.Braided] {G : C ⥤ D}
  [G.LaxBraided] (adj : F ⊣ G) [adj.IsMonoidal]

namespace LinearExponentialComonad

/-- The unit and `δ`: `G(δ_{A, B}) ∘ η_{A ⊗ B} = μ_{FA, FB} ∘ (η_A ⊗ η_B)`, as the unit of a
monoidal adjunction is a monoidal natural transformation. -/
theorem unit_comp_map_δ (A B : D) :
    adj.unit.app (A ⊗ B) ≫ G.map (δ F A B) =
      (adj.unit.app A ⊗ₘ adj.unit.app B) ≫ μ G (F.obj A) (F.obj B) := by
  have h := NatTrans.IsMonoidal.tensor (τ := adj.unit) A B
  simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Functor.LaxMonoidal.comp_μ] at h
  rw [h, Category.assoc, Category.assoc, ← G.map_comp, Functor.Monoidal.μ_δ, G.map_id,
    Category.comp_id]

/-- **`dig` is monoidal, at the unit**: `dig_I ∘ m_I = !m_I ∘ m_I` for `dig = F η G`, from the
monoidal natural transformation `F η G` of Mathlib. -/
theorem dig_unit :
    ε (G ⋙ F) ≫ F.map (adj.unit.app (G.obj (𝟙_ C))) = ε ((G ⋙ F) ⋙ (G ⋙ F)) := by
  have h := NatTrans.IsMonoidal.unit
    (τ := Functor.whiskerRight (Functor.whiskerLeft G adj.unit) F)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc,
    Category.id_comp] at h ⊢
  exact h

/-- **`dig` is monoidal, at tensor products**: `dig_{X ⊗ Y} ∘ m_{X, Y} = !m_{X, Y} ∘ m ∘
(dig_X ⊗ dig_Y)` for `dig = F η G`, from the monoidal natural transformation `F η G` of Mathlib. -/
theorem dig_tensor (X Y : C) :
    μ (G ⋙ F) X Y ≫ F.map (adj.unit.app (G.obj (X ⊗ Y))) =
      (F.map (adj.unit.app (G.obj X)) ⊗ₘ F.map (adj.unit.app (G.obj Y))) ≫
        μ ((G ⋙ F) ⋙ (G ⋙ F)) X Y := by
  have h := NatTrans.IsMonoidal.tensor
    (τ := Functor.whiskerRight (Functor.whiskerLeft G adj.unit) F) X Y
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
    Functor.map_comp, Category.assoc, Category.id_comp] at h ⊢
  exact h

/-- **`dig = F η G` is a monoidal natural transformation** (`dig_unit`, `dig_tensor`). -/
theorem isMonoidal_dig_of :
    NatTrans.IsMonoidal (F₁ := G ⋙ F) (F₂ := (G ⋙ F) ⋙ (G ⋙ F)) adj.toComonad.δ where
  unit := dig_unit adj
  tensor := dig_tensor adj

/-- **`weak` is a morphism of coalgebras**: `m_I ∘ weak = !weak ∘ dig`, by the naturality of the
unit and `ν_0 = η_I`, that is, `ε G = G(η F) ∘ η_I`. -/
theorem weak_coalgebra_of (X : C) :
    F.map (adj.unit.app (G.obj X)) ≫ F.map (G.map ((adjWeak F G).app X)) =
      (adjWeak F G).app X ≫ ε (G ⋙ F) := by
  rw [adjWeak_app, Functor.LaxMonoidal.comp_ε, Category.assoc, Functor.Monoidal.η_ε_assoc,
    ← F.map_comp, ← F.map_comp, G.map_comp, Adjunction.IsMonoidal.leftAdjoint_ε (adj := adj)]
  exact congrArg F.map (adj.unit_naturality_assoc _ _)

/-- **`dup` is a morphism of coalgebras**: `m ∘ (dig ⊗ dig) ∘ dup = !dup ∘ dig`, by the naturality
of the unit and `ν ∘ (η ⊗ η) = G(δ) ∘ η` (`unit_comp_map_δ`). -/
theorem dup_coalgebra_of (X : C) :
    F.map (adj.unit.app (G.obj X)) ≫ F.map (G.map ((adjDup F G).app X)) =
      (adjDup F G).app X ≫ (F.map (adj.unit.app (G.obj X)) ⊗ₘ F.map (adj.unit.app (G.obj X))) ≫
        μ (G ⋙ F) (F.obj (G.obj X)) (F.obj (G.obj X)) := by
  have h : adj.unit.app (G.obj X) ≫ G.map ((adjDup F G).app X) =
      lift (𝟙 (G.obj X)) (𝟙 (G.obj X)) ≫ (adj.unit.app (G.obj X) ⊗ₘ adj.unit.app (G.obj X)) ≫
        μ G (F.obj (G.obj X)) (F.obj (G.obj X)) := by
    rw [adjDup_app, G.map_comp, ← unit_comp_map_δ adj]
    exact adj.unit_naturality_assoc _ _
  rw [← F.map_comp, h, F.map_comp, F.map_comp, Functor.Monoidal.map_tensor, adjDup_app,
    Functor.LaxMonoidal.comp_μ]
  simp only [Category.assoc]
  rfl

/-- **Benton's construction**, by the route of the appendix proof of Theorem 7.11 (2) of Paper III
at main e351704d, which uses only that the category `D` has finite products: for a symmetric
monoidal adjunction `F ⊣ G` from a cartesian monoidal category `D`, with its braiding, which is
necessarily the swap, to a symmetric monoidal category `C`, with `F` braided strong monoidal, the
comonad `FG` (Mathlib's `G ⋙ F`) of the adjunction, with `weak := η_F ∘ F(ω_G)` and
`dup := δ_F ∘ F(Δ_G)`, is a linear exponential comonad. -/
def ofAdjunction : LinearExponentialComonad C where
  toComonad := adj.toComonad
  laxBraided := inferInstanceAs (G ⋙ F).LaxBraided
  isMonoidal_der := inferInstanceAs (NatTrans.IsMonoidal adj.counit)
  isMonoidal_dig := isMonoidal_dig_of adj
  weak := adjWeak F G
  dup := adjDup F G
  isMonoidal_weak := inferInstanceAs (NatTrans.IsMonoidal (adjWeak F G))
  isMonoidal_dup := inferInstanceAs (NatTrans.IsMonoidal (adjDup F G))
  counit_comul X := by
    let := CartesianCopyDiscard.instComonObjOfCartesian (G.obj X)
    let := Functor.obj.instComonObj (G.obj X) F
    exact ComonObj.counit_comul (X := F.obj (G.obj X))
  comul_counit X := by
    let := CartesianCopyDiscard.instComonObjOfCartesian (G.obj X)
    let := Functor.obj.instComonObj (G.obj X) F
    exact ComonObj.comul_counit (X := F.obj (G.obj X))
  comul_assoc X := by
    let := CartesianCopyDiscard.instComonObjOfCartesian (G.obj X)
    let := Functor.obj.instComonObj (G.obj X) F
    exact ComonObj.comul_assoc (X := F.obj (G.obj X))
  comul_comm X := comul_comm_of F G X
  weak_coalgebra X := weak_coalgebra_of adj X
  dup_coalgebra X := dup_coalgebra_of adj X
  free h hh := free_of adj h hh

end LinearExponentialComonad

end Adjunction

end Cartesian

end Contraction
