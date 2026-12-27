import Mathlib.CategoryTheory.Monad.Basic
import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids

/-!
# The free exponential

Paper III (Logic) at main 53df42cb, Corollary 8.8 (LOG-451), for every braided monoidal
category, in particular every symmetric one: cofree commutative comonoids `(!Ψ, w, Δ)` with
`d : !Ψ → Ψ` (`CofreeCommComon`, `Algebra/CofreeComonoids.lean`), given on the objects at hand,
define "`!f := (f ∘ d)^♯`, `dig := id^♯`, `m_I := id_I^♯`", and these satisfy the laws that the
paper's proof of Corollary 8.8 derives from the uniqueness of cofree extensions without `m`.
This module has no model.

* **The functor** (`CofreeCommComon.map`): `!f` is a morphism of comonoids, so `w` and `Δ` are
  natural, with `d ∘ !f = f ∘ d` (`CofreeCommComon.map_der`); `!g ∘ !f = !(g ∘ f)` and
  `!id = id` (`CofreeCommComon.map_comp`, `CofreeCommComon.map_id`).
* **The comonad**: `dig` is a morphism of comonoids with `d ∘ dig = id`, `!d ∘ dig = id` and
  `dig ∘ dig = !dig ∘ dig`, and it is natural (`CofreeCommComon.dig`,
  `CofreeCommComon.dig_der`, `CofreeCommComon.dig_map_der`, `CofreeCommComon.dig_dig`,
  `CofreeCommComon.map_dig`). With a cofree commutative comonoid on every object, `(!, d, dig)`
  is a comonad (`CofreeCommComon.comonad`, Mathlib's `Comonad`).
* **Coalgebras**: `w` is a morphism of coalgebras, `m_I ∘ w = !w ∘ dig`
  (`CofreeCommComon.counit_mI`); `(I, m_I)` is a coalgebra, `dig ∘ m_I = !m_I ∘ m_I`, the half
  of the monoidality of `dig` that does not use `m` (`CofreeCommComon.mI_dig`); and a morphism
  of coalgebras `h : (!Ψ, dig) → (!Φ, dig)` is a morphism of comonoids, as
  `h = !(d ∘ h) ∘ dig` (`CofreeCommComon.isComonHom_of_dig`).
* **Promotion**: `m_I` is a morphism of comonoids from `(I, id_I, λ⁻¹)` with `d ∘ m_I = id_I`
  (`CofreeCommComon.mI`, `CofreeCommComon.mI_der`). The promotion of a point `u` is
  `u^! := u^♯` (`CofreeCommComon.promotion`), `u^! = !u ∘ m_I` (`CofreeCommComon.mI_map`), and
  `der ∘ u^! = u`, `weak ∘ u^! = []`, `dup ∘ u^! = u^! ⊗ u^!` (`CofreeCommComon.promotion_der`,
  `CofreeCommComon.promotion_counit`, `CofreeCommComon.promotion_comul`).
* **Facts on cofree extensions** (Appendix, "Facts on cofree extensions"): (C2),
  `r^♯ ∘ η = (r ∘ η)^!` for a group-like point `η` (`CofreeCommComon.comp_lift_of_groupLike`);
  (C3), `!g ∘ r^♯ = (g ∘ r)^♯` (`CofreeCommComon.lift_map`); (C4), `dig ∘ r^♯ = (r^♯)^♯`
  (`CofreeCommComon.lift_dig`); and for promotions, `!g ∘ u^! = (g ∘ u)^!`,
  `dig ∘ u^! = (u^!)^!` and `m_I = []^!` (`CofreeCommComon.promotion_map`,
  `CofreeCommComon.promotion_dig`, `CofreeCommComon.mI_eq_promotion`).

`m := (d ⊗ d)^♯` and the half of the linear exponential comonad that uses it are not here, nor
are the comonoids of Theorem 8.7 (5) in `Kar(Cfg)` and `u^♯ = e^{enc(R) ∘ u}`.

Package declarations used: `Contraction.CofreeCommComon`, `Contraction.CofreeCommComon.X`,
`Contraction.CofreeCommComon.der`, `Contraction.CofreeCommComon.lift`,
`Contraction.CofreeCommComon.isComonHom_lift`, `Contraction.CofreeCommComon.lift_der`,
`Contraction.CofreeCommComon.lift_der_assoc`, `Contraction.CofreeCommComon.lift_counit`,
`Contraction.CofreeCommComon.lift_comul`,
`Contraction.CofreeCommComon.lift_der_self`, `Contraction.CofreeCommComon.hom_ext`,
`Contraction.CofreeCommComon.comp_lift` and `Contraction.Comonoids.isComonHom_counit`
(`Algebra/CofreeComonoids.lean`).
-/

namespace Contraction

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace CofreeCommComon

variable {Y Z W : C} {Φ : C} [ComonObj Φ] [IsCommComonObj Φ]
  (DY : CofreeCommComon Y) (DZ : CofreeCommComon Z) (DW : CofreeCommComon W)

/-- `!g := (g ∘ d)^♯ : !Y → !Z` (Paper III, Corollary 8.8). -/
def map (g : Y ⟶ Z) : DY.X ⟶ DZ.X :=
  DZ.lift (DY.der ≫ g)

/-- `!g` is a morphism of comonoids: `w` and `Δ` are natural (Corollary 8.8). -/
instance isComonHom_map (g : Y ⟶ Z) : IsComonHom (DY.map DZ g) :=
  DZ.isComonHom_lift _

/-- `d ∘ !g = g ∘ d`: `d` is natural. -/
@[reassoc (attr := simp)]
theorem map_der (g : Y ⟶ Z) : DY.map DZ g ≫ DZ.der = DY.der ≫ g :=
  DZ.lift_der _

/-- `!id = id`. -/
@[simp]
theorem map_id : DY.map DY (𝟙 Y) = 𝟙 DY.X := by
  rw [map, Category.comp_id, lift_der_self]

/-- `!g ∘ !f = !(g ∘ f)`: "`d ∘ !g ∘ !f = g ∘ d ∘ !f = g ∘ f ∘ d`". -/
theorem map_comp (f : Y ⟶ Z) (g : Z ⟶ W) : DY.map DZ f ≫ DZ.map DW g = DY.map DW (f ≫ g) :=
  DW.hom_ext (by simp)

/-- **(C3)**: `!g ∘ r^♯ = (g ∘ r)^♯`. -/
theorem lift_map (r : Φ ⟶ Y) (g : Y ⟶ Z) : DY.lift r ≫ DY.map DZ g = DZ.lift (r ≫ g) :=
  DZ.hom_ext (by simp)

variable (DDY : CofreeCommComon DY.X) (DDZ : CofreeCommComon DZ.X)

/-- `dig := id^♯ : !Y → !!Y` (Corollary 8.8). -/
def dig : DY.X ⟶ DDY.X :=
  DDY.lift (𝟙 DY.X)

/-- `dig` is a morphism of comonoids. -/
instance isComonHom_dig : IsComonHom (DY.dig DDY) :=
  DDY.isComonHom_lift _

/-- `d ∘ dig = id`. -/
@[reassoc (attr := simp)]
theorem dig_der : DY.dig DDY ≫ DDY.der = 𝟙 DY.X :=
  DDY.lift_der _

/-- **(C4)**: `dig ∘ r^♯ = (r^♯)^♯`. -/
theorem lift_dig (r : Φ ⟶ Y) : DY.lift r ≫ DY.dig DDY = DDY.lift (DY.lift r) := by
  rw [dig, DDY.comp_lift, Category.comp_id]

/-- `!d ∘ dig = id`: "`!d ∘ dig` gives `d ∘ d ∘ dig = d`". -/
@[reassoc (attr := simp)]
theorem dig_map_der : DY.dig DDY ≫ DDY.map DY DY.der = 𝟙 DY.X :=
  DY.hom_ext (by simp)

/-- `dig` is natural: "`dig ∘ !f` and `!!f ∘ dig` both give `!f`". -/
theorem map_dig (g : Y ⟶ Z) :
    DY.map DZ g ≫ DZ.dig DDZ = DY.dig DDY ≫ DDY.map DDZ (DY.map DZ g) :=
  DDZ.hom_ext (by simp)

/-- `dig ∘ dig = !dig ∘ dig`: "`dig ∘ dig` and `!dig ∘ dig` both give `dig`". -/
theorem dig_dig (DDDY : CofreeCommComon DDY.X) :
    DY.dig DDY ≫ DDY.dig DDDY = DY.dig DDY ≫ DDY.map DDDY (DY.dig DDY) :=
  DDDY.hom_ext (by simp)

/-- **A morphism of coalgebras is a morphism of comonoids** (Corollary 8.8): if
`dig ∘ h = !h ∘ dig`, then `h = !d ∘ dig ∘ h = !(d ∘ h) ∘ dig`, a composite of morphisms of
comonoids. -/
theorem isComonHom_of_dig (h : DY.X ⟶ DZ.X)
    (hh : h ≫ DZ.dig DDZ = DY.dig DDY ≫ DDY.map DDZ h) : IsComonHom h := by
  have e : h = DY.dig DDY ≫ DDY.map DZ (h ≫ DZ.der) := by
    calc h = h ≫ DZ.dig DDZ ≫ DDZ.map DZ DZ.der := by rw [dig_map_der, Category.comp_id]
      _ = DY.dig DDY ≫ DDY.map DDZ h ≫ DDZ.map DZ DZ.der := by rw [reassoc_of% hh]
      _ = DY.dig DDY ≫ DDY.map DZ (h ≫ DZ.der) := by rw [map_comp]
  rw [e]
  infer_instance

section Comonad

variable (D : ∀ Y : C, CofreeCommComon Y)

/-- The functor `!` of a cofree commutative comonoid on every object (Corollary 8.8). -/
@[simps]
def functor : C ⥤ C where
  obj Y := (D Y).X
  map g := (D _).map (D _) g
  map_id Y := (D Y).map_id
  map_comp f g := ((D _).map_comp (D _) (D _) f g).symm

/-- **The free exponential is a comonad** (Corollary 8.8): `(!, d, dig)`, for a cofree
commutative comonoid on every object. -/
def comonad : Comonad C where
  toFunctor := functor D
  ε := { app Y := (D Y).der, naturality _ _ g := (D _).map_der (D _) g }
  δ :=
    { app Y := (D Y).dig (D (D Y).X)
      naturality _ _ g := (D _).map_dig (D _) (D _) (D _) g }
  coassoc Y := ((D Y).dig_dig (D _) (D _)).symm
  left_counit Y := (D Y).dig_der (D _)
  right_counit Y := (D Y).dig_map_der (D _)

end Comonad

section Unit

open ComonObj

attribute [local instance] ComonObj.instTensorUnit

variable (DI : CofreeCommComon (𝟙_ C))

/-- `m_I := id_I^♯ : I → !I` (Corollary 8.8), out of the comonoid `(I, id_I, λ⁻¹)`. -/
def mI : 𝟙_ C ⟶ DI.X :=
  DI.lift (𝟙 (𝟙_ C))

/-- `d ∘ m_I = id_I`. -/
@[reassoc (attr := simp)]
theorem mI_der : DI.mI ≫ DI.der = 𝟙 (𝟙_ C) :=
  DI.lift_der _

/-- `m_I` is a morphism of comonoids from `(I, id_I, λ⁻¹)`. -/
instance isComonHom_mI : IsComonHom DI.mI :=
  DI.isComonHom_lift _

/-- **The promotion** `u^! := u^♯ : I → !Y` of a point `u : I → Y` (Corollary 8.8), the cofree
extension of `u` out of the comonoid `(I, id_I, λ⁻¹)`. -/
def promotion (u : 𝟙_ C ⟶ Y) : 𝟙_ C ⟶ DY.X :=
  DY.lift u

/-- `m_I = []^!`, the promotion of `id_I`. -/
theorem mI_eq_promotion : DI.mI = DI.promotion (𝟙 (𝟙_ C)) :=
  rfl

/-- `u^! = !u ∘ m_I` (Corollary 8.8): "`!u ∘ m_I` is a morphism of comonoids from
`(I, id_I, id_I)` with `d ∘ !u ∘ m_I = u ∘ d ∘ m_I = u`, so it is `u^♯`". -/
theorem mI_map (u : 𝟙_ C ⟶ Y) : DI.mI ≫ DI.map DY u = DY.promotion u := by
  rw [map, DY.comp_lift, mI_der_assoc]
  rfl

/-- `der ∘ u^! = u`. -/
@[reassoc (attr := simp)]
theorem promotion_der (u : 𝟙_ C ⟶ Y) : DY.promotion u ≫ DY.der = u :=
  DY.lift_der u

/-- `weak ∘ u^! = [] = id_I`. -/
@[reassoc (attr := simp)]
theorem promotion_counit (u : 𝟙_ C ⟶ Y) : DY.promotion u ≫ ε[DY.X] = 𝟙 (𝟙_ C) :=
  DY.lift_counit u

/-- `dup ∘ u^! = u^! ⊗ u^!`, along `λ⁻¹ : I → I ⊗ I`. -/
@[reassoc]
theorem promotion_comul (u : 𝟙_ C ⟶ Y) :
    DY.promotion u ≫ Δ[DY.X] = (λ_ (𝟙_ C)).inv ≫ (DY.promotion u ⊗ₘ DY.promotion u) :=
  DY.lift_comul u

/-- **(C2)**: for a group-like point `η` of a commutative comonoid `Φ`, `w ∘ η = id_I` and
`δ ∘ η = η ⊗ η`, `r^♯ ∘ η = (r ∘ η)^!`, "as `η` is a morphism of comonoids from
`(I, [], [])`". -/
theorem comp_lift_of_groupLike (η : 𝟙_ C ⟶ Φ) (hε : η ≫ ε[Φ] = 𝟙 (𝟙_ C))
    (hΔ : η ≫ Δ[Φ] = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) (r : Φ ⟶ Y) :
    η ≫ DY.lift r = DY.promotion (η ≫ r) :=
  haveI : IsComonHom η := ⟨hε, hΔ⟩
  DY.comp_lift η r

/-- `!g ∘ u^! = (g ∘ u)^!`. -/
theorem promotion_map (u : 𝟙_ C ⟶ Y) (g : Y ⟶ Z) :
    DY.promotion u ≫ DY.map DZ g = DZ.promotion (u ≫ g) :=
  DY.lift_map DZ u g

/-- `dig ∘ u^! = (u^!)^!`. -/
theorem promotion_dig (u : 𝟙_ C ⟶ Y) :
    DY.promotion u ≫ DY.dig DDY = DDY.promotion (DY.promotion u) :=
  DY.lift_dig DDY u

/-- **`w` is a morphism of coalgebras** (Corollary 8.8): "`m_I ∘ w` and `!w ∘ dig` are morphisms
of comonoids by (F2), and both give `w`". -/
theorem counit_mI : ε[DY.X] ≫ DI.mI = DY.dig DDY ≫ DDY.map DI ε[DY.X] := by
  have := Comonoids.isComonHom_counit DY.X
  exact DI.hom_ext (by simp)

/-- **`(I, m_I)` is a coalgebra** (Corollary 8.8), `dig ∘ m_I = !m_I ∘ m_I`, the half of the
monoidality of `dig` that does not use `m`: "`dig ∘ m_I` and `!m_I ∘ m_I` both give `m_I`". -/
theorem mI_dig (DDI : CofreeCommComon DI.X) : DI.mI ≫ DI.dig DDI = DI.mI ≫ DI.map DDI DI.mI :=
  DDI.hom_ext (by simp)

end Unit

end CofreeCommComon

end Contraction
