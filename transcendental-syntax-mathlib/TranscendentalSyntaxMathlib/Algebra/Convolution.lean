import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.CategoryTheory.Monoidal.Bimon_
import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids

/-!
# Convolution of a comonoid and a monoid

Paper III (Logic) at main c21fa109, Section 8.2, for the proof of Theorem 8.7(1) (LOG-132) by
convolution, a route that the paper does not take (`Cfg/CofreeOneLiteral.lean`): facts on
Mathlib's convolution monoid `Conv M N` of the morphisms from a comonoid `M` to a monoid `N`, in
every monoidal category, and in every braided one.

* **The product** (`Convolution.mul_hom_eq`): `f * g = Δ_M ≫ (f ⊗ g) ≫ μ_N`.
* **Composing** first with a morphism of comonoids, or last with a morphism of monoids, is a
  morphism of convolution monoids (`Convolution.precomp`, `Convolution.postcomp`). The unit of a
  monoid is a morphism of monoids (`Convolution.isMonHom_one`).
* **Powers** (`Convolution.mulPow`, `Convolution.pow_hom`): the iterated multiplication
  `μ^{(n)} : N^{⊗n} → N`, dual to the iterated comultiplication `δ^{(n)}` of
  `Algebra/CofreeComonoids.lean`; the convolution power `f^n` is `μ^{(n)} ∘ f^{⊗n} ∘ δ^{(n)}`.
* **The units into a tensor** (`Convolution.unitRight`, `Convolution.unitLeft`): `M → M ⊗ N` and
  `N → M ⊗ N`, with the unit of the other factor; `Δ_M ≫ (f ⊗ (ε_M ≫ η_{N₂}))` is `f` followed by
  the first (`Convolution.comul_tensorHom_counit_one`, `Convolution.comul_counit_one_tensorHom`).
* **In a braided category**: convolution commutes when `M` is cocommutative and `N` commutative
  (`Convolution.commute`); the comultiplication and the counit of a bimonoid are morphisms of
  monoids (`Convolution.isMonHom_comul`, `Convolution.isMonHom_counit`), and so are the units into
  a tensor (`Convolution.isMonHom_unitRight`, `Convolution.isMonHom_unitLeft`); and the product of
  `a` followed by the first and `b` followed by the second is `Δ ≫ (a ⊗ b)`
  (`Convolution.unitRight_mul_unitLeft`).
* **For Lemma 8.34** (LOG-470), at main 63647c06, the rearrangements of the Leibniz rule of
  `Cfg/OneLiteralCopies.lean`: the unit on the right of the last factor, then multiplied
  (`Convolution.whiskerLeft_unitRight_mul`, `Convolution.tensorHom_unitRight_mul`); and products
  in `M ⊗ M` of comultiplications of a bimonoid `M` (`Convolution.comul_tensorHom_comul_mul`).

Package declarations used: `Comonoids.comulPow`, `Comonoids.tensorPow`, `Comonoids.tensorPowMap`
(from `Algebra/CofreeComonoids.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Convolution

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Monoidal

variable {M N : C} [ComonObj M] [MonObj N]

/-- **The convolution product**: `f * g = Δ_M ≫ (f ⊗ g) ≫ μ_N`. -/
theorem mul_hom_eq (f g : Conv M N) : (f * g).hom = Δ[M] ≫ (f.hom ⊗ₘ g.hom) ≫ μ[N] := by
  rw [Conv.mul_hom, tensorHom_def, Category.assoc]

/-- **Composing first with a morphism of comonoids** `g : M' → M` is a morphism of convolution
monoids. -/
def precomp {M' : C} [ComonObj M'] (g : M' ⟶ M) [IsComonHom g] : Conv M N →* Conv M' N where
  toFun f := ⟨g ≫ f.hom⟩
  map_one' := by
    ext
    simp
  map_mul' f f' := by
    ext
    simp only [mul_hom_eq, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom_assoc]

/-- **Composing last with a morphism of monoids** `h : N → N'` is a morphism of convolution
monoids. -/
def postcomp {N' : C} [MonObj N'] (h : N ⟶ N') [IsMonHom h] : Conv M N →* Conv M N' where
  toFun f := ⟨f.hom ≫ h⟩
  map_one' := by
    ext
    simp
  map_mul' f f' := by
    ext
    simp only [mul_hom_eq, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

end Monoidal

/-- The iterated multiplication `μ^{(n)} : N^{⊗n} → N` of a monoid `(N, η, μ)`, dual to
`Comonoids.comulPow`: `μ^{(0)} := η` and `μ^{(n + 1)} := μ ∘ (μ^{(n)} ⊗ id_N)`. -/
def mulPow (N : C) [MonObj N] : (n : ℕ) → (Comonoids.tensorPow N n ⟶ N)
  | 0 => η[N]
  | n + 1 => mulPow N n ▷ N ≫ μ[N]

/-- `μ^{(0)} = η`. -/
theorem mulPow_zero (N : C) [MonObj N] : mulPow N 0 = η[N] :=
  rfl

/-- `μ^{(n + 1)} = μ ∘ (μ^{(n)} ⊗ id_N)`. -/
theorem mulPow_succ (N : C) [MonObj N] (n : ℕ) : mulPow N (n + 1) = mulPow N n ▷ N ≫ μ[N] :=
  rfl

/-- **Convolution powers**: `f^n = μ^{(n)} ∘ f^{⊗n} ∘ δ^{(n)}`. -/
theorem pow_hom {M N : C} [ComonObj M] [MonObj N] (f : Conv M N) (n : ℕ) :
    (f ^ n).hom = Comonoids.comulPow M n ≫ Comonoids.tensorPowMap f.hom n ≫ mulPow N n := by
  induction n with
  | zero =>
    rw [pow_zero, Conv.one_hom]
    show ε[M] ≫ η[N] = ε[M] ≫ 𝟙 (𝟙_ C) ≫ η[N]
    rw [Category.id_comp]
  | succ n ih =>
    rw [pow_succ, Conv.mul_hom, ih]
    show _ = (Δ[M] ≫ Comonoids.comulPow M n ▷ M) ≫
      (Comonoids.tensorPowMap f.hom n ⊗ₘ f.hom) ≫ mulPow N n ▷ N ≫ μ[N]
    rw [tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc]

/-- **The unit of a monoid is a morphism of monoids**, from the unit object. -/
instance isMonHom_one (N : C) [MonObj N] : IsMonHom η[N] where
  one_hom := by simp
  mul_hom := by
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
    rfl

/-- **The unit into a tensor, on the right**: `M → M ⊗ N`, with the unit of `N`. -/
def unitRight (M N : C) [MonObj N] : M ⟶ M ⊗ N :=
  (ρ_ M).inv ≫ M ◁ η[N]

/-- **The unit into a tensor, on the left**: `N → M ⊗ N`, with the unit of `M`. -/
def unitLeft (M N : C) [MonObj M] : N ⟶ M ⊗ N :=
  (λ_ N).inv ≫ η[M] ▷ N

/-- `Δ_M ≫ (f ⊗ (ε_M ≫ η_{N₂}))` is `f` followed by the unit into `N₁ ⊗ N₂` on the right. -/
theorem comul_tensorHom_counit_one {M N₁ N₂ : C} [ComonObj M] [MonObj N₂] (f : M ⟶ N₁) :
    Δ[M] ≫ (f ⊗ₘ (ε[M] ≫ η[N₂])) = f ≫ unitRight N₁ N₂ := by
  have h : f ⊗ₘ (ε[M] ≫ η[N₂]) = M ◁ ε[M] ≫ (f ⊗ₘ η[N₂]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, ComonObj.comul_counit_assoc, tensorHom_def, ← rightUnitor_inv_naturality_assoc,
    unitRight]

/-- `Δ_M ≫ ((ε_M ≫ η_{N₁}) ⊗ f)` is `f` followed by the unit into `N₁ ⊗ N₂` on the left. -/
theorem comul_counit_one_tensorHom {M N₁ N₂ : C} [ComonObj M] [MonObj N₁] (f : M ⟶ N₂) :
    Δ[M] ≫ ((ε[M] ≫ η[N₁]) ⊗ₘ f) = f ≫ unitLeft N₁ N₂ := by
  have h : (ε[M] ≫ η[N₁]) ⊗ₘ f = ε[M] ▷ M ≫ (η[N₁] ⊗ₘ f) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, ComonObj.counit_comul_assoc, tensorHom_def', ← leftUnitor_inv_naturality_assoc,
    unitLeft]

section Braided

variable [BraidedCategory C]

/-- **Convolution commutes** when `M` is cocommutative and `N` commutative. -/
theorem commute {M N : C} [ComonObj M] [IsCommComonObj M] [MonObj N] [IsCommMonObj N]
    (f g : Conv M N) : Commute f g := by
  show f * g = g * f
  ext
  rw [mul_hom_eq, mul_hom_eq]
  conv_rhs => rw [← IsCommComonObj.comul_comm M]
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

/-- **The comultiplication of a bimonoid is a morphism of monoids.** -/
instance isMonHom_comul (M : C) [BimonObj M] : IsMonHom Δ[M] where
  one_hom := by rw [BimonObj.one_comul]
  mul_hom := by rw [BimonObj.mul_comul, MonObj.tensorObj.mul_def]

/-- **The counit of a bimonoid is a morphism of monoids.** -/
instance isMonHom_counit (M : C) [BimonObj M] : IsMonHom ε[M] where
  one_hom := by rw [BimonObj.one_counit]; rfl
  mul_hom := by rw [BimonObj.mul_counit]; rfl

/-- The unit into a tensor on the right is a morphism of monoids. -/
instance isMonHom_unitRight (M N : C) [MonObj M] [MonObj N] : IsMonHom (unitRight M N) := by
  unfold unitRight
  infer_instance

/-- The unit into a tensor on the left is a morphism of monoids. -/
instance isMonHom_unitLeft (M N : C) [MonObj M] [MonObj N] : IsMonHom (unitLeft M N) := by
  unfold unitLeft
  infer_instance

/-- The two units into a tensor, tensored and multiplied, give the identity. -/
theorem unitRight_tensorHom_unitLeft_mul (M N : C) [MonObj M] [MonObj N] :
    (unitRight M N ⊗ₘ unitLeft M N) ≫ μ[M ⊗ N] = 𝟙 (M ⊗ N) := by
  have h₁ : unitRight M N ⊗ₘ unitLeft M N =
      ((ρ_ M).inv ⊗ₘ (λ_ N).inv) ≫ ((𝟙 M ⊗ₘ η[N]) ⊗ₘ (η[M] ⊗ₘ 𝟙 N)) := by
    rw [unitRight, unitLeft, tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id]
  have h₂ : ((𝟙 M ⊗ₘ η[M]) ⊗ₘ (η[N] ⊗ₘ 𝟙 N)) ≫ (μ[M] ⊗ₘ μ[N]) =
      (ρ_ M).hom ⊗ₘ (λ_ N).hom := by
    rw [tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, MonObj.mul_one, MonObj.one_mul]
  rw [MonObj.tensorObj.mul_def, h₁, Category.assoc, tensorμ_natural_assoc, h₂]
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

/-- **The product of the two units into a tensor**: `a` followed by the unit on the right, times
`b` followed by the unit on the left, is `Δ ≫ (a ⊗ b)`. -/
theorem unitRight_mul_unitLeft {Φ M N : C} [ComonObj Φ] [MonObj M] [MonObj N] (a : Φ ⟶ M)
    (b : Φ ⟶ N) :
    ((⟨a ≫ unitRight M N⟩ : Conv Φ (M ⊗ N)) * ⟨b ≫ unitLeft M N⟩).hom = Δ[Φ] ≫ (a ⊗ₘ b) := by
  rw [mul_hom_eq, ← tensorHom_comp_tensorHom, Category.assoc, unitRight_tensorHom_unitLeft_mul,
    Category.comp_id]

/-- **The unit on the right of the last factor, then multiplied**: on `(N ⊗ N') ⊗ N`, inserting
the unit of `N'` after the last factor and multiplying in `N ⊗ N'` multiplies the two factors in
`N`. -/
theorem whiskerLeft_unitRight_mul (N N' : C) [MonObj N] [MonObj N'] :
    (N ⊗ N') ◁ unitRight N N' ≫ μ[N ⊗ N'] =
      ((α_ N N' N).hom ≫ N ◁ (β_ N' N).hom ≫ (α_ N N N').inv) ≫ μ[N] ▷ N' := by
  have h₁ : (N ⊗ N') ◁ (N ◁ η[N']) ≫ tensorμ N N' N N' =
      tensorμ N N' N (𝟙_ C) ≫ (N ⊗ N) ◁ (N' ◁ η[N']) := by
    have := tensorμ_natural (𝟙 N) (𝟙 N') (𝟙 N) η[N']
    simpa only [id_tensorHom, tensorHom_id, id_whiskerRight, whiskerLeft_id] using this
  have h₂ : (N ⊗ N') ◁ (ρ_ N).inv ≫ tensorμ N N' N (𝟙_ C) ≫ (N ⊗ N) ◁ (ρ_ N').hom =
      (α_ N N' N).hom ≫ N ◁ (β_ N' N).hom ≫ (α_ N N N').inv := by
    simp only [tensorμ]
    monoidal
  rw [MonObj.tensorObj.mul_def, unitRight, whiskerLeft_comp, Category.assoc, reassoc_of% h₁,
    whiskerLeft_comp_tensorHom, MonObj.mul_one, tensorHom_def', reassoc_of% h₂]
  simp only [Category.assoc]

/-- The same, after a tensor `(f ⊗ g) ⊗ h` of morphisms: `f` and `h` are multiplied in `N`. -/
theorem tensorHom_unitRight_mul {X Y Z N N' : C} [MonObj N] [MonObj N'] (f : X ⟶ N)
    (g : Y ⟶ N') (h : Z ⟶ N) :
    ((f ⊗ₘ g) ⊗ₘ (h ≫ unitRight N N')) ≫ μ[N ⊗ N'] =
      ((α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫ (((f ⊗ₘ h) ≫ μ[N]) ⊗ₘ g) := by
  rw [← tensorHom_comp_whiskerLeft, Category.assoc, whiskerLeft_unitRight_mul]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
    BraidedCategory.braiding_naturality, ← whiskerLeft_comp_tensorHom_assoc,
    associator_inv_naturality_assoc, tensorHom_comp_whiskerRight]

/-- **Products in `M ⊗ M` of comultiplications**, for a bimonoid `M`: the product of
`Δ ≫ (id ⊗ a)` and `Δ ≫ (id ⊗ b)` multiplies the first copies, and the second copies after `a`
and `b`. -/
theorem comul_tensorHom_comul_mul {M : C} [BimonObj M] (a b : M ⟶ M) :
    (Δ[M] ⊗ₘ Δ[M]) ≫ tensorμ M M M M ≫ (μ[M] ⊗ₘ ((a ⊗ₘ b) ≫ μ[M])) =
      ((Δ[M] ≫ M ◁ a) ⊗ₘ (Δ[M] ≫ M ◁ b)) ≫ μ[M ⊗ M] := by
  have h : μ[M] ⊗ₘ ((a ⊗ₘ b) ≫ μ[M]) = ((𝟙 M ⊗ₘ 𝟙 M) ⊗ₘ (a ⊗ₘ b)) ≫ (μ[M] ⊗ₘ μ[M]) := by
    rw [tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp]
  rw [h, ← tensorμ_natural_assoc, ← tensorHom_comp_tensorHom_assoc, id_tensorHom, id_tensorHom,
    MonObj.tensorObj.mul_def]

end Braided

end Contraction.Convolution
