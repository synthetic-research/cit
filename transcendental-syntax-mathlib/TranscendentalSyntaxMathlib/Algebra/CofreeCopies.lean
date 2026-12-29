import TranscendentalSyntaxMathlib.Algebra.FreeExponential

/-!
# Splitting a cofree comonoid into copies

Paper III (Logic) at main 63647c06, the definition of `Q^B_n` before Lemma 8.34 (LOG-470), for
every braided monoidal category, in particular every symmetric one: for a cofree commutative
comonoid `(!Y, w, Δ)` with `d : !Y → Y` (`CofreeCommComon`, `Algebra/CofreeComonoids.lean`),
splitting into `n` copies is `Q_n := d^{⊗n} ∘ δ^{(n)} : !Y → Y^{⊗n}`
(`CofreeCommComon.splitPow`), with the iterated comultiplication `δ^{(n)}` of `!Y`
(`Comonoids.comulPow`). This module has no model.

* `Q_0 = w`, and `Q_1 = d` up to the unitor `λ⁻¹ : Y → I ⊗ Y` (`CofreeCommComon.splitPow_zero`,
  `CofreeCommComon.splitPow_one`).
* **Cofree extensions** (`CofreeCommComon.lift_comp_splitPow`): `Q_n ∘ f^♯ = f^{⊗n} ∘ δ^{(n)}`
  for every morphism `f : Φ → Y` out of a commutative comonoid, as `f^♯` is a morphism of
  comonoids with `d ∘ f^♯ = f`. For a point `u` of `Y`, `Q_n ∘ u^! = u^{⊗n} ∘ δ^{(n)}`, with the
  comonoid `(I, id_I, λ⁻¹)` (`CofreeCommComon.promotion_comp_splitPow`).
* **Naturality** (`CofreeCommComon.map_comp_splitPow`): `Q_n ∘ !g = g^{⊗n} ∘ Q_n`, as `d` and
  `Δ` are natural.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `CofreeCommComon.der`,
`CofreeCommComon.lift`, `CofreeCommComon.lift_der`, `Comonoids.comp_comulPow`, `Comonoids.comulPow`,
`Comonoids.comulPow_zero`, `Comonoids.tensorPow`, `Comonoids.tensorPowMap`,
`Comonoids.tensorPowMap_comp`, `Comonoids.tensorPowMap_zero` (from `Algebra/CofreeComonoids.lean`);
`CofreeCommComon.map`, `CofreeCommComon.map_der`, `CofreeCommComon.promotion` (from
`Algebra/FreeExponential.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory ComonObj Comonoids

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace CofreeCommComon

variable {Y Z : C} (DY : CofreeCommComon Y) (DZ : CofreeCommComon Z)

/-- **Splitting into `n` copies** (Paper III, before Lemma 8.34):
`Q_n := d^{⊗n} ∘ δ^{(n)} : !Y → Y^{⊗n}`. -/
def splitPow (n : ℕ) : DY.X ⟶ tensorPow Y n :=
  comulPow DY.X n ≫ tensorPowMap DY.der n

/-- `Q_0 = w`. -/
theorem splitPow_zero : DY.splitPow 0 = ε[DY.X] := by
  rw [splitPow, comulPow_zero, tensorPowMap_zero]
  exact Category.comp_id _

/-- `Q_1 = λ⁻¹ ∘ d`, by the counit law. -/
theorem splitPow_one : DY.splitPow 1 = DY.der ≫ (λ_ Y).inv := by
  show (Δ[DY.X] ≫ ε[DY.X] ▷ DY.X) ≫ (𝟙 (𝟙_ C) ⊗ₘ DY.der) = DY.der ≫ (λ_ Y).inv
  rw [ComonObj.counit_comul, id_tensorHom, ← leftUnitor_inv_naturality]

/-- **`Q_n ∘ f^♯ = f^{⊗n} ∘ δ^{(n)}`**, as `f^♯` is a morphism of comonoids with `d ∘ f^♯ = f`. -/
theorem lift_comp_splitPow {Φ : C} [ComonObj Φ] [IsCommComonObj Φ] (f : Φ ⟶ Y) (n : ℕ) :
    DY.lift f ≫ DY.splitPow n = comulPow Φ n ≫ tensorPowMap f n := by
  rw [splitPow, ← Category.assoc, comp_comulPow, Category.assoc, ← tensorPowMap_comp, lift_der]

/-- **`Q_n` is natural**: `Q_n ∘ !g = g^{⊗n} ∘ Q_n`, as `d` and `Δ` are. -/
theorem map_comp_splitPow (g : Y ⟶ Z) (n : ℕ) :
    DY.map DZ g ≫ DZ.splitPow n = DY.splitPow n ≫ tensorPowMap g n := by
  rw [splitPow, splitPow, ← Category.assoc, comp_comulPow, Category.assoc, ← tensorPowMap_comp,
    map_der, tensorPowMap_comp, Category.assoc]

section Unit

attribute [local instance] ComonObj.instTensorUnit

/-- **`Q_n ∘ u^! = u^{⊗n} ∘ δ^{(n)}`** for a point `u`, with the comonoid `(I, id_I, λ⁻¹)`. -/
theorem promotion_comp_splitPow (u : 𝟙_ C ⟶ Y) (n : ℕ) :
    DY.promotion u ≫ DY.splitPow n = comulPow (𝟙_ C) n ≫ tensorPowMap u n :=
  DY.lift_comp_splitPow u n

end Unit

end CofreeCommComon

end Contraction
