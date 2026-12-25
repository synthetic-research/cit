import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Injectivity

/-!
# Configurations form a compact closed category

Paper III (Logic) at main 0e8f3800, Theorem 8.3 (LOG-127), for the category `Cfg` of
Definition 8.1 (LOG-125), on interfaces read as finite types of signed ports
(`CalculusProg.toCfg`): parts (1), (2) and (4), and of part (3) the identities, the tensor
products and the structure maps (`CalculusCfg.compactClosed`). The composition law of (3),
`e^{(f + g)_S} = e^g ∘ e^f`, rests on Lemma 8.2 (LOG-126), the exponential formula at 1, which is
not proved here.

This module only collects; it is the bridge between the general theory and the model.
* **General.** The rules of execution (`Contraction.Logic.ExecutionRules`) and the construction
  of `Prog` from any model of them (`Contraction.Logic.Prog`), which carries the proof of
  Theorem 2.8: a category, symmetric monoidal, with duals.
* **The model.** The series at 1 under the product, with the expectation as execution, satisfy
  the rules (`SortedCfgSeries.executionRules`, `Lists/AtOne/Cfg/Rules.lean`). So `Cfg` is `Prog`
  of this model, and parts (1) and (2) follow without Lemma 8.2: Paper III's proof of
  Theorem 2.8 applies to `Cfg` as it stands. The facts of the model are proved in
  `Lists/AtOne/Cfg/Category.lean` (Definition 8.1, parts (1), (2) and (3)) and
  `Lists/AtOne/Cfg/Injectivity.lean` (part (4)).

Package declarations used: `CalculusCfg.relabel_inl_comp_val`, `CalculusCfg.id_eq_exponential`,
`CalculusCfg.tensorHom_val`, `CalculusCfg.homEquiv_series_val`,
`CalculusCfg.exponential_structure`, `CalculusCfg.comp_sum`, `CalculusCfg.sum_comp`,
`CalculusCfg.comp_smul`, `CalculusCfg.smul_comp`, `CalculusCfg.tensorHom_sum`,
`CalculusCfg.sum_tensorHom`, `CalculusCfg.tensorHom_smul`, `CalculusCfg.smul_tensorHom`,
`CalculusCfg.comp_zero`, `CalculusCfg.zero_comp`, `CalculusCfg.comp_val_of_unit`,
`CalculusCfg.id_unit_val`, `CalculusCfg.exponential_tensorHom`,
`CalculusCfg.exponential_injective_of_ne_top`, `CalculusCfg.exponential_injective_of_oneOutput`,
`CalculusCfg.exponential_witness`.
-/

namespace Contraction.AtOne.CalculusCfg

open TranscendentalSyntax
open Function (Embedding)
open CategoryTheory MonoidalCategory
open Contraction.Logic CalculusProg
open scoped ENNReal

universe u v

variable {Γ : Type u}

/-- **Theorem 8.3 of Paper III, without the composition law of (3)** (Paper III at main
0e8f3800, Theorem 8.3, LOG-127), for the category `Cfg` of Definition 8.1 (LOG-125) on interfaces
read as finite types of signed ports, with term symbols in `Γ`:
* Definition 8.1: the composite is `E_S[Z · Z']`, the identity is `e^{w_R}`, the tensor product
  is `Z · Z'`, and the morphisms are those of `Prog`, the same series;
* (1) with the instances `symmetricCategory` and `rigidCategory`, `Cfg` is compact closed, and
  its structure maps are the exponentials of those of `Prog`;
* (2) composition and the tensor product keep all sums, also infinite ones, and all multiples by
  numbers in `[0, ∞]`, in each argument; the zero series is a zero morphism; the scalars compose
  by the product, and `id_I = [ ]`;
* (3) `e^{w_R} = id_R` (the first structure map of (1)) and `e^{f + h} = e^f ⊗ e^h`;
* (4) the exponential is injective on the morphisms with finite weights and on the morphisms
  with one output; for a symbol `nil` of the terms, the points `f := ∞ [a⁺]` and
  `f' := f + [a⁺, a⁺]` of `{a}`, with the sign `+` and `a⁺ := a⁺(nil)`, have `e^f = e^{f'}`, and
  `f ≠ f'`. -/
theorem compactClosed :
    (∀ (R S Q : CalculusCfg Γ) (f : R ⟶ S) (g : S ⟶ Q),
      (ExecutionRules.relabel Embedding.inl (f ≫ g).series).val =
        CfgSeries.expect (Sum.inl '' Set.range Sum.inr)
          ((ExecutionRules.relabel (Prog.leftIn R S Q) f.series).val *
            (ExecutionRules.relabel (Prog.rightIn R S Q) g.series).val)) ∧
    (∀ R : CalculusProg Γ,
      Prog.Hom.series (𝟙 R.toCfg) = SortedCfgSeries.exp (Prog.Hom.series (𝟙 R))) ∧
    (∀ (R S R' S' : CalculusCfg Γ) (f : R ⟶ S) (g : R' ⟶ S'),
      (f ⊗ₘ g).series.val =
        (ExecutionRules.relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series).val *
          (ExecutionRules.relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series).val) ∧
    (∀ (R S : CalculusProg Γ) (f : R.toCfg ⟶ S.toCfg),
      (homEquiv R S f).series.1 = CfgSeries.toSeries f.series.val) ∧
    (∀ R S Q : CalculusProg Γ,
      exponential (𝟙 R) = 𝟙 R.toCfg ∧
      exponential (α_ R S Q).hom = (α_ R.toCfg S.toCfg Q.toCfg).hom ∧
      exponential (α_ R S Q).inv = (α_ R.toCfg S.toCfg Q.toCfg).inv ∧
      exponential (λ_ R).hom = (λ_ R.toCfg).hom ∧ exponential (λ_ R).inv = (λ_ R.toCfg).inv ∧
      exponential (ρ_ R).hom = (ρ_ R.toCfg).hom ∧ exponential (ρ_ R).inv = (ρ_ R.toCfg).inv ∧
      exponential (β_ R S).hom = (β_ R.toCfg S.toCfg).hom ∧
      exponential (η_ R Rᘁ) = η_ R.toCfg R.toCfgᘁ ∧
      exponential (ε_ R Rᘁ) = ε_ R.toCfg R.toCfgᘁ ∧
      exponential (η_ ᘁR R) = η_ ᘁR.toCfg R.toCfg ∧
      exponential (ε_ ᘁR R) = ε_ ᘁR.toCfg R.toCfg) ∧
    (∀ (X Y Z : CalculusCfg Γ) (ι : Type v) (f : X ⟶ Y) (g : ι → (Y ⟶ Z)),
      f ≫ sum g = sum fun i => f ≫ g i) ∧
    (∀ (X Y Z : CalculusCfg Γ) (ι : Type v) (f : ι → (X ⟶ Y)) (g : Y ⟶ Z),
      sum f ≫ g = sum fun i => f i ≫ g) ∧
    (∀ (X Y Z : CalculusCfg Γ) (c : ℝ≥0∞) (f : X ⟶ Y) (g : Y ⟶ Z),
      f ≫ smul c g = smul c (f ≫ g) ∧ smul c f ≫ g = smul c (f ≫ g)) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (ι : Type v) (f : X ⟶ Y) (g : ι → (X' ⟶ Y')),
      f ⊗ₘ sum g = sum fun i => f ⊗ₘ g i) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (ι : Type v) (f : ι → (X ⟶ Y)) (g : X' ⟶ Y'),
      sum f ⊗ₘ g = sum fun i => f i ⊗ₘ g) ∧
    (∀ (X Y X' Y' : CalculusCfg Γ) (c : ℝ≥0∞) (f : X ⟶ Y) (g : X' ⟶ Y'),
      f ⊗ₘ smul c g = smul c (f ⊗ₘ g) ∧ smul c f ⊗ₘ g = smul c (f ⊗ₘ g)) ∧
    (∀ (X Y Z : CalculusCfg Γ) (f : X ⟶ Y), f ≫ zero Y Z = zero X Z) ∧
    (∀ (X Y Z : CalculusCfg Γ) (g : Y ⟶ Z), zero X Y ≫ g = zero X Z) ∧
    (∀ s s' : (Prog.unit : CalculusCfg Γ) ⟶ Prog.unit,
      (s ≫ s').series.val = s.series.val * s'.series.val) ∧
    (Prog.Hom.series (𝟙 (Prog.unit : CalculusCfg Γ))).val = 1 ∧
    (∀ (R S R' S' : CalculusProg Γ) (f : R ⟶ S) (g : R' ⟶ S'),
      exponential (f ⊗ₘ g) =
        (exponential f ⊗ₘ exponential g : R.toCfg ⊗ R'.toCfg ⟶ S.toCfg ⊗ S'.toCfg)) ∧
    (∀ (R S : CalculusProg Γ) (f f' : R ⟶ S), (∀ E, f'.series.1 E ≠ ∞) →
      exponential f = exponential f' → f = f') ∧
    (∀ (R S : CalculusProg Γ) (f f' : R ⟶ S), OneOutput f → OneOutput f' →
      exponential f = exponential f' → f = f') ∧
    (∀ nil : Γ,
      exponential (witness nil) = exponential (witness' nil) ∧ witness nil ≠ witness' nil) :=
  ⟨fun _ _ _ f g => relabel_inl_comp_val f g, id_eq_exponential,
    fun _ _ _ _ f g => tensorHom_val f g, fun _ _ f => homEquiv_series_val f,
    exponential_structure, fun _ _ _ _ f g => comp_sum f g, fun _ _ _ _ f g => sum_comp f g,
    fun _ _ _ c f g => ⟨comp_smul c f g, smul_comp c f g⟩,
    fun _ _ _ _ _ f g => tensorHom_sum f g, fun _ _ _ _ _ f g => sum_tensorHom f g,
    fun _ _ _ _ c f g => ⟨tensorHom_smul c f g, smul_tensorHom c f g⟩,
    fun _ _ _ f => comp_zero f, fun _ _ _ g => zero_comp g, comp_val_of_unit, id_unit_val,
    fun _ _ _ _ f g => exponential_tensorHom f g,
    fun _ _ _ _ hf' h => exponential_injective_of_ne_top hf' h,
    fun _ _ _ _ hf hf' h => exponential_injective_of_oneOutput hf hf' h, exponential_witness⟩

end Contraction.AtOne.CalculusCfg
