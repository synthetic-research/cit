import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Graded.ExponentialFormula

/-!
# Theorem 8.3 for Paper III's own interfaces

Paper III (Logic) at main 556a49f3, Theorem 8.3 (LOG-127), for the category `Cfg` of
Definition 8.1 (LOG-125) on the paper's own interfaces, finite sets of symbols of an infinite set
`Sym` with a sign each (`InterfaceCfg`, `Lists/AtOne/Cfg/Interfaces.lean`), in one statement
(`InterfaceCfg.compactClosed`). This module adds what needs Lemma 8.2 (LOG-126,
`CfgSeries.expect_exp`), and so graded series, to `Lists/AtOne/Cfg/Interfaces.lean`:

* **the composition law of (3)**, `e^{(f + g)_S} = e^g ∘ e^f` (`InterfaceCfg.exponential_comp`),
  read in `Sym` for interfaces with pairwise no common symbol
  (`InterfaceCfg.toSym_exponential_comp`), so that the exponential is a functor from Paper III's
  `Prog` to its `Cfg`, the identity on objects (`InterfaceCfg.exponentialFunctor`);
* **the exponential is a strict symmetric monoidal functor** (Theorem 8.3 (3)): its comparison
  maps are identities (`InterfaceCfg.μ_exponentialFunctor`, `InterfaceCfg.ε_exponentialFunctor`),
  and it keeps the symmetry (`InterfaceCfg.exponentialFunctorBraided`), from
  `e^{f + h} = e^f ⊗ e^h` and the structure maps of part (1).

The same holds for interfaces as finite types of signed ports
(`CalculusCfg.exponentialFunctorBraided`, `CalculusCfg.μ_exponentialFunctor`,
`CalculusCfg.ε_exponentialFunctor`), from the facts of `CalculusCfg.compactClosed`.

Package declarations used: `CalculusCfg.exponential_comp`, `CalculusCfg.exponentialFunctor`,
`CfgSeries.expect_exp` (from `Lists/AtOne/Graded/ExponentialFormula.lean`);
`CalculusCfg.exponential_id`, `CalculusCfg.exponential_tensorHom`,
`CalculusCfg.exponential_structure` (from `Lists/AtOne/Cfg/Category.lean`); the declarations of
`InterfaceCfg` in `Lists/AtOne/Cfg/Interfaces.lean`; `InterfaceProg.toSym_comp` and
`Interface.signed_tensor_of_disjoint` (from `Lists/AtOne/Prog/Interfaces.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u v

/-! ## Identities that are identities only up to unfolding

The tensor product of two interfaces, and the unit, are the same in `Prog` and in `Cfg` up to
unfolding the definitions, so the comparison maps of the exponential are identities whose two
ends agree only up to unfolding. These four facts, in any monoidal category, take them away. -/

section Strict

variable {C : Type*} [Category C]

private theorem comp_id_eq_id_comp_of_eq {A B : C} {f g : A ⟶ B} (h : f = g) :
    f ≫ 𝟙 B = 𝟙 A ≫ g := by
  rw [Category.comp_id, Category.id_comp, h]

variable [MonoidalCategory C]

private theorem associativity_of_eq {X Y Z : C} {f g : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)}
    (h : f = g) :
    𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ f = g ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z)) := by
  simp [h]

private theorem leftUnitality_of_eq {X : C} {f g : 𝟙_ C ⊗ X ⟶ X} (h : f = g) :
    f = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ g := by
  simp [h]

private theorem rightUnitality_of_eq {X : C} {f g : X ⊗ 𝟙_ C ⟶ X} (h : f = g) :
    f = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ g := by
  simp [h]

end Strict

/-! ## Finite types of signed ports -/

namespace CalculusCfg

variable {Γ : Type u}

theorem exponentialFunctor_obj (R : CalculusProg Γ) : (exponentialFunctor Γ).obj R = R.toCfg :=
  rfl

theorem exponentialFunctor_map {R S : CalculusProg Γ} (f : R ⟶ S) :
    (exponentialFunctor Γ).map f = exponential f :=
  rfl

/-- `e^{X ◁ f} = X ◁ e^f`, from `e^{f + h} = e^f ⊗ e^h` and `e^{w_X} = id_X`. -/
theorem exponential_whiskerLeft (X : CalculusProg Γ) {R S : CalculusProg Γ} (f : R ⟶ S) :
    exponential (X ◁ f) =
      (X.toCfg ◁ exponential f : X.toCfg ⊗ R.toCfg ⟶ X.toCfg ⊗ S.toCfg) := by
  rw [← id_tensorHom, exponential_tensorHom, exponential_id, id_tensorHom]

/-- `e^{f ▷ X} = e^f ▷ X`. -/
theorem exponential_whiskerRight {R S : CalculusProg Γ} (f : R ⟶ S) (X : CalculusProg Γ) :
    exponential (f ▷ X) =
      (exponential f ▷ X.toCfg : R.toCfg ⊗ X.toCfg ⟶ S.toCfg ⊗ X.toCfg) := by
  rw [← tensorHom_id, exponential_tensorHom, exponential_id, tensorHom_id]

/-- **The exponential is strict monoidal**: it keeps the tensor product and the unit of
interfaces, with identities as its comparison maps. -/
noncomputable def exponentialCoreMonoidal : (exponentialFunctor Γ).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := comp_id_eq_id_comp_of_eq (exponential_whiskerRight f X).symm
  μIso_hom_natural_right X f := comp_id_eq_id_comp_of_eq (exponential_whiskerLeft X f).symm
  associativity X Y Z := associativity_of_eq (exponential_structure X Y Z).2.1
  left_unitality X := leftUnitality_of_eq (exponential_structure X X X).2.2.2.1.symm
  right_unitality X := rightUnitality_of_eq (exponential_structure X X X).2.2.2.2.2.1.symm

noncomputable instance exponentialFunctorMonoidal : (exponentialFunctor Γ).Monoidal :=
  exponentialCoreMonoidal.toMonoidal

/-- The comparison map of the tensor product is the identity. -/
theorem μ_exponentialFunctor (R S : CalculusProg Γ) :
    Functor.LaxMonoidal.μ (exponentialFunctor Γ) R S = 𝟙 _ :=
  rfl

/-- The comparison map of the unit is the identity. -/
theorem ε_exponentialFunctor : Functor.LaxMonoidal.ε (exponentialFunctor Γ) = 𝟙 _ :=
  rfl

/-- **The exponential is a strict symmetric monoidal functor** (Paper III at main 556a49f3,
Theorem 8.3 (3), LOG-127), on interfaces as finite types of signed ports: it keeps the symmetry,
`e^{β} = β`. -/
noncomputable instance exponentialFunctorBraided : (exponentialFunctor Γ).Braided where
  braided X Y :=
    (comp_id_eq_id_comp_of_eq (exponential_structure X Y X).2.2.2.2.2.2.2.1.symm).symm

end CalculusCfg

/-! ## The paper's interfaces -/

namespace InterfaceCfg

variable {Sym : Type u}

/-- **`e^{(f + g)_S} = e^g ∘ e^f`** (Paper III at main 556a49f3, Theorem 8.3 (3), LOG-127), on
the paper's interfaces, by Lemma 8.2 (LOG-126): the composite `g ∘ f` of Paper III's `Prog` is
`(f + g)_S` (`InterfaceProg.toSym_comp`). -/
theorem exponential_comp {R S Q : InterfaceProg Sym} (f : R ⟶ S) (g : S ⟶ Q) :
    exponential (f ≫ g) = exponential f ≫ exponential g :=
  InducedCategory.hom_ext (CalculusCfg.exponential_comp f.hom g.hom)

/-- **`e^{(f + g)_S} = e^g ∘ e^f`, read in `Sym`** (Paper III at main 556a49f3, Theorem 8.3 (3),
LOG-127): for interfaces with pairwise no common symbol, the exponential of the execution on `S`
of `f + g` is the composite in `Cfg` of the exponentials, `E_S[e^f · e^g]` (`toSym_comp`). -/
theorem toSym_exponential_comp [DecidableEq Sym] {R S Q : InterfaceProg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) (f : R ⟶ S) (g : S ⟶ Q) :
    CfgSeries.exp (CfgSeries.ofSeries
        ((InterfaceProg.toSym (R.place S hRS) f +
          InterfaceProg.toSym (S.place Q hSQ) g).execution S.symbols)) =
      toSym (R := of R) (S := of Q) (R.place Q hRQ) (exponential f ≫ exponential g) := by
  rw [← exponential_comp, toSym_exponential, InterfaceProg.toSym_comp hRS hRQ hSQ]

/-- **The exponential is a functor** from Paper III's `Prog` to its `Cfg`, the identity on
objects (Paper III at main 556a49f3, Theorem 8.3 (3), LOG-127). -/
noncomputable def exponentialFunctor (Sym : Type u) : InterfaceProg Sym ⥤ InterfaceCfg Sym where
  obj R := of R
  map f := exponential f
  map_id R := exponential_id R
  map_comp f g := exponential_comp f g

/-- The exponential is the identity on objects. -/
theorem exponentialFunctor_obj (R : InterfaceProg Sym) : (exponentialFunctor Sym).obj R = of R :=
  rfl

theorem exponentialFunctor_map {R S : InterfaceProg Sym} (f : R ⟶ S) :
    (exponentialFunctor Sym).map f = exponential f :=
  rfl

section Monoidal

variable [Infinite Sym]

/-- `e^{X ◁ f} = X ◁ e^f`. -/
theorem exponential_whiskerLeft (X : InterfaceProg Sym) {R S : InterfaceProg Sym} (f : R ⟶ S) :
    exponential (X ◁ f) = (of X ◁ exponential f : of X ⊗ of R ⟶ of X ⊗ of S) := by
  rw [← id_tensorHom, exponential_tensorHom, exponential_id, id_tensorHom]

/-- `e^{f ▷ X} = e^f ▷ X`. -/
theorem exponential_whiskerRight {R S : InterfaceProg Sym} (f : R ⟶ S) (X : InterfaceProg Sym) :
    exponential (f ▷ X) = (exponential f ▷ of X : of R ⊗ of X ⟶ of S ⊗ of X) := by
  rw [← tensorHom_id, exponential_tensorHom, exponential_id, tensorHom_id]

/-- **The exponential is strict monoidal** on the paper's interfaces: the tensor product of
interfaces and the empty interface are the same in `Prog` and `Cfg`, and the comparison maps are
identities. -/
noncomputable def exponentialCoreMonoidal : (exponentialFunctor Sym).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := comp_id_eq_id_comp_of_eq (exponential_whiskerRight f X).symm
  μIso_hom_natural_right X f := comp_id_eq_id_comp_of_eq (exponential_whiskerLeft X f).symm
  associativity X Y Z := associativity_of_eq (exponential_associator_hom X Y Z)
  left_unitality X := leftUnitality_of_eq (exponential_leftUnitor_hom X).symm
  right_unitality X := rightUnitality_of_eq (exponential_rightUnitor_hom X).symm

noncomputable instance exponentialFunctorMonoidal : (exponentialFunctor Sym).Monoidal :=
  exponentialCoreMonoidal.toMonoidal

/-- The comparison map of the tensor product is the identity. -/
theorem μ_exponentialFunctor (R S : InterfaceProg Sym) :
    Functor.LaxMonoidal.μ (exponentialFunctor Sym) R S = 𝟙 _ :=
  rfl

/-- The comparison map of the unit is the identity. -/
theorem ε_exponentialFunctor : Functor.LaxMonoidal.ε (exponentialFunctor Sym) = 𝟙 _ :=
  rfl

/-- **The exponential is a strict symmetric monoidal functor** from Paper III's `Prog` to its
`Cfg` (Paper III at main 556a49f3, Theorem 8.3 (3), LOG-127), on the paper's interfaces: it keeps
the symmetry, `e^{β} = β`. -/
noncomputable instance exponentialFunctorBraided : (exponentialFunctor Sym).Braided where
  braided X Y := (comp_id_eq_id_comp_of_eq (exponential_braiding_hom X Y).symm).symm

end Monoidal

/-! ## Theorem 8.3 -/

/-- **Theorem 8.3 of Paper III for its own interfaces** (Paper III at main 556a49f3,
Theorem 8.3, LOG-127), for the category `Cfg` of Definition 8.1 (LOG-125) on the interfaces in
the infinite set `Sym`, read in `Sym` for interfaces with no common symbol:
* Definition 8.1: the morphisms are those of Paper III's `Prog`, with the same series; the
  composite is `E_S[Z · Z']`, the identity `e^{w_R}` and the tensor product `Z · Z'`;
* (1) with the instances `symmetricCategory` and `rigidCategory`, `Cfg` is compact closed, with
  the tensor product of interfaces, the unit `I := ∅` and the duals `R*`; its structure maps are
  the exponentials of those of `Prog`, and its cup and cap are the exponentials of the wires;
* (2) all sums, also infinite ones, and all multiples by numbers in `[0, ∞]`, are those of the
  series, and composition and the tensor product keep them in each argument; the zero series is a
  zero morphism; the scalars are those of `Prog`, they compose by the product, and `id_I = [ ]`;
* (3) `e^{(f + g)_S} = e^g ∘ e^f`, `e^{w_R} = id_R` (the first structure map of (1)) and
  `e^{f + h} = e^f ⊗ e^h`; the exponential is the identity on objects, and with the instance
  `exponentialFunctorBraided` it is a symmetric monoidal functor whose comparison maps are
  identities;
* (4) the exponential is injective on the morphisms with finite weights and on the morphisms with
  one output; for symbols `a` and `nil`, the points `f := ∞ [a⁺]` and `f' := f + [a⁺, a⁺]` of
  `{a}`, with the sign `+` and `a⁺ := a⁺(nil)`, have `e^f = e^{f'}`, and `f ≠ f'`. -/
theorem compactClosed [Infinite Sym] :
    (∀ (R S : InterfaceProg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym) (f : of R ⟶ of S),
      InterfaceProg.toSym i (homEquivProg R S f) = CfgSeries.toSeries (toSym i f)) ∧
    (∀ (R S Q : InterfaceCfg Sym) (hRS : Disjoint R.symbols S.symbols)
      (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols) (f : R ⟶ S)
      (g : S ⟶ Q),
        toSym (R.place Q hRQ) (f ≫ g) =
          CfgSeries.expect S.symbols (toSym (R.place S hRS) f * toSym (S.place Q hSQ) g)) ∧
    (∀ (R : InterfaceCfg Sym) (c : R.symbols ↪ Sym)
      (hc : ∀ a b, Embedding.subtype (· ∈ R.symbols) a ≠ c b),
        toSym (sumElimEmbedding (Embedding.subtype _) c hc) (𝟙 R) =
          CfgSeries.exp (CfgSeries.ofSeries
            (∑ a : R.symbols, CalculusProg.wireSeries (R.sign a) (a : Sym) (c a)))) ∧
    (∀ (R S R' S' : InterfaceCfg Sym), Disjoint R.symbols S.symbols →
      Disjoint R'.symbols S'.symbols → ∀ (hRR' : Disjoint R.symbols R'.symbols)
      (hSS' : Disjoint S.symbols S'.symbols)
      (h : Disjoint (Interface.tensor R S).symbols (Interface.tensor R' S').symbols)
      (f : R ⟶ R') (g : S ⟶ S'),
        toSym (Interface.place (Interface.tensor R S) (Interface.tensor R' S') h) (f ⊗ₘ g) =
          toSym (R.place R' hRR') f * toSym (S.place S' hSS') g) ∧
    (∀ R S : InterfaceCfg Sym, R ⊗ S = Interface.tensor R S) ∧
    (∀ R S : InterfaceCfg Sym, Disjoint R.symbols S.symbols →
      (Interface.tensor R S).signed = R.signed ∪ S.signed) ∧
    𝟙_ (InterfaceCfg Sym) = empty ∧
    (∀ R : InterfaceCfg Sym, HasRightDual.rightDual R = R.dual ∧
      HasLeftDual.leftDual R = R.dual) ∧
    (∀ R S Q : InterfaceProg Sym,
      exponential (𝟙 R) = 𝟙 (of R) ∧
      exponential (α_ R S Q).hom = (α_ (of R) (of S) (of Q)).hom ∧
      exponential (α_ R S Q).inv = (α_ (of R) (of S) (of Q)).inv ∧
      exponential (λ_ R).hom = (λ_ (of R)).hom ∧ exponential (λ_ R).inv = (λ_ (of R)).inv ∧
      exponential (ρ_ R).hom = (ρ_ (of R)).hom ∧ exponential (ρ_ R).inv = (ρ_ (of R)).inv ∧
      exponential (β_ R S).hom = (β_ (of R) (of S)).hom ∧
      exponential (η_ R R.dual) = η_ (of R) (of R).dual ∧
      exponential (ε_ R R.dual) = ε_ (of R) (of R).dual ∧
      exponential (η_ R.dual R) = η_ (of R).dual (of R) ∧
      exponential (ε_ R.dual R) = ε_ (of R).dual (of R)) ∧
    (∀ R : InterfaceCfg Sym,
      toSym (Interface.place Interface.empty (Interface.tensor R.dual R)
          (Interface.disjoint_empty_left _)) (η_ R.dual R) =
        CfgSeries.exp (CfgSeries.ofSeries (∑ a : R.symbols,
          CalculusProg.wireSeries (R.sign a) (a : Sym) (Interface.copy R.dual R a))) ∧
      toSym (Interface.place (Interface.tensor R R.dual) Interface.empty
          (Interface.disjoint_empty_right _)) (ε_ R.dual R) =
        CfgSeries.exp (CfgSeries.ofSeries (∑ a : R.symbols,
          CalculusProg.wireSeries (R.sign a) (a : Sym) (Interface.copy R R.dual a)))) ∧
    (∀ (R S : InterfaceCfg Sym) (ι : Type v) (i : R.symbols ⊕ S.symbols ↪ Sym)
      (f : ι → (R ⟶ S)), toSym i (sum f) = ∑' j, toSym i (f j)) ∧
    (∀ (R S : InterfaceCfg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym) (c : ℝ≥0∞) (f : R ⟶ S),
      toSym i (smul c f) = c • toSym i f) ∧
    (∀ (R S : InterfaceCfg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym), toSym i (zero R S) = 0) ∧
    (∀ (R S Q : InterfaceCfg Sym) (ι : Type v) (f : R ⟶ S) (g : ι → (S ⟶ Q)),
      f ≫ sum g = sum fun j => f ≫ g j) ∧
    (∀ (R S Q : InterfaceCfg Sym) (ι : Type v) (f : ι → (R ⟶ S)) (g : S ⟶ Q),
      sum f ≫ g = sum fun j => f j ≫ g) ∧
    (∀ (R S Q : InterfaceCfg Sym) (c : ℝ≥0∞) (f : R ⟶ S) (g : S ⟶ Q),
      f ≫ smul c g = smul c (f ≫ g) ∧ smul c f ≫ g = smul c (f ≫ g)) ∧
    (∀ (R S R' S' : InterfaceCfg Sym) (ι : Type v) (f : R ⟶ S) (g : ι → (R' ⟶ S')),
      f ⊗ₘ sum g = sum fun j => f ⊗ₘ g j) ∧
    (∀ (R S R' S' : InterfaceCfg Sym) (ι : Type v) (f : ι → (R ⟶ S)) (g : R' ⟶ S'),
      sum f ⊗ₘ g = sum fun j => f j ⊗ₘ g) ∧
    (∀ (R S R' S' : InterfaceCfg Sym) (c : ℝ≥0∞) (f : R ⟶ S) (g : R' ⟶ S'),
      f ⊗ₘ smul c g = smul c (f ⊗ₘ g) ∧ smul c f ⊗ₘ g = smul c (f ⊗ₘ g)) ∧
    (∀ (R S Q : InterfaceCfg Sym) (f : R ⟶ S), f ≫ zero S Q = zero R Q) ∧
    (∀ (R S Q : InterfaceCfg Sym) (g : S ⟶ Q), zero R S ≫ g = zero R Q) ∧
    (∀ s : (empty : InterfaceCfg Sym) ⟶ empty,
      (InterfaceProg.scalarEquiv (homEquivProg _ _ s)).1 = CfgSeries.toSeries (scalarEquiv s).1) ∧
    (∀ s t : (empty : InterfaceCfg Sym) ⟶ empty,
      (scalarEquiv (s ≫ t)).1 = (scalarEquiv s).1 * (scalarEquiv t).1) ∧
    (scalarEquiv (𝟙 (empty : InterfaceCfg Sym))).1 = 1 ∧
    (∀ (R S Q : InterfaceProg Sym) (f : R ⟶ S) (g : S ⟶ Q),
      exponential (f ≫ g) = exponential f ≫ exponential g) ∧
    (∀ (R S R' S' : InterfaceProg Sym) (f : R ⟶ S) (g : R' ⟶ S'),
      exponential (f ⊗ₘ g) = (exponential f ⊗ₘ exponential g : of R ⊗ of R' ⟶ of S ⊗ of S')) ∧
    (∀ R : InterfaceProg Sym, (exponentialFunctor Sym).obj R = of R) ∧
    (∀ R S : InterfaceProg Sym, Functor.LaxMonoidal.μ (exponentialFunctor Sym) R S = 𝟙 _) ∧
    Functor.LaxMonoidal.ε (exponentialFunctor Sym) = 𝟙 _ ∧
    (∀ (R S : InterfaceProg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym) (f f' : R ⟶ S),
      (∀ E, InterfaceProg.toSym i f' E ≠ ∞) → exponential f = exponential f' → f = f') ∧
    (∀ (R S : InterfaceProg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym) (f f' : R ⟶ S),
      OneOutput i f → OneOutput i f' → exponential f = exponential f' → f = f') ∧
    (∀ a nil : Sym,
      exponential (witness a nil) = exponential (witness' a nil) ∧
        witness a nil ≠ witness' a nil) :=
  ⟨fun _ _ i f => toSym_homEquivProg i f,
    fun _ _ _ hRS hRQ hSQ f g => toSym_comp hRS hRQ hSQ f g, fun R c hc => toSym_id R c hc,
    fun _ _ _ _ hRS hRS' hRR' hSS' h f g => toSym_tensorHom_of_disjoint hRS hRS' hRR' hSS' h f g,
    tensorObj_eq, fun _ _ h => Interface.signed_tensor_of_disjoint h, tensorUnit_eq,
    fun R => ⟨rightDual_eq R, leftDual_eq R⟩, exponential_structure,
    fun R => ⟨(toSym_cup R).trans (toSym_id R _ _), (toSym_cap R).trans (toSym_id R _ _)⟩,
    fun _ _ _ i f => toSym_sum i f, fun _ _ i c f => toSym_smul i c f, fun _ _ i => toSym_zero i,
    fun _ _ _ _ f g => comp_sum f g, fun _ _ _ _ f g => sum_comp f g,
    fun _ _ _ c f g => ⟨comp_smul c f g, smul_comp c f g⟩,
    fun _ _ _ _ _ f g => tensorHom_sum f g, fun _ _ _ _ _ f g => sum_tensorHom f g,
    fun _ _ _ _ c f g => ⟨tensorHom_smul c f g, smul_tensorHom c f g⟩,
    fun _ _ _ f => comp_zero f, fun _ _ _ g => zero_comp g, scalarEquiv_homEquivProg,
    scalarEquiv_comp, scalarEquiv_id, fun _ _ _ f g => exponential_comp f g,
    fun _ _ _ _ f g => exponential_tensorHom f g, exponentialFunctor_obj, μ_exponentialFunctor,
    ε_exponentialFunctor, fun _ _ i _ _ hf' h => exponential_injective_of_ne_top i hf' h,
    fun _ _ i _ _ hf hf' h => exponential_injective_of_oneOutput i hf hf' h,
    exponential_witness⟩

end InterfaceCfg

end Contraction.AtOne
