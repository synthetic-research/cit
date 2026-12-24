import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ProgStarAutonomy
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceDuals

/-!
# The dual of a type on `R*`

Paper III (Logic) at main 0e8f3800, for the paper's own `Prog` (`InterfaceProg Sym`, the
interfaces in an infinite set `Sym` of symbols), at every focus on its scalars: the dual of a type
on the dual interface `R*`, Definition 4.1(4) (LOG-028), `A* := (R*, X, U)`, a test of `R` read
as a point of `R*` and a point of `R` as a test of `R*`, the same series
(`InterfaceProg.testPoint`, `InterfaceProg.pointTest`).

The theorems of `Types/` take the dual of `A` to be the internal hom `A ⊸ ⊥`, whose interface is
`R ⊸ I = R* ⊗ I` in `Prog` (`InterfaceProg.ihom_obj`). This module identifies it with the dual
on `R*`, through the unitor `R* ⊗ I ≅ R*`:

* `InterfaceProg.homPoint_comp_rightUnitor`: the point of `R ⊸ I` that names a test `x` of `R`
  is, through the unitor, the point of `R*` with the series of `x`;
  `InterfaceProg.rightUnitor_hom_comp_pointTest`: the evaluation `u + ζ` at a point `u` of `R`
  is, through the unitor, the test of `R*` with the series of `u`. Both come from the cap of `R`
  (`InterfaceProg.cap_testPoint`, `InterfaceProg.cap_point`).
* `InterfaceProg.dualType q A`: the dual `(R*, X, U)` of a slack type; the unitor is an
  isomorphism of slack types from `A ⊸ ⊥s` to it (`InterfaceProg.linearHomDualIso`), and from the
  interval internal hom `clt(A ⊸ ⊥)` to it when `A` is an interval type
  (`InterfaceProg.intervalHomDualIso`); so the points and tests of `A*` in
  `Contraction.Logic.SlackType.starAutonomy` and `Contraction.Logic.SlackType.intervalStarAutonomy`
  are those of `(R*, X, U)`.
* Polars move to `R*` (`InterfaceProg.polar_image_testPoint`,
  `InterfaceProg.testPolar_image_pointTest`), so the dual of an interval or tight type is one
  (`InterfaceProg.isInterval_dualType_iff`, `InterfaceProg.isTight_dualType_iff`), and Theorem
  4.3(3) (LOG-030) holds on `R*`: `⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`
  (`InterfaceProg.dualType_ival`).
* `A** = A`: with `R** = R` (`Interface.dual_dual`), the identity of `R` is an isomorphism of slack
  types `A ≅ A**` (`InterfaceProg.dualTypeDualIso`).
* Paper III's formulation of star-autonomy (`Contraction.Logic.InvolutiveDuality`) for the slack,
  interval and tight types of `Prog`, with the dual on `R*` (`InterfaceProg.slackInvolutiveDuality`,
  `InterfaceProg.intervalInvolutiveDuality`, `InterfaceProg.tightInvolutiveDuality`): Barr's
  formulation gives it (`Contraction.Logic.involutiveDuality`), and it moves along the unitor
  isomorphisms (`Contraction.Logic.InvolutiveDuality.ofIso`). The dual acts on maps as Lean's dual
  does, read through the unitors.

`InterfaceProg.dualType_comparison` collects the comparison.
-/

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set
open Contraction.Logic Contraction.Logic.SlackType

universe u

/-- `R** = R`. -/
theorem Interface.dual_dual {Sym : Type u} (R : Interface Sym) : R.dual.dual = R := by
  rcases R with ⟨symbols, sign⟩
  show Interface.mk symbols (fun a => (sign a).flip.flip) = Interface.mk symbols sign
  congr 1
  funext a
  exact TranscendentalSyntax.Sign.flip_flip _

namespace InterfaceProg

variable {Sym : Type u} [Infinite Sym]

/-! ## `R ⊸ I = R* ⊗ I` and `R*` -/

/-- **`R ⊸ I = R* ⊗ I ≅ R*`**: Lean's dual of an interface, read as the paper's `R*` through the
unitor. -/
noncomputable def ihomUnitIso (R : InterfaceProg Sym) :
    (ihom R).obj (𝟙_ (InterfaceProg Sym)) ≅ R.dual :=
  ρ_ R.dual

theorem ihomUnitIso_hom (R : InterfaceProg Sym) : (ihomUnitIso R).hom = (ρ_ R.dual).hom :=
  rfl

/-- The morphism named by a point `g` of `R ⊸ I = R* ⊗ I`: the cap after `g`, read in `R*`
through the unitor. -/
theorem pointHom_eq_cap (R : InterfaceProg Sym)
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj (𝟙_ (InterfaceProg Sym))) :
    pointHom g = (ρ_ R).inv ≫ R ◁ (g ≫ (ihomUnitIso R).hom) ≫ ε_ R.dual R := by
  unfold pointHom
  rw [uncurry_eq]
  change (ρ_ R).inv ≫ R ◁ (g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ 𝟙_ _) ≫
      (tensorLeftHomEquiv (R.dual ⊗ 𝟙_ _) R.dual R (𝟙_ _)).symm (𝟙 _) =
    (ρ_ R).inv ≫ R ◁ ((g : 𝟙_ (InterfaceProg Sym) ⟶ R.dual ⊗ 𝟙_ _) ≫ (ρ_ R.dual).hom) ≫
      ε_ R.dual R
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- **The point of `R ⊸ I` that names a test `x` of `R` is the point of `R*` with the series of
`x`**, through the unitor `R* ⊗ I ≅ R*`. -/
theorem homPoint_comp_ihomUnitIso (R : InterfaceProg Sym) (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    homPoint x ≫ (ihomUnitIso R).hom = testPoint R x := by
  have h : pointHom (testPoint R x ≫ (ihomUnitIso R).inv) = x := by
    rw [pointHom_eq_cap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact cap_testPoint R x
  calc homPoint x ≫ (ihomUnitIso R).hom
      = homPoint (pointHom (testPoint R x ≫ (ihomUnitIso R).inv)) ≫ (ihomUnitIso R).hom := by
        rw [h]
    _ = testPoint R x := by
      rw [homPoint_pointHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A point `g` of `R ⊸ I`, read in `R*` through the unitor, is the point of `R*` with the series
of the test that `g` names. -/
theorem comp_ihomUnitIso_hom (R : InterfaceProg Sym)
    (g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom R).obj (𝟙_ (InterfaceProg Sym))) :
    g ≫ (ihomUnitIso R).hom = testPoint R (pointHom g) := by
  conv_lhs => rw [← homPoint_pointHom g]
  exact homPoint_comp_ihomUnitIso R (pointHom g)

theorem testPoint_comp_ihomUnitIso_inv (R : InterfaceProg Sym)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    testPoint R x ≫ (ihomUnitIso R).inv = homPoint x := by
  rw [← homPoint_comp_ihomUnitIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The test `u + ζ` of `R ⊸ I` at a point `u` of `R` is the test of `R*` with the series of
`u`**, through the unitor. -/
theorem ihomUnitIso_hom_comp_pointTest (R : InterfaceProg Sym)
    (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    (ihomUnitIso R).hom ≫ pointTest R u = evalTest u (𝟙 (𝟙_ (InterfaceProg Sym))) := by
  rw [← cap_point R u]
  change (ρ_ R.dual).hom ≫ (λ_ R.dual).inv ≫ u ▷ R.dual ≫ ε_ R.dual R =
    (λ_ (R.dual ⊗ 𝟙_ _)).inv ≫ u ▷ (R.dual ⊗ 𝟙_ _) ≫
      (tensorLeftHomEquiv (R.dual ⊗ 𝟙_ _) R.dual R (𝟙_ _)).symm (𝟙 _) ≫ 𝟙 (𝟙_ _)
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, Category.comp_id]
  monoidal

theorem ihomUnitIso_inv_comp_evalTest (R : InterfaceProg Sym)
    (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    (ihomUnitIso R).inv ≫ evalTest u (𝟙 (𝟙_ (InterfaceProg Sym))) = pointTest R u := by
  rw [← ihomUnitIso_hom_comp_pointTest, Iso.inv_hom_id_assoc]

/-! ## The dual of a type on `R*` -/

variable (q : Focus (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)))

/-- **The dual of a slack type on `R*`** (Paper III at main 0e8f3800, Definition 4.1(4)):
`A* := (R*, X, U)`, with the tests of `A` read as points of `R*` and its points as tests of `R*`,
the same series. -/
noncomputable def dualType (A : SlackType q) : SlackType q where
  interface := A.interface.dual
  points := testPoint A.interface '' A.tests
  tests := pointTest A.interface '' A.points
  compatible := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨u, hu, rfl⟩
    show q (testPoint A.interface x ≫ pointTest A.interface u)
    rw [testPoint_comp_pointTest]
    exact A.compatible hu hx

@[simp] theorem dualType_interface (A : SlackType q) :
    (dualType q A).interface = A.interface.dual := rfl

@[simp] theorem dualType_points (A : SlackType q) :
    (dualType q A).points = testPoint A.interface '' A.tests := rfl

@[simp] theorem dualType_tests (A : SlackType q) :
    (dualType q A).tests = pointTest A.interface '' A.points := rfl

variable {q}

private theorem isMap_rightUnitor_hom (A : SlackType q)
    {P : Set (𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj (𝟙_ (InterfaceProg Sym)))}
    {T : Set ((ihom A.interface).obj (𝟙_ (InterfaceProg Sym)) ⟶ 𝟙_ (InterfaceProg Sym))}
    (hc : P ⊆ q.testPolar T) (hP : P = {g | pointHom g ∈ A.tests})
    (hT : T = (fun u => evalTest u (𝟙 (𝟙_ (InterfaceProg Sym)))) '' A.points) :
    IsMap ⟨_, P, T, hc⟩ (dualType q A) (ihomUnitIso A.interface).hom := by
  subst hP hT
  refine ⟨fun g hg => ⟨pointHom g, hg, (comp_ihomUnitIso_hom _ g).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu, (ihomUnitIso_hom_comp_pointTest _ u).symm⟩

private theorem isMap_rightUnitor_inv (A : SlackType q)
    {P : Set (𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj (𝟙_ (InterfaceProg Sym)))}
    {T : Set ((ihom A.interface).obj (𝟙_ (InterfaceProg Sym)) ⟶ 𝟙_ (InterfaceProg Sym))}
    (hc : P ⊆ q.testPolar T) (hP : P = {g | pointHom g ∈ A.tests})
    (hT : T = (fun u => evalTest u (𝟙 (𝟙_ (InterfaceProg Sym)))) '' A.points) :
    IsMap (dualType q A) ⟨_, P, T, hc⟩ (ihomUnitIso A.interface).inv := by
  subst hP hT
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show pointHom (testPoint A.interface x ≫ (ihomUnitIso A.interface).inv) ∈ A.tests
    rwa [testPoint_comp_ihomUnitIso_inv, pointHom_homPoint]
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, (ihomUnitIso_inv_comp_evalTest _ u).symm⟩

/-- **Lean's dual `A ⊸ ⊥s` is the dual on `R*`** (Paper III at main 0e8f3800, Proposition
4.10(4), last sentence): the unitor `R* ⊗ I ≅ R*` is an isomorphism of slack types from the
internal hom from `A` to `⊥s` to `(R*, X, U)`. -/
noncomputable def linearHomDualIso (A : SlackType q) :
    linearHom A (slackParUnit q) ≅ dualType q A where
  hom := Hom.mk' _ (isMap_rightUnitor_hom A (linearHom A (slackParUnit q)).compatible
    (linearHom_slackParUnit_points A) (linearHom_slackParUnit_tests A))
  inv := Hom.mk' _ (isMap_rightUnitor_inv A (linearHom A (slackParUnit q)).compatible
    (linearHom_slackParUnit_points A) (linearHom_slackParUnit_tests A))
  hom_inv_id := hom_ext (Iso.hom_inv_id (ihomUnitIso A.interface))
  inv_hom_id := hom_ext (Iso.inv_hom_id (ihomUnitIso A.interface))

@[simp] theorem linearHomDualIso_hom_hom (A : SlackType q) :
    (linearHomDualIso A).hom.hom = (ihomUnitIso A.interface).hom := rfl

@[simp] theorem linearHomDualIso_inv_hom (A : SlackType q) :
    (linearHomDualIso A).inv.hom = (ihomUnitIso A.interface).inv := rfl

/-- **Lean's dual `clt(A ⊸ ⊥)` of an interval type is the dual on `R*`** (Paper III at main
0e8f3800, Theorem 4.11(3)): the unitor `R* ⊗ I ≅ R*` is an isomorphism of slack types from the
interval internal hom from `A` to `⊥` to `(R*, X, U)`. -/
noncomputable def intervalHomDualIso (A : SlackType q) (hA : IsInterval q A) :
    intervalHom A (parUnit q) ≅ dualType q A :=
  haveI := isDualising_unit (Sym := Sym) A.interface
  { hom := Hom.mk' _ (isMap_rightUnitor_hom A (intervalHom A (parUnit q)).compatible
      (intervalHom_parUnit_points hA.2) (intervalHom_parUnit_tests hA.1))
    inv := Hom.mk' _ (isMap_rightUnitor_inv A (intervalHom A (parUnit q)).compatible
      (intervalHom_parUnit_points hA.2) (intervalHom_parUnit_tests hA.1))
    hom_inv_id := hom_ext (Iso.hom_inv_id (ihomUnitIso A.interface))
    inv_hom_id := hom_ext (Iso.inv_hom_id (ihomUnitIso A.interface)) }

@[simp] theorem intervalHomDualIso_hom_hom (A : SlackType q) (hA : IsInterval q A) :
    (intervalHomDualIso A hA).hom.hom = (ihomUnitIso A.interface).hom := rfl

@[simp] theorem intervalHomDualIso_inv_hom (A : SlackType q) (hA : IsInterval q A) :
    (intervalHomDualIso A hA).inv.hom = (ihomUnitIso A.interface).inv := rfl

/-! ## Polars on `R*` and Theorem 4.3(3) -/

variable (q) in
/-- The tests of `R*` that pass the points `X` of `R*`, tests of `R`, are the points of `R` that
pass `X`. -/
theorem polar_image_testPoint (R : InterfaceProg Sym) (X : Set (R ⟶ 𝟙_ (InterfaceProg Sym))) :
    q.polar (testPoint R '' X) = pointTest R '' q.testPolar X := by
  ext t
  obtain ⟨u, rfl⟩ := (pointTest R).surjective t
  rw [(pointTest R).injective.mem_set_image, Focus.mem_polar, Focus.mem_testPolar,
    forall_mem_image]
  simp only [testPoint_comp_pointTest]
  exact Iff.rfl

variable (q) in
/-- The points of `R*` that pass the tests `U` of `R*`, points of `R`, are the tests of `R` that
pass `U`. -/
theorem testPolar_image_pointTest (R : InterfaceProg Sym) (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) :
    q.testPolar (pointTest R '' U) = testPoint R '' q.polar U := by
  ext p
  obtain ⟨x, rfl⟩ := (testPoint R).surjective p
  rw [(testPoint R).injective.mem_set_image, Focus.mem_testPolar, Focus.mem_polar,
    forall_mem_image]
  simp only [testPoint_comp_pointTest]
  exact Iff.rfl

variable (q) in
theorem isClosed_image_testPoint_iff (R : InterfaceProg Sym)
    (X : Set (R ⟶ 𝟙_ (InterfaceProg Sym))) :
    q.IsClosed (testPoint R '' X) ↔ q.IsTestClosed X := by
  rw [Focus.IsClosed, Focus.closure_eq_testPolar, polar_image_testPoint,
    testPolar_image_pointTest, (Set.image_injective.2 (testPoint R).injective).eq_iff,
    Focus.IsTestClosed, Focus.testClosure_eq_polar]

variable (q) in
theorem isTestClosed_image_pointTest_iff (R : InterfaceProg Sym)
    (U : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) :
    q.IsTestClosed (pointTest R '' U) ↔ q.IsClosed U := by
  rw [Focus.IsTestClosed, Focus.testClosure_eq_polar, testPolar_image_pointTest,
    polar_image_testPoint, (Set.image_injective.2 (pointTest R).injective).eq_iff,
    Focus.IsClosed, Focus.closure_eq_testPolar]

/-- The dual on `R*` of an interval type is an interval type, and conversely. -/
theorem isInterval_dualType_iff {A : SlackType q} :
    IsInterval q (dualType q A) ↔ IsInterval q A :=
  (and_congr (isClosed_image_testPoint_iff q _ _)
    (isTestClosed_image_pointTest_iff q _ _)).trans and_comm

/-- The dual on `R*` of a tight type is a tight type, and conversely. -/
theorem isTight_dualType_iff {A : SlackType q} : IsTight q (dualType q A) ↔ IsTight q A := by
  change (testPoint _ '' A.tests = q.testPolar (pointTest _ '' A.points) ∧
      pointTest _ '' A.points = q.polar (testPoint _ '' A.tests)) ↔ _
  rw [testPolar_image_pointTest, polar_image_testPoint,
    (Set.image_injective.2 (testPoint _).injective).eq_iff,
    (Set.image_injective.2 (pointTest _).injective).eq_iff]
  exact and_comm

/-- **Theorem 4.3(3) on `R*`** (Paper III at main 0e8f3800, LOG-030):
`⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`, with the tests `pol(U')` and `pol(U)` of `R` read as points of
`R*`. -/
theorem dualType_ival {R : InterfaceProg Sym} {U U' : Set (𝟙_ (InterfaceProg Sym) ⟶ R)}
    (h : U ⊆ U') (hU : q.IsClosed U) :
    dualType q (ival q U U' h) = ival q (testPoint R '' q.polar U') (testPoint R '' q.polar U)
      (image_mono (q.polar_anti h)) := by
  change (⟨R.dual, testPoint R '' q.polar U', pointTest R '' U, _⟩ : SlackType q) =
    ⟨R.dual, testPoint R '' q.polar U', q.polar (testPoint R '' q.polar U), _⟩
  congr 1
  rw [polar_image_testPoint, ← Focus.closure_eq_testPolar, hU]

/-! ## `A** = A` -/

omit [Infinite Sym] in
/-- `R** = R`, in Paper III's `Prog`. -/
theorem dual_dual (R : InterfaceProg Sym) : (R.dual.dual : InterfaceProg Sym) = R :=
  Interface.dual_dual R

omit [Infinite Sym] in
theorem toSym_comp_eqToHom {R R' : InterfaceProg Sym} (h : R = R')
    (u : (empty : InterfaceProg Sym) ⟶ R) :
    toSym (Interface.place empty R' (Interface.disjoint_empty_left _)) (u ≫ eqToHom h) =
      toSym (Interface.place empty R (Interface.disjoint_empty_left _)) u := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

omit [Infinite Sym] in
theorem toSym_eqToHom_comp {R R' : InterfaceProg Sym} (h : R = R')
    (x : R' ⟶ (empty : InterfaceProg Sym)) :
    toSym (R.place empty (Interface.disjoint_empty_right _)) (eqToHom h ≫ x) =
      toSym (R'.place empty (Interface.disjoint_empty_right _)) x := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- A point of `R`, read as a test of `R*` and then as a point of `R**`, is the point itself, on
`R** = R`. -/
theorem testPoint_pointTest (R : InterfaceProg Sym) (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    testPoint R.dual (pointTest R u) = u ≫ eqToHom (dual_dual R).symm :=
  (homEquiv empty R.dual.dual (Interface.disjoint_empty_left _)).injective (Subtype.ext
    (((toSym_testPoint R.dual (pointTest R u)).trans (toSym_pointTest R u)).trans
      (toSym_comp_eqToHom _ u).symm))

/-- A test of `R`, read as a point of `R*` and then as a test of `R**`, is the test itself, on
`R** = R`. -/
theorem pointTest_testPoint (R : InterfaceProg Sym) (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    pointTest R.dual (testPoint R x) = eqToHom (dual_dual R) ≫ x :=
  (homEquiv R.dual.dual empty (Interface.disjoint_empty_right _)).injective (Subtype.ext
    (((toSym_pointTest R.dual (testPoint R x)).trans (toSym_testPoint R x)).trans
      (toSym_eqToHom_comp _ x).symm))

/-- **`A** = A`** (Paper III at main 0e8f3800, the paragraph after Definition 4.1): on
`R** = R`, the identity is an isomorphism of slack types from `A` to its double dual on `R**`. -/
noncomputable def dualTypeDualIso (A : SlackType q) : A ≅ dualType q (dualType q A) where
  hom := Hom.mk' (eqToHom (dual_dual A.interface).symm)
    ⟨fun u hu => ⟨pointTest _ u, ⟨u, hu, rfl⟩, testPoint_pointTest _ u⟩, by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      show eqToHom _ ≫ pointTest _ (testPoint _ x) ∈ A.tests
      rwa [pointTest_testPoint, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩
  inv := Hom.mk' (eqToHom (dual_dual A.interface))
    ⟨by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      show testPoint _ (pointTest _ u) ≫ eqToHom _ ∈ A.points
      rwa [testPoint_pointTest, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id],
     fun x hx => ⟨testPoint _ x, ⟨x, hx, rfl⟩, pointTest_testPoint _ x⟩⟩
  hom_inv_id := hom_ext (by
    show eqToHom (dual_dual A.interface).symm ≫ eqToHom (dual_dual A.interface) = 𝟙 _
    simp)
  inv_hom_id := hom_ext (by
    show eqToHom (dual_dual A.interface) ≫ eqToHom (dual_dual A.interface).symm = 𝟙 _
    simp)

/-! ## Paper III's formulation of star-autonomy with the dual on `R*` -/

variable (q)

/-- The dual on `R*` as a contravariant functor on slack types, acting on maps as Lean's dual
`A ⊸ ⊥s` does, read through the unitors. -/
noncomputable def dualTypeFunctor : (SlackType q)ᵒᵖ ⥤ SlackType q :=
  (dualFunctor (slackParUnit q)).copyObj (fun A => dualType q A.unop)
    fun A => linearHomDualIso A.unop

/-- The dual on `R*` is isomorphic to Lean's dual `A ⊸ ⊥s`, through the unitors. -/
noncomputable def dualTypeFunctorIso : dualTypeFunctor q ≅ dualFunctor (slackParUnit q) :=
  ((dualFunctor (slackParUnit q)).isoCopyObj (fun A => dualType q A.unop)
    fun A => linearHomDualIso A.unop).symm

/-- **Proposition 4.10(4) in Paper III's formulation** (Paper III at main 0e8f3800, LOG-037):
slack types over the paper's `Prog` carry an involution `A ↦ A*`, with `A*` the dual on `R*`,
and natural bijections between the maps `A ⊗ B ⟶ C*` and the maps `A ⟶ (B ⊗ C)*`. -/
noncomputable def slackInvolutiveDuality : InvolutiveDuality (SlackType q) :=
  (involutiveDuality (isDualising_slackParUnit isDualising_unit)).ofIso (dualTypeFunctorIso q)

/-- The dual on `R*` of an interval type, as an interval type. -/
noncomputable def dualIntervalType (A : IntervalType q) : IntervalType q :=
  ⟨dualType q A.obj, isInterval_dualType_iff.2 A.property⟩

/-- The dual on `R*` as a contravariant functor on interval types, acting on maps as Lean's dual
`clt(A ⊸ ⊥)` does, read through the unitors. -/
noncomputable def dualIntervalTypeFunctor : (IntervalType q)ᵒᵖ ⥤ IntervalType q :=
  (dualFunctor (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q)).copyObj
    (fun A => dualIntervalType q A.unop)
    fun A => ObjectProperty.isoMk _ (intervalHomDualIso A.unop.obj A.unop.property)

/-- The dual on `R*` of interval types is isomorphic to Lean's dual `clt(A ⊸ ⊥)`, through the
unitors. -/
noncomputable def dualIntervalTypeFunctorIso : dualIntervalTypeFunctor q ≅
    dualFunctor (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q) :=
  ((dualFunctor (⟨parUnit q, isTight_le_isInterval _ isTight_parUnit⟩ : IntervalType q)).isoCopyObj
    (fun A => dualIntervalType q A.unop)
    fun A => ObjectProperty.isoMk _ (intervalHomDualIso A.unop.obj A.unop.property)).symm

/-- **Theorem 4.11(3) in Paper III's formulation, interval types** (Paper III at main 0e8f3800,
LOG-038), with the dual on `R*`. -/
noncomputable def intervalInvolutiveDuality : InvolutiveDuality (IntervalType q) :=
  (involutiveDuality (starAutonomy q).2.1).ofIso (dualIntervalTypeFunctorIso q)

/-- The dual on `R*` of a tight type, as a tight type. -/
noncomputable def dualTightType (A : TightType q) : TightType q :=
  ⟨dualType q A.obj, isTight_dualType_iff.2 A.property⟩

/-- The dual on `R*` as a contravariant functor on tight types. -/
noncomputable def dualTightTypeFunctor : (TightType q)ᵒᵖ ⥤ TightType q :=
  (dualFunctor (⟨parUnit q, isTight_parUnit⟩ : TightType q)).copyObj
    (fun A => dualTightType q A.unop)
    fun A => ObjectProperty.isoMk _
      (intervalHomDualIso A.unop.obj (isTight_le_isInterval _ A.unop.property))

/-- The dual on `R*` of tight types is isomorphic to Lean's dual, through the unitors. -/
noncomputable def dualTightTypeFunctorIso : dualTightTypeFunctor q ≅
    dualFunctor (⟨parUnit q, isTight_parUnit⟩ : TightType q) :=
  ((dualFunctor (⟨parUnit q, isTight_parUnit⟩ : TightType q)).isoCopyObj
    (fun A => dualTightType q A.unop)
    fun A => ObjectProperty.isoMk _
      (intervalHomDualIso A.unop.obj (isTight_le_isInterval _ A.unop.property))).symm

/-- **Theorem 4.11(3) in Paper III's formulation, tight types** (Paper III at main 0e8f3800,
LOG-038), with the dual on `R*`. -/
noncomputable def tightInvolutiveDuality : InvolutiveDuality (TightType q) :=
  (involutiveDuality (starAutonomy q).2.2).ofIso (dualTightTypeFunctorIso q)

/-- **The dual on `R*`** (Paper III at main 0e8f3800, Definition 4.1(4), Theorem 4.3(3),
Proposition 4.10(4), Theorem 4.11(3) and Corollary 4.12(1); LOG-028, LOG-030, LOG-037, LOG-038
and LOG-039), for the paper's own `Prog` at every focus on its scalars: the dual
`A* = (R*, X, U)` (`dualType`) has the interface `R*`, so the forgetful functor sends it to the
dual interface; the unitor `R* ⊗ I ≅ R*` is an isomorphism of slack types from Lean's dual
`A ⊸ ⊥s` to it, and from `clt(A ⊸ ⊥)` to it for an interval type `A`, whose points and tests are
those of `Contraction.Logic.SlackType.starAutonomy` and
`Contraction.Logic.SlackType.intervalStarAutonomy`; the dual of an interval or tight type is one;
`⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`; `A** = A` on `R** = R`; and Paper III's formulation of
star-autonomy holds for the three kinds with the dual on `R*`. -/
theorem dualType_comparison :
    (∀ A : SlackType q, (forget q).obj (dualType q A) = ((forget q).obj A).dual ∧
      (dualType q A).points = testPoint A.interface '' A.tests ∧
      (dualType q A).tests = pointTest A.interface '' A.points) ∧
    (∀ R : InterfaceProg Sym, (ihomUnitIso R).hom = (ρ_ R.dual).hom) ∧
    (∀ A : SlackType q, (linearHomDualIso A).hom.hom = (ihomUnitIso A.interface).hom ∧
      (∀ g : 𝟙_ (InterfaceProg Sym) ⟶ (ihom A.interface).obj (𝟙_ (InterfaceProg Sym)),
        g ≫ (ihomUnitIso A.interface).hom = testPoint A.interface (pointHom g)) ∧
      (∀ u : 𝟙_ (InterfaceProg Sym) ⟶ A.interface,
        (ihomUnitIso A.interface).hom ≫ pointTest A.interface u =
          evalTest u (𝟙 (𝟙_ (InterfaceProg Sym))))) ∧
    (∀ (A : SlackType q) (hA : IsInterval q A),
      (intervalHomDualIso A hA).hom.hom = (ihomUnitIso A.interface).hom) ∧
    (∀ A : SlackType q, IsInterval q (dualType q A) ↔ IsInterval q A) ∧
    (∀ A : SlackType q, IsTight q (dualType q A) ↔ IsTight q A) ∧
    (∀ (R : InterfaceProg Sym) (U U' : Set (𝟙_ (InterfaceProg Sym) ⟶ R)) (h : U ⊆ U'),
      q.IsClosed U → dualType q (ival q U U' h) =
        ival q (testPoint R '' q.polar U') (testPoint R '' q.polar U)
          (image_mono (q.polar_anti h))) ∧
    (∀ A : SlackType q,
      (dualTypeDualIso A).hom.hom = eqToHom (dual_dual A.interface).symm) ∧
    (slackInvolutiveDuality q).dual = dualTypeFunctor q ∧
    (intervalInvolutiveDuality q).dual = dualIntervalTypeFunctor q ∧
    (tightInvolutiveDuality q).dual = dualTightTypeFunctor q :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, ihomUnitIso_hom,
    fun A => ⟨rfl, comp_ihomUnitIso_hom A.interface, ihomUnitIso_hom_comp_pointTest A.interface⟩,
    fun _ _ => rfl, fun _ => isInterval_dualType_iff, fun _ => isTight_dualType_iff,
    fun _ _ _ h hU => dualType_ival h hU, fun _ => rfl, rfl, rfl, rfl⟩

end InterfaceProg

end Contraction.AtOne
