import TranscendentalSyntaxMathlib.Algebra.PolynomialExtensions

/-!
# Residuals along maps

The residuals `Res(X)` of a groupoid over a groupoid `B` (Paper I (Structure) at main c21fa109,
the residuals of a programme, its labelled lists `p(x)` up to variants), and how maps over `B`
carry them, for Corollary "The Gassmann obstruction"(1) (STR-130).

* `GroupoidOver.residuals`: the objects `K` of `B` with a morphism `K → p(x)` for some object
  `x`, that is, as `B` is a groupoid, the objects isomorphic to some `p(x)`.
* `GroupoidOver.residuals_subset`: a map over `B` carries residuals to residuals.
* `GroupoidOver.residuals_eq_of_essImage`: **a map over `B` whose functor reaches every object up
  to isomorphism keeps the residuals**; it need not be full or faithful, nor keep weights or
  degrees.
* `GroupoidPolynomial.residuals_over_eq_of_essImage`: the same for the extensions along a
  polynomial `F`: such a map gives extensions `Ext_F(X)` and `Ext_F(X')` with the same residuals,
  since its functor is essentially surjective, and so is the extension of the map
  (`GroupoidPolynomial.Extension.essSurj_mapFunctor`).

Reading of the paper's text: the residuals, labelled lists up to variants, are read as a set of
objects of `B` closed under isomorphism, so that two groupoids have the same residuals when the
two sets are equal.

The package declarations used are `GroupoidOver` with its field `proj`, and `MapOver` with its
fields `functor` and `iso` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`);
`GroupoidPolynomial` (`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`); and
`GroupoidPolynomial.Extension.over`, `GroupoidPolynomial.Extension.mapFunctor`,
`GroupoidPolynomial.Extension.essSurj_mapFunctor` and `GroupoidPolynomial.Extension.map`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' u'''' v'''' w

namespace Contraction

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y'] {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}

/-- **The residuals** of a groupoid over `B`: the objects `K` of `B` with a morphism `K → p(x)` for
some object `x`, the classes of the `p(x)`. -/
def residuals (X : GroupoidOver B W Y) : Set B :=
  {K | ∃ y, Nonempty (K ⟶ X.proj.obj y)}

/-- A map over `B` carries residuals to residuals: `K → p(x)` gives `K → p'(G x)` through `a_x`. -/
theorem residuals_subset (φ : MapOver X X') : X.residuals ⊆ X'.residuals :=
  fun _ ⟨y, ⟨f⟩⟩ => ⟨φ.functor.obj y, ⟨f ≫ φ.iso.hom.app y⟩⟩

/-- **Residuals along an essentially surjective map**: a map over `B` whose functor reaches every
object up to isomorphism keeps the residuals. -/
theorem residuals_eq_of_essImage (φ : MapOver X X') (h : ∀ y', φ.functor.essImage y') :
    X.residuals = X'.residuals := by
  refine (residuals_subset φ).antisymm ?_
  rintro K ⟨y', ⟨f⟩⟩
  obtain ⟨y, ⟨i⟩⟩ := h y'
  exact ⟨y, ⟨f ≫ X'.proj.map i.inv ≫ φ.iso.inv.app y⟩⟩

end GroupoidOver

namespace GroupoidPolynomial

variable {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J]
  {W : Type*} [CommMonoid W] {Y : Type u''} [Groupoid.{v''} Y] {Y' : Type u'''}
  [Groupoid.{v'''} Y'] {X : GroupoidOver I W Y} {X' : GroupoidOver I W Y'}

variable (F : GroupoidPolynomial.{u'''', v'''', w} I J) in
/-- **Residuals of extensions along an essentially surjective map**: the extensions of two
groupoids over `I` along a polynomial `F` have the same residuals when a map over `I` between the
two groupoids reaches every object up to isomorphism. -/
theorem residuals_over_eq_of_essImage (φ : MapOver X X') (h : ∀ y', φ.functor.essImage y') :
    (Extension.over F X).residuals = (Extension.over F X').residuals := by
  have : φ.functor.EssSurj := ⟨h⟩
  have := Extension.essSurj_mapFunctor (F := F) φ.functor φ.iso.hom
  exact GroupoidOver.residuals_eq_of_essImage (Extension.map F φ) fun e =>
    Functor.EssSurj.mem_essImage (Extension.mapFunctor F φ.functor φ.iso.hom) e

end GroupoidPolynomial

end Contraction
