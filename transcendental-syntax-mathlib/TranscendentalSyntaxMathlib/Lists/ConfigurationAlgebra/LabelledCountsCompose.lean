import TranscendentalSyntaxMathlib.Algebra.ExtensionShapes
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists

/-!
# Counts compose over the groupoid of labelled lists: finiteness

Paper I (Structure) at main c21fa109, Section "What a context can see", subsection "Counts": the
first claim of Theorem "Counts compose" (STR-127), for the polynomials from the groupoid `ℛ` of
labelled lists of Definition "The groupoid `ℛ`" (STR-020), `LabelledLists Symbol Pos`, to itself,
and the groupoids over `ℛ` with weights in any commutative monoid: the result of
`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`, which holds over any groupoid with
finite hom-sets, at `ℛ`, whose hom-sets are finite (`LabelledLists.instFiniteHom`).

* `LabelledLists.extension_finiteInEachDegree`: **the extension of a locally finite polynomial is
  finite in each degree** (Theorem "Counts compose", its first claim): for a locally finite
  polynomial `F` from `ℛ` to `ℛ` and a groupoid `X` over `ℛ` with degrees at least `1`, finite in
  each degree, `Ext_F(X)` has finite hom-sets, finitely many classes of each degree and degrees at
  least `1`.

The identity of the theorem, `χ_{Ext_F(X)}(K; y)` as a sum over the classes of shapes, is not
proved here.

The readings are those of `TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`, with `ℛ`
itself in place of the groupoids `I` and `J`: two labelled lists are variants when there is a
morphism from one to the other, "finite in each degree" is read as finitely many automorphisms of
each object and finitely many classes of each degree, and the degree of `(b, x)` is
`∑_u n(x_u)`. Paper I's weights lie in `[0, ∞]`, a commutative monoid under multiplication
(Mathlib's `ℝ≥0∞`); the claim holds for weights in any commutative monoid, which play no part.

The package declarations used are `GroupoidPolynomial.LocallyFinite`,
`GroupoidPolynomial.LocallyFinite.finiteInEachDegree`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`); `GroupoidPolynomial` and
`GroupoidPolynomial.Extension` with `GroupoidPolynomial.Extension.over`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`,
`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`); `IsoClasses`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver` with its fields
`proj` and `degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); and
`LabelledLists` with `LabelledLists.instFiniteHom`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' w u₀ v₀ w₀

variable {Symbol : Type u} {Pos : Type v} {W : Type w} [CommMonoid W] {Y : Type u'}
  [Groupoid.{v'} Y]

namespace LabelledLists

/-- **The extension of a locally finite polynomial is finite in each degree** (Paper I, Theorem
"Counts compose", STR-127, its first claim), for a locally finite polynomial `F` from `ℛ` to `ℛ`
and a groupoid `X` over `ℛ` with degrees at least `1`, finitely many automorphisms of each object
and finitely many classes of each degree: `Ext_F(X)` has finite hom-sets, finitely many classes
of each degree and degrees at least `1`. -/
theorem extension_finiteInEachDegree
    (F : GroupoidPolynomial.{u₀, v₀, w₀} (LabelledLists Symbol Pos) (LabelledLists Symbol Pos))
    (hF : F.LocallyFinite) (X : GroupoidOver (LabelledLists Symbol Pos) W Y)
    [∀ x : Y, Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.degree x) :
    (∀ e e' : F.Extension X.proj, Finite (e ⟶ e')) ∧
      (∀ d, {κ : IsoClasses (F.Extension X.proj) |
        (GroupoidPolynomial.Extension.over F X).degree κ.out = d}.Finite) ∧
      ∀ e, 1 ≤ (GroupoidPolynomial.Extension.over F X).degree e :=
  hF.finiteInEachDegree X hX h1

end LabelledLists

end Contraction
