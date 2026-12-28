import TranscendentalSyntaxMathlib.Algebra.CountsCompose
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists

/-!
# Counts compose over the groupoid of labelled lists

Paper I (Structure) at main c21fa109, Section "What a context can see", subsection "Counts":
Theorem "Counts compose" (STR-127), for the polynomials from the groupoid `ℛ` of labelled lists of
Definition "The groupoid `ℛ`" (STR-020), `LabelledLists Symbol Pos`, to itself, and the groupoids
over `ℛ` with weights in any commutative monoid: the results of
`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean` and
`TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`, which hold over any groupoids with
finite hom-sets, at `ℛ`, whose hom-sets are finite (`LabelledLists.instFiniteHom`).

* `LabelledLists.extension_finiteInEachDegree`: **the extension of a locally finite polynomial is
  finite in each degree** (Theorem "Counts compose", its first claim): for a locally finite
  polynomial `F` from `ℛ` to `ℛ` and a groupoid `X` over `ℛ` with degrees at least `1`, finite in
  each degree, `Ext_F(X)` has finite hom-sets, finitely many classes of each degree and degrees at
  least `1`.
* `LabelledLists.countsCompose`: **Counts compose**, both claims: with it, for every labelled
  list `K`, every `y ∈ Aut(K)` and every degree `d`, the coefficient of `z^d` in
  `χ_{Ext_F(X)}(K; y)` is `|C(y)| ∑_b |Aut(b)|⁻¹ ∑_β ∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`,
  read in `ℚ`, the sum over the classes of shapes having finitely many nonzero terms.

The readings are those of `TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`, with `ℛ`
itself in place of the groupoids `I` and `J`: two labelled lists are variants when there is a
morphism from one to the other, "finite in each degree" is read as finitely many automorphisms of
each object and finitely many classes of each degree, and the degree of `(b, x)` is
`∑_u n(x_u)`, with those of `TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean` for the
identity. Paper I's weights lie in `[0, ∞]`, a commutative monoid under multiplication (Mathlib's
`ℝ≥0∞`); the theorem holds for weights in any commutative monoid, which play no part.

The package declarations used are `GroupoidPolynomial.countsCompose`, `cyclesSeries`
(`TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`,
`TranscendentalSyntaxMathlib/Algebra/CycleDecorations.lean`);
`GroupoidPolynomial.LocallyFinite`, `GroupoidPolynomial.LocallyFinite.finiteInEachDegree`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`); `GroupoidPolynomial.LiesOver`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionInertia.lean`); `GroupoidPolynomial` with its
fields `Shape` and `output`, and `GroupoidPolynomial.Extension` with
`GroupoidPolynomial.Extension.over`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`,
`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`); `GroupoidOver.characterSeries`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); `IsoClasses` and `isoClass`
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

/-- **Counts compose** (Paper I, Theorem "Counts compose", STR-127), for a locally finite
polynomial `F` from `ℛ` to `ℛ` and a groupoid `X` over `ℛ` with degrees at least `1`, finitely
many automorphisms of each object and finitely many classes of each degree: `Ext_F(X)` is finite
in each degree, and, for every labelled list `K`, every `y ∈ Aut(K)` and every degree `d`, read in
`ℚ`, the coefficient of `z^d` in `χ_{Ext_F(X)}(K; y)` is
`|C(y)| ∑_b |Aut(b)|⁻¹ ∑_β ∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`, where `b = B κ` runs over the
shape chosen in each class `κ` of shapes with a morphism `K ⟶ polout(b)`, `β` over the
automorphisms of `b` that lie over the class of `y` and `c` over the cycles of `β`; the sum over
the classes has finitely many nonzero terms. -/
theorem countsCompose
    (F : GroupoidPolynomial.{u₀, v₀, w₀} (LabelledLists Symbol Pos) (LabelledLists Symbol Pos))
    (hF : F.LocallyFinite) (X : GroupoidOver (LabelledLists Symbol Pos) W Y)
    [∀ x : Y, Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.degree x) (B : IsoClasses F.Shape → F.Shape)
    (hB : ∀ κ, isoClass (B κ) = κ) :
    ((∀ e e' : F.Extension X.proj, Finite (e ⟶ e')) ∧
      (∀ d, {κ : IsoClasses (F.Extension X.proj) |
        (GroupoidPolynomial.Extension.over F X).degree κ.out = d}.Finite) ∧
      ∀ e, 1 ≤ (GroupoidPolynomial.Extension.over F X).degree e) ∧
    ∀ (K : LabelledLists Symbol Pos) (y : Aut K) (d : ℕ),
      (Function.support fun κ : IsoClasses F.Shape => (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ *
        ∑ᶠ (β : B κ ⟶ B κ) (_ : GroupoidPolynomial.LiesOver β y),
          PowerSeries.coeff d (GroupoidPolynomial.cyclesSeries X β)).Finite ∧
      ((PowerSeries.coeff d
          ((GroupoidPolynomial.Extension.over F X).characterSeries K y) : ℕ) : ℚ) =
        Nat.card (Subgroup.centralizer {y}) * ∑ᶠ (κ : IsoClasses F.Shape)
          (_ : Nonempty (K ⟶ F.output.obj (B κ))), (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ *
            ∑ᶠ (β : B κ ⟶ B κ) (_ : GroupoidPolynomial.LiesOver β y),
              PowerSeries.coeff d (GroupoidPolynomial.cyclesSeries X β) :=
  F.countsCompose X hF hX h1 B hB

end LabelledLists

end Contraction
