import TranscendentalSyntaxMathlib.Algebra.TwistedInertia
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists

/-!
# Twisted inertia over the groupoid of labelled lists

Paper I (Structure) at main c21fa109, the appendix "Twisted inertia" of the proofs for Section
"What a context can see", for the groupoids over the groupoid `ℛ` of labelled lists of
Definition "The groupoid `ℛ`" (STR-020), `LabelledLists Symbol Pos`, with weights in any type:
the result of `TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`, which holds over any
groupoid with finite hom-sets, at `ℛ`, whose hom-sets are finite (`LabelledLists.instFiniteHom`).

* `LabelledLists.twistedInertia`: **twisted inertia** (Lemma `lem:inertia`, STR-189), for every
  groupoid `X` over `ℛ` with degrees at least `1` and finite in each degree, `K` and
  `y ∈ Aut(K)`: the twisted inertia groupoid `Λ_{K,y}(X)` is finite in each degree,
  `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|` over one object `x` in each class of degree `n`, and
  `|Λ_{K,y}(X)| = χ_X(K; y)`.

The readings are those of `TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`, with `ℛ`
itself in place of the groupoid `B`: "finite in each degree" is read as finitely many
automorphisms of each object and finitely many classes of each degree, and the identities are
read in `ℚ`, coefficientwise for the series.

The package declarations used are `GroupoidOver.twistedInertia`, `GroupoidOver.TwistedInertia`
with `GroupoidOver.TwistedInertia.degree`, `GroupoidOver.TwistedPair`
(`TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`); `GroupoidOver.character` and
`GroupoidOver.characterSeries` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`cardinality` (`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `IsoClasses` and
`isoClass` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver` with its
field `degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); and `LabelledLists`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' w

variable {Symbol : Type u} {Pos : Type v} {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]

namespace LabelledLists

/-- **Twisted inertia** (Paper I, Lemma `lem:inertia`, STR-189) for a groupoid `X` over `ℛ` with
degrees at least `1`, finitely many automorphisms of each object and finitely many classes of each
degree, a labelled list `K` and `y ∈ Aut(K)`: `Λ_{K,y}(X)` is finite in each degree (finite
hom-sets and finitely many classes of each degree), `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|` for every
`n`, the sum running over the objects `b(κ)` chosen in the classes `κ` of degree `n`, and
`|Λ_{K,y}(X)| = χ_X(K; y)`; the identities are read in `ℚ`. -/
theorem twistedInertia (X : GroupoidOver (LabelledLists Symbol Pos) W Y)
    [∀ x : Y, Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.degree x) {K : LabelledLists Symbol Pos} (y : Aut K)
    (b : IsoClasses Y → Y) (hb : ∀ κ, isoClass (b κ) = κ) :
    ((∀ a a' : X.TwistedInertia y, Finite (a ⟶ a')) ∧
      ∀ n, {κ : IsoClasses (X.TwistedInertia y) |
        GroupoidOver.TwistedInertia.degree κ.out = n}.Finite) ∧
    (∀ n, (X.character n K y : ℚ) = ∑ᶠ (κ : IsoClasses Y)
        (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = n}),
        (Nat.card (X.TwistedPair y (b κ)) : ℚ) / Nat.card (b κ ⟶ b κ)) ∧
    cardinality (GroupoidOver.TwistedInertia.degree (X := X) (y := y)) =
      PowerSeries.map (Nat.castRingHom ℚ) (X.characterSeries K y) :=
  X.twistedInertia hX h1 y b hb

end LabelledLists

end Contraction
