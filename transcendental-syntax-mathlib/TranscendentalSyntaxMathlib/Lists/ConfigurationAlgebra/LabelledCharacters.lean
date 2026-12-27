import TranscendentalSyntaxMathlib.Algebra.Characters
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledLists

/-!
# Characters over the groupoid of labelled lists

Paper I (Structure), Section "Counts", for the groupoids over the groupoid `ℛ` of labelled lists of
Definition "The groupoid `ℛ`" (STR-020), `LabelledLists Symbol Pos`, with weights in any type:
the results of `TranscendentalSyntaxMathlib/Algebra/Characters.lean`, which hold over any groupoid
with finite hom-sets, at `ℛ`, whose hom-sets are finite (`LabelledLists.instFiniteHom`).

* `LabelledLists.finite_framedFibre`: the framed fibre `F_X(n, K)` of Definition "Framed fibres
  and characters" (STR-125) is finite when `X` has finitely many classes of degree `n`.
* `LabelledLists.cosets`: **the lemma on cosets** (STR-126), for every choice of a framed pair
  `(x_κ, ψ_κ)` with `x_κ` in each class `κ` of degree `n` over `K`: `F_X(n, K)` is isomorphic, as
  a set with an action of `Aut(K)`, to the disjoint union over `κ` of the sets of cosets
  `Aut(K)/H_κ` of the framed images `H_κ := ψ_κ⁻¹ p(Aut x_κ) ψ_κ`, on which `Aut(K)` acts by
  multiplication on the left, and `χ_X(n, K; y) = ∑_κ |C(y)| |H_κ ∩ y^{Aut K}| / |H_κ|`.
* `LabelledLists.natCard_classesOver_eq`: the count displayed in Corollary "Factoring"(1)
  (STR-128), for every groupoid over `ℛ` with finitely many classes of degree `n`: the number of
  its classes of degree `n` over `K` is `(1/|Aut(K)|) ∑_{y ∈ Aut(K)} χ_X(n, K; y)`.

The readings are those of `TranscendentalSyntaxMathlib/Algebra/Characters.lean`, with `ℛ` itself
in place of the groupoid `B`. "Finite in each degree" is used at the degree `n` at hand, as
finitely many classes of degree `n`; the finite hom-sets of `ℛ` give the rest. Characters are
natural numbers, and the formula of the lemma on cosets, with its division, is read in `ℚ`.

The package declarations used are `GroupoidOver.FramedFibre`, `GroupoidOver.FramedPair` with its
fields `obj` and `frame`, `GroupoidOver.character`, `GroupoidOver.classesOver`,
`GroupoidOver.framedImage`, `GroupoidOver.finite_framedFibre`, `GroupoidOver.framedFibreEquiv`,
`GroupoidOver.framedFibreEquiv_smul`, `GroupoidOver.character_eq_finsum_div` and
`GroupoidOver.natCard_classesOver_eq` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`IsoClasses` and `isoClass` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidOver` with its field `degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`);
and `LabelledLists` with `instFiniteHom`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`). No core declaration
is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' w

variable {Symbol : Type u} {Pos : Type v} {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]

namespace LabelledLists

/-- The framed fibre `F_X(n, K)` of a groupoid `X` over `ℛ` (Definition "Framed fibres and
characters", STR-125) is finite when `X` has finitely many classes of degree `n`. -/
theorem finite_framedFibre (X : GroupoidOver (LabelledLists Symbol Pos) W Y) {n : ℕ}
    (K : LabelledLists Symbol Pos) (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) :
    Finite (X.FramedFibre n K) :=
  X.finite_framedFibre hn

/-- **The lemma on cosets** (STR-126) for a groupoid `X` over `ℛ` with finitely many classes of
degree `n`: for every choice of a framed pair `b κ = (x_κ, ψ_κ)` with `x_κ` in each class `κ` of
degree `n` over `K`, `F_X(n, K)` is isomorphic, as a set with an action of `Aut(K)`, to the
disjoint union over `κ` of the sets of cosets `Aut(K)/H_κ` of the framed images
`H_κ := ψ_κ⁻¹ p(Aut x_κ) ψ_κ`, on which `Aut(K)` acts by multiplication on the left, and
`χ_X(n, K; y) = ∑_κ |C(y)| |H_κ ∩ y^{Aut K}| / |H_κ|`, with `C(y)` the centraliser and
`y^{Aut K}` the conjugacy class of `y` in `Aut(K)`. -/
theorem cosets (X : GroupoidOver (LabelledLists Symbol Pos) W Y) {n : ℕ}
    {K : LabelledLists Symbol Pos} (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (b : X.classesOver n K → X.FramedPair n K) (hb : ∀ κ, isoClass (b κ).obj = κ.1) :
    (∃ e : X.FramedFibre n K ≃
        Σ κ : X.classesOver n K, Aut K ⧸ X.framedImage (b κ).obj (b κ).frame,
      ∀ (y : Aut K) (f : X.FramedFibre n K), e (y • f) = y • e f) ∧
    ∀ y : Aut K, (X.character n K y : ℚ) = ∑ᶠ κ : X.classesOver n K,
      (Nat.card (Subgroup.centralizer {y}) *
        Nat.card ↥((X.framedImage (b κ).obj (b κ).frame : Set (Aut K)) ∩ conjugatesOf y) : ℚ) /
          Nat.card (X.framedImage (b κ).obj (b κ).frame) :=
  ⟨⟨X.framedFibreEquiv b hb, X.framedFibreEquiv_smul b hb⟩, X.character_eq_finsum_div hn b hb⟩

/-- The count displayed in Corollary "Factoring"(1) (STR-128), for a groupoid `X` over `ℛ` with
finitely many classes of degree `n`: the number of its classes of degree `n` over `K` is
`(1/|Aut(K)|) ∑_{y ∈ Aut(K)} χ_X(n, K; y)`. -/
theorem natCard_classesOver_eq (X : GroupoidOver (LabelledLists Symbol Pos) W Y) {n : ℕ}
    (K : LabelledLists Symbol Pos) (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) :
    (Nat.card (X.classesOver n K) : ℚ) =
      (Nat.card (Aut K) : ℚ)⁻¹ * ∑ᶠ y : Aut K, (X.character n K y : ℚ) :=
  X.natCard_classesOver_eq hn

end LabelledLists

end Contraction
