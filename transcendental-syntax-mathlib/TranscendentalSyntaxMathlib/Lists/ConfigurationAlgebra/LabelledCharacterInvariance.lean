import TranscendentalSyntaxMathlib.Algebra.CharacterInvariance
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledProgrammes

/-!
# Invariance and sums of characters over the groupoid of labelled lists

Paper I (Structure) at main c21fa109, the appendix "Invariance and sums" of the proofs for
Section "What a context can see", for the groupoids over the groupoid `ℛ` of labelled lists of
Definition "The groupoid `ℛ`" (STR-020), `LabelledLists Symbol Pos`, with weights in any type, and
for Paper II's programmes over `ℛ` (`LabelledProgramme`): the results of
`TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`, which hold over any groupoid
with finite hom-sets, at `ℛ`, whose hom-sets are finite (`LabelledLists.instFiniteHom`).

* `LabelledLists.characterInvariance`: **invariance and sums** (Lemma `lem:character-invariance`,
  STR-190), for groupoids `X` and `X'` over `ℛ`: (1) an equivalence over `ℛ` that keeps degrees
  gives `χ_X = χ_{X'}`; (2) when `X` and `X'` have finitely many classes in each degree,
  `χ_{X + X'} = χ_X + χ_{X'}`. Part (1) with weights in `ℝ≥0∞` is the lemma's "in particular" for
  Paper I's programmes, whose weights lie in `[0, ∞]`.
* `LabelledProgramme.character_eq_of_equivalence`: the same result for Paper II's programmes over
  `ℛ` (`LabelledProgramme`), whose weights lie in a field `k`: programmes related by an
  equivalence over `ℛ` that keeps weights and degrees have the same character.

The readings are those of `TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`. The
character `χ_X` is the family of the numbers `χ_X(n, K; y)` and of the series `χ_X(K; y)`; the
lemma's `W` is `X'` here, since `W` names the type of the weights. Part (1) assumes no
finiteness. The programmes of the "in particular" are Paper I's (Definition "Programmes"):
groupoids over `ℛ` with weights in `[0, ∞]`, for which part (1) holds with weights in `ℝ≥0∞`, the
characters not reading the weights. Definition "Equivalence over `ℛ`" also asks that weights be
kept and that `Req(X) = Req(Y)`; the characters read neither, and part (1) does not use them.

The package declarations used are `GroupoidOver.character_eq_of_isEquivalence`,
`GroupoidOver.characterSeries_eq_of_isEquivalence`, `GroupoidOver.character_sum` and
`GroupoidOver.characterSeries_sum`
(`TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`); `GroupoidOver.character` and
`GroupoidOver.characterSeries` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`IsoClasses` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver.sum`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); `GroupoidOver` with its field
`degree`, `MapOver` with its field `functor` and `MapOver.Keeps` with its field `degree`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `LabelledLists`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledLists.lean`); and
`LabelledProgramme` with its field `toGroupoidOver`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledProgrammes.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' u'' v'' w

variable {Symbol : Type u} {Pos : Type v} {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y']

namespace LabelledLists

/-- **Invariance and sums** (Paper I, Lemma `lem:character-invariance`, STR-190) for groupoids `X`
and `X'` over `ℛ`: (1) a map `(G, a)` over `ℛ` whose functor is an equivalence and that keeps
degrees gives `χ_X = χ_{X'}`, for the numbers `χ_X(n, K; y)` and for the series `χ_X(K; y)`;
(2) when `X` and `X'` have finitely many classes of each degree,
`χ_{X + X'}(n, K; y) = χ_X(n, K; y) + χ_{X'}(n, K; y)` and
`χ_{X + X'}(K; y) = χ_X(K; y) + χ_{X'}(K; y)`. -/
theorem characterInvariance (X : GroupoidOver (LabelledLists Symbol Pos) W Y)
    (X' : GroupoidOver (LabelledLists Symbol Pos) W Y') :
    (∀ F : MapOver X X', F.functor.IsEquivalence →
      (∀ x, X'.degree (F.functor.obj x) = X.degree x) →
        X.character = X'.character ∧ X.characterSeries = X'.characterSeries) ∧
    ((∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) →
      (∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) →
      (∀ (n : ℕ) (K : LabelledLists Symbol Pos) (y : Aut K),
        (X.sum X').character n K y = X.character n K y + X'.character n K y) ∧
      ∀ (K : LabelledLists Symbol Pos) (y : Aut K),
        (X.sum X').characterSeries K y = X.characterSeries K y + X'.characterSeries K y) :=
  ⟨fun F _ hF => ⟨GroupoidOver.character_eq_of_isEquivalence F hF,
      GroupoidOver.characterSeries_eq_of_isEquivalence F hF⟩,
    fun hX hX' => ⟨fun n _ y => GroupoidOver.character_sum (hX n) (hX' n) y,
      fun K y => GroupoidOver.characterSeries_sum hX hX' K y⟩⟩

end LabelledLists

/-- **Programmes equivalent over `ℛ` have the same character**, for Paper II's programmes: the
result of the "in particular" of Paper I's Lemma `lem:character-invariance` (STR-190), whose
programmes have weights in `[0, ∞]` and which is part (1) of `LabelledLists.characterInvariance`.
For programmes `P` and `P'` over `ℛ` with weights in a field, a map `(G, a)` over `ℛ` whose functor
is an equivalence and that keeps weights and degrees gives `χ_P = χ_{P'}`, for the numbers and for
the series. Definition "Equivalence over `ℛ`" also asks `Req(P) = Req(P')`, which the characters
do not read. -/
theorem LabelledProgramme.character_eq_of_equivalence {k : Type*} [Field k] [DecidableEq Pos]
    {I : Type u'} [Groupoid.{v'} I] {I' : Type u''} [Groupoid.{v''} I']
    (P : LabelledProgramme k Symbol Pos I) (P' : LabelledProgramme k Symbol Pos I')
    (F : MapOver P.toGroupoidOver P'.toGroupoidOver) [F.functor.IsEquivalence] (hF : F.Keeps) :
    P.toGroupoidOver.character = P'.toGroupoidOver.character ∧
      P.toGroupoidOver.characterSeries = P'.toGroupoidOver.characterSeries :=
  ⟨GroupoidOver.character_eq_of_isEquivalence F hF.degree,
    GroupoidOver.characterSeries_eq_of_isEquivalence F hF.degree⟩

end Contraction
