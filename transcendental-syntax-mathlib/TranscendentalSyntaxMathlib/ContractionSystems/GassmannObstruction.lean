import TranscendentalSyntaxMathlib.Algebra.MapsOfSums
import TranscendentalSyntaxMathlib.Algebra.OneIndexPresentations
import TranscendentalSyntaxMathlib.Algebra.Presentations
import TranscendentalSyntaxMathlib.Algebra.Residuals
import TranscendentalSyntaxMathlib.ContractionSystems.Factoring

/-!
# The Gassmann obstruction

Paper I (Structure) at main c21fa109, Section "What a context can see": Corollary "The Gassmann
obstruction" (STR-130), parts (1) and (2), with their proof, in the form of the contraction
systems in which `TranscendentalSyntaxMathlib/ContractionSystems/Factoring.lean` states Corollary
"Factoring" (STR-128): for every contraction system that satisfies (C2), with the executions
`Int_σ` of groupoids over `R_k` in place of the executions of programmes, and any selection `σ` in
place of the set of symbols `B` and the requirement.

* `residuals_int_eq_of_essImage`: **residuals of executions along an essentially surjective map**:
  a map over `R_k` from `Y` to `Y'` whose functor reaches every object up to isomorphism gives
  `Int_σ(Y)` and `Int_σ(Y')` the same residuals; the map need not be full or faithful, nor keep
  weights or degrees.
* `residuals_int_sum_presentation`: **Corollary "The Gassmann obstruction"(1)**: `Int_σ(X + W)`
  and `Int_σ(X' + W)` have the same residuals when presentations `P` and `P'` with the same
  labelled lists map to `X` and to `X'` over `R_k` by functors that reach every object up to
  isomorphism, as the inclusions of skeletal presentations do, whatever the groups, weights and
  degrees of `P` and `P'`, for every `W` over `R_k` and every selection `σ`.
* `mk_classesOver_int_sum_presentation_congr`: **Corollary "The Gassmann obstruction"(2)**: for
  `X` and `X'` equivalent over `R_k`, keeping weights and degrees, to presentations `P` and `P'`
  that differ only at the index `j_0`, with the same degree there and degrees at least `1`: when
  `ρ(G)` and `ρ'(G')` are Gassmann equivalent in `Aut(L_{j_0})`, `Int_σ(X + W)` and
  `Int_σ(X' + W)` have the same counts, refined by degree, as cardinals, for every `W` over `R_k`
  with degrees at least `1`, finite in each degree or not, and every selection `σ`.
* `residuals_int_sum_oneIndex` and `mk_classesOver_int_sum_oneIndex_congr`: (1) and (2) for the
  sums `X = U + V` and `X' = U' + V` of the paper's proof of (2), with `U` and `U'` the
  presentations of the index `j_0` alone (`GroupoidOver.Bundled.oneIndex`) and `V` any groupoid
  over `R_k`, as `Int_σ((U + V) + W)` and `Int_σ((U' + V) + W)`.
* `div_natCard_eq_div_natCard_iff`: **the remark of Corollary "The Gassmann obstruction"(3)**: for
  faithful actions with Gassmann equivalent images, the condition `w / |G| = w' / |G'|` reads
  `w = w'`.

Readings of the paper's text, besides those of `Factoring.lean`, none of which changes a
statement:
* "`X` and `X'` have skeletal presentations that differ only at one index `j_0`" is read through
  presentations `P` and `P'` (`Presentation`) with the same indices `J` and labelled lists `L`,
  equal at the other indices (`P.comap Subtype.val = P'.comap Subtype.val`: the same groups with
  their actions, weights and degrees), with the same degree at `j_0`, and equivalences over `R_k`
  from `P` to `X` and from `P'` to `X'` that keep weights and degrees. A skeletal presentation
  gives one, the inclusion of the chosen objects (`GroupoidOver.skeletalMap`,
  `GroupoidOver.isEquivalence_skeletalMap`); any other equivalence is allowed. At `j_0`, the
  paper's `G`, `G'`, `ρ`, `ρ'`, `w` and `w'` are `P.Grp j₀`, `P'.Grp j₀`, `P.act j₀`,
  `P'.act j₀`, `P.weight j₀` and `P'.weight j₀`.
* `(X + W)_B` is read as `Int_σ(X + W)` for a selection `σ`, the same for `X` and `X'`, as in
  `Factoring.lean`; the requirements, the same for `X` and `X'`, are not part of the groupoids.
* The residuals of a groupoid over `R_k` are `GroupoidOver.residuals`, the configurations with a
  morphism to some `p(x)`, closed under isomorphism; "the same residuals" is the equality of these
  sets.
* The counts of (2) are cardinals, as in Definition "Observations"(2) and in Corollary
  "Factoring"(2) (`mk_classesOver_int_sum_congr`), since `W` may have infinitely many classes of a
  degree; the degrees are at least `1`, as for every programme of Paper I.
* The configuration `K` of the paper is named `L'` in (2), as `K` names the contraction system and
  `L` the labelled lists.

By hand remain (3) itself, the same weights, which needs Theorem "Weights"(2), by hand at main
c21fa109, so that only its remark is in Lean; the stellar form, through Lemma "The stellar
reading", as for Corollary "Characters of executions"; "the same holds under completeness", for
the requirements and the completions, as in Corollary "Factoring"; and the consequences for the
contextual equivalences on sets, on counts and on weights, `X ≃^H_set X'` for every set of
symbols `H`, `X ≃^H_# X'` under the hypothesis of (2) and `X ≃^H_μ X'` under that of (3), the case
of executions on all the symbols beside contexts free of `H`.

Part (1) is proved in a stronger form than printed: the residuals of executions are the same
along any map over `R_k` whose functor reaches every object up to isomorphism
(`residuals_int_eq_of_essImage`). So (1) holds for presentations with the same labelled lists
that differ at any number of indices at once, in their groups, weights and degrees, as both
receive such a map from the presentation with trivial groups (`Presentation.trivialMap`), and the
maps to `X` and to `X'` need only reach every object up to isomorphism. One index at a time,
differing at finitely many indices, with equal degrees, this already follows from the printed (1);
what is new is
any number of indices at once, any degrees, and any essentially surjective map. The proof goes
through the polynomial of execution: the extension of such a map along a polynomial reaches every
object up to isomorphism, so that the extensions have the same residuals
(`GroupoidPolynomial.residuals_over_eq_of_essImage`), and `Φ` is surjective on objects
(`polyExtToInt_surjective`). The paper's proof of (1) uses Lemma `lem:orbit-stabiliser` (STR-185)
instead: the interactions over `X + W` are those over the presentations with trivial groups.

The proof of (2) is the paper's. The paper identifies `X` with its skeletal presentation and that
with `U + V`, through Lemma "Execution respects equivalence" (STR-037); here the equivalence
from `U + V` to `X` through `P` (`Presentation.splitMap`), and its sum with `W`
(`MapOver.isEquivalence_sum`), are carried to the executions by Lemma "Maps and equivalences"(3)
(`intMap_isEquivalence`), which gives a bijection of the classes of each degree over each
configuration (`GroupoidOver.classesOverEquiv`); the same for `X'`, with the same `V`. The index
`j_0` alone has the same character in `X` and in `X'` by Lemma `lem:cosets` (STR-126) with the
frame `id_L` (`GroupoidOver.characterSeries_oneIndex_eq`), and Corollary "Factoring"(2), with the
context `V + W` (`mk_classesOver_int_sum_congr`), gives the counts of `Int_σ(U + (V + W))`,
carried to `Int_σ((U + V) + W)` along the associativity map in the same way.

The package declarations used are `GroupoidOver` with its field `degree`, `GroupoidOver.Bundled`
with its field `over`, `MapOver` with its field `functor`, `MapOver.id`, `MapOver.comp`, and
`MapOver.Keeps` with its field `degree`, `MapOver.Keeps.id` and `MapOver.Keeps.comp`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `IsGassmannEquivalent` and
`GroupoidOver.classesOver` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.Bundled.sum` (`TranscendentalSyntaxMathlib/Algebra/ContextCounts.lean`);
`GroupoidOver.classesOverEquiv` (`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`);
`MapOver.sum`, `MapOver.sum_keeps`, `MapOver.essImage_sum`, `MapOver.isEquivalence_sum`,
`GroupoidOver.Bundled.sumAssoc` and `GroupoidOver.Bundled.sumAssoc_keeps`
(`TranscendentalSyntaxMathlib/Algebra/MapsOfSums.lean`); `GroupoidOver.residuals`,
`GroupoidOver.residuals_eq_of_essImage` and `GroupoidPolynomial.residuals_over_eq_of_essImage`
(`TranscendentalSyntaxMathlib/Algebra/Residuals.lean`); `GroupoidOver.Bundled.oneIndex`,
`GroupoidOver.oneIndexMap`, `GroupoidOver.essImage_oneIndexMap`,
`GroupoidOver.finite_setOf_degree_oneIndex`, `GroupoidOver.characterSeries_oneIndex_eq` and
`GroupoidOver.natCard_eq_of_isGassmannEquivalent`
(`TranscendentalSyntaxMathlib/Algebra/OneIndexPresentations.lean`); `Presentation` with its fields
`act`, `weight` and `degree`, `Presentation.bundled`, `Presentation.comap`,
`Presentation.splitMap`, `Presentation.splitMap_keeps`, `Presentation.trivial` and
`Presentation.trivialMap` (`TranscendentalSyntaxMathlib/Algebra/Presentations.lean`); `Selection`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `ContractionSystem`,
`ContractionSystem.Natural`, `ContractionSystem.GroupoidOver`, `ContractionSystem.MapOver` and
`Configurations` (`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `int`,
`intMap` and `intMap_keeps` (`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`);
`intMap_isEquivalence` (`TranscendentalSyntaxMathlib/ContractionSystems/MapsAndEquivalences.lean`);
`polyExt`, `polyExtToInt` and `polyExtToInt_surjective`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExecutionPolynomial.lean`); and
`mk_classesOver_int_sum_congr` (`TranscendentalSyntaxMathlib/ContractionSystems/Factoring.lean`).
No core declaration is used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v} {K : ContractionSystem Sym Ty Conf}
  (h2 : K.Natural) (σ : Selection ℕ Ty)

/-! ## Residuals along a map -/

/-- **Residuals of executions along an essentially surjective map**: `Int_σ(Y)` and `Int_σ(Y')`
have the same residuals when a map over `R_k` from `Y` to `Y'` reaches every object up to
isomorphism. -/
theorem residuals_int_eq_of_essImage {Y Y' : GroupoidOver.{u, v, w, w', x, x'} K}
    (φ : MapOver Y Y') (h : ∀ y', φ.functor.essImage y') :
    (int h2 σ Y).over.residuals = (int h2 σ Y').over.residuals := by
  have e (Z : GroupoidOver.{u, v, w, w', x, x'} K) :
      (polyExt h2 σ Z).over.residuals = (int h2 σ Z).over.residuals :=
    GroupoidOver.residuals_eq_of_essImage (polyExtToInt h2 σ Z) fun Γ =>
      ⟨_, ⟨eqToIso (polyExtToInt_surjective (X := Z) Γ).choose_spec⟩⟩
  rw [← e, ← e]
  exact GroupoidPolynomial.residuals_over_eq_of_essImage _ φ h

/-! ## The Gassmann obstruction for sums -/

variable {L : K.Configurations} {G G' : Type x'} [Group G] [Group G'] [Finite G] [Finite G']

/-- **Corollary "The Gassmann obstruction"(1) for the sums of its proof**, in the form of the
contraction systems: `Int_σ((U + V) + W)` and `Int_σ((U' + V) + W)` have the same residuals, for
presentations `U` and `U'` of one index over the same `L`, whatever their groups, weights and
degrees. -/
theorem residuals_int_sum_oneIndex (ρ : G →* Aut L) (ρ' : G' →* Aut L) (w w' : ENNReal)
    (n n' : ℕ) (V W : GroupoidOver.{u, v, w, w', x, x'} K) :
    (int h2 σ (((GroupoidOver.Bundled.oneIndex L ρ w n).sum V).sum W)).over.residuals =
      (int h2 σ (((GroupoidOver.Bundled.oneIndex L ρ' w' n').sum V).sum W)).over.residuals := by
  have key (G₀ : Type x') [Group G₀] [Finite G₀] (ρ₀ : G₀ →* Aut L) (w₀ : ENNReal) (n₀ : ℕ) :
      (int h2 σ (((GroupoidOver.Bundled.oneIndex L (1 : PUnit.{x' + 1} →* Aut L) 0 0).sum
        V).sum W)).over.residuals =
      (int h2 σ (((GroupoidOver.Bundled.oneIndex L ρ₀ w₀ n₀).sum V).sum W)).over.residuals :=
    residuals_int_eq_of_essImage h2 σ
      (Y := ((GroupoidOver.Bundled.oneIndex L (1 : PUnit.{x' + 1} →* Aut L) 0 0).sum V).sum W)
      (Y' := ((GroupoidOver.Bundled.oneIndex L ρ₀ w₀ n₀).sum V).sum W)
      (((GroupoidOver.oneIndexMap L 1 ρ₀ 1 (MonoidHom.comp_one ρ₀) 0 w₀ 0 n₀).sum
        (Contraction.MapOver.id V.over)).sum (Contraction.MapOver.id W.over))
      (Contraction.MapOver.essImage_sum (Contraction.MapOver.essImage_sum
        (GroupoidOver.essImage_oneIndexMap L 1 ρ₀ 1 (MonoidHom.comp_one ρ₀) 0 w₀ 0 n₀)
        fun z => Functor.obj_mem_essImage _ z) fun z => Functor.obj_mem_essImage _ z)
  rw [← key G ρ w n, ← key G' ρ' w' n']

/-- **Corollary "The Gassmann obstruction"(2) for the sums of its proof**, in the form of the
contraction systems: when `ρ(G)` and `ρ'(G')` are Gassmann equivalent in `Aut(L)`,
`Int_σ((U + V) + W)` and `Int_σ((U' + V) + W)` have, in each degree `m` and over each
configuration `L'`, the same number of classes, as a cardinal, for presentations `U` and `U'` of
one index over `L` of one degree `n ≥ 1`, and every `V` and `W` over `R_k` with degrees at least
`1`, finite in each degree or not. -/
theorem mk_classesOver_int_sum_oneIndex_congr (ρ : G →* Aut L) (ρ' : G' →* Aut L)
    (w w' : ENNReal) {n : ℕ} (hn : 1 ≤ n) {V W : GroupoidOver.{u, v, w, w', x, x'} K}
    (hV1 : ∀ y, 1 ≤ V.over.degree y) (hW1 : ∀ y, 1 ≤ W.over.degree y)
    (hG : IsGassmannEquivalent ρ.range ρ'.range) (m : ℕ) (L' : K.Configurations) :
    Cardinal.mk ((int h2 σ (((GroupoidOver.Bundled.oneIndex L ρ w n).sum V).sum W)).over.classesOver
      m L') =
      Cardinal.mk ((int h2 σ (((GroupoidOver.Bundled.oneIndex L ρ' w' n).sum V).sum
        W)).over.classesOver m L') := by
  set U := GroupoidOver.Bundled.oneIndex.{_, _, _, x} L ρ w n
  set U' := GroupoidOver.Bundled.oneIndex.{_, _, _, x} L ρ' w' n
  have := intMap_isEquivalence h2 σ (GroupoidOver.Bundled.sumAssoc U V W)
  have := intMap_isEquivalence h2 σ (GroupoidOver.Bundled.sumAssoc U' V W)
  have e := Cardinal.mk_congr (GroupoidOver.classesOverEquiv
    (intMap (GroupoidOver.Bundled.sumAssoc U V W) h2 σ)
    (intMap_keeps _ h2 σ (GroupoidOver.Bundled.sumAssoc_keeps U V W)).degree m L')
  have e' := Cardinal.mk_congr (GroupoidOver.classesOverEquiv
    (intMap (GroupoidOver.Bundled.sumAssoc U' V W) h2 σ)
    (intMap_keeps _ h2 σ (GroupoidOver.Bundled.sumAssoc_keeps U' V W)).degree m L')
  have hVW : ∀ y, 1 ≤ (V.sum W).over.degree y := by
    rintro (y | y)
    exacts [hV1 y, hW1 y]
  have c := mk_classesOver_int_sum_congr h2 σ (X := U) (X' := U') (W := V.sum W)
    (GroupoidOver.finite_setOf_degree_oneIndex L ρ w n) (fun _ => hn)
    (GroupoidOver.finite_setOf_degree_oneIndex L ρ' w' n) (fun _ => hn) hVW
    (GroupoidOver.characterSeries_oneIndex_eq L ρ ρ' w w' n hG) m L'
  exact e.trans (c.trans e'.symm)

omit [Finite G'] in
/-- **The remark of Corollary "The Gassmann obstruction"(3)**: for faithful actions `ρ` and `ρ'`
with Gassmann equivalent images, the condition `w / |G| = w' / |G'|` on the weights at `j_0`
reads `w = w'`, as `|G| = |G'|` (`GroupoidOver.natCard_eq_of_isGassmannEquivalent`). -/
theorem div_natCard_eq_div_natCard_iff {ρ : G →* Aut L} {ρ' : G' →* Aut L}
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    (h : IsGassmannEquivalent ρ.range ρ'.range) (w w' : ENNReal) :
    w / Nat.card G = w' / Nat.card G' ↔ w = w' := by
  rw [← GroupoidOver.natCard_eq_of_isGassmannEquivalent hρ hρ' h]
  have hc : (Nat.card G : ENNReal) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hc' : (Nat.card G : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_div_iff hc hc' hc hc', ENNReal.mul_right_inj hc hc']

/-! ## The Gassmann obstruction for programmes with presentations -/

section Presentations

variable {J : Type x} {L : J → K.Configurations}

/-- **Corollary "The Gassmann obstruction"(1) for presentations**, in the form of the contraction
systems: `Int_σ(X + W)` and `Int_σ(X' + W)` have the same residuals when presentations `P` and
`P'` with the same labelled lists map to `X` and to `X'` over `R_k` by functors that reach every
object up to isomorphism, whatever the groups, weights and degrees of `P` and `P'`. Both then
receive such a map from the presentation with trivial groups. -/
theorem residuals_int_sum_presentation (P P' : Presentation.{_, _, 0, x, x'} L ENNReal)
    {X X' : GroupoidOver.{u, v, w, w', x, x'} K} (φ : MapOver P.bundled X)
    (hφ : ∀ y, φ.functor.essImage y) (φ' : MapOver P'.bundled X')
    (hφ' : ∀ y, φ'.functor.essImage y) (W : GroupoidOver.{u, v, w, w', x, x'} K) :
    (int h2 σ (X.sum W)).over.residuals = (int h2 σ (X'.sum W)).over.residuals := by
  set T := (Presentation.trivial.{_, _, 0, x, x'} L (fun _ => (0 : ENNReal)) fun _ => 0).bundled
  have key (Q : Presentation.{_, _, 0, x, x'} L ENNReal) (Z : GroupoidOver.{u, v, w, w', x, x'} K)
      (ψ : MapOver Q.bundled Z) (hψ : ∀ y, ψ.functor.essImage y) :
      (int h2 σ (T.sum W)).over.residuals = (int h2 σ (Z.sum W)).over.residuals :=
    residuals_int_eq_of_essImage h2 σ (Y := T.sum W) (Y' := Z.sum W)
      (((Q.trivialMap (fun _ => 0) fun _ => 0).comp ψ).sum (Contraction.MapOver.id W.over))
      (Contraction.MapOver.essImage_sum (fun y => by
          obtain ⟨j, ⟨e⟩⟩ := hψ y
          exact ⟨j, ⟨e⟩⟩)
        fun z => Functor.obj_mem_essImage _ z)
  rw [← key P X φ hφ, ← key P' X' φ' hφ']

/-- **Corollary "The Gassmann obstruction"(2) for presentations**, in the form of the contraction
systems: let `P` and `P'` be presentations with the same labelled lists that differ only at the
index `j_0`, with the same degrees, at least `1`, and the same groups, actions and weights at the
other indices; let `X` and `X'` be equivalent over `R_k` to `P` and to `P'`, keeping weights and
degrees. When `ρ(G)` and `ρ'(G')` are Gassmann equivalent in `Aut(L_{j_0})`, `Int_σ(X + W)` and
`Int_σ(X' + W)` have, in each degree `m` and over each configuration `L'`, the same number of
classes, as a cardinal, for every `W` over `R_k` with degrees at least `1`. -/
theorem mk_classesOver_int_sum_presentation_congr {P P' : Presentation.{_, _, 0, x, x'} L ENNReal}
    (j₀ : J) (hc : P.comap (Subtype.val : {j // j ≠ j₀} → J) = P'.comap Subtype.val)
    (hn : P.degree j₀ = P'.degree j₀) (h1 : ∀ j, 1 ≤ P.degree j)
    (hG : IsGassmannEquivalent (P.act j₀).range (P'.act j₀).range)
    {X X' W : GroupoidOver.{u, v, w, w', x, x'} K} (φ : MapOver P.bundled X)
    [φ.functor.IsEquivalence] (hφ : φ.Keeps) (φ' : MapOver P'.bundled X')
    [φ'.functor.IsEquivalence] (hφ' : φ'.Keeps) (hW1 : ∀ y, 1 ≤ W.over.degree y) (m : ℕ)
    (L' : K.Configurations) :
    Cardinal.mk ((int h2 σ (X.sum W)).over.classesOver m L') =
      Cardinal.mk ((int h2 σ (X'.sum W)).over.classesOver m L') := by
  have e (Q : Presentation.{_, _, 0, x, x'} L ENNReal) (Z : GroupoidOver.{u, v, w, w', x, x'} K)
      (ψ : MapOver Q.bundled Z) [ψ.functor.IsEquivalence] (hψ : ψ.Keeps) :
      Cardinal.mk ((int h2 σ (((GroupoidOver.Bundled.oneIndex.{_, _, _, x} (L j₀) (Q.act j₀)
        (Q.weight j₀) (Q.degree j₀)).sum (Q.comap (Subtype.val : {j // j ≠ j₀} → J)).bundled).sum
        W)).over.classesOver m L') =
      Cardinal.mk ((int h2 σ (Z.sum W)).over.classesOver m L') := by
    let χ : MapOver ((GroupoidOver.Bundled.oneIndex.{_, _, _, x} (L j₀) (Q.act j₀) (Q.weight j₀)
        (Q.degree j₀)).sum (Q.comap (Subtype.val : {j // j ≠ j₀} → J)).bundled) Z :=
      (Q.splitMap j₀).comp ψ
    have : χ.functor.IsEquivalence :=
      inferInstanceAs ((Q.splitMap j₀).functor ⋙ ψ.functor).IsEquivalence
    let χW : MapOver (((GroupoidOver.Bundled.oneIndex.{_, _, _, x} (L j₀) (Q.act j₀)
        (Q.weight j₀) (Q.degree j₀)).sum (Q.comap (Subtype.val : {j // j ≠ j₀} → J)).bundled).sum
        W) (Z.sum W) :=
      χ.sum (Contraction.MapOver.id W.over)
    have : χW.functor.IsEquivalence := Contraction.MapOver.isEquivalence_sum
    have := intMap_isEquivalence h2 σ χW
    exact Cardinal.mk_congr (GroupoidOver.classesOverEquiv (intMap χW h2 σ)
      (intMap_keeps χW h2 σ (Contraction.MapOver.sum_keeps ((Q.splitMap_keeps j₀).comp hψ)
        Contraction.MapOver.Keeps.id)).degree m L')
  have c := mk_classesOver_int_sum_oneIndex_congr h2 σ (P.act j₀) (P'.act j₀) (P.weight j₀)
    (P'.weight j₀) (h1 j₀) (V := (P.comap (Subtype.val : {j // j ≠ j₀} → J)).bundled) (W := W)
    (fun y => h1 (Subtype.val y)) hW1 hG m L'
  have e' := e P' X' φ' hφ'
  rw [← hn, ← hc] at e'
  exact (e P X φ hφ).symm.trans (c.trans e')

end Presentations

end ContractionSystem

end Contraction
