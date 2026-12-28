import Mathlib.Algebra.Group.Action.Sum
import TranscendentalSyntaxMathlib.Algebra.Characters
import TranscendentalSyntaxMathlib.Algebra.GroupoidSums

/-!
# Invariance and sums of characters

Paper I (Structure) at main c21fa109, the appendix "Invariance and sums" of the proofs for
Section "What a context can see": Lemma `lem:character-invariance` (STR-190), for groupoids `X`
and `X'` over any groupoid `B`, with the characters of Definition "Framed fibres and characters"
(STR-125).

* `fixedBySumEquiv`: the points of `α ⊕ β` that `g` fixes are those of `α` and those of `β`.
* `FramedPair.mapOver`, `framedFibreMap`, `framedFibreMap_mk` and `framedFibreMap_smul`: a map
  `(G, a)` over `B` that keeps degrees sends the class of `(x, ψ)` in `F_X(n, K)` to the class of
  `(G x, a_x ψ)` in `F_{X'}(n, K)`, well defined by the naturality of `a`, and this map commutes
  with the actions of `Aut(K)`. `framedFibreMap_injective`: it is injective when `G` is full;
  `framedFibreMap_surjective`: it is onto when `G` is essentially surjective.
* `framedFibreEquivOfMapOver`, `character_eq_of_isEquivalence` and
  `characterSeries_eq_of_isEquivalence`: **part (1) of the lemma**: an equivalence over `B` that
  keeps degrees gives a bijection of the framed fibres that commutes with the actions, so
  `χ_X = χ_{X'}`, for the numbers `χ_X(n, K; y)` and for the series `χ_X(K; y)`.
* `inlOver`, `inrOver`, `degree_inlOver`, `degree_inrOver`, `framedFibreSumMap`,
  `framedFibreSumMap_smul` and `framedFibreSumEquiv`: the inclusions of `X` and of `X'` in
  `X + X'` are maps over `B` that keep degrees, and the framed fibre of `X + X'` is the disjoint
  union of those of `X` and of `X'`, with the same actions.
* `character_sum` and `characterSeries_sum`: **part (2) of the lemma**, `χ_{X + X'} = χ_X + χ_{X'}`,
  for the numbers and for the series.

Conventions are those of `TranscendentalSyntaxMathlib/Algebra/Characters.lean`: composition is
diagrammatic, so the paper's `a_x ψ` is `ψ ≫ F.iso.hom.app x`.

Readings of the paper's statement:
* Paper I's groupoid `ℛ` of labelled lists (`LabelledLists` in Lean) is read as any groupoid `B`,
  with finite hom-sets for part (2); the lemma at `ℛ`, with programmes, is stated in
  `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledCharacterInvariance.lean`.
* "An equivalence `(G, a) : X → X'` over `ℛ` that keeps degrees" is read as a map over `B`
  (`MapOver`: a functor `G` with a natural isomorphism `a : p_X ≅ G ⋙ p_{X'}`) whose functor is an
  equivalence and that keeps degrees. Definition "Equivalence over `ℛ`" also asks that `G` keep
  weights and that the requirements be equal; part (1) uses neither and holds without them.
* `χ_X = χ_{X'}` is read as the equality of the functions `(n, K, y) ↦ χ_X(n, K; y)`, and of the
  functions `(K, y) ↦ χ_X(K; y)`.
* Part (1) holds without finiteness. Part (2) is read with finitely many classes of degree `n` in
  `X` and in `X'` for the numbers, and of each degree for the series, with the finite hom-sets of
  `B`: this is "finite in each degree", without finite hom-sets in `X` and `X'`. The characters
  are natural numbers, and the identities hold in `ℕ`.
* The lemma's second groupoid `W` is `X'` here, since `W` names the type of the weights.

The proof is the paper's.

The package declarations used are `GroupoidOver.FramedFibre` with `FramedFibre.mk`,
`FramedFibre.mk_eq_mk`, `FramedFibre.ind` and `FramedFibre.smul_mk`, `GroupoidOver.FramedPair`
with its fields `obj`, `degree_obj` and `frame`, `GroupoidOver.character`,
`GroupoidOver.characterSeries`, `GroupoidOver.coeff_characterSeries`,
`GroupoidOver.finite_framedFibre` and `fixedByEquiv`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); `IsoClasses`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver.sum`,
`fullyFaithfulSumInl` and `fullyFaithfulSumInr`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); and `GroupoidOver` with its fields
`proj`, `degree` and `degree_eq_of_hom`, and `MapOver` with its fields `functor` and `iso`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory MulAction

universe u v u' v' u'' v'' w

/-- The elements of `α ⊕ β` that `g` fixes are those of `α` and those of `β`. -/
def fixedBySumEquiv {G α β : Type*} [Monoid G] [MulAction G α] [MulAction G β] (g : G) :
    fixedBy (α ⊕ β) g ≃ fixedBy α g ⊕ fixedBy β g :=
  Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight fun a => by simp [mem_fixedBy])
    (Equiv.subtypeEquivRight fun b => by simp [mem_fixedBy]))

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y'] {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}
  {n : ℕ} {K : B}

/-! ### The map of framed fibres of a map over `B` -/

section MapOver

variable (F : MapOver X X') (hF : ∀ x, X'.degree (F.functor.obj x) = X.degree x)

/-- The framed pair `(G x, a_x ψ)` of a map `(G, a)` over `B` that keeps degrees, in diagrammatic
order `ψ ≫ a_x`. -/
def FramedPair.mapOver (p : X.FramedPair n K) : X'.FramedPair n K :=
  ⟨F.functor.obj p.obj, (hF p.obj).trans p.degree_obj, p.frame ≫ F.iso.hom.app p.obj⟩

/-- The map `[(x, ψ)] ↦ [(G x, a_x ψ)]` of the framed fibres of a map `(G, a)` over `B` that keeps
degrees, well defined by the naturality of `a`. -/
def framedFibreMap : X.FramedFibre n K → X'.FramedFibre n K :=
  Quotient.map (FramedPair.mapOver F hF) fun p p' hr => by
    obtain ⟨h, e⟩ := hr
    refine ⟨F.functor.map h, ?_⟩
    change p'.frame ≫ F.iso.hom.app p'.obj =
      (p.frame ≫ F.iso.hom.app p.obj) ≫ X'.proj.map (F.functor.map h)
    rw [e, Category.assoc, Category.assoc, F.iso.hom.naturality h]
    rfl

/-- `framedFibreMap` sends the class of `(x, ψ)` to that of `(G x, a_x ψ)`. -/
theorem framedFibreMap_mk (p : X.FramedPair n K) :
    framedFibreMap F hF (FramedFibre.mk p) = FramedFibre.mk (p.mapOver F hF) :=
  rfl

/-- `framedFibreMap` carries the action of `Aut(K)` on `F_X(n, K)` to that on `F_{X'}(n, K)`. -/
theorem framedFibreMap_smul (y : Aut K) (f : X.FramedFibre n K) :
    framedFibreMap F hF (y • f) = y • framedFibreMap F hF f := by
  induction f using FramedFibre.ind with
  | h p =>
    rw [FramedFibre.smul_mk, framedFibreMap_mk, framedFibreMap_mk, FramedFibre.smul_mk,
      FramedFibre.mk_eq_mk]
    exact ⟨𝟙 _, by simp [FramedPair.mapOver]⟩

/-- `framedFibreMap` is injective when `G` is full: if `a_{x'} ψ' = p'(k) a_x ψ` for a morphism
`k : G x ⟶ G x'`, then `k = G h` and `ψ' = p(h) ψ`. -/
theorem framedFibreMap_injective [F.functor.Full] :
    Function.Injective (framedFibreMap (n := n) (K := K) F hF) := by
  intro f f'
  induction f using FramedFibre.ind with | h p => ?_
  induction f' using FramedFibre.ind with | h p' => ?_
  rw [framedFibreMap_mk, framedFibreMap_mk, FramedFibre.mk_eq_mk, FramedFibre.mk_eq_mk]
  rintro ⟨k, e⟩
  change F.functor.obj p.obj ⟶ F.functor.obj p'.obj at k
  refine ⟨F.functor.preimage k, ?_⟩
  rw [← cancel_mono (F.iso.hom.app p'.obj), Category.assoc, F.iso.hom.naturality,
    Functor.comp_map, F.functor.map_preimage]
  simpa [FramedPair.mapOver] using e

/-- `framedFibreMap` is onto when `G` is essentially surjective: a pair `(x'', ψ'')` with an
isomorphism `e : G x ⟶ x''` lies in the class of the image of `(x, a_x⁻¹ p'(e)⁻¹ ψ'')`. -/
theorem framedFibreMap_surjective [F.functor.EssSurj] :
    Function.Surjective (framedFibreMap (n := n) (K := K) F hF) := by
  intro f
  induction f using FramedFibre.ind with | h p => ?_
  let e := F.functor.objObjPreimageIso p.obj
  refine ⟨FramedFibre.mk ⟨F.functor.objPreimage p.obj,
    (hF _).symm.trans ((X'.degree_eq_of_hom e.hom).symm.trans p.degree_obj),
    p.frame ≫ X'.proj.map e.inv ≫ F.iso.inv.app _⟩, ?_⟩
  rw [framedFibreMap_mk, FramedFibre.mk_eq_mk]
  exact ⟨e.hom, by simp [FramedPair.mapOver]⟩

include hF in
/-- **The framed fibres of equivalent groupoids**: an equivalence `(G, a)` over `B` that keeps
degrees gives the bijection `[(x, ψ)] ↦ [(G x, a_x ψ)]` from `F_X(n, K)` onto `F_{X'}(n, K)`. -/
noncomputable def framedFibreEquivOfMapOver [F.functor.IsEquivalence] :
    X.FramedFibre n K ≃ X'.FramedFibre n K :=
  Equiv.ofBijective _ ⟨framedFibreMap_injective F hF, framedFibreMap_surjective F hF⟩

include hF in
/-- **Invariance of characters** (Lemma `lem:character-invariance`(1), STR-190): an equivalence
over `B` that keeps degrees gives `χ_X(n, K; y) = χ_{X'}(n, K; y)` for all `n`, `K` and `y`. -/
theorem character_eq_of_isEquivalence [F.functor.IsEquivalence] :
    X.character = X'.character := by
  funext n K y
  exact Nat.card_congr (fixedByEquiv (framedFibreEquivOfMapOver F hF) id
    (framedFibreMap_smul F hF) y)

include hF in
/-- **Invariance of characters** (Lemma `lem:character-invariance`(1), STR-190), for the series:
`χ_X(K; y) = χ_{X'}(K; y)` for all `K` and `y`. -/
theorem characterSeries_eq_of_isEquivalence [F.functor.IsEquivalence] :
    X.characterSeries = X'.characterSeries := by
  funext K y
  simp only [characterSeries, character_eq_of_isEquivalence F hF]

end MapOver

/-! ### Sums -/

variable (X X') in
/-- The inclusion `(inl, id)` of `X` in `X + X'`, a map over `B`. -/
noncomputable def inlOver : MapOver X (X.sum X') where
  functor := Sum.inl_ Y Y'
  iso := (Functor.inlCompSum' X.proj X'.proj).symm

variable (X X') in
/-- The inclusion `(inr, id)` of `X'` in `X + X'`, a map over `B`. -/
noncomputable def inrOver : MapOver X' (X.sum X') where
  functor := Sum.inr_ Y Y'
  iso := (Functor.inrCompSum' X.proj X'.proj).symm

variable (X X') in
/-- The inclusion of `X` in `X + X'` keeps degrees. -/
theorem degree_inlOver (x : Y) : (X.sum X').degree ((inlOver X X').functor.obj x) = X.degree x :=
  rfl

variable (X X') in
/-- The inclusion of `X'` in `X + X'` keeps degrees. -/
theorem degree_inrOver (x : Y') :
    (X.sum X').degree ((inrOver X X').functor.obj x) = X'.degree x :=
  rfl

/-- The framed fibres of `X` and of `X'` give that of `X + X'`, by the two inclusions. -/
noncomputable def framedFibreSumMap :
    X.FramedFibre n K ⊕ X'.FramedFibre n K → (X.sum X').FramedFibre n K :=
  Sum.elim (framedFibreMap (inlOver X X') (degree_inlOver X X'))
    (framedFibreMap (inrOver X X') (degree_inrOver X X'))

/-- `framedFibreSumMap` carries the actions of `Aut(K)` to that on `F_{X + X'}(n, K)`. -/
theorem framedFibreSumMap_smul (y : Aut K) (s : X.FramedFibre n K ⊕ X'.FramedFibre n K) :
    framedFibreSumMap (y • s) = y • framedFibreSumMap s := by
  rcases s with f | f
  · exact framedFibreMap_smul _ _ y f
  · exact framedFibreMap_smul _ _ y f

/-- **The framed fibre of a sum** is the disjoint union of the framed fibres of the summands, with
the same actions (`framedFibreSumMap_smul`). -/
noncomputable def framedFibreSumEquiv :
    X.FramedFibre n K ⊕ X'.FramedFibre n K ≃ (X.sum X').FramedFibre n K := by
  haveI : (inlOver X X').functor.Full := (fullyFaithfulSumInl Y Y').full
  haveI : (inrOver X X').functor.Full := (fullyFaithfulSumInr Y Y').full
  refine Equiv.ofBijective framedFibreSumMap ⟨Function.Injective.sumElim
    (framedFibreMap_injective _ _) (framedFibreMap_injective _ _) fun f f' => ?_, fun f => ?_⟩
  · induction f using FramedFibre.ind with | h p => ?_
    induction f' using FramedFibre.ind with | h p' => ?_
    intro h
    obtain ⟨k, -⟩ := FramedFibre.mk_eq_mk.1 h
    exact hom_inl_inr_false Y Y' k
  · induction f using FramedFibre.ind with | h p => ?_
    obtain ⟨s | s, hs, ψ⟩ := p
    · refine ⟨.inl (FramedFibre.mk ⟨s, hs, ψ⟩), FramedFibre.mk_eq_mk.2 ⟨𝟙 _, ?_⟩⟩
      change ψ = (ψ ≫ 𝟙 _) ≫ (X.sum X').proj.map (𝟙 _)
      simp
    · refine ⟨.inr (FramedFibre.mk ⟨s, hs, ψ⟩), FramedFibre.mk_eq_mk.2 ⟨𝟙 _, ?_⟩⟩
      change ψ = (ψ ≫ 𝟙 _) ≫ (X.sum X').proj.map (𝟙 _)
      simp

/-- **Characters of a sum** (Lemma `lem:character-invariance`(2), STR-190): when `B` has finite
hom-sets and `X` and `X'` have finitely many classes of degree `n`,
`χ_{X + X'}(n, K; y) = χ_X(n, K; y) + χ_{X'}(n, K; y)`. -/
theorem character_sum [∀ K K' : B, Finite (K ⟶ K')]
    (hX : {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (hX' : {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (y : Aut K) :
    (X.sum X').character n K y = X.character n K y + X'.character n K y := by
  have := X.finite_framedFibre (K := K) hX
  have := X'.finite_framedFibre (K := K) hX'
  calc (X.sum X').character n K y =
        Nat.card (fixedBy (X.FramedFibre n K ⊕ X'.FramedFibre n K) y) :=
      (Nat.card_congr (fixedByEquiv framedFibreSumEquiv id framedFibreSumMap_smul y)).symm
    _ = X.character n K y + X'.character n K y := by
      rw [Nat.card_congr (fixedBySumEquiv y), Nat.card_sum]
      rfl

/-- **Characters of a sum** (Lemma `lem:character-invariance`(2), STR-190), for the series: when
`B` has finite hom-sets and `X` and `X'` have finitely many classes of each degree,
`χ_{X + X'}(K; y) = χ_X(K; y) + χ_{X'}(K; y)`. -/
theorem characterSeries_sum [∀ K K' : B, Finite (K ⟶ K')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (K : B) (y : Aut K) :
    (X.sum X').characterSeries K y = X.characterSeries K y + X'.characterSeries K y := by
  ext n
  rw [map_add, coeff_characterSeries, coeff_characterSeries, coeff_characterSeries]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, add_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, character_sum (hX n) (hX' n) y]

end GroupoidOver

end Contraction
