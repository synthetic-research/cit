import TranscendentalSyntaxMathlib.Algebra.CharacterInvariance
import TranscendentalSyntaxMathlib.Algebra.CountsCompose
import TranscendentalSyntaxMathlib.Algebra.FullSubgroupoids

/-!
# Counts beside a context

Paper I (Structure) at main c21fa109, Corollary "Factoring" (STR-128), for a locally finite
polynomial `F` from a groupoid `I` to a groupoid `J`, both with finite hom-sets, in place of the
execution of a programme. Its part (2) says that two groupoids `X` and `X'` over `I` with the
same character have extensions `Ext_F(X + Z)` and `Ext_F(X' + Z)` with the same counts, refined
by degree, for every groupoid `Z` over `I`, finite in each degree or not. Its part (1) is proved
here for one stage, beside a context finite in each degree; the stages are formed in
`TranscendentalSyntaxMathlib/ContractionSystems/Factoring.lean`.

* `full_sum`: the sum of two full functors is full.
* `GroupoidOver.comap`: a groupoid over `B` read along a functor; `GroupoidOver.restrict`: the
  full subgroupoid on the objects with a property `P`, with the functor, weights and degrees of
  the groupoid; for `P` the property of lying in a class of a set `S`, the `W|_S` of the proof of
  the corollary, here `Z|_S`, with finitely many classes when `S` is finite
  (`GroupoidOver.finite_isoClasses_restrict`). `GroupoidOver.Bundled.sum`: the sum of two bundled
  groupoids over `B`.
* `GroupoidOver.finite_setOf_degree_sum`: a sum of groupoids finite in each degree is finite in
  each degree.
* `GroupoidOver.sumComapMap`, `GroupoidOver.sumComapMap_keeps`: the map `X + Z' → X + Z` over `B`
  of a functor `G`, for `Z'` the groupoid `Z` read along `G`, which keeps weights and degrees.
* `GroupoidOver.classMap_mem_classesOver_iff` and `GroupoidOver.image_classMap_classesOver`: a map
  over `B` that keeps degrees carries the classes of degree `n` over `K` onto those whose objects
  lie in the essential image of its functor; `GroupoidOver.encard_classesOver_of_full`: one to one
  when the map is full; `GroupoidOver.encard_classesOver_of_isEquivalence`: an equivalence over `B`
  that keeps degrees keeps their number in `ℕ∞`.
* `GroupoidOver.character_eq_of_characterSeries_eq`: with degrees at least `1`, the series
  `χ_X(K; y)` give the characters `χ_X(n, K; y)` at every `n`, `0` included.
* `GroupoidPolynomial.Extension.mem_essImage_mapFunctor`: an object of an extension whose objects
  at the leaves lie in the essential image of a functor lies in that of its extension.
* `GroupoidPolynomial.Extension.meets`, `finite_meets`, `meets_subset_of_hom` and
  `meets_eq_of_hom`: the classes of the context that an object of `Ext_F(X + Z)` meets, finitely
  many and the same for isomorphic objects.
* `GroupoidPolynomial.restrictMap`, `essImage_map_restrictMap_iff` and
  `encard_classesOver_meets_subset`: the classes of `Ext_F(X + Z|_S)` are, through the extension
  of `X + Z|_S → X + Z`, those of `Ext_F(X + Z)` that meet only classes of `S`;
  `le_encard_classesOver_iff`: a number is at most a count of `Ext_F(X + Z)` exactly when it is at
  most the number of its classes that meet only the classes of some finite set.
* `GroupoidPolynomial.cyclesSeries_congr` and `GroupoidPolynomial.characterSeries_over_congr`:
  **characters compose**, the character of `Ext_F(X)` is determined by that of `X`;
  `characterSeries_over_sum_congr`, the same beside a context finite in each degree, and
  `natCard_classesOver_over_sum_congr`, the counts, finite.
* `GroupoidPolynomial.meets_subset_congr`: for a finite set `S`, the classes of `Ext_F(X + Z)` and
  of `Ext_F(X' + Z)` that meet only classes of `S` are finitely many, and as many.
* `GroupoidPolynomial.encard_classesOver_over_sum_congr`: **Corollary "Factoring"(2)**, abstract
  form, with the counts in `ℕ∞`, which does not tell infinite counts apart; the counts as cardinals
  are in `TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`.

Readings of the paper's text, none of which changes a statement except the second, a departure
that `ContextCardinals.lean` removes:
* `χ_X = χ_{X'}` is the equality of the series `χ_X(K; y)` for every `K` and `y`, the family that
  the paper calls the character of `X`.
* "The same counts, refined by degree" is read here, for every degree `n` and every object `K` of
  `J`, as the equality of the numbers of classes of degree `n` over `K` in `ℕ∞` (Mathlib's
  `Set.encard`). The context may be infinite in each degree, and the counts may then be infinite.
  Paper I's counts are cardinals (Definition "Observations"(2)), and `ℕ∞` does not tell infinite
  cardinals apart, so this form is weaker than the paper's exactly when the counts are infinite;
  `ContextCardinals.lean` proves the counts equal as cardinals, by a bijection of the classes.
* The groupoids over `I` have degrees at least `1`, as in Paper I, and finite hom-sets; the context
  is named `Z`, as `W` names the type of the weights.

The proof of (2) in `ℕ∞` differs from the paper's. The paper counts, for a finite set `S` of
classes of the context, the classes that meet exactly the classes of `S` by inclusion and
exclusion over the subsets of `S`, and sums over the finite sets `S`. Lean compares the counts
through the finite sets only: the classes of `Ext_F(X + Z|_S)` are those of `Ext_F(X + Z)` that
meet only classes of `S` (`encard_classesOver_meets_subset`), as many for `X` as for `X'` by part
(1) for one stage, as `Z|_S` has finitely many classes (`meets_subset_congr`), and a number `m` is
at most the count of `Ext_F(X + Z)` exactly when it is at most that of `Ext_F(X + Z|_S)` for a
finite `S`, since `m` classes meet finitely many classes of `Z` (`le_encard_classesOver_iff`). No
subtraction is needed, but infinite counts are not told apart; for the cardinals,
`ContextCardinals.lean` follows the paper's proof, with a strong induction on `S` in place of its
inclusion and exclusion formula.

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`nonempty_hom_out`, `ValuedGroupoid.classMap`, `ValuedGroupoid.classMap_isoClass` and
`ValuedGroupoid.classMap_injective` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidOver` with its fields `proj`, `weight`, `degree`, `weight_eq_of_hom` and
`degree_eq_of_hom`, `GroupoidOver.Bundled` with its fields `Obj`, `finiteHom` and `over`,
`MapOver` with its fields `functor` and `iso`, and `MapOver.Keeps` with its fields `weight` and
`degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `finite_hom_sum` and
`GroupoidOver.sum` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); `FullSubgroupoid`
and `FullSubgroupoid.incl` (`TranscendentalSyntaxMathlib/Algebra/FullSubgroupoids.lean`);
`GroupoidOver.FramedPair` with its fields `obj` and `degree_obj`, `GroupoidOver.classesOver`,
`GroupoidOver.finite_classesOver`, `GroupoidOver.character`, `GroupoidOver.characterSeries`,
`GroupoidOver.coeff_characterSeries`, `GroupoidOver.character_eq_zero_of_isEmpty` and
`GroupoidOver.natCard_classesOver_eq` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.characterSeries_sum`
(`TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`); `GroupoidPolynomial` with its
fields `Shape` and `leaves`, `GroupoidPolynomial.eq_of_map_id` and
`GroupoidPolynomial.input_map_liftTo_id_comp`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`); `GroupoidPolynomial.Extension`
with its fields `shape`, `obj` and `frame`, its morphisms `GroupoidPolynomial.Extension.Hom` with
their fields `shape`, `obj` and `frame_comp`, `GroupoidPolynomial.Extension.mapFunctor`,
`GroupoidPolynomial.Extension.full_mapFunctor`, `GroupoidPolynomial.Extension.over`,
`GroupoidPolynomial.Extension.map` and `GroupoidPolynomial.Extension.map_keeps`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`);
`GroupoidPolynomial.LocallyFinite` and `GroupoidPolynomial.LocallyFinite.finiteInEachDegree`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`);
`GroupoidPolynomial.Cycles.characterSeries_mk`
(`TranscendentalSyntaxMathlib/Algebra/Holonomy.lean`); `GroupoidPolynomial.cyclesSeries`
(`TranscendentalSyntaxMathlib/Algebra/CycleDecorations.lean`); and
`GroupoidPolynomial.countsCompose` (`TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`). No
core declaration is used.
-/

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' w

namespace Contraction

/-! ## Sums of functors -/

section SumFunctor

variable {A : Type u} [Category.{v} A] {A' : Type u'} [Category.{v'} A'] {C : Type u''}
  [Category.{v''} C] {C' : Type u'''} [Category.{v'''} C']

/-- The sum `F ⊕ G : A ⊕ C ⥤ A' ⊕ C'` of two full functors is full. -/
instance full_sum (F : A ⥤ A') (G : C ⥤ C') [F.Full] [G.Full] : (F.sum G).Full where
  map_surjective {a b} f := by
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨g, hg⟩ := F.map_surjective (ULift.down f)
      exact ⟨ULift.up g, congrArg ULift.up hg⟩
    · exact (hom_inl_inr_false _ _ f).elim
    · exact (hom_inr_inl_false _ _ f).elim
    · obtain ⟨g, hg⟩ := G.map_surjective (ULift.down f)
      exact ⟨ULift.up g, congrArg ULift.up hg⟩

end SumFunctor

/-! ## Groupoids over `B`: restrictions, sums and classes over `K` -/

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w}

section Restrict

variable {Q : Type u'} [Groupoid.{v'} Q] {Q' : Type u''} [Groupoid.{v''} Q']

/-- A groupoid over `B` read along a functor `G : Q' ⥤ Q`: each object of `Q'` lies over the image
under `p` of its image, with the weight and the degree of its image. -/
def comap (Z : GroupoidOver B W Q) (G : Q' ⥤ Q) : GroupoidOver B W Q' where
  proj := G ⋙ Z.proj
  weight q := Z.weight (G.obj q)
  degree q := Z.degree (G.obj q)
  weight_eq_of_hom f := Z.weight_eq_of_hom (G.map f)
  degree_eq_of_hom f := Z.degree_eq_of_hom (G.map f)

/-- **A groupoid over `B` restricted** to the full subgroupoid on the objects with a property `P`,
with the functor, the weights and the degrees of the groupoid. -/
abbrev restrict (Z : GroupoidOver B W Q) (P : Q → Prop) :
    GroupoidOver B W (FullSubgroupoid Q P) :=
  Z.comap (FullSubgroupoid.incl Q P)

/-- A restriction to the objects in the classes of a finite set has finitely many classes. -/
theorem finite_isoClasses_restrict {S : Set (IsoClasses Q)} (hS : S.Finite) :
    (Set.univ : Set (IsoClasses (FullSubgroupoid Q fun q => isoClass q ∈ S))).Finite := by
  refine (hS.preimage
    (ValuedGroupoid.classMap_injective (G := FullSubgroupoid.incl Q _)).injOn).subset ?_
  intro κ _
  exact κ.out.2

end Restrict

/-- **The sum of two bundled groupoids over `B`**: the sum of the groupoids over `B`, whose
hom-sets are finite. -/
noncomputable def Bundled.sum (X X' : Bundled.{u, v, u', v', w} B W) :
    Bundled.{u, v, u', v', w} B W where
  Obj := X.Obj ⊕ X'.Obj
  finiteHom := finite_hom_sum X.Obj X'.Obj
  «over» := X.over.sum X'.over

variable {Y : Type u'} [Groupoid.{v'} Y] {Y' : Type u''} [Groupoid.{v''} Y']

/-- A sum of two groupoids over `B` with finitely many classes of each degree has finitely many
classes of each degree. -/
theorem finite_setOf_degree_sum {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (n : ℕ) :
    {κ : IsoClasses (Y ⊕ Y') | (X.sum X').degree κ.out = n}.Finite := by
  refine (((hX n).image (ValuedGroupoid.classMap (Sum.inl_ Y Y'))).union
    ((hX' n).image (ValuedGroupoid.classMap (Sum.inr_ Y Y')))).subset ?_
  intro κ hκ
  obtain ⟨z, rfl⟩ : ∃ z, isoClass z = κ := ⟨κ.out, isoClass_out κ⟩
  obtain ⟨h⟩ := nonempty_hom_out z
  have hz : (X.sum X').degree z = n := ((X.sum X').degree_eq_of_hom h).trans hκ
  rcases z with y | y
  · obtain ⟨h'⟩ := nonempty_hom_out y
    exact Or.inl ⟨isoClass y, (X.degree_eq_of_hom h').symm.trans hz,
      ValuedGroupoid.classMap_isoClass y⟩
  · obtain ⟨h'⟩ := nonempty_hom_out y
    exact Or.inr ⟨isoClass y, (X'.degree_eq_of_hom h').symm.trans hz,
      ValuedGroupoid.classMap_isoClass y⟩

section Sum

variable {Q : Type u''} [Groupoid.{v''} Q] {Q' : Type u'''} [Groupoid.{v'''} Q']

/-- The map `X + Z' → X + Z` over `B` of a functor `G : Q' ⥤ Q`, for `Z'` the groupoid `Z` read
along `G`: the identity on `X` and `G` on `Z'`. -/
noncomputable def sumComapMap (X : GroupoidOver B W Y) (Z : GroupoidOver B W Q) (G : Q' ⥤ Q) :
    MapOver (X.sum (Z.comap G)) (X.sum Z) where
  functor := (𝟭 Y).sum G
  iso := Functor.sumIsoExt (Iso.refl _) (Iso.refl _)

/-- The map `X + Z' → X + Z` keeps weights and degrees. -/
theorem sumComapMap_keeps (X : GroupoidOver B W Y) (Z : GroupoidOver B W Q) (G : Q' ⥤ Q) :
    (sumComapMap X Z G).Keeps where
  weight a := by rcases a with a | a <;> rfl
  degree a := by rcases a with a | a <;> rfl

end Sum

/-! ### Classes over `K` along a map -/

variable {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}

/-- A map over `B` that keeps degrees carries a class to a class of degree `n` over `K` exactly
when it is one. -/
theorem classMap_mem_classesOver_iff (φ : MapOver X X')
    (hn : ∀ y, X'.degree (φ.functor.obj y) = X.degree y) {n : ℕ} {K : B} (κ : IsoClasses Y) :
    ValuedGroupoid.classMap φ.functor κ ∈ X'.classesOver n K ↔ κ ∈ X.classesOver n K := by
  obtain ⟨h⟩ := nonempty_hom_out (φ.functor.obj κ.out)
  change X'.degree (isoClass (φ.functor.obj κ.out)).out = n ∧
      Nonempty (K ⟶ X'.proj.obj (isoClass (φ.functor.obj κ.out)).out) ↔
    X.degree κ.out = n ∧ Nonempty (K ⟶ X.proj.obj κ.out)
  rw [← X'.degree_eq_of_hom h, hn]
  exact and_congr_right fun _ =>
    ⟨fun ⟨g⟩ => ⟨g ≫ X'.proj.map h ≫ (φ.iso.app κ.out).inv⟩,
      fun ⟨g⟩ => ⟨g ≫ (φ.iso.app κ.out).hom ≫ X'.proj.map (inv h)⟩⟩

/-- **The classes over `K` along a map**: a map over `B` that keeps degrees carries the classes of
degree `n` over `K` onto those whose objects lie in the essential image of its functor. -/
theorem image_classMap_classesOver (φ : MapOver X X')
    (hn : ∀ y, X'.degree (φ.functor.obj y) = X.degree y) (n : ℕ) (K : B) :
    ValuedGroupoid.classMap φ.functor '' X.classesOver n K =
      {κ' | κ' ∈ X'.classesOver n K ∧ φ.functor.essImage κ'.out} := by
  ext κ'
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    refine ⟨(classMap_mem_classesOver_iff φ hn κ).2 hκ, ?_⟩
    obtain ⟨h⟩ := nonempty_hom_out (φ.functor.obj κ.out)
    exact ⟨κ.out, ⟨(asIso h).symm⟩⟩
  · rintro ⟨hκ', y, ⟨i⟩⟩
    have he : ValuedGroupoid.classMap φ.functor (isoClass y) = κ' := by
      rw [ValuedGroupoid.classMap_isoClass, ← isoClass_out κ', isoClass_eq_iff]
      exact ⟨i.hom⟩
    exact ⟨isoClass y, (classMap_mem_classesOver_iff φ hn _).1 (he ▸ hκ'), he⟩

/-- A full map over `B` that keeps degrees: `X` has as many classes of degree `n` over `K` as `X'`
has whose objects lie in the essential image of its functor, finitely many or not. -/
theorem encard_classesOver_of_full (φ : MapOver X X') [φ.functor.Full]
    (hn : ∀ y, X'.degree (φ.functor.obj y) = X.degree y) (n : ℕ) (K : B) :
    (X.classesOver n K).encard =
      {κ' | κ' ∈ X'.classesOver n K ∧ φ.functor.essImage κ'.out}.encard := by
  rw [← image_classMap_classesOver φ hn n K, ValuedGroupoid.classMap_injective.injOn.encard_image]

/-- **An equivalence over `B` that keeps degrees keeps the counts**: `X` and `X'` have as many
classes of degree `n` over `K`, finitely many or not. -/
theorem encard_classesOver_of_isEquivalence (φ : MapOver X X') [φ.functor.IsEquivalence]
    (hn : ∀ y, X'.degree (φ.functor.obj y) = X.degree y) (n : ℕ) (K : B) :
    (X'.classesOver n K).encard = (X.classesOver n K).encard := by
  rw [encard_classesOver_of_full φ hn n K]
  congr 1
  ext κ'
  exact (and_iff_left (Functor.EssSurj.mem_essImage (F := φ.functor) _)).symm

/-- With degrees at least `1`, the series `χ_X(K; y)` give the characters `χ_X(n, K; y)` at every
degree `n`: at `n = 0` both characters are `0`. -/
theorem character_eq_of_characterSeries_eq (h1 : ∀ x, 1 ≤ X.degree x)
    (h1' : ∀ x, 1 ≤ X'.degree x) (h : X.characterSeries = X'.characterSeries) :
    X.character = X'.character := by
  funext n K y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (X.FramedPair 0 K) := ⟨fun a => by simpa [a.degree_obj] using h1 a.obj⟩
    have : IsEmpty (X'.FramedPair 0 K) := ⟨fun a => by simpa [a.degree_obj] using h1' a.obj⟩
    rw [character_eq_zero_of_isEmpty, character_eq_zero_of_isEmpty]
  · have e := congrArg (PowerSeries.coeff n) (congrFun (congrFun h K) y)
    rwa [coeff_characterSeries, coeff_characterSeries, ite_eq_right hn.ne',
      ite_eq_right hn.ne'] at e

end GroupoidOver

/-! ## Extensions -/

namespace GroupoidPolynomial

variable {I : Type u} [Groupoid.{v} I] {J : Type u'} [Groupoid.{v'} J]
  {F : GroupoidPolynomial.{u'', v'', w} I J}

namespace Extension

variable {Y : Type u'''} [Groupoid.{v'''} Y] {Y' : Type*} [Groupoid Y'] {p : Y ⥤ I} {p' : Y' ⥤ I}

/-- An object `(b, (y_s, ω_s)_s)` of `Ext_F(p')` whose objects `y_s` lie in the essential image of
`G` lies in that of `Ext_F(G, a)`: it is the image of `(b, (x_s, a_{x_s}⁻¹ p'(ξ_s)⁻¹ ω_s)_s)` for
chosen isomorphisms `ξ_s : G x_s → y_s`, by `(id_b, ξ)`. -/
theorem mem_essImage_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') (e : F.Extension p')
    (he : ∀ s, G.essImage (e.obj s)) : (mapFunctor F G a).essImage e :=
  ⟨⟨e.shape, fun s => (he s).witness, fun s =>
      e.frame s ≫ p'.map (he s).getIso.inv ≫ Groupoid.inv (a.app (he s).witness)⟩,
    ⟨asIso ⟨𝟙 e.shape, fun s t h =>
      (he s).getIso.hom ≫ eqToHom (congrArg e.obj (F.eq_of_map_id h)),
      fun s t h => by
        obtain rfl : s = t := F.eq_of_map_id h
        dsimp only [mapFunctor]
        simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id, ← p'.map_comp,
          Iso.inv_hom_id, eqToHom_refl, p'.map_id]
        exact (F.input_map_liftTo_id_comp h _).symm⟩⟩⟩

variable {Q : Type*} [Groupoid Q] {p : Y ⊕ Q ⥤ I}

/-- **The classes of `Q` that an object of the extension meets**, for an extension over `Y ⊕ Q`:
the classes of its objects at the leaves that lie in `Q`. -/
def meets (e : F.Extension p) : Set (IsoClasses Q) :=
  ⋃ s, {c | ∃ q, e.obj s = Sum.inr q ∧ isoClass q = c}

/-- An object of the extension meets finitely many classes, as a shape has finitely many leaves.
-/
theorem finite_meets (e : F.Extension p) : e.meets.Finite := by
  refine Set.finite_iUnion fun s => Set.Subsingleton.finite ?_
  rintro c ⟨q, hq, rfl⟩ c' ⟨q', hq', rfl⟩
  rw [hq] at hq'
  rw [Sum.inr_injective hq']

/-- A morphism of the extension carries the classes that an object meets into those that its
target meets: each `ξ_s : y_s → y'_t` stays in `Q`, and keeps the class. -/
theorem meets_subset_of_hom {e e' : F.Extension p} (f : e ⟶ e') : e.meets ⊆ e'.meets := by
  intro c hc
  obtain ⟨s, q, hs, rfl⟩ := Set.mem_iUnion.1 hc
  have g : e.obj s ⟶ e'.obj (F.leaves.map f.shape s) := f.obj s _ rfl
  rw [hs] at g
  obtain ⟨z, hz⟩ : ∃ z, e'.obj (F.leaves.map f.shape s) = z := ⟨_, rfl⟩
  rw [hz] at g
  rcases z with y | q'
  · exact (hom_inr_inl_false _ _ g).elim
  · exact Set.mem_iUnion.2 ⟨_, q', hz, (isoClass_eq_iff.2 ⟨ULift.down g⟩).symm⟩

/-- Isomorphic objects of the extension meet the same classes. -/
theorem meets_eq_of_hom {e e' : F.Extension p} (f : e ⟶ e') : e.meets = e'.meets :=
  (meets_subset_of_hom f).antisymm (meets_subset_of_hom (Groupoid.inv f))

end Extension

variable {W : Type*} [CommMonoid W] {Y : Type u'''} [Groupoid.{v'''} Y] {Y' : Type*}
  [Groupoid Y'] {X : GroupoidOver I W Y} {X' : GroupoidOver I W Y'} {Q : Type*} [Groupoid Q]
  {Z : GroupoidOver I W Q}

/-! ## Restrictions of the context -/

section Context

variable (X Z) in
/-- The map `X + Z|_S → X + Z` over `I`, for the restriction `Z|_S` of `Z` to the objects in the
classes of a set `S`. -/
noncomputable abbrev restrictMap (S : Set (IsoClasses Q)) :
    MapOver (X.sum (Z.restrict fun q => isoClass q ∈ S)) (X.sum Z) :=
  GroupoidOver.sumComapMap X Z (FullSubgroupoid.incl Q fun q => isoClass q ∈ S)

/-- An object of `Ext_F(X + Z)` lies in the essential image of the extension of
`X + Z|_S → X + Z` exactly when it meets only classes of `S`. -/
theorem essImage_map_restrictMap_iff (S : Set (IsoClasses Q))
    (e : F.Extension (X.sum Z).proj) :
    (Extension.map F (restrictMap X Z S)).functor.essImage e ↔ e.meets ⊆ S := by
  constructor
  · rintro ⟨e', ⟨i⟩⟩
    rw [← Extension.meets_eq_of_hom i.hom]
    intro c hc
    obtain ⟨s, q, hs, rfl⟩ := Set.mem_iUnion.1 hc
    change ((𝟭 Y).sum (FullSubgroupoid.incl Q _)).obj (e'.obj s) = Sum.inr q at hs
    obtain ⟨z, hz⟩ : ∃ z, e'.obj s = z := ⟨_, rfl⟩
    rw [hz] at hs
    rcases z with y | q₀
    · exact (Sum.inl_ne_inr hs).elim
    · rw [← Sum.inr_injective hs]
      exact q₀.2
  · intro hS
    refine Extension.mem_essImage_mapFunctor _ _ e fun s => ?_
    obtain ⟨z, hz⟩ : ∃ z, e.obj s = z := ⟨_, rfl⟩
    rw [hz]
    rcases z with y | q
    · exact ⟨Sum.inl y, ⟨Iso.refl _⟩⟩
    · have hq : isoClass q ∈ S := hS (Set.mem_iUnion.2 ⟨s, q, hz, rfl⟩)
      exact ⟨Sum.inr (⟨q, hq⟩ : {q : Q // isoClass q ∈ S}), ⟨Iso.refl _⟩⟩

/-- The classes of degree `n` over `K` of `Ext_F(X + Z|_S)` are as many as those of
`Ext_F(X + Z)` that meet only classes of `S`. -/
theorem encard_classesOver_meets_subset (S : Set (IsoClasses Q)) (n : ℕ) (K : J) :
    ((Extension.over F (X.sum (Z.restrict fun q => isoClass q ∈ S))).classesOver n K).encard =
      {κ | κ ∈ (Extension.over F (X.sum Z)).classesOver n K ∧ κ.out.meets ⊆ S}.encard := by
  have : (restrictMap X Z S).functor.Full := full_sum _ _
  have : (Extension.map F (restrictMap X Z S)).functor.Full :=
    Extension.full_mapFunctor _ _
  rw [GroupoidOver.encard_classesOver_of_full (Extension.map F (restrictMap X Z S))
    (Extension.map_keeps (GroupoidOver.sumComapMap_keeps X Z _)).degree n K]
  congr 1
  ext κ
  exact and_congr_right fun _ => essImage_map_restrictMap_iff S κ.out

/-- A number `m` is at most the count of `Ext_F(X + Z)` in degree `n` over `K` exactly when it is
at most the number of its classes that meet only the classes of some finite set: `m` classes meet
finitely many classes. -/
theorem le_encard_classesOver_iff (m : ℕ) (n : ℕ) (K : J) :
    (m : ℕ∞) ≤ ((Extension.over F (X.sum Z)).classesOver n K).encard ↔
      ∃ S : Set (IsoClasses Q), S.Finite ∧
        (m : ℕ∞) ≤ {κ | κ ∈ (Extension.over F (X.sum Z)).classesOver n K ∧
          κ.out.meets ⊆ S}.encard := by
  constructor
  · intro hm
    obtain ⟨T, hT, hTm⟩ := Set.exists_subset_encard_eq hm
    have hTf : T.Finite := Set.finite_of_encard_eq_coe hTm
    refine ⟨⋃ κ ∈ T, κ.out.meets, hTf.biUnion fun κ _ => Extension.finite_meets κ.out, ?_⟩
    rw [← hTm]
    exact Set.encard_le_encard fun κ hκ =>
      ⟨hT hκ, Set.subset_biUnion_of_mem (u := fun κ => Extension.meets κ.out) hκ⟩
  · rintro ⟨S, -, hS⟩
    exact hS.trans (Set.encard_le_encard fun κ hκ => hκ.1)

end Context

/-! ## Characters compose -/

omit [CommMonoid W] in
/-- The series `∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})` of an automorphism `β` of a shape
involves `X` only through its character. -/
theorem cyclesSeries_congr (h : X.characterSeries = X'.characterSeries) {b : F.Shape}
    (β : b ⟶ b) : cyclesSeries X β = cyclesSeries X' β := by
  unfold cyclesSeries
  refine finprod_congr fun γ => ?_
  induction γ using Quotient.inductionOn with
  | h s => rw [Cycles.characterSeries_mk, Cycles.characterSeries_mk, h]

variable [∀ K K' : I, Finite (K ⟶ K')] [∀ K K' : J, Finite (K ⟶ K')]

/-- **Characters compose**: for a locally finite polynomial `F`, two groupoids over `I` with
degrees at least `1`, finitely many classes of each degree and the same character have extensions
with the same character, by the identity of Theorem "Counts compose", whose right side reads `X`
only through its character. -/
theorem characterSeries_over_congr (hF : F.LocallyFinite) [∀ x : Y, Finite (x ⟶ x)]
    [∀ x : Y', Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.degree x) (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.degree x) (h : X.characterSeries = X'.characterSeries) :
    (Extension.over F X).characterSeries = (Extension.over F X').characterSeries := by
  funext K y
  ext d
  have e := ((countsCompose F X hF hX h1 (fun κ => κ.out) isoClass_out).2 K y d).2
  have e' := ((countsCompose F X' hF hX' h1' (fun κ => κ.out) isoClass_out).2 K y d).2
  simp only [cyclesSeries_congr h] at e
  exact_mod_cast e.trans e'.symm

/-- **Characters compose beside a context** finite in each degree: `Ext_F(X + Z)` and
`Ext_F(X' + Z)` have the same character when `X` and `X'` have, as characters are additive. -/
theorem characterSeries_over_sum_congr (hF : F.LocallyFinite) [∀ x x' : Y, Finite (x ⟶ x')]
    [∀ x x' : Y', Finite (x ⟶ x')] [∀ q q' : Q, Finite (q ⟶ q')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (h1' : ∀ x, 1 ≤ X'.degree x)
    (hZ : ∀ n, {κ : IsoClasses Q | Z.degree κ.out = n}.Finite) (hZ1 : ∀ q, 1 ≤ Z.degree q)
    (h : X.characterSeries = X'.characterSeries) :
    (Extension.over F (X.sum Z)).characterSeries =
      (Extension.over F (X'.sum Z)).characterSeries := by
  refine characterSeries_over_congr hF (GroupoidOver.finite_setOf_degree_sum hX hZ) ?_
    (GroupoidOver.finite_setOf_degree_sum hX' hZ) ?_ ?_
  · rintro (x | q)
    exacts [h1 x, hZ1 q]
  · rintro (x | q)
    exacts [h1' x, hZ1 q]
  · funext K y
    rw [GroupoidOver.characterSeries_sum hX hZ, GroupoidOver.characterSeries_sum hX' hZ, h]

/-- **The counts beside a context** finite in each degree: `Ext_F(X + Z)` and `Ext_F(X' + Z)` have
as many classes of degree `n` over `K`, finitely many, when `X` and `X'` have the same
character; the proof counts them by Burnside's lemma, `(1/|Aut(K)|) ∑_{y ∈ Aut(K)} χ(n, K; y)`.
-/
theorem natCard_classesOver_over_sum_congr (hF : F.LocallyFinite) [∀ x x' : Y, Finite (x ⟶ x')]
    [∀ x x' : Y', Finite (x ⟶ x')] [∀ q q' : Q, Finite (q ⟶ q')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (h1' : ∀ x, 1 ≤ X'.degree x)
    (hZ : ∀ n, {κ : IsoClasses Q | Z.degree κ.out = n}.Finite) (hZ1 : ∀ q, 1 ≤ Z.degree q)
    (h : X.characterSeries = X'.characterSeries) (n : ℕ) (K : J) :
    ((Extension.over F (X.sum Z)).classesOver n K).Finite ∧
      ((Extension.over F (X'.sum Z)).classesOver n K).Finite ∧
      Nat.card ((Extension.over F (X.sum Z)).classesOver n K) =
        Nat.card ((Extension.over F (X'.sum Z)).classesOver n K) := by
  have hs1 : ∀ x : Y ⊕ Q, 1 ≤ (X.sum Z).degree x := by
    rintro (x | q)
    exacts [h1 x, hZ1 q]
  have hs1' : ∀ x : Y' ⊕ Q, 1 ≤ (X'.sum Z).degree x := by
    rintro (x | q)
    exacts [h1' x, hZ1 q]
  obtain ⟨-, hE, hE1⟩ := hF.finiteInEachDegree (X.sum Z)
    (GroupoidOver.finite_setOf_degree_sum hX hZ) hs1
  obtain ⟨-, hE', hE1'⟩ := hF.finiteInEachDegree (X'.sum Z)
    (GroupoidOver.finite_setOf_degree_sum hX' hZ) hs1'
  have hc := GroupoidOver.character_eq_of_characterSeries_eq hE1 hE1'
    (characterSeries_over_sum_congr hF hX h1 hX' h1' hZ hZ1 h)
  refine ⟨GroupoidOver.finite_classesOver _ (hE n), GroupoidOver.finite_classesOver _ (hE' n), ?_⟩
  have e := GroupoidOver.natCard_classesOver_eq (Extension.over F (X.sum Z)) (K := K) (hE n)
  have e' := GroupoidOver.natCard_classesOver_eq (Extension.over F (X'.sum Z)) (K := K) (hE' n)
  rw [hc] at e
  exact_mod_cast e.trans e'.symm

/-! ## Counts beside any context -/

/-- **The classes that meet only a finite set of classes of the context**: for a finite set `S`,
`Ext_F(X + Z)` and `Ext_F(X' + Z)` have finitely many classes of degree `n` over `K` that meet only
classes of `S`, and as many, by part (1) for one stage beside `Z|_S`. -/
theorem meets_subset_congr (hF : F.LocallyFinite) [∀ x x' : Y, Finite (x ⟶ x')]
    [∀ x x' : Y', Finite (x ⟶ x')] [∀ q q' : Q, Finite (q ⟶ q')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (h1' : ∀ x, 1 ≤ X'.degree x)
    (hZ1 : ∀ q, 1 ≤ Z.degree q) (h : X.characterSeries = X'.characterSeries) (n : ℕ) (K : J)
    {S : Set (IsoClasses Q)} (hS : S.Finite) :
    {κ | κ ∈ (Extension.over F (X.sum Z)).classesOver n K ∧ κ.out.meets ⊆ S}.Finite ∧
      {κ | κ ∈ (Extension.over F (X'.sum Z)).classesOver n K ∧ κ.out.meets ⊆ S}.Finite ∧
      {κ | κ ∈ (Extension.over F (X.sum Z)).classesOver n K ∧ κ.out.meets ⊆ S}.encard =
        {κ | κ ∈ (Extension.over F (X'.sum Z)).classesOver n K ∧ κ.out.meets ⊆ S}.encard := by
  rw [← Set.encard_lt_top_iff, ← Set.encard_lt_top_iff, ← encard_classesOver_meets_subset,
    ← encard_classesOver_meets_subset]
  have hR : ∀ d, {κ : IsoClasses (FullSubgroupoid Q fun q => isoClass q ∈ S) |
      (Z.restrict fun q => isoClass q ∈ S).degree κ.out = d}.Finite := fun d =>
    (GroupoidOver.finite_isoClasses_restrict hS).subset (Set.subset_univ _)
  obtain ⟨hf, hf', hc⟩ := natCard_classesOver_over_sum_congr (Z := Z.restrict _) hF hX h1 hX'
    h1' hR (fun q => hZ1 q.1) h n K
  refine ⟨hf.encard_lt_top, hf'.encard_lt_top, ?_⟩
  rw [← hf.cast_ncard_eq, ← hf'.cast_ncard_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hc]

/-- **Corollary "Factoring"(2)**, abstract form: for a locally finite polynomial `F` and two
groupoids `X` and `X'` over `I` with degrees at least `1`, finitely many classes of each degree
and the same character, `Ext_F(X + Z)` and `Ext_F(X' + Z)` have, in each degree `n` and over each
`K`, the same number of classes, for every groupoid `Z` over `I` with degrees at least `1`, finite
in each degree or not; the numbers are read in `ℕ∞`, which does not tell infinite counts apart
(for the cardinals, `nonempty_equiv_classesOver_over_sum` in `ContextCardinals.lean`). -/
theorem encard_classesOver_over_sum_congr (hF : F.LocallyFinite) [∀ x x' : Y, Finite (x ⟶ x')]
    [∀ x x' : Y', Finite (x ⟶ x')] [∀ q q' : Q, Finite (q ⟶ q')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (hX' : ∀ n, {κ : IsoClasses Y' | X'.degree κ.out = n}.Finite) (h1' : ∀ x, 1 ≤ X'.degree x)
    (hZ1 : ∀ q, 1 ≤ Z.degree q) (h : X.characterSeries = X'.characterSeries) (n : ℕ) (K : J) :
    ((Extension.over F (X.sum Z)).classesOver n K).encard =
      ((Extension.over F (X'.sum Z)).classesOver n K).encard := by
  have key (S : Set (IsoClasses Q)) (hS : S.Finite) :=
    (meets_subset_congr hF hX h1 hX' h1' hZ1 h n K hS).2.2
  refine ENat.eq_of_forall_natCast_le_iff fun m => ?_
  rw [le_encard_classesOver_iff, le_encard_classesOver_iff]
  exact exists_congr fun S => and_congr_right fun hS => by rw [key S hS]

end GroupoidPolynomial

end Contraction
