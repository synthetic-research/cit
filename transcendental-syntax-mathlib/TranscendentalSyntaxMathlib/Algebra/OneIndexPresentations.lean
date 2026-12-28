import TranscendentalSyntaxMathlib.Algebra.Characters

/-!
# Presentations of one index

Paper I (Structure) at main c21fa109, Definition "Presentations" (STR-022) for one index, as the
proof of Corollary "The Gassmann obstruction" (STR-130) uses it: the presentation of the index
`j_0` alone, with the labelled list `L`, a finite group `G` acting on `L` through
`ρ : G → Aut(L)`, the weight `w` and the degree `n`, over any groupoid `B` in place of `R_c`.

* `OneIndex G`: the one object, whose automorphisms are the elements of `G`; `OneIndex.proj L ρ`,
  the functor to `B`, `g ↦ ρ(g)`.
* `GroupoidOver.oneIndex L ρ w n`: **the presentation of one index** as a groupoid over `B`;
  `GroupoidOver.Bundled.oneIndex`, bundled with its finite hom-sets when `G` is finite.
* `GroupoidOver.framedImage_oneIndexPair`: the framed image of its group, for the frame `id_L`
  (`GroupoidOver.oneIndexPair`), is `ρ(G)`.
* `GroupoidOver.character_oneIndex_eq_iff`: **two presentations of one index over `L`, of one
  degree, have the same character exactly when `ρ(G)` and `ρ'(G')` are Gassmann equivalent in
  `Aut(L)`**, the claim on one class of the paragraph after Lemma `lem:cosets` (STR-126), for
  these groupoids, through `character_eq_iff_isGassmannEquivalent_of_oneClass`;
  `GroupoidOver.characterSeries_oneIndex_eq`, the same character series.
* `GroupoidOver.finite_setOf_degree_oneIndex`: it is finite in each degree.
* `GroupoidOver.oneIndexMap`: the map over `B` between presentations of one index over `L` of a
  homomorphism `φ : G → G'` with `ρ' ∘ φ = ρ`, the identity on the object and on `L`, whatever the
  weights and the degrees; its functor reaches the one object (`GroupoidOver.essImage_oneIndexMap`).
* `GroupoidOver.natCard_eq_of_isGassmannEquivalent`: for faithful actions with Gassmann
  equivalent images, `|G| = |G'|`, the order part of the remark of Corollary "The Gassmann
  obstruction"(3), whose weight part is in
  `TranscendentalSyntaxMathlib/ContractionSystems/GassmannObstruction.lean`.

Readings of the paper's text, none of which changes a statement: `R_c` is read as any groupoid
`B`, with finite hom-sets where characters are compared, and the labelled list `L` as an object of
`B`; the homomorphism `p_{j_0} : G → Aut(L)` is `ρ`, not necessarily injective, as in the paper.
Composition in Lean is diagrammatic and Mathlib multiplies automorphisms as functions compose, so
`g ≫ h` is `h * g` in `G`, and `p(g ≫ h) = ρ(g) ≫ ρ(h)` is `ρ(h * g)`.

The package declarations used are `GroupoidOver` with its fields `proj`, `weight`, `degree`,
`weight_eq_of_hom` and `degree_eq_of_hom`, `GroupoidOver.Bundled` with its fields `Obj` and
`over`, and `MapOver` with its fields `functor` and `iso`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `IsoClasses`, `isoClass` and
`isoClass_out` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); and
`IsGassmannEquivalent`, `IsGassmannEquivalent.natCard_eq`, `GroupoidOver.FramedPair` with its
fields `obj` and `frame`, `GroupoidOver.framedImage`, `GroupoidOver.mem_framedImage_iff`,
`GroupoidOver.character`, `GroupoidOver.characterSeries`, `GroupoidOver.coeff_characterSeries`
and `GroupoidOver.character_eq_iff_isGassmannEquivalent_of_oneClass`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v w x x'

namespace Contraction

/-- **The object of the presentation of one index** with the group `G`: one object, whose
automorphisms are the elements of `G`. -/
def OneIndex (_G : Type x') : Type x := PUnit

namespace OneIndex

variable (G : Type x') [Group G]

/-- The one object. -/
def star : OneIndex.{x} G := PUnit.unit

/-- The groupoid with one object and the elements of `G` as automorphisms: `g ≫ h := h * g`, so
that `g ↦ ρ(g)` is a functor for Mathlib's multiplication of automorphisms. -/
instance instGroupoid : Groupoid.{x'} (OneIndex.{x} G) where
  Hom _ _ := G
  id _ := 1
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm
  inv f := f⁻¹
  inv_comp f := mul_inv_cancel f
  comp_inv f := inv_mul_cancel f

/-- The hom-sets are finite when `G` is. -/
instance instFiniteHom [Finite G] (a b : OneIndex.{x} G) : Finite (a ⟶ b) :=
  inferInstanceAs (Finite G)

/-- There is one object. -/
instance instUnique : Unique (OneIndex.{x} G) := inferInstanceAs (Unique PUnit)

variable {G} {B : Type u} [Groupoid.{v} B]

/-- **The functor of the presentation of one index**: the object goes to `L`, and `g` to
`ρ(g)`. -/
def proj (L : B) (ρ : G →* Aut L) : OneIndex.{x} G ⥤ B where
  obj _ := L
  map g := (ρ g).asIso.hom
  map_id _ := by
    change (ρ 1).asIso.hom = 𝟙 L
    rw [map_one]
    rfl
  map_comp f g := by
    change (ρ (g * f)).asIso.hom = (ρ f).asIso.hom ≫ (ρ g).asIso.hom
    rw [map_mul]
    rfl

end OneIndex

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {G : Type x'} [Group G] {G' : Type x'}
  [Group G']

/-! ## The presentation of one index -/

/-- **The presentation of one index**: one object over `L`, whose automorphisms are the elements
of `G`, acting on `L` through `ρ`, with the weight `w` and the degree `n`. -/
def oneIndex (L : B) (ρ : G →* Aut L) (w : W) (n : ℕ) : GroupoidOver B W (OneIndex.{x} G) where
  proj := OneIndex.proj L ρ
  weight _ := w
  degree _ := n
  weight_eq_of_hom _ := rfl
  degree_eq_of_hom _ := rfl

/-- **The presentation of one index**, bundled with its finite hom-sets, for a finite group. -/
def Bundled.oneIndex [Finite G] (L : B) (ρ : G →* Aut L) (w : W) (n : ℕ) :
    Bundled.{u, v, x, x', w} B W where
  Obj := OneIndex.{x} G
  «over» := GroupoidOver.oneIndex L ρ w n

/-- The presentation of one index is finite in each degree: it has one class. -/
theorem finite_setOf_degree_oneIndex (L : B) (ρ : G →* Aut L) (w : W) (n m : ℕ) :
    {κ : IsoClasses (OneIndex.{x} G) | (oneIndex L ρ w n).degree κ.out = m}.Finite :=
  have : Finite (IsoClasses (OneIndex.{x} G)) :=
    Finite.of_surjective isoClass fun κ => ⟨κ.out, isoClass_out κ⟩
  Set.toFinite _

/-! ## Characters and Gassmann equivalence -/

/-- The framed pair of the presentation of one index: its object, of degree `n`, framed by
`id_L`. -/
def oneIndexPair (L : B) (ρ : G →* Aut L) (w : W) (n : ℕ) :
    (oneIndex.{_, _, _, x} L ρ w n).FramedPair n L :=
  ⟨OneIndex.star G, rfl, 𝟙 L⟩

/-- The framed image of the group of the presentation of one index, for the frame `id_L`, is the
image `ρ(G)`. -/
theorem framedImage_oneIndexPair (L : B) (ρ : G →* Aut L) (w : W) (n : ℕ) :
    (oneIndex.{_, _, _, x} L ρ w n).framedImage (oneIndexPair.{_, _, _, x} L ρ w n).obj
      (oneIndexPair.{_, _, _, x} L ρ w n).frame = ρ.range := by
  ext a
  rw [mem_framedImage_iff, MonoidHom.mem_range]
  change (∃ g : G, a.asIso.hom ≫ 𝟙 L = 𝟙 L ≫ (ρ g).asIso.hom) ↔ _
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, Aut.ext (Iso.ext ?_)⟩
    simpa using hg.symm
  · rintro ⟨g, rfl⟩
    exact ⟨g, by simp⟩

/-- **Same character exactly when Gassmann equivalent**, for presentations of one index over the
same `L`, of the same degree: their characters agree at every degree, object and automorphism
exactly when `ρ(G)` and `ρ'(G')` are Gassmann equivalent in `Aut(L)`. -/
theorem character_oneIndex_eq_iff [∀ K K' : B, Finite (K ⟶ K')] (L : B) (ρ : G →* Aut L)
    (ρ' : G' →* Aut L) (w w' : W) (n : ℕ) :
    (∀ (m : ℕ) (K : B) (y : Aut K), (oneIndex.{_, _, _, x} L ρ w n).character m K y =
      (oneIndex.{_, _, _, x} L ρ' w' n).character m K y) ↔
      IsGassmannEquivalent ρ.range ρ'.range := by
  have h := (oneIndex.{_, _, _, x} L ρ w n).character_eq_iff_isGassmannEquivalent_of_oneClass
    (oneIndex.{_, _, _, x} L ρ' w' n) (oneIndexPair.{_, _, _, x} L ρ w n)
    (oneIndexPair.{_, _, _, x} L ρ' w' n) (fun _ => ⟨1⟩) (fun _ => ⟨1⟩)
  rw [h, framedImage_oneIndexPair, framedImage_oneIndexPair]

/-- With Gassmann equivalent images, two presentations of one index over `L`, of one degree, have
the same character series. -/
theorem characterSeries_oneIndex_eq [∀ K K' : B, Finite (K ⟶ K')] (L : B) (ρ : G →* Aut L)
    (ρ' : G' →* Aut L) (w w' : W) (n : ℕ) (h : IsGassmannEquivalent ρ.range ρ'.range) :
    (oneIndex.{_, _, _, x} L ρ w n).characterSeries =
      (oneIndex.{_, _, _, x} L ρ' w' n).characterSeries := by
  funext K y
  ext m
  rw [coeff_characterSeries, coeff_characterSeries,
    (character_oneIndex_eq_iff L ρ ρ' w w' n).2 h m K y]

/-! ## Maps between presentations of one index -/

/-- **The map between presentations of one index** of a homomorphism `φ : G → G'` with
`ρ' ∘ φ = ρ`: the identity on the object, `φ` on the automorphisms, over the identity of `L`; the
weights and the degrees may differ. -/
def oneIndexMap (L : B) (ρ : G →* Aut L) (ρ' : G' →* Aut L) (φ : G →* G')
    (hφ : ρ'.comp φ = ρ) (w w' : W) (n n' : ℕ) :
    MapOver (oneIndex.{_, _, _, x} L ρ w n) (oneIndex.{_, _, _, x} L ρ' w' n') where
  functor :=
    { obj _ := OneIndex.star G'
      map g := φ g
      map_id _ := φ.map_one
      map_comp f g := φ.map_mul g f }
  iso := NatIso.ofComponents (fun _ => Iso.refl L) fun g => by
    change (ρ g).asIso.hom ≫ 𝟙 L = 𝟙 L ≫ (ρ' (φ g)).asIso.hom
    rw [← hφ]
    simp

/-- The functor of a map between presentations of one index reaches the one object. -/
theorem essImage_oneIndexMap (L : B) (ρ : G →* Aut L) (ρ' : G' →* Aut L) (φ : G →* G')
    (hφ : ρ'.comp φ = ρ) (w w' : W) (n n' : ℕ) (a : OneIndex.{x} G') :
    (oneIndexMap L ρ ρ' φ hφ w w' n n').functor.essImage a :=
  ⟨OneIndex.star G, ⟨Iso.refl _⟩⟩

/-! ## The remark of the Gassmann obstruction (3) -/

/-- **Equal orders**: for faithful actions `ρ` and `ρ'` whose images are Gassmann equivalent in
`Aut(L)`, `|G| = |G'|`, as Gassmann equivalent subgroups have the same order. -/
theorem natCard_eq_of_isGassmannEquivalent {L : B} [Finite (L ⟶ L)] {ρ : G →* Aut L}
    {ρ' : G' →* Aut L} (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    (h : IsGassmannEquivalent ρ.range ρ'.range) : Nat.card G = Nat.card G' := by
  rw [Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv,
    Nat.card_congr (MonoidHom.ofInjective hρ').toEquiv]
  exact h.natCard_eq

end GroupoidOver

end Contraction
