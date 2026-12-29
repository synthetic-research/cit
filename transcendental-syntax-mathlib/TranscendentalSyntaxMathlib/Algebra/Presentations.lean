import TranscendentalSyntaxMathlib.Algebra.GroupoidSums
import TranscendentalSyntaxMathlib.Algebra.OneIndexPresentations

/-!
# Skeletal presentations

Paper I (Structure) at main c21fa109, Definition "Presentations" (STR-022) and the paragraph after
Definition "Equivalence over `R_c`", over any groupoid `B` in place of `R_c`, for Corollary "The
Gassmann obstruction" (STR-130), whose proof writes a programme as the sum `U + V` of the
presentation of one index `j_0` and that of the other indices.

* `Presentation`, `Presentation.over` and `Presentation.bundled`: **a skeletal presentation**, on
  labelled objects `L_j` of `B` indexed by any type `J`, with finite groups `G_j`, homomorphisms
  `p_j : G_j → Aut(L_j)`, weights `w_j` and degrees `n_j`, and its groupoid over `B`, whose
  objects are the indices, with `Hom(j, j) = G_j` and no morphism between distinct indices,
  `p(j) = L_j` and `p(g) = p_j(g)`.
* `Presentation.comap`: the presentation of some of the indices, along a map of indices.
* `Presentation.splitMap`, `Presentation.splitMap_keeps` and
  `Presentation.isEquivalence_splitMap`: **a presentation is equivalent over `B` to the sum
  `U + V`** of the presentation `U` of one index `j_0` alone (`GroupoidOver.oneIndex`) and the
  presentation `V` of the other indices, by a map that keeps weights and degrees, with `a` the
  identity.
* `Presentation.trivial`, `Presentation.trivialMap` and `Presentation.essImage_trivialMap`: the
  presentation with trivial groups maps to every presentation on the same labelled objects, by a
  functor that reaches every index.
* `GroupoidOver.skeletal`, `GroupoidOver.skeletalMap`, `GroupoidOver.skeletalMap_keeps` and
  `GroupoidOver.isEquivalence_skeletalMap`: **a groupoid over `B` with finite hom-sets is
  equivalent over `B` to each of its skeletal presentations**: for a family `c` that chooses one
  object in each class, the presentation with `L_j = p(c_j)` and `G_j = Aut(c_j)`, acting through
  `p`, with the weights and degrees of the `c_j`, and the inclusion of the chosen objects, an
  equivalence that keeps weights and degrees, with `a` the identity. Every groupoid has such a
  family, the representatives of its classes (`bijective_isoClass_out`).

Readings of the paper's text, none of which changes a statement:
* The requirement `selr` of a skeletal presentation is not part of a groupoid over `B`, as for the
  groupoids over `R_k` of the contraction systems, whose executions take a selection in its place.
* The degrees are natural numbers; Definition "Programmes"(3) asks them to be at least `1`, and
  the theorems that use it say so.
* The indices of the skeletal presentation that a programme builds are its chosen objects; here
  they are any type `J`, with a family `c : J → Y` that meets each class exactly once
  (`fun j => isoClass (c j)` bijective), which renames them.
* A morphism `i → j` of the groupoid of a presentation is an element of `G_j` with a proof of
  `i = j`, and `g ≫ h := h * g`, the convention of `OneIndex`, so that `g ↦ p_j(g)` is a functor
  for Mathlib's multiplication of automorphisms; `Aut_{R_c}(L_j)` is Mathlib's `Aut (L j)`.

The paragraph after Definition "Equivalence over `R_c`" also says that sums respect `≃`, which is
used: `MapOver.isEquivalence_sum` with `MapOver.sum_keeps`
(`TranscendentalSyntaxMathlib/Algebra/MapsOfSums.lean`). That executions respect `≃` is Lemma
"Execution respects equivalence" (STR-037), used in the form of Lemma "Maps and equivalences"(3):
`ContractionSystem.intMap_isEquivalence`
(`TranscendentalSyntaxMathlib/ContractionSystems/MapsAndEquivalences.lean`) with
`ContractionSystem.intMap_keeps` (`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`).
Its sentence on when two skeletal presentations are equivalent is not used, and stays by hand.

The package declarations used are `GroupoidOver` with its fields `proj`, `weight`, `degree`,
`weight_eq_of_hom` and `degree_eq_of_hom`, `GroupoidOver.Bundled` with its fields `Obj` and
`over`, `MapOver` with its fields `functor` and `iso`, and `MapOver.Keeps` with its fields
`weight` and `degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `IsoClasses`,
`isoClass`, `isoClass_eq_iff` and `isoClass_out`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver.sum`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`); and `OneIndex.star` and
`GroupoidOver.oneIndex` (`TranscendentalSyntaxMathlib/Algebra/OneIndexPresentations.lean`). No
core declaration is used.
-/

open CategoryTheory

universe u v w x x' y

namespace Contraction

/-- **A skeletal presentation** over a groupoid `B` on the labelled objects `L : J → B`: at each
index `j`, a finite group `G_j` acting on `L_j` through `p_j : G_j → Aut(L_j)`, a weight `w_j` and
a degree `n_j`. -/
structure Presentation {B : Type u} [Groupoid.{v} B] {J : Type x} (L : J → B) (W : Type w) where
  /-- The group `G_j` at each index. -/
  Grp : J → Type x'
  /-- The group structure of `G_j`. -/
  [group : ∀ j, Group (Grp j)]
  /-- The groups are finite. -/
  [finite : ∀ j, Finite (Grp j)]
  /-- The homomorphism `p_j : G_j → Aut(L_j)`. -/
  act : ∀ j, Grp j →* Aut (L j)
  /-- The weight `w_j`. -/
  weight : J → W
  /-- The degree `n_j`. -/
  degree : J → ℕ

attribute [instance] Presentation.group Presentation.finite

namespace Presentation

variable {B : Type u} [Groupoid.{v} B] {J : Type x} {L : J → B} {W : Type w}

/-! ## The groupoid of a presentation -/

/-- **The indices** of a presentation, the objects of its groupoid. -/
def Index (_P : Presentation.{u, v, w, x, x'} L W) : Type x := J

variable (P : Presentation.{u, v, w, x, x'} L W)

/-- The group `G_j` at an object `j` of the groupoid of a presentation, for instance search, which
does not read the objects as indices. -/
instance instGroupIndex (j : P.Index) : Group (P.Grp j) := P.group j

/-- The group `G_j` at an object `j` of the groupoid of a presentation is finite. -/
instance instFiniteIndex (j : P.Index) : Finite (P.Grp j) := P.finite j

/-- An index `j`, as an object of the groupoid of `P`. -/
def toIndex (j : J) : P.Index := j

/-- **The groupoid of a presentation**: `Hom(j, j) = G_j`, and no morphism between distinct
indices. A morphism `i → j` is an element of `G_j` with a proof of `i = j`, and `g ≫ h := h * g`,
so that `g ↦ p_j(g)` is a functor for Mathlib's multiplication of automorphisms. -/
instance instGroupoid : Groupoid.{x'} P.Index where
  Hom i j := {g : P.Grp j // i = j}
  id j := ⟨1, rfl⟩
  comp f g := ⟨g.1 * cast (congrArg P.Grp g.2) f.1, f.2.trans g.2⟩
  id_comp := by
    rintro i j ⟨a, rfl⟩
    exact Subtype.ext (mul_one a)
  comp_id := by
    rintro i j ⟨a, rfl⟩
    exact Subtype.ext (one_mul a)
  assoc := by
    rintro i j k l ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact Subtype.ext (mul_assoc c b a).symm
  inv f := ⟨cast (congrArg P.Grp f.2.symm) f.1⁻¹, f.2.symm⟩
  inv_comp := by
    rintro i j ⟨a, rfl⟩
    exact Subtype.ext (mul_inv_cancel a)
  comp_inv := by
    rintro i j ⟨a, rfl⟩
    exact Subtype.ext (inv_mul_cancel a)

/-- The hom-sets of a presentation are finite. -/
instance instFiniteHom (i j : P.Index) : Finite (i ⟶ j) :=
  inferInstanceAs (Finite {_g : P.Grp j // i = j})

/-- **The functor of a presentation** to `B`: `j ↦ L_j`, and `g ∈ G_j` to `p_j(g)`. -/
@[simps] def proj : P.Index ⥤ B where
  obj j := L j
  map {i j} f := eqToHom (congrArg L f.2) ≫ (P.act j f.1).asIso.hom
  map_id j := by
    change eqToHom rfl ≫ (P.act j 1).asIso.hom = 𝟙 (L j)
    simp
  map_comp := by
    rintro i j k ⟨a, rfl⟩ ⟨b, rfl⟩
    change eqToHom rfl ≫ (P.act i (b * a)).asIso.hom =
      (eqToHom rfl ≫ (P.act i a).asIso.hom) ≫ eqToHom rfl ≫ (P.act i b).asIso.hom
    simp

/-- **The groupoid over `B` of a presentation**: its groupoid, its functor, and the weights and
degrees of its indices. -/
@[simps] def «over» : GroupoidOver B W P.Index where
  proj := P.proj
  weight := P.weight
  degree := P.degree
  weight_eq_of_hom f := congrArg P.weight f.2.symm
  degree_eq_of_hom f := congrArg P.degree f.2.symm

/-- **The groupoid over `B` of a presentation**, bundled with its finite hom-sets. -/
abbrev bundled : GroupoidOver.Bundled.{u, v, x, x', w} B W where
  Obj := P.Index
  «over» := P.over

/-! ## The presentation of some indices -/

/-- **The presentation of some indices**: `P` read along a map `f : J' → J` of indices, on the
labelled objects `L ∘ f`. For the inclusion of the indices other than `j_0`, it is the presentation
of the other indices. -/
def comap {J' : Type y} (f : J' → J) : Presentation.{u, v, w, y, x'} (L ∘ f) W where
  Grp j := P.Grp (f j)
  act j := P.act (f j)
  weight j := P.weight (f j)
  degree j := P.degree (f j)

variable (j₀ : J)

/-- **The splitting of a presentation at an index `j_0`**: the map `U + V → P` over `B`, for `U` the
presentation of `j_0` alone and `V` that of the other indices: `j_0` and an element of `G_{j_0}` on
`U`, the inclusion on `V`, with `a` the identity. -/
noncomputable def splitMap :
    MapOver ((GroupoidOver.oneIndex.{u, v, w, x} (L j₀) (P.act j₀) (P.weight j₀)
      (P.degree j₀)).sum (P.comap (Subtype.val : {j // j ≠ j₀} → J)).over) P.over where
  functor := Functor.sum'
    { obj _ := (j₀ : P.Index)
      map g := (⟨g, rfl⟩ : {g : P.Grp j₀ // j₀ = j₀})
      map_id _ := rfl
      map_comp _ _ := rfl }
    { obj j := (j.1 : P.Index)
      map f := (⟨f.1, congrArg Subtype.val f.2⟩ : {g : P.Grp _ // _ = _})
      map_id _ := rfl
      map_comp := by
        rintro i j k ⟨a, rfl⟩ ⟨b, rfl⟩
        rfl }
  iso := Functor.sumIsoExt
    (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
      change (P.act j₀ g).asIso.hom ≫ 𝟙 _ = 𝟙 _ ≫ (eqToHom rfl ≫ (P.act j₀ g).asIso.hom)
      simp)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      rintro i j ⟨a, rfl⟩
      change (eqToHom rfl ≫ (P.act i.1 a).asIso.hom) ≫ 𝟙 _ =
        𝟙 _ ≫ (eqToHom rfl ≫ (P.act i.1 a).asIso.hom)
      simp))

/-- The splitting map keeps weights and degrees. -/
theorem splitMap_keeps : (P.splitMap j₀).Keeps where
  weight a := by rcases a with a | a <;> rfl
  degree a := by rcases a with a | a <;> rfl

/-- **The splitting map is an equivalence**: it is faithful and full, and every index is `j_0` or
another index. -/
instance isEquivalence_splitMap : (P.splitMap j₀).functor.IsEquivalence where
  faithful := ⟨fun {a b} f g h => by
    rcases a with a | a <;> rcases b with b | b
    · exact ULift.ext (congrArg Subtype.val h :)
    · exact (hom_inl_inr_false _ _ f).elim
    · exact (hom_inr_inl_false _ _ f).elim
    · exact ULift.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  full := ⟨fun {a b} f => by
    rcases a with a | a <;> rcases b with b | b
    · exact ⟨ULift.up f.1, Subtype.ext rfl⟩
    · exact (b.2 f.2.symm).elim
    · exact (a.2 f.2).elim
    · exact ⟨ULift.up ⟨f.1, Subtype.ext f.2⟩, Subtype.ext rfl⟩⟩
  essSurj := Functor.essSurj_of_surj fun j => by
    by_cases h : j = j₀
    · exact ⟨Sum.inl (OneIndex.star _), h.symm⟩
    · exact ⟨Sum.inr ⟨j, h⟩, rfl⟩

/-! ## Trivial groups -/

variable (L) in
/-- **The presentation with trivial groups** on the labelled objects `L`, with the weights `w` and
the degrees `n`. -/
def trivial (w : J → W) (n : J → ℕ) : Presentation.{u, v, w, x, x'} L W where
  Grp _ := PUnit
  act _ := 1
  weight := w
  degree := n

/-- **The map from the presentation with trivial groups**: the identity on the indices, and `1` on
the morphisms, with `a` the identity. -/
def trivialMap (w : J → W) (n : J → ℕ) : MapOver (trivial L w n).over P.over where
  functor :=
    { obj := P.toIndex
      map f := ⟨1, f.2⟩
      map_id _ := rfl
      map_comp := by
        rintro i j k ⟨a, rfl⟩ ⟨b, rfl⟩
        exact Subtype.ext (mul_one 1).symm }
  iso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro i j ⟨a, rfl⟩
    change (eqToHom rfl ≫ ((1 : PUnit →* Aut (L i)) a).asIso.hom) ≫ 𝟙 _ =
      𝟙 _ ≫ (eqToHom rfl ≫ (P.act (P.toIndex i) 1).asIso.hom)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, map_one]
    rfl)

/-- The functor of the map from the presentation with trivial groups reaches every index. -/
theorem essImage_trivialMap (w : J → W) (n : J → ℕ) (j : P.Index) :
    (P.trivialMap w n).functor.essImage j :=
  ⟨(j : J), ⟨Iso.refl _⟩⟩

end Presentation

/-! ## Skeletal presentations of a groupoid over `B` -/

/-- **Every groupoid has a choice of one object in each class**: the representatives `κ.out` of
the classes. -/
theorem bijective_isoClass_out {Y : Type x} [Groupoid.{x'} Y] :
    Function.Bijective fun κ : IsoClasses Y => isoClass κ.out :=
  ⟨fun κ κ' h => by simpa only [isoClass_out] using h, fun κ => ⟨κ, isoClass_out κ⟩⟩

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type x} [Groupoid.{x'} Y]
  [∀ y y' : Y, Finite (y ⟶ y')] {J : Type y}

/-- **The skeletal presentation of a groupoid over `B`** on a family `c` of objects, as
Definition "Presentations" builds it when `c` chooses one object in each class: at the index `j`,
`L_j = p(c_j)` and `G_j = Aut(c_j)`, acting through `p`, with the weight and the degree of
`c_j`. -/
def skeletal (X : GroupoidOver B W Y) (c : J → Y) :
    Presentation.{u, v, w, y, x'} (fun j => X.proj.obj (c j)) W where
  Grp j := Aut (c j)
  act j := X.proj.mapAut (c j)
  weight j := X.weight (c j)
  degree j := X.degree (c j)

/-- **The inclusion of the chosen objects** `j ↦ c_j`, an automorphism of `c_j` going to itself,
with `a` the identity. -/
def skeletalMap (X : GroupoidOver B W Y) (c : J → Y) : MapOver (X.skeletal c).over X where
  functor :=
    { obj := c
      map {i j} f := eqToHom (congrArg c f.2) ≫ f.1.asIso.hom
      map_id j := by
        change eqToHom rfl ≫ (1 : Aut (c j)).asIso.hom = 𝟙 _
        simp
      map_comp := by
        rintro i j k ⟨a, rfl⟩ ⟨b, rfl⟩
        change eqToHom rfl ≫ (b * a).asIso.hom =
          (eqToHom rfl ≫ a.asIso.hom) ≫ eqToHom rfl ≫ b.asIso.hom
        simp only [eqToHom_refl, Category.id_comp]
        rfl }
  iso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro i j ⟨a, rfl⟩
    change (eqToHom rfl ≫ (X.proj.mapAut _ a).asIso.hom) ≫ 𝟙 _ =
      𝟙 _ ≫ X.proj.map (eqToHom rfl ≫ a.asIso.hom)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- The inclusion of the chosen objects keeps weights and degrees. -/
theorem skeletalMap_keeps (X : GroupoidOver B W Y) (c : J → Y) : (X.skeletalMap c).Keeps where
  weight _ := rfl
  degree _ := rfl

/-- **The inclusion of the chosen objects is an equivalence** when `c` chooses one object in each
class, as the paragraph after Definition "Equivalence over `R_c`" says: it is faithful, as an
automorphism is its underlying morphism; full, as a morphism `c_i → c_j` makes `i = j`; and every
object is isomorphic to the chosen object of its class. -/
theorem isEquivalence_skeletalMap (X : GroupoidOver B W Y) {c : J → Y}
    (hc : Function.Bijective fun j => isoClass (c j)) :
    (X.skeletalMap c).functor.IsEquivalence where
  faithful := ⟨by
    rintro i j ⟨a, rfl⟩ ⟨b, h⟩ hab
    refine Subtype.ext (Aut.ext (Iso.ext ?_))
    change eqToHom _ ≫ a.asIso.hom = eqToHom _ ≫ b.asIso.hom at hab
    simpa using hab⟩
  full := ⟨fun {i j} f => by
    obtain rfl : i = j := hc.1 (isoClass_eq_iff.2 ⟨f⟩)
    exact ⟨⟨Aut.of ((Groupoid.isoEquivHom _ _).symm f), rfl⟩, Category.id_comp f⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨j, hj⟩ := hc.2 (isoClass y)
    exact ⟨j, ⟨(Groupoid.isoEquivHom _ _).symm (isoClass_eq_iff.1 hj).some⟩⟩⟩

end GroupoidOver

end Contraction
