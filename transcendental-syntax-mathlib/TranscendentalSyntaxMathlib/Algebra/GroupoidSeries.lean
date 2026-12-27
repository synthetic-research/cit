import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The series of a groupoid with weights, degrees and values

Paper II (Algebra) at main 1bc4e5e9, Section 4.3: the series of a groupoid over `R_k` (the
paragraphs before Lemma 4.6), and Lemma 4.6(4) (ALG-032), *Equivalences*, in an abstract form. The
series is Baez and Dolan's cardinality of groupoids, graded by degree and weighted, as in Paper I
(Structure) at main 1bc4e5e9, the paragraph before Lemma 5.16 (STR-100).

A groupoid over `R_k` enters its series `μ(Y) = ∑_{[y]} w(y)/|Aut y| z^{n(y)} C_y` only through
its weights, its degrees, the classes `[C_y]` of its configurations and its automorphism groups.
This module states the series for a groupoid with a weight in a field `k`, a degree in `ℕ` and a
value in a commutative monoid `M` at each object, all equal on isomorphic objects.
`ContractionSystems/ConfigurationGroupoid.lean` takes for `M` the monoid of the classes of
configurations, whose monoid algebra is the configuration algebra `Λ(𝕂)`.

* `IsoClasses Y`: the classes of a groupoid, the quotient by Mathlib's `isIsomorphicSetoid`, with
  `isoClass y`, the class `[y]`.
* `ValuedGroupoid k M Y`: a weight, a degree and a value at each object, equal on isomorphic
  objects. `FiniteInEachDegree`: finitely many classes of each degree.
* `term y`: `w(y)/|Aut y|` at the value `v(y)`, in the monoid algebra `k[M]`, with
  `|Aut y| = Nat.card (y ⟶ y)`. `series`: in degree `d`, the sum of the terms of the classes of
  degree `d`, a `finsum`, which is the paper's sum when the groupoid is finite in each degree;
  with degrees at least `1` it has no constant term (`constantCoeff_series`).
* `classMap G`: the map that a functor induces on the classes; it is injective when `G` is full
  (`classMap_injective`), and bijective when `G` is an equivalence (`classMap_bijective`).
* `series_eq_of_fullyFaithful` (Lemma 4.6(4), abstract form): a fully faithful, essentially
  surjective functor that keeps weights, degrees and values keeps the series;
  `finiteInEachDegree_iff`: one that keeps degrees keeps finiteness in each degree, both ways.
* **Outside the paper's finite setting** two conventions of Mathlib decide the values, and the
  statements hold with them; they are not convergence results. `Nat.card` of an infinite type is
  `0`, and division by `0` gives `0`, so an object with infinitely many automorphisms has the
  term `0`. A `finsum` over an infinite support is `0`, so infinitely many classes of one degree
  with nonzero terms give the coefficient `0` there: a discrete groupoid with infinitely many
  objects of degree `1`, each of weight `1` at the unit value, has the coefficient `0` in degree
  `1`. Without finiteness, `series_eq_of_fullyFaithful` equates two such expressions.
* `natCard_iso_mul_natCard_aut`: the count behind Paper I's Lemma 5.16 (STR-100) for a category
  of elements `∫S` of a functor `S` from a groupoid to finite sets (Mathlib's `Functor.Elements`):
  for an element `e` over an object isomorphic to `y`, the number of `s` with `(y, s)` isomorphic to
  `e`, times `|Aut e|`, is `|Aut y|`. It is proved by double counting the morphisms from `e` to the
  elements over `y` (`elementsHomEquiv`), with no group action; summed over the classes it gives
  the fibred cardinality behind Lemma 4.6(2) and (5), which are not formalised.

No package or core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u' v'

/-! ## Isomorphism classes -/

/-- The isomorphism classes of a category. -/
abbrev IsoClasses (Y : Type u) [Category.{v} Y] : Type u := Quotient (isIsomorphicSetoid Y)

section Classes

variable {Y : Type u} [Groupoid.{v} Y]

/-- The class `[y]` of an object. -/
def isoClass (y : Y) : IsoClasses Y := Quotient.mk'' y

theorem isoClass_eq_iff {y y' : Y} : isoClass y = isoClass y' ↔ Nonempty (y ⟶ y') :=
  Quotient.eq''.trans ⟨fun ⟨e⟩ => ⟨e.hom⟩, fun ⟨f⟩ => ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩

theorem isoClass_out (κ : IsoClasses Y) : isoClass κ.out = κ := Quotient.out_eq' κ

theorem nonempty_hom_out (y : Y) : Nonempty ((isoClass y).out ⟶ y) :=
  isoClass_eq_iff.1 (isoClass_out _)

/-- In a groupoid, isomorphic objects have automorphism groups of the same order. -/
theorem natCard_hom_self_eq {y y' : Y} (f : y ⟶ y') : Nat.card (y ⟶ y) = Nat.card (y' ⟶ y') :=
  Nat.card_congr (Iso.homCongr ((Groupoid.isoEquivHom _ _).symm f)
    ((Groupoid.isoEquivHom _ _).symm f))

theorem natCard_hom_out (y : Y) :
    Nat.card ((isoClass y).out ⟶ (isoClass y).out) = Nat.card (y ⟶ y) :=
  natCard_hom_self_eq (nonempty_hom_out y).some

/-- In a groupoid, the morphisms between isomorphic objects are as many as the automorphisms. -/
theorem natCard_hom_of_hom {y y' : Y} (g : y ⟶ y') : Nat.card (y ⟶ y') = Nat.card (y ⟶ y) :=
  (Nat.card_congr (Iso.homCongr (Iso.refl y) ((Groupoid.isoEquivHom _ _).symm g))).symm

end Classes

/-! ## Groupoids with weights, degrees and values -/

/-- **A valued groupoid**: a weight in `k`, a degree in `ℕ` and a value in `M` at each object of a
groupoid, equal on isomorphic objects. -/
structure ValuedGroupoid (k M : Type*) (Y : Type u) [Groupoid.{v} Y] where
  /-- The weight of an object. -/
  weight : Y → k
  /-- The degree of an object. -/
  degree : Y → ℕ
  /-- The value of an object. -/
  value : Y → M
  weight_eq_of_hom {y y' : Y} : (y ⟶ y') → weight y' = weight y
  degree_eq_of_hom {y y' : Y} : (y ⟶ y') → degree y' = degree y
  value_eq_of_hom {y y' : Y} : (y ⟶ y') → value y' = value y

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y]

section Basic

variable (X : ValuedGroupoid k M Y)

/-- It is *finite in each degree* when it has finitely many classes of each degree. -/
def FiniteInEachDegree : Prop :=
  ∀ d : ℕ, {κ : IsoClasses Y | X.degree κ.out = d}.Finite

theorem weight_out (y : Y) : X.weight (isoClass y).out = X.weight y :=
  (X.weight_eq_of_hom (nonempty_hom_out y).some).symm

theorem degree_out (y : Y) : X.degree (isoClass y).out = X.degree y :=
  (X.degree_eq_of_hom (nonempty_hom_out y).some).symm

theorem value_out (y : Y) : X.value (isoClass y).out = X.value y :=
  (X.value_eq_of_hom (nonempty_hom_out y).some).symm

end Basic

section Series

variable [Field k] (X : ValuedGroupoid k M Y)

/-- The term of an object: its groupoid weight `w(y)/|Aut y|` at its value. When `y ⟶ y` is
infinite, `Nat.card` gives `0` and the term is `0`. -/
noncomputable def term (y : Y) : MonoidAlgebra k M :=
  MonoidAlgebra.single (X.value y) (X.weight y / Nat.card (y ⟶ y))

theorem term_out (y : Y) : X.term (isoClass y).out = X.term y := by
  rw [term, term, X.value_out, X.weight_out, natCard_hom_out]

variable [CommMonoid M]

/-- **The series** `μ(Y) = ∑_{[y]} w(y)/|Aut y| z^{n(y)} v(y)`: in degree `d`, the sum of the
terms of the classes of degree `d`. The sum is a `finsum`, which is `0` when infinitely many classes
of degree `d` have nonzero terms; it is the paper's sum when the groupoid is finite in each
degree. -/
noncomputable def series : PowerSeries (MonoidAlgebra k M) :=
  PowerSeries.mk fun d => ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}),
    X.term κ.out

theorem coeff_series (d : ℕ) :
    PowerSeries.coeff d X.series =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}), X.term κ.out :=
  PowerSeries.coeff_mk _ _

/-- With degrees at least `1`, the series has no constant term. -/
theorem constantCoeff_series (hn : ∀ y, 1 ≤ X.degree y) :
    PowerSeries.constantCoeff X.series = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series]
  have h : {κ : IsoClasses Y | X.degree κ.out = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun κ hκ => by
      have := hn κ.out
      rw [Set.mem_ofPred_eq] at hκ
      omega
  rw [h]
  exact finsum_mem_empty

end Series

/-! ## Equivalences -/

section Equivalence

variable {Y' : Type u'} [Groupoid.{v'} Y'] (X : ValuedGroupoid k M Y) (X' : ValuedGroupoid k M Y')
  (G : Y ⥤ Y')

/-- A functor *keeps the weights, degrees and values* of valued groupoids. -/
structure Keeps : Prop where
  weight (y : Y) : X'.weight (G.obj y) = X.weight y
  degree (y : Y) : X'.degree (G.obj y) = X.degree y
  value (y : Y) : X'.value (G.obj y) = X.value y

/-- The map that a functor induces on the classes. -/
noncomputable def classMap (κ : IsoClasses Y) : IsoClasses Y' := isoClass (G.obj κ.out)

variable {X X' G}

theorem classMap_isoClass (y : Y) : classMap G (isoClass y) = isoClass (G.obj y) :=
  isoClass_eq_iff.2 ⟨G.map (nonempty_hom_out y).some⟩

/-- A full functor of groupoids is injective on the classes: the preimage of a morphism between the
images is a morphism of a groupoid, hence an isomorphism. -/
theorem classMap_injective [G.Full] : Function.Injective (classMap G) := by
  intro κ κ' h
  rw [classMap, classMap, isoClass_eq_iff] at h
  obtain ⟨f⟩ := h
  rw [← isoClass_out κ, ← isoClass_out κ', isoClass_eq_iff]
  exact ⟨G.preimage f⟩

/-- A fully faithful, essentially surjective functor is a bijection on the classes. -/
theorem classMap_bijective (hG : G.FullyFaithful) [G.EssSurj] :
    Function.Bijective (classMap G) :=
  haveI := hG.full
  ⟨classMap_injective, fun κ' => ⟨isoClass (G.objPreimage κ'.out), (classMap_isoClass _).trans
    ((isoClass_eq_iff.2 ⟨(G.objObjPreimageIso κ'.out).hom⟩).trans (isoClass_out κ'))⟩⟩

theorem natCard_hom_self_map (hG : G.FullyFaithful) (y : Y) :
    Nat.card (G.obj y ⟶ G.obj y) = Nat.card (y ⟶ y) :=
  (Nat.card_congr hG.homEquiv).symm

theorem degree_classMap (hn : ∀ y, X'.degree (G.obj y) = X.degree y) (κ : IsoClasses Y) :
    X'.degree (classMap G κ).out = X.degree κ.out := by
  rw [classMap, X'.degree_out, hn]

/-- A fully faithful, essentially surjective functor that keeps degrees maps the classes of each
degree onto the classes of that degree. -/
theorem image_classMap (hn : ∀ y, X'.degree (G.obj y) = X.degree y) (hG : G.FullyFaithful)
    [G.EssSurj] (d : ℕ) :
    classMap G '' {κ : IsoClasses Y | X.degree κ.out = d} =
      {κ' : IsoClasses Y' | X'.degree κ'.out = d} := by
  ext κ'
  obtain ⟨κ, rfl⟩ := (classMap_bijective hG).2 κ'
  simp only [Set.mem_image, Set.mem_ofPred_eq, degree_classMap hn]
  exact ⟨fun ⟨κ₀, h₀, he⟩ => (classMap_bijective hG).1 he ▸ h₀, fun h => ⟨κ, h, rfl⟩⟩

/-- A fully faithful, essentially surjective functor that keeps degrees keeps finiteness in each
degree, both ways. -/
theorem finiteInEachDegree_iff (hn : ∀ y, X'.degree (G.obj y) = X.degree y)
    (hG : G.FullyFaithful) [G.EssSurj] : X'.FiniteInEachDegree ↔ X.FiniteInEachDegree := by
  refine forall_congr' fun d => ?_
  rw [← image_classMap hn hG d]
  exact Set.finite_image_iff ((classMap_bijective hG).1.injOn)

variable [Field k]

theorem term_map (h : Keeps X X' G) (hG : G.FullyFaithful) (y : Y) :
    X'.term (G.obj y) = X.term y := by
  rw [term, term, h.value, h.weight, natCard_hom_self_map hG]

/-- **Lemma 4.6(4)**, *Equivalences*, abstract form (Paper II (Algebra) at main 1bc4e5e9, ALG-032):
a fully faithful, essentially surjective functor that keeps weights, degrees and values keeps the
series. Neither groupoid needs to be finite in each degree; without that, the two series are read
with Mathlib's conventions (a `finsum` over an infinite support is `0`, and `Nat.card` of an
infinite automorphism group is `0`), so the equality is of those expressions and gives no
convergence. -/
theorem series_eq_of_fullyFaithful [CommMonoid M] (h : Keeps X X' G) (hG : G.FullyFaithful)
    [G.EssSurj] : X'.series = X.series := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_series, coeff_series]
  have hdeg := degree_classMap (X := X) (X' := X') (G := G) h.degree
  refine (finsum_mem_eq_of_bijOn (s := {κ : IsoClasses Y | X.degree κ.out = d})
    (t := {κ' : IsoClasses Y' | X'.degree κ'.out = d}) (f := fun κ => X.term κ.out)
    (g := fun κ' => X'.term κ'.out) (classMap G) ⟨fun κ hκ => ?_, fun κ _ κ' _ h' =>
      (classMap_bijective hG).1 h', fun κ' hκ' => ?_⟩ fun κ _ => ?_).symm
  · rw [Set.mem_ofPred_eq, hdeg]
    exact hκ
  · obtain ⟨κ, rfl⟩ := (classMap_bijective hG).2 κ'
    refine ⟨κ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← hdeg]
    exact hκ'
  · rw [classMap, X'.term_out, term_map h hG]

end Equivalence

end ValuedGroupoid

/-! ## Categories of elements -/

section Elements

variable {Y : Type u} [Groupoid.{v} Y] (S : Y ⥤ Type w)

/-- A morphism from an element `e` to `(y, s)` is a morphism `g` of `Y` with `S(g)(e) = s`. -/
def elementsHomEquivSubtype (e : S.Elements) (y : Y) (s : S.obj y) :
    (e ⟶ S.elementsMk y s) ≃ {g : e.obj ⟶ y // S.map g e.val = s} where
  toFun f := ⟨f.hom, f.map_val⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The morphisms from an element `e` to the elements over `y`, over all values, are the morphisms
from the object of `e` to `y`. -/
def elementsHomEquiv (e : S.Elements) (y : Y) :
    (Σ s : S.obj y, (e ⟶ S.elementsMk y s)) ≃ (e.obj ⟶ y) :=
  (Equiv.sigmaCongrRight fun s => elementsHomEquivSubtype S e y s).trans
    (Equiv.sigmaFiberEquiv fun g : e.obj ⟶ y => S.map g e.val)

variable [∀ y y' : Y, Finite (y ⟶ y')] [∀ y, Finite (S.obj y)]

instance (e e' : S.Elements) : Finite (e ⟶ e') :=
  Finite.of_injective (fun f : Functor.Elements.Hom e e' => f.hom) fun _ _ h =>
    Functor.Elements.Hom.ext h

/-- **The count behind the fibred cardinality** (Paper I (Structure) at main 1bc4e5e9, the proof of
Lemma 5.16, STR-100, for a category of elements): for an element `e` and an object `y` isomorphic
to its object, the values `s` with `(y, s)` isomorphic to `e`, counted with the automorphisms of
`e`, are as many as the automorphisms of `y`. -/
theorem natCard_iso_mul_natCard_aut (e : S.Elements) {y : Y} (g : e.obj ⟶ y) :
    Nat.card {s : S.obj y // Nonempty (e ⟶ S.elementsMk y s)} * Nat.card (e ⟶ e) =
      Nat.card (y ⟶ y) := by
  classical
  have := Fintype.ofFinite (S.obj y)
  have hsum : ∑ s : S.obj y, Nat.card (e ⟶ S.elementsMk y s) = Nat.card (y ⟶ y) := by
    rw [← Nat.card_sigma, Nat.card_congr (elementsHomEquiv S e y), natCard_hom_of_hom g,
      natCard_hom_self_eq g]
  have hterm : ∀ s : S.obj y, Nat.card (e ⟶ S.elementsMk y s) =
      if Nonempty (e ⟶ S.elementsMk y s) then Nat.card (e ⟶ e) else 0 := fun s => by
    split_ifs with h
    · exact natCard_hom_of_hom h.some
    · have : IsEmpty (e ⟶ S.elementsMk y s) := not_nonempty_iff.1 h
      exact Nat.card_of_isEmpty
  rw [← hsum, Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Elements

end Contraction
