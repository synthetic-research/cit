import Mathlib.CategoryTheory.Sums.Basic
import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries
import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# Sums of groupoids and their series

Paper II (Algebra) at main 556a49f3, Definition 4.6 (ALG-030): the sum `X + Y` of two programmes is
their disjoint union, and `μ(X + Y) = μ(X) + μ(Y)` (the paragraph after the definition). This
module gives the disjoint union of two groupoids and of two groupoids over a groupoid, and the
series of a sum, in the abstract form of `Algebra/GroupoidSeries.lean`.

* `sumGroupoid`: the groupoid on `Y ⊕ Y'`, Mathlib's category `CategoryTheory.sum`, whose morphisms
  are those of `Y` and those of `Y'`, with their inverses. `finite_hom_sum`: its hom-sets are
  finite when those of `Y` and `Y'` are. `fullyFaithfulSumInl`, `fullyFaithfulSumInr`: the two
  inclusions are fully faithful.
* `isoClass_inl_ne_isoClass_inr`: a class of `Y` and a class of `Y'` stay apart in `Y ⊕ Y'`.
* `faithful_sum`, `full_sum`: the sum `F ⊕ G` of two faithful functors is faithful, and that of
  two full functors is full; Mathlib has neither instance for `Functor.sum`.
* `ValuedGroupoid.setOf_degree_eq_union`: for a valued groupoid on `Y ⊕ Y'` that restricts along
  the two inclusions to `X` and `X'` (`Keeps`), its classes of degree `d` are those of `X` and those
  of `X'` of degree `d`. `ValuedGroupoid.series_eq_add_of_keeps`: its series is
  `μ(X) + μ(X')` when `X` and `X'` are finite in each degree, and it is then finite in each degree
  (`ValuedGroupoid.finiteInEachDegree_of_keeps`).
* `GroupoidOver.sum`: the sum of two groupoids over `B`, over `B` by `p` on `Y` and `p'` on `Y'`
  (Mathlib's `Functor.sum'`), with the weights and degrees of the two parts.
  `GroupoidOver.Bundled.sum`: the same for bundled groupoids over `B`, whose hom-sets are finite.

Without finiteness in each degree the sum of the series can fail: Mathlib's `finsum` is `0` over an
infinite support, so when a part has infinitely many classes of nonzero term in one degree, that
part and the sum have the coefficient `0` there, while `μ(X) + μ(X')` has the coefficient of the
other part.

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`ValuedGroupoid` with `degree_out`, `term_out`, `series`, `coeff_series`, `FiniteInEachDegree`,
`Keeps`, `classMap`, `classMap_isoClass`, `classMap_injective` and `term_map`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), and `GroupoidOver` with the fields
`proj`, `weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`, which `GroupoidOver.sum`
uses, and `GroupoidOver.Bundled` with its fields `Obj`, `finiteHom` and `over`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' w

/-! ## The groupoid of a disjoint union -/

section SumGroupoid

variable (Y : Type u) [Groupoid.{v} Y] (Y' : Type u') [Groupoid.{v'} Y']

/-- The groupoid on the disjoint union `Y ⊕ Y'`: Mathlib's category `CategoryTheory.sum`, whose
morphisms are those of `Y` and those of `Y'`, each invertible. -/
noncomputable instance sumGroupoid : Groupoid.{max v v'} (Y ⊕ Y') :=
  Groupoid.ofIsIso fun f => by
    induction f with
    | inl y y₁ f => infer_instance
    | inr y y₁ f => infer_instance

/-- The hom-sets of `Y ⊕ Y'` are finite when those of `Y` and `Y'` are. -/
instance finite_hom_sum [∀ y y₁ : Y, Finite (y ⟶ y₁)] [∀ y y₁ : Y', Finite (y ⟶ y₁)]
    (a b : Y ⊕ Y') : Finite (a ⟶ b) := by
  rcases a with a | a <;> rcases b with b | b
  · exact inferInstanceAs (Finite (ULift (a ⟶ b)))
  · exact inferInstanceAs (Finite PEmpty)
  · exact inferInstanceAs (Finite PEmpty)
  · exact inferInstanceAs (Finite (ULift (a ⟶ b)))

/-- The inclusion of `Y` in `Y ⊕ Y'` is fully faithful. -/
def fullyFaithfulSumInl : (Sum.inl_ Y Y').FullyFaithful where
  preimage f := ULift.down f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inclusion of `Y'` in `Y ⊕ Y'` is fully faithful. -/
def fullyFaithfulSumInr : (Sum.inr_ Y Y').FullyFaithful where
  preimage f := ULift.down f
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {Y Y'}

/-- A class of `Y` and a class of `Y'` stay apart in `Y ⊕ Y'`. -/
theorem isoClass_inl_ne_isoClass_inr (y : Y) (y' : Y') :
    isoClass (Sum.inl y : Y ⊕ Y') ≠ isoClass (Sum.inr y') := by
  rw [Ne, isoClass_eq_iff]
  rintro ⟨f⟩
  exact PEmpty.elim f

end SumGroupoid

/-! ## Sums of functors -/

section SumFunctor

variable {A : Type u} [Category.{v} A] {A' : Type u'} [Category.{v'} A'] {C : Type u''}
  [Category.{v''} C] {C' : Type u'''} [Category.{v'''} C']

/-- The sum `F ⊕ G : A ⊕ C ⥤ A' ⊕ C'` of two faithful functors is faithful. -/
instance faithful_sum (F : A ⥤ A') (G : C ⥤ C') [F.Faithful] [G.Faithful] :
    (F.sum G).Faithful where
  map_injective {a b} f g h := by
    induction f with
    | inl a b f =>
      obtain ⟨g⟩ := g
      have h' := congrArg ULift.down h
      rw [Functor.sum_map_inl] at h'
      exact congrArg ULift.up (F.map_injective h')
    | inr a b f =>
      obtain ⟨g⟩ := g
      have h' := congrArg ULift.down h
      rw [Functor.sum_map_inr] at h'
      exact congrArg ULift.up (G.map_injective h')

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

/-! ## The series of a sum -/

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y] {Y' : Type u'} [Groupoid.{v'} Y']

/-- The classes of `Y` and those of `Y'` stay apart in `Y ⊕ Y'`. -/
theorem disjoint_image_classMap (s : Set (IsoClasses Y)) (t : Set (IsoClasses Y')) :
    Disjoint (classMap (Sum.inl_ Y Y') '' s) (classMap (Sum.inr_ Y Y') '' t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨κ, -, rfl⟩ ⟨κ', -, he⟩
  rw [classMap, classMap] at he
  exact isoClass_inl_ne_isoClass_inr _ _ he.symm

variable {X : ValuedGroupoid k M Y} {X' : ValuedGroupoid k M Y'} {Z : ValuedGroupoid k M (Y ⊕ Y')}

/-- The classes of `Y ⊕ Y'` of degree `d` are those of `Y` and those of `Y'` of degree `d`, for a
valued groupoid on `Y ⊕ Y'` that restricts to `X` and `X'` along the inclusions. -/
theorem setOf_degree_eq_union (h : Keeps X Z (Sum.inl_ Y Y')) (h' : Keeps X' Z (Sum.inr_ Y Y'))
    (d : ℕ) :
    {κ : IsoClasses (Y ⊕ Y') | Z.degree κ.out = d} =
      classMap (Sum.inl_ Y Y') '' {κ | X.degree κ.out = d} ∪
        classMap (Sum.inr_ Y Y') '' {κ | X'.degree κ.out = d} := by
  ext κ
  obtain ⟨z, rfl⟩ : ∃ z, isoClass z = κ := ⟨κ.out, isoClass_out κ⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Z.degree_out]
  rcases z with y | y
  · rw [show Z.degree (Sum.inl y) = X.degree y from h.degree y]
    refine ⟨fun hy => Or.inl ⟨isoClass y, by rw [X.degree_out, hy], classMap_isoClass y⟩, ?_⟩
    rintro (⟨κ, hκ, he⟩ | ⟨κ, -, he⟩)
    · rw [← isoClass_out κ, classMap_isoClass] at he
      obtain ⟨f⟩ := isoClass_eq_iff.1 he
      rw [← hκ, X.degree_eq_of_hom ((fullyFaithfulSumInl Y Y').preimage f)]
    · rw [← isoClass_out κ, classMap_isoClass] at he
      exact absurd he.symm (isoClass_inl_ne_isoClass_inr _ _)
  · rw [show Z.degree (Sum.inr y) = X'.degree y from h'.degree y]
    refine ⟨fun hy => Or.inr ⟨isoClass y, by rw [X'.degree_out, hy], classMap_isoClass y⟩, ?_⟩
    rintro (⟨κ, -, he⟩ | ⟨κ, hκ, he⟩)
    · rw [← isoClass_out κ, classMap_isoClass] at he
      exact absurd he (isoClass_inl_ne_isoClass_inr _ _)
    · rw [← isoClass_out κ, classMap_isoClass] at he
      obtain ⟨f⟩ := isoClass_eq_iff.1 he
      rw [← hκ, X'.degree_eq_of_hom ((fullyFaithfulSumInr Y Y').preimage f)]

/-- A valued groupoid on `Y ⊕ Y'` that restricts to `X` and `X'`, both finite in each degree, is
finite in each degree. -/
theorem finiteInEachDegree_of_keeps (h : Keeps X Z (Sum.inl_ Y Y'))
    (h' : Keeps X' Z (Sum.inr_ Y Y')) (hX : X.FiniteInEachDegree)
    (hX' : X'.FiniteInEachDegree) : Z.FiniteInEachDegree := fun d => by
  rw [setOf_degree_eq_union h h' d]
  exact ((hX d).image _).union ((hX' d).image _)

/-- **The series of a sum** (after Definition 4.6, ALG-030): a valued groupoid on `Y ⊕ Y'` that
restricts to `X` and `X'` along the inclusions has the series `μ(X) + μ(X')`, when `X` and `X'`
are finite in each degree. -/
theorem series_eq_add_of_keeps [Field k] [CommMonoid M] (h : Keeps X Z (Sum.inl_ Y Y'))
    (h' : Keeps X' Z (Sum.inr_ Y Y')) (hX : X.FiniteInEachDegree)
    (hX' : X'.FiniteInEachDegree) : Z.series = X.series + X'.series := by
  refine PowerSeries.ext fun d => ?_
  have := (fullyFaithfulSumInl Y Y').full
  have := (fullyFaithfulSumInr Y Y').full
  rw [map_add, coeff_series, coeff_series, coeff_series, setOf_degree_eq_union h h' d,
    finsum_mem_union (disjoint_image_classMap _ _) ((hX d).image _) ((hX' d).image _),
    finsum_mem_image (classMap_injective (G := Sum.inl_ Y Y')).injOn,
    finsum_mem_image (classMap_injective (G := Sum.inr_ Y Y')).injOn]
  congr 1 <;> refine finsum_mem_congr rfl fun κ _ => ?_
  · rw [classMap, Z.term_out, term_map h (fullyFaithfulSumInl Y Y')]
  · rw [classMap, Z.term_out, term_map h' (fullyFaithfulSumInr Y Y')]

end ValuedGroupoid

/-! ## The sum of two groupoids over a groupoid -/

namespace GroupoidOver

variable {B : Type u''} [Groupoid.{v''} B] {W : Type w} {Y : Type u} [Groupoid.{v} Y]
  {Y' : Type u'} [Groupoid.{v'} Y']

/-- **The sum** of two groupoids over `B` (Definition 4.6, ALG-030, the sum of programmes): the
disjoint union `Y ⊕ Y'`, over `B` by `p` on `Y` and `p'` on `Y'`, with the weights and the degrees
of the two parts. -/
def sum (X : GroupoidOver B W Y) (X' : GroupoidOver B W Y') : GroupoidOver B W (Y ⊕ Y') where
  proj := X.proj.sum' X'.proj
  weight := Sum.elim X.weight X'.weight
  degree := Sum.elim X.degree X'.degree
  weight_eq_of_hom f := by
    induction f with
    | inl y y₁ f => exact X.weight_eq_of_hom f
    | inr y y₁ f => exact X'.weight_eq_of_hom f
  degree_eq_of_hom f := by
    induction f with
    | inl y y₁ f => exact X.degree_eq_of_hom f
    | inr y y₁ f => exact X'.degree_eq_of_hom f

/-- **The sum of two bundled groupoids over `B`**: the sum of the groupoids over `B`, whose
hom-sets are finite. -/
noncomputable def Bundled.sum (X X' : Bundled.{u'', v'', u, v, w} B W) :
    Bundled.{u'', v'', u, v, w} B W where
  Obj := X.Obj ⊕ X'.Obj
  finiteHom := finite_hom_sum X.Obj X'.Obj
  «over» := X.over.sum X'.over

end GroupoidOver

end Contraction
