import TranscendentalSyntaxMathlib.Algebra.FamilyComponents
import TranscendentalSyntaxMathlib.Algebra.FibredSeries
import TranscendentalSyntaxMathlib.ContractionSystems.PlacedFamilies

/-!
# Interactions of a groupoid over the groupoid of configurations

Paper II (Algebra) at main 0e8f3800, Section 3.4, the paragraph before Theorem 3.15 (ALG-022): an
*interaction* of a groupoid `X` over `R_k` is a pair `Γ = (F, N)` of a family `F` of objects and a
matching `N` of `C_F`; an isomorphism `(F, N) → (F', N')` is a morphism of `Fam(X)` whose bijection
of positions carries `N` onto `N'`. It has the weight `m(N) w(F)`, the degree `n(F)` and the value
`val(F, N)`.

Here a set of pairs of positions of a family is a set of marked pairs for the positions functor
with marks in `Unit`, that is with no marks, and the interactions with a property of their
matchings kept by the morphisms of families are the category of elements of the functor
`IndexedFamily.PairProperty.pairSets` from the families to the sets of their matchings with the
property: the isomorphisms of the paper are exactly its morphisms. The families are indexed by
finite types in `Type`. For a selection `σ = (m, q)`:

* `IsInteraction σ F N`: `N` is a matching of `F`, complete for `q`, with `m(N) ≠ 0`;
  `interactionProperty σ` is that property, `Interactions σ` the groupoid of these interactions,
  and `ConnectedInteractions σ` that of the connected ones (`IndexedFamily.PairProperty.connected`),
  the groupoids of Theorem 3.15.
* `pairsValued`: the valued groupoid of interactions, with the weight `m(N) w(F)`, the degree `n(F)`
  and the value `val(F, N)` in `Λ(𝕂)`, under (C1) and (C2), which make the value constant on
  isomorphism classes; `interactionsValued` and `connectedValued`.
* `finiteInEachDegree_pairsValued`: the groupoid of interactions is finite in each degree when `X`
  is and has degrees at least `1`; `one_le_connectedValued_degree`: connected interactions have
  degree at least `1`.

The package declarations used are `Selection` with `marks` and `required`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`), `GroupoidOver` with `toValued`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`), `ValuedGroupoid`
with `FiniteInEachDegree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`),
`finiteInEachDegree_elements` (`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`),
`IndexedFamily`, `ValuedGroupoid.indexedFamilies` and
`ValuedGroupoid.FiniteInEachDegree.indexedFamilies`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), `IndexedFamily.MarkedPairs` with
`map_pairs`, `IndexedFamily.PairProperty` with `pairSets`, `Elements`, `val_eq_map_of_hom` and
`connected` (`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`), and
`GroupoidOver.positionsFunctor`, `FamPos`, `posMap`, `IsFamMatching`, `isFamMatching_image`,
`famMarks`, `famMarks_image`, `FamComplete`, `famComplete_image`, `famValue` and `famValue_image`
(`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`).
No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory

universe u v

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-! ## Sets of pairs with a property -/

/-- A family has finitely many sets of pairs of positions with a property. -/
instance (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (F : IndexedFamily Y) : Finite (P.pairSets.obj F) :=
  Finite.of_injective
    (fun A : {A : IndexedFamily.MarkedPairs X.positionsFunctor Unit F // P.holds F A} =>
      A.1.pairs)
    (by
      intro A B h
      exact Subtype.ext (IndexedFamily.MarkedPairs.ext h (funext fun _ => rfl)))

noncomputable instance (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (F : IndexedFamily Y) : Fintype (P.pairSets.obj F) :=
  Fintype.ofFinite _

/-! ## Interactions and connected interactions of a selection -/

/-- `N` is an *interaction* matching of `F` for a selection `σ = (m, q)`: a matching complete for
`q` whose pairs have nonzero marks. -/
def IsInteraction (σ : Selection k Ty) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    Prop :=
  X.IsFamMatching F N ∧ X.FamComplete σ.required F N ∧ X.famMarks σ.marks F N ≠ 0

/-- The interaction matchings of a selection, a property of sets of pairs with no marks kept by
morphisms. -/
def interactionProperty (σ : Selection k Ty) :
    IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit where
  holds F A := X.IsInteraction σ F A.pairs
  holds_map f A := by
    rw [IndexedFamily.MarkedPairs.map_pairs, IsInteraction, IsInteraction, isFamMatching_image,
      famComplete_image, famMarks_image]

/-- **The groupoid of the interactions** of `X` for a selection `σ = (m, q)`: complete for `q`,
with nonzero marks. -/
abbrev Interactions (σ : Selection k Ty) : Type _ := (X.interactionProperty σ).Elements

/-- **The groupoid of the connected interactions** of `X` for a selection. -/
abbrev ConnectedInteractions (σ : Selection k Ty) : Type _ :=
  (X.interactionProperty σ).connected.Elements

/-! ## The valued groupoid of interactions -/

variable {X} [Infinite Pos]

/-- **The valued groupoid of interactions** with a property of matchings: the interaction `(F, N)`
has the weight `m(N) w(F)`, the degree `n(F)` and the value `val(F, N)`; under (C1) and (C2) the
value is constant on isomorphism classes. -/
noncomputable def pairsValued (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (hP : ∀ {F A}, P.holds F A → X.IsFamMatching F A.pairs) :
    ValuedGroupoid k K.ClassAlgebra P.Elements where
  weight e := X.famMarks m e.obj e.val.1.pairs * X.toValued.indexedFamilies.weight e.obj
  degree e := X.toValued.indexedFamilies.degree e.obj
  value e := X.famValue e.obj e.val.1.pairs
  weight_eq_of_hom f := by
    rw [IndexedFamily.PairProperty.val_eq_map_of_hom f, IndexedFamily.MarkedPairs.map_pairs,
      famMarks_image, X.toValued.indexedFamilies.weight_eq_of_hom f.hom]
  degree_eq_of_hom f := X.toValued.indexedFamilies.degree_eq_of_hom f.hom
  value_eq_of_hom {e _} f := by
    rw [IndexedFamily.PairProperty.val_eq_map_of_hom f, IndexedFamily.MarkedPairs.map_pairs,
      famValue_image h1 h2 f.hom (hP e.val.2)]

theorem pairsValued_weight (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (hP : ∀ {F A}, P.holds F A → X.IsFamMatching F A.pairs) (e : P.Elements) :
    (pairsValued h1 h2 m P hP).weight e =
      X.famMarks m e.obj e.val.1.pairs * ∏ v, X.weight (e.obj.member v) :=
  rfl

theorem pairsValued_degree (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (hP : ∀ {F A}, P.holds F A → X.IsFamMatching F A.pairs) (e : P.Elements) :
    (pairsValued h1 h2 m P hP).degree e = ∑ v, X.degree (e.obj.member v) :=
  rfl

theorem pairsValued_value (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (hP : ∀ {F A}, P.holds F A → X.IsFamMatching F A.pairs) (e : P.Elements) :
    (pairsValued h1 h2 m P hP).value e = X.famValue e.obj e.val.1.pairs :=
  rfl

/-- The groupoid of interactions with a property is finite in each degree when `X` is and has
degrees at least `1`. -/
theorem finiteInEachDegree_pairsValued (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : IndexedFamily.PairProperty.{u, v, _, 0, 0} X.positionsFunctor Unit)
    (hP : ∀ {F A}, P.holds F A → X.IsFamMatching F A.pairs) (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) : (pairsValued h1 h2 m P hP).FiniteInEachDegree :=
  finiteInEachDegree_elements _ X.toValued.indexedFamilies.degree
    (fun f => X.toValued.indexedFamilies.degree_eq_of_hom f) (fun _ => rfl)
    (ValuedGroupoid.FiniteInEachDegree.indexedFamilies X.toValued hn hX)

variable (X) in
/-- The valued groupoid of the interactions of a selection, under (C1) and (C2). -/
noncomputable abbrev interactionsValued (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection k Ty) : ValuedGroupoid k K.ClassAlgebra (X.Interactions σ) :=
  pairsValued h1 h2 σ.marks (X.interactionProperty σ) fun h => h.1

variable (X) in
/-- The valued groupoid of the connected interactions of a selection, under (C1) and (C2). -/
noncomputable abbrev connectedValued (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection k Ty) : ValuedGroupoid k K.ClassAlgebra (X.ConnectedInteractions σ) :=
  pairsValued h1 h2 σ.marks (X.interactionProperty σ).connected fun h => h.1.1

/-- Connected interactions have degree at least `1`, when the objects of `X` do. -/
theorem one_le_connectedValued_degree (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection k Ty)
    (hn : ∀ y, 1 ≤ X.degree y) (e : X.ConnectedInteractions σ) :
    1 ≤ (X.connectedValued h1 h2 σ).degree e := by
  obtain ⟨v⟩ := e.val.2.2.1
  rw [pairsValued_degree h1 h2 σ.marks (X.interactionProperty σ).connected fun h => h.1.1]
  exact (hn _).trans (Finset.single_le_sum (f := fun w => X.degree (e.obj.member w))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

end GroupoidOver

end LinearContractionSystem

end Contraction
