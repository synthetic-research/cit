import TranscendentalSyntaxMathlib.Algebra.FibredSeries
import TranscendentalSyntaxMathlib.ContractionSystems.PlacedFamilies

/-!
# Interactions of a groupoid over the groupoid of configurations

Paper II (Algebra) at main 0e8f3800, Section 3.4, the paragraph before Theorem 3.15 (ALG-022): an
*interaction* of a groupoid `X` over `R_k` is a pair `Γ = (F, N)` of a family `F` of objects and a
matching `N` of `C_F`; an isomorphism `(F, N) → (F', N')` is a morphism of `Fam(X)` whose bijection
of positions carries `N` onto `N'`. It has the weight `m(N) w(F)`, the degree `n(F)` and the value
`val(F, N)`.

Here the interactions with a property of their matchings kept by the morphisms of families are the
category of elements of the functor `pairSets` from the families to the sets of their matchings
with the property: the isomorphisms of the paper are exactly its morphisms. For a selection
`σ = (m, q)`:

* `IsInteraction σ F N`: `N` is a matching of `F`, complete for `q`, with `m(N) ≠ 0`;
  `Interactions σ` is the groupoid of these interactions, and `ConnectedInteractions σ` that of
  the connected ones, the groupoids of Theorem 3.15.
* `pairsValued`: the valued groupoid of interactions, with the weight `m(N) w(F)`, the degree `n(F)`
  and the value `val(F, N)` in `Λ(𝕂)`, under (C1) and (C2), which make the value constant on
  isomorphism classes; `interactionsValued` and `connectedValued`.
* `finiteInEachDegree_pairsValued`: the groupoid of interactions is finite in each degree when `X`
  is and has degrees at least `1`; `one_le_connectedValued_degree`: connected interactions have
  degree at least `1`.

The package declarations used are `Selection` with `marks` and `required`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectionLaw.lean`), `GroupoidOver` with
`toValued` (`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`),
`ValuedGroupoid` with `FiniteInEachDegree`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), `finiteInEachDegree_elements`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`), `IndexedFamily`,
`ValuedGroupoid.indexedFamilies` and `ValuedGroupoid.FiniteInEachDegree.indexedFamilies`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), and `GroupoidOver.FamPos`, `posMap`,
`image_posMap_id`, `image_posMap_comp`, `IsFamMatching`, `isFamMatching_image`, `famMarks`,
`famMarks_image`, `FamComplete`, `famComplete_image`, `FamConnected`, `famConnected_image`,
`famValue` and `famValue_image`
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

/-- A property of the sets of pairs of positions of families, kept by the morphisms of families.
The families are indexed by finite types in `Type`. -/
structure PairProperty where
  /-- The property. -/
  holds : ∀ F : IndexedFamily.{u, 0} Y, Finset (Sym2 (X.FamPos F)) → Prop
  holds_image {F F' : IndexedFamily.{u, 0} Y} (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) :
    holds F' (N.image (Sym2.map (X.posMap f))) ↔ holds F N
  isFamMatching {F : IndexedFamily.{u, 0} Y} {N : Finset (Sym2 (X.FamPos F))} :
    holds F N → X.IsFamMatching F N

variable {X}

/-- The functor from the families to the sets of their pairs of positions with a property. -/
def pairSets (P : X.PairProperty) : IndexedFamily Y ⥤ Type _ where
  obj F := {N : Finset (Sym2 (X.FamPos F)) // P.holds F N}
  map f := ↾fun N => ⟨N.1.image (Sym2.map (X.posMap f)), (P.holds_image f N.1).2 N.2⟩
  map_id F := by
    ext N a
    exact Iff.of_eq (congrArg (a ∈ ·) (X.image_posMap_id N.1))
  map_comp f g := by
    ext N a
    exact Iff.of_eq (congrArg (a ∈ ·) (X.image_posMap_comp f g N.1))

theorem pairSets_map_val (P : X.PairProperty) {F F' : IndexedFamily Y} (f : F ⟶ F')
    (N : (pairSets P).obj F) : ((pairSets P).map f N).1 = N.1.image (Sym2.map (X.posMap f)) :=
  rfl

/-- The matching of the target of a morphism of interactions is the image of that of its source. -/
theorem val_eq_image_of_hom {P : X.PairProperty} {e e' : (pairSets P).Elements} (f : e ⟶ e') :
    e'.val.1 = e.val.1.image (Sym2.map (X.posMap f.hom)) :=
  (congrArg Subtype.val f.map_val).symm

instance (P : X.PairProperty) (F : IndexedFamily Y) : Finite ((pairSets P).obj F) :=
  Finite.of_injective (fun N : {N : Finset (Sym2 (X.FamPos F)) // P.holds F N} => N.1)
    Subtype.val_injective

noncomputable instance (P : X.PairProperty) (F : IndexedFamily Y) :
    Fintype ((pairSets P).obj F) :=
  Fintype.ofFinite _

/-! ## Interactions and connected interactions of a selection -/

variable (X) in
/-- `N` is an *interaction* matching of `F` for a selection `σ = (m, q)`: a matching complete for
`q` whose pairs have nonzero marks. -/
def IsInteraction (σ : Selection k Ty) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    Prop :=
  X.IsFamMatching F N ∧ X.FamComplete σ.required F N ∧ X.famMarks σ.marks F N ≠ 0

variable (X) in
/-- The interaction matchings of a selection, a property kept by morphisms. -/
def interactionProperty (σ : Selection k Ty) : X.PairProperty where
  holds := X.IsInteraction σ
  holds_image f N := by
    rw [IsInteraction, IsInteraction, isFamMatching_image, famComplete_image, famMarks_image]
  isFamMatching h := h.1

variable (X) in
/-- The connected interaction matchings of a selection, a property kept by morphisms. -/
def connectedProperty (σ : Selection k Ty) : X.PairProperty where
  holds F N := X.IsInteraction σ F N ∧ X.FamConnected F N
  holds_image f N := by
    rw [IsInteraction, IsInteraction, isFamMatching_image, famComplete_image, famMarks_image,
      famConnected_image]
  isFamMatching h := h.1.1

variable (X) in
/-- **The groupoid of the interactions** of `X` for a selection `σ = (m, q)`: complete for `q`,
with nonzero marks. -/
abbrev Interactions (σ : Selection k Ty) : Type _ := (pairSets (X.interactionProperty σ)).Elements

variable (X) in
/-- **The groupoid of the connected interactions** of `X` for a selection. -/
abbrev ConnectedInteractions (σ : Selection k Ty) : Type _ :=
  (pairSets (X.connectedProperty σ)).Elements

/-! ## The valued groupoid of interactions -/

variable [Infinite Pos]

/-- **The valued groupoid of interactions** with a property: the interaction `(F, N)` has the
weight `m(N) w(F)`, the degree `n(F)` and the value `val(F, N)`; under (C1) and (C2) the value is
constant on isomorphism classes. -/
noncomputable def pairsValued (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : X.PairProperty) : ValuedGroupoid k K.ClassAlgebra (pairSets P).Elements where
  weight e := X.famMarks m e.obj e.val.1 * X.toValued.indexedFamilies.weight e.obj
  degree e := X.toValued.indexedFamilies.degree e.obj
  value e := X.famValue e.obj e.val.1
  weight_eq_of_hom f := by
    rw [val_eq_image_of_hom f, famMarks_image, X.toValued.indexedFamilies.weight_eq_of_hom f.hom]
  degree_eq_of_hom f := X.toValued.indexedFamilies.degree_eq_of_hom f.hom
  value_eq_of_hom {e _} f := by
    rw [val_eq_image_of_hom f, famValue_image h1 h2 f.hom (P.isFamMatching e.val.2)]

theorem pairsValued_weight (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : X.PairProperty) (e : (pairSets P).Elements) :
    (pairsValued h1 h2 m P).weight e =
      X.famMarks m e.obj e.val.1 * ∏ v, X.weight (e.obj.member v) :=
  rfl

theorem pairsValued_degree (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : X.PairProperty) (e : (pairSets P).Elements) :
    (pairsValued h1 h2 m P).degree e = ∑ v, X.degree (e.obj.member v) :=
  rfl

theorem pairsValued_value (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : X.PairProperty) (e : (pairSets P).Elements) :
    (pairsValued h1 h2 m P).value e = X.famValue e.obj e.val.1 :=
  rfl

/-- The groupoid of interactions with a property is finite in each degree when `X` is and has
degrees at least `1`. -/
theorem finiteInEachDegree_pairsValued (h1 : K.TypesKept) (h2 : K.Natural) (m : Sym2 Ty → k)
    (P : X.PairProperty) (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (pairsValued h1 h2 m P).FiniteInEachDegree :=
  finiteInEachDegree_elements _ X.toValued.indexedFamilies.degree
    (fun f => X.toValued.indexedFamilies.degree_eq_of_hom f) (fun _ => rfl)
    (ValuedGroupoid.FiniteInEachDegree.indexedFamilies X.toValued hn hX)

variable (X) in
/-- The valued groupoid of the interactions of a selection, under (C1) and (C2). -/
noncomputable abbrev interactionsValued (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection k Ty) : ValuedGroupoid k K.ClassAlgebra (X.Interactions σ) :=
  pairsValued h1 h2 σ.marks (X.interactionProperty σ)

variable (X) in
/-- The valued groupoid of the connected interactions of a selection, under (C1) and (C2). -/
noncomputable abbrev connectedValued (h1 : K.TypesKept) (h2 : K.Natural)
    (σ : Selection k Ty) : ValuedGroupoid k K.ClassAlgebra (X.ConnectedInteractions σ) :=
  pairsValued h1 h2 σ.marks (X.connectedProperty σ)

/-- Connected interactions have degree at least `1`, when the objects of `X` do. -/
theorem one_le_connectedValued_degree (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection k Ty)
    (hn : ∀ y, 1 ≤ X.degree y) (e : X.ConnectedInteractions σ) :
    1 ≤ (X.connectedValued h1 h2 σ).degree e := by
  obtain ⟨v⟩ := e.val.2.2.1
  rw [pairsValued_degree]
  exact (hn _).trans (Finset.single_le_sum (f := fun w => X.degree (e.obj.member w))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

end GroupoidOver

end LinearContractionSystem

end Contraction
