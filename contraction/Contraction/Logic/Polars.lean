import Mathlib.Order.Concept
import Mathlib.CategoryTheory.Category.Basic

/-!
# Foci, polars and closure

Paper III (Logic) at 964c2c6a, Sections 3.1 and 3.3: Definition 3.2 (outcomes and foci,
LOG-015), Lemma 3.4 (polars, LOG-017), Lemma 3.5 (transfer, LOG-018), and the paragraph
"Transfer is the same as having a focus" before Section 3.3.

## The setting

Paper III works in the category `Prog` of interfaces and series at `1`. Here `C` is any category,
with two objects `I` and `K`:
* a *point* of an object `R` is a morphism `u : I ⟶ R`, and a *test* of `R` is `x : R ⟶ K`;
* the *outcome* of `u` against `x` is `u ≫ x : I ⟶ K`, Paper III's `x ∘ u`;
* a *focus* (`Focus I K`) is a predicate on the outcomes, and `u ⊥ x` (`Focus.Orthogonal`) when
  the focus accepts `u ≫ x`.

Paper III takes `K = I`, so that outcomes are scalars. Nothing in this module uses it: with
`K` arbitrary this is the setting of Hyland and Schalk's orthogonalities, whose tests take values
in an arbitrary object `⊥`, and a focus is their *focussed* orthogonality (their Example 5.1(2)).

A predicate on points is a set `Set (I ⟶ R)`, and `U ≤ V` is `U ⊆ V`. The polar of a predicate
on points is `Focus.polar`, the polar of a predicate on tests is `Focus.testPolar`; they are
Mathlib's `upperPolar` and `lowerPolar` (Mathlib/Order/Concept.lean) of the orthogonality
relation, so that Lemma 3.4 is formal concept analysis:
* the closed predicates on the points of `R` are the *extents* of the formal concepts of the
  relation `⊥` between the points and the tests of `R`, and the closed predicates on the tests
  are the *intents* (`Focus.isClosed_iff_isExtent`, `Focus.isTestClosed_iff_isIntent`);
* the complete lattice `C(R)` of Lemma 3.4(4) is Mathlib's concept lattice
  (`Focus.ClosedPredicates`, `Focus.closedEquiv`), and a concept is a pair `(U, X)` with
  `U = pol(X)` and `X = pol(U)`: a *tight type* on `R` (Definition 4.1(2)).

## Main declarations

* `Focus`, `Focus.Orthogonal`, `Focus.polar`, `Focus.testPolar`, `Focus.closure`,
  `Focus.testClosure`, `Focus.IsClosed`, `Focus.IsTestClosed`: Definition 3.2 and Section 3.3.
* Lemma 3.4: (1) `Focus.subset_testPolar_iff`; (2) `Focus.polar_anti`, `Focus.subset_closure`,
  `Focus.polar_closure`; (3) `Focus.isClosed_iff_exists`, `Focus.closure_subset_iff`;
  (4) `Focus.ClosedPredicates`, `Focus.closedEquiv`, `Focus.testClosedEquiv`,
  `Focus.extent_iInf`, `Focus.extent_iSup`, `Focus.iSup_ofObjects`, `Focus.extent_top`,
  `Focus.extent_bot`, `Focus.polar_iUnion`, `Focus.polarEquiv`, `Focus.polar_iInter`.
* Lemma 3.5: `Focus.orthogonal_comp_iff`, (T) `Focus.mapsTo_testPolar_iff`, (T′)
  `Focus.mapsTo_testPolar_iff_closure` and `Focus.mapsTo_testPolar_iff_testClosure`, and the last
  sentence `Focus.mapsTo_closure` and `Focus.mapsTo_testClosure`.
* The converse of transfer: `Focus.orthogonal_of_transfer`.

It uses Mathlib's `upperPolar`, `lowerPolar`, `Order.IsExtent`, `Order.IsIntent` and `Concept`,
and no declaration of the core or of the package.
-/

namespace Contraction.Logic

open CategoryTheory Set

universe v u

variable {C : Type u} [Category.{v} C]

/-- A *focus* (Paper III at 964c2c6a, Definition 3.2, LOG-015): a predicate on the outcomes
`I ⟶ K`; `q s` says that the focus accepts the outcome `s`. Paper III takes `K = I`, the outcomes
being its scalars. -/
def Focus (I K : C) : Type v := (I ⟶ K) → Prop

namespace Focus

variable {I K : C} (q : Focus I K) {R S : C}

/-- Orthogonality (Definition 3.2): the point `u` and the test `x` are orthogonal, `u ⊥ x`, when
the focus accepts their outcome `u ≫ x` (Paper III's `x ∘ u`). -/
def Orthogonal (u : I ⟶ R) (x : R ⟶ K) : Prop := q (u ≫ x)

/-- The polar `pol(U)` of a predicate `U` on the points of `R` (Section 3.3): the tests that every
point satisfying `U` passes. It is Mathlib's `upperPolar` of the orthogonality relation. -/
def polar (U : Set (I ⟶ R)) : Set (R ⟶ K) := upperPolar q.Orthogonal U

/-- The polar `pol(X)` of a predicate `X` on the tests of `R` (Section 3.3): the points that pass
every test satisfying `X`. It is Mathlib's `lowerPolar` of the orthogonality relation. -/
def testPolar (X : Set (R ⟶ K)) : Set (I ⟶ R) := lowerPolar q.Orthogonal X

/-- The closure `cl(U) := pol(pol(U))` of a predicate on the points (Section 3.3). -/
def closure (U : Set (I ⟶ R)) : Set (I ⟶ R) := q.testPolar (q.polar U)

/-- The closure `cl(X) := pol(pol(X))` of a predicate on the tests. -/
def testClosure (X : Set (R ⟶ K)) : Set (R ⟶ K) := q.polar (q.testPolar X)

/-- A predicate on the points is *closed* when it equals its closure (Section 3.3). -/
def IsClosed (U : Set (I ⟶ R)) : Prop := q.closure U = U

/-- A predicate on the tests is *closed* when it equals its closure. -/
def IsTestClosed (X : Set (R ⟶ K)) : Prop := q.testClosure X = X

theorem orthogonal_iff {u : I ⟶ R} {x : R ⟶ K} : q.Orthogonal u x ↔ q (u ≫ x) := Iff.rfl

theorem mem_polar {U : Set (I ⟶ R)} {x : R ⟶ K} : x ∈ q.polar U ↔ ∀ u ∈ U, q (u ≫ x) :=
  Iff.rfl

theorem mem_testPolar {X : Set (R ⟶ K)} {u : I ⟶ R} :
    u ∈ q.testPolar X ↔ ∀ x ∈ X, q (u ≫ x) :=
  Iff.rfl

theorem closure_eq_testPolar (U : Set (I ⟶ R)) : q.closure U = q.testPolar (q.polar U) := rfl

theorem testClosure_eq_polar (X : Set (R ⟶ K)) : q.testClosure X = q.polar (q.testPolar X) := rfl

/-! ## Lemma 3.4 (polars) -/

/-- **Lemma 3.4(1)** (Paper III at 964c2c6a, LOG-017): `U ≤ pol(X)` exactly when
`X ≤ pol(U)`. -/
theorem subset_testPolar_iff {U : Set (I ⟶ R)} {X : Set (R ⟶ K)} :
    U ⊆ q.testPolar X ↔ X ⊆ q.polar U :=
  subset_upperPolar_iff_subset_lowerPolar.symm

/-- **Lemma 3.4(2)**, first claim: the polar reverses the order. -/
theorem polar_anti {U U' : Set (I ⟶ R)} (h : U ⊆ U') : q.polar U' ⊆ q.polar U :=
  upperPolar_anti _ h

/-- **Lemma 3.4(2)**, first claim, for tests. -/
theorem testPolar_anti {X X' : Set (R ⟶ K)} (h : X ⊆ X') : q.testPolar X' ⊆ q.testPolar X :=
  lowerPolar_anti _ h

/-- **Lemma 3.4(2)**: `U ≤ cl(U)`. -/
theorem subset_closure (U : Set (I ⟶ R)) : U ⊆ q.closure U :=
  subset_lowerPolar_upperPolar _ U

/-- **Lemma 3.4(2)**, for tests: `X ≤ cl(X)`. -/
theorem subset_testClosure (X : Set (R ⟶ K)) : X ⊆ q.testClosure X :=
  subset_upperPolar_lowerPolar _ X

/-- **Lemma 3.4(2)**: `pol(cl(U)) = pol(U)`. -/
theorem polar_closure (U : Set (I ⟶ R)) : q.polar (q.closure U) = q.polar U :=
  upperPolar_lowerPolar_upperPolar _ U

/-- **Lemma 3.4(2)**, for tests: `pol(cl(X)) = pol(X)`. -/
theorem testPolar_testClosure (X : Set (R ⟶ K)) : q.testPolar (q.testClosure X) = q.testPolar X :=
  lowerPolar_upperPolar_lowerPolar _ X

theorem closure_mono {U U' : Set (I ⟶ R)} (h : U ⊆ U') : q.closure U ⊆ q.closure U' :=
  q.testPolar_anti (q.polar_anti h)

theorem testClosure_mono {X X' : Set (R ⟶ K)} (h : X ⊆ X') : q.testClosure X ⊆ q.testClosure X' :=
  q.polar_anti (q.testPolar_anti h)

/-- Polars are closed (Lemma 3.4(3)). -/
theorem isClosed_testPolar (X : Set (R ⟶ K)) : q.IsClosed (q.testPolar X) :=
  q.testPolar_testClosure X

/-- Polars are closed (Lemma 3.4(3)), for tests. -/
theorem isTestClosed_polar (U : Set (I ⟶ R)) : q.IsTestClosed (q.polar U) :=
  q.polar_closure U

theorem isClosed_closure (U : Set (I ⟶ R)) : q.IsClosed (q.closure U) :=
  q.isClosed_testPolar _

theorem isTestClosed_testClosure (X : Set (R ⟶ K)) : q.IsTestClosed (q.testClosure X) :=
  q.isTestClosed_polar _

/-- **Lemma 3.4(3)**: the closed predicates on the points are the polars `pol(X)`. -/
theorem isClosed_iff_exists {U : Set (I ⟶ R)} :
    q.IsClosed U ↔ ∃ X : Set (R ⟶ K), q.testPolar X = U :=
  ⟨fun h => ⟨q.polar U, h⟩, fun ⟨X, hX⟩ => hX ▸ q.isClosed_testPolar X⟩

/-- **Lemma 3.4(3)**, for tests. -/
theorem isTestClosed_iff_exists {X : Set (R ⟶ K)} :
    q.IsTestClosed X ↔ ∃ U : Set (I ⟶ R), q.polar U = X :=
  ⟨fun h => ⟨q.testPolar X, h⟩, fun ⟨U, hU⟩ => hU ▸ q.isTestClosed_polar U⟩

/-- The closed predicates on the points are Mathlib's *extents* of the orthogonality relation. -/
theorem isClosed_iff_isExtent {U : Set (I ⟶ R)} :
    q.IsClosed U ↔ Order.IsExtent q.Orthogonal U :=
  Order.isExtent_iff.symm

/-- The closed predicates on the tests are Mathlib's *intents* of the orthogonality relation. -/
theorem isTestClosed_iff_isIntent {X : Set (R ⟶ K)} :
    q.IsTestClosed X ↔ Order.IsIntent q.Orthogonal X :=
  Order.isIntent_iff.symm

/-- **Lemma 3.4(3)**: `cl(U)` is the least closed predicate above `U`. -/
theorem closure_subset_iff {U V : Set (I ⟶ R)} (hV : q.IsClosed V) :
    q.closure U ⊆ V ↔ U ⊆ V :=
  ⟨(q.subset_closure U).trans, fun h => (q.closure_mono h).trans hV.subset⟩

/-- **Lemma 3.4(3)**, for tests. -/
theorem testClosure_subset_iff {X Y : Set (R ⟶ K)} (hY : q.IsTestClosed Y) :
    q.testClosure X ⊆ Y ↔ X ⊆ Y :=
  ⟨(q.subset_testClosure X).trans, fun h => (q.testClosure_mono h).trans hY.subset⟩

theorem IsClosed.closure_eq {U : Set (I ⟶ R)} (hU : q.IsClosed U) : q.closure U = U := hU

theorem IsTestClosed.testClosure_eq {X : Set (R ⟶ K)} (hX : q.IsTestClosed X) :
    q.testClosure X = X := hX

theorem isClosed_univ : q.IsClosed (univ : Set (I ⟶ R)) :=
  (q.isClosed_iff_isExtent).2 Order.IsExtent.univ

theorem isTestClosed_univ : q.IsTestClosed (univ : Set (R ⟶ K)) :=
  (q.isTestClosed_iff_isIntent).2 Order.IsIntent.univ

/-- `true` is the polar of `false`. -/
theorem polar_empty : q.polar (∅ : Set (I ⟶ R)) = univ := upperPolar_empty _

/-- `true` is the polar of `false`, for tests. -/
theorem testPolar_empty : q.testPolar (∅ : Set (R ⟶ K)) = univ := lowerPolar_empty _

theorem polar_union (U U' : Set (I ⟶ R)) : q.polar (U ∪ U') = q.polar U ∩ q.polar U' :=
  upperPolar_union _ U U'

theorem testPolar_union (X X' : Set (R ⟶ K)) :
    q.testPolar (X ∪ X') = q.testPolar X ∩ q.testPolar X' :=
  lowerPolar_union _ X X'

theorem IsClosed.inter {U U' : Set (I ⟶ R)} (hU : q.IsClosed U) (hU' : q.IsClosed U') :
    q.IsClosed (U ∩ U') :=
  q.isClosed_iff_isExtent.2 ((q.isClosed_iff_isExtent.1 hU).inter (q.isClosed_iff_isExtent.1 hU'))

theorem IsTestClosed.inter {X X' : Set (R ⟶ K)} (hX : q.IsTestClosed X)
    (hX' : q.IsTestClosed X') : q.IsTestClosed (X ∩ X') :=
  q.isTestClosed_iff_isIntent.2
    ((q.isTestClosed_iff_isIntent.1 hX).inter (q.isTestClosed_iff_isIntent.1 hX'))

/-! ### Lemma 3.4(4): the complete lattice `C(R)` -/

variable (R) in
/-- The complete lattice `C(R)` of **Lemma 3.4(4)** (Paper III at 964c2c6a, LOG-017): Mathlib's
concept lattice of the orthogonality relation between the points and the tests of `R`. A concept
`c` is a closed predicate `c.extent` on the points with its polar `c.intent`, the order is the
order of the extents (`Focus.closedEquiv`), and the complete lattice is Mathlib's. A concept is
also a tight type on `R` (Definition 4.1(2)). -/
abbrev ClosedPredicates : Type v := Concept (I ⟶ R) (R ⟶ K) q.Orthogonal

variable (R) in
/-- **Lemma 3.4(4)**: the closed predicates on the points of `R`, ordered by `≤`, are the
concept lattice `C(R)`, through the extent. -/
def closedEquiv : {U : Set (I ⟶ R) // q.IsClosed U} ≃o q.ClosedPredicates R where
  toFun U := Concept.ofIsExtent _ U.1 (q.isClosed_iff_isExtent.1 U.2)
  invFun c := ⟨c.extent, q.isClosed_iff_isExtent.2 c.isExtent_extent⟩
  left_inv _ := rfl
  right_inv _ := Concept.ext rfl
  map_rel_iff' := Iff.rfl

variable (R) in
/-- **Lemma 3.4(4)**: the closed predicates on the tests of `R` are the concept lattice in the
reverse order, through the intent. -/
def testClosedEquiv : {X : Set (R ⟶ K) // q.IsTestClosed X} ≃o (q.ClosedPredicates R)ᵒᵈ where
  toFun X := OrderDual.toDual (Concept.ofIsIntent _ X.1 (q.isTestClosed_iff_isIntent.1 X.2))
  invFun c := ⟨(OrderDual.ofDual c).intent,
    q.isTestClosed_iff_isIntent.2 (OrderDual.ofDual c).isIntent_intent⟩
  left_inv _ := rfl
  right_inv _ := Concept.ext' rfl
  map_rel_iff' {X Y} :=
    (Concept.intent_subset_intent_iff
      (c := Concept.ofIsIntent _ X.1 (q.isTestClosed_iff_isIntent.1 X.2))
      (d := Concept.ofIsIntent _ Y.1 (q.isTestClosed_iff_isIntent.1 Y.2))).symm

@[simp] theorem closedEquiv_apply_extent (U : {U : Set (I ⟶ R) // q.IsClosed U}) :
    (q.closedEquiv R U).extent = U.1 := rfl

@[simp] theorem closedEquiv_apply_intent (U : {U : Set (I ⟶ R) // q.IsClosed U}) :
    (q.closedEquiv R U).intent = q.polar U.1 := rfl

/-- The extent of the concept generated by `U` is `cl(U)`: Mathlib's `Concept.ofObjects` is the
closure with its values in `C(R)`. -/
theorem extent_ofObjects (U : Set (I ⟶ R)) :
    (Concept.ofObjects q.Orthogonal U).extent = q.closure U := rfl

/-- **Lemma 3.4(4)**: the meet in `C(R)` is the pointwise "and". -/
theorem extent_iInf {ι : Sort*} (c : ι → q.ClosedPredicates R) :
    (⨅ i, c i).extent = ⋂ i, (c i).extent :=
  Concept.extent_iInf c

/-- **Lemma 3.4(4)**: the join in `C(R)` is `⋁ᵢ Uᵢ = cl(Uᵢ for some i)`. -/
theorem extent_iSup {ι : Sort*} (c : ι → q.ClosedPredicates R) :
    (⨆ i, c i).extent = q.closure (⋃ i, (c i).extent) := by
  rw [Concept.extent_iSup, closure_eq_testPolar, polar, upperPolar_iUnion]
  simp only [Concept.upperPolar_extent]
  rfl

/-- **Lemma 3.4(4)**: `⋁ᵢ cl(Eᵢ) = cl(Eᵢ for some i)` for all predicates `Eᵢ`. -/
theorem iSup_ofObjects {ι : Sort*} (E : ι → Set (I ⟶ R)) :
    ⨆ i, Concept.ofObjects q.Orthogonal (E i) = Concept.ofObjects q.Orthogonal (⋃ i, E i) := by
  have gc : GaloisConnection (Concept.ofObjects (q.Orthogonal (R := R))) Concept.extent :=
    fun _ _ => Concept.ofObjects_le_iff
  rw [← Set.iSup_eq_iUnion, gc.l_iSup]

/-- **Lemma 3.4(4)**, for the extents: `⋁ᵢ cl(Eᵢ) = cl(Eᵢ for some i)`. -/
theorem closure_iUnion_closure {ι : Sort*} (E : ι → Set (I ⟶ R)) :
    q.closure (⋃ i, q.closure (E i)) = q.closure (⋃ i, E i) := by
  have := congrArg Concept.extent (q.iSup_ofObjects E)
  rwa [q.extent_iSup] at this

/-- **Lemma 3.4(4)**: the top of `C(R)` is `true`. -/
theorem extent_top : (⊤ : q.ClosedPredicates R).extent = univ := rfl

/-- **Lemma 3.4(4)**: the bottom of `C(R)` is `cl(false)`. -/
theorem extent_bot : (⊥ : q.ClosedPredicates R).extent = q.closure ∅ := by
  change lowerPolar _ univ = q.testPolar (q.polar ∅)
  rw [polar_empty]
  rfl

/-- **Lemma 3.4(4)**: the polar of "`Uᵢ` for some `i`" is the meet `⋀ᵢ pol(Uᵢ)`. -/
theorem polar_iUnion {ι : Sort*} (U : ι → Set (I ⟶ R)) :
    q.polar (⋃ i, U i) = ⋂ i, q.polar (U i) :=
  upperPolar_iUnion _ U

theorem testPolar_iUnion {ι : Sort*} (X : ι → Set (R ⟶ K)) :
    q.testPolar (⋃ i, X i) = ⋂ i, q.testPolar (X i) :=
  lowerPolar_iUnion _ X

variable (R) in
/-- **Lemma 3.4(4)**: `pol` is an order-reversing bijection from the closed predicates on the
points onto the closed predicates on the tests, with the inverse `pol`. -/
def polarEquiv :
    {U : Set (I ⟶ R) // q.IsClosed U} ≃o {X : Set (R ⟶ K) // q.IsTestClosed X}ᵒᵈ where
  toFun U := OrderDual.toDual ⟨q.polar U.1, q.isTestClosed_polar U.1⟩
  invFun X := ⟨q.testPolar (OrderDual.ofDual X).1, q.isClosed_testPolar _⟩
  left_inv U := Subtype.ext U.2
  right_inv X := Subtype.ext (OrderDual.ofDual X).2
  map_rel_iff' := by
    intro U V
    change q.polar V.1 ⊆ q.polar U.1 ↔ U.1 ⊆ V.1
    refine ⟨fun h => ?_, q.polar_anti⟩
    rw [← U.2, ← V.2]
    exact q.testPolar_anti h

/-- **Lemma 3.4(4)**: `pol` sends the join `⋁ᵢ Uᵢ = cl(Uᵢ for some i)` to the meet of the
polars. -/
theorem polar_closure_iUnion {ι : Sort*} (U : ι → Set (I ⟶ R)) :
    q.polar (q.closure (⋃ i, U i)) = ⋂ i, q.polar (U i) := by
  rw [polar_closure, polar_iUnion]

/-- **Lemma 3.4(4)**: `pol` sends the meet of closed predicates to the join
`cl(pol(Uᵢ) for some i)` of their polars. -/
theorem polar_iInter {ι : Sort*} {U : ι → Set (I ⟶ R)} (hU : ∀ i, q.IsClosed (U i)) :
    q.polar (⋂ i, U i) = q.testClosure (⋃ i, q.polar (U i)) := by
  have : (⋂ i, U i) = q.testPolar (⋃ i, q.polar (U i)) := by
    rw [testPolar_iUnion]
    exact iInter_congr fun i => (hU i).symm
  rw [this]
  rfl

/-! ## Lemma 3.5 (transfer)

A morphism `f : R ⟶ S` acts on the points by `u ↦ u ≫ f` and on the tests by `y ↦ f ≫ y`.
"`f` sends `U` into `V`", `f ∘ U ≤ V`, is `MapsTo (· ≫ f) U V`, and `Y ∘ f ≤ X` is
`MapsTo (f ≫ ·) Y X`. -/

/-- **Lemma 3.5** (Paper III at 964c2c6a, LOG-018): `f ∘ u ⊥ y` exactly when `u ⊥ y ∘ f`, by
associativity. -/
theorem orthogonal_comp_iff (f : R ⟶ S) {u : I ⟶ R} {y : S ⟶ K} :
    q.Orthogonal (u ≫ f) y ↔ q.Orthogonal u (f ≫ y) := by
  rw [Orthogonal, Orthogonal, Category.assoc]

/-- **Lemma 3.5 (T)**: `f ∘ U ≤ pol(Y)` exactly when `Y ∘ f ≤ pol(U)`. -/
theorem mapsTo_testPolar_iff (f : R ⟶ S) {U : Set (I ⟶ R)} {Y : Set (S ⟶ K)} :
    MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (f ≫ ·) Y (q.polar U) :=
  ⟨fun h _ hy _ hu => (q.orthogonal_comp_iff f).1 (h hu hy),
    fun h _ hu _ hy => (q.orthogonal_comp_iff f).2 (h hy hu)⟩

/-- **Lemma 3.5 (T′)**: `f ∘ U ≤ pol(Y)` exactly when `f ∘ cl(U) ≤ pol(Y)`. -/
theorem mapsTo_testPolar_iff_closure (f : R ⟶ S) {U : Set (I ⟶ R)} {Y : Set (S ⟶ K)} :
    MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (· ≫ f) (q.closure U) (q.testPolar Y) := by
  rw [q.mapsTo_testPolar_iff, q.mapsTo_testPolar_iff, polar_closure]

/-- **Lemma 3.5 (T′)**: `f ∘ U ≤ pol(Y)` exactly when `cl(Y) ∘ f ≤ pol(U)`. -/
theorem mapsTo_testPolar_iff_testClosure (f : R ⟶ S) {U : Set (I ⟶ R)} {Y : Set (S ⟶ K)} :
    MapsTo (· ≫ f) U (q.testPolar Y) ↔ MapsTo (f ≫ ·) (q.testClosure Y) (q.polar U) := by
  rw [← q.mapsTo_testPolar_iff, testPolar_testClosure]

/-- **Lemma 3.5**, last sentence: if `V` is closed and `f ∘ U ≤ V`, then `f ∘ cl(U) ≤ V`. -/
theorem mapsTo_closure (f : R ⟶ S) {U : Set (I ⟶ R)} {V : Set (I ⟶ S)} (hV : q.IsClosed V)
    (h : MapsTo (· ≫ f) U V) : MapsTo (· ≫ f) (q.closure U) V := by
  have h' : MapsTo (· ≫ f) U (q.closure V) := by rw [hV]; exact h
  have := (q.mapsTo_testPolar_iff_closure f (Y := q.polar V)).1 h'
  rwa [← closure_eq_testPolar, hV] at this

/-- **Lemma 3.5**, last sentence: if `X` is closed and `Y ∘ f ≤ X`, then `cl(Y) ∘ f ≤ X`. -/
theorem mapsTo_testClosure (f : R ⟶ S) {X : Set (R ⟶ K)} {Y : Set (S ⟶ K)}
    (hX : q.IsTestClosed X) (h : MapsTo (f ≫ ·) Y X) : MapsTo (f ≫ ·) (q.testClosure Y) X := by
  have h' : MapsTo (f ≫ ·) Y (q.testClosure X) := by rw [hX]; exact h
  have h'' := (q.mapsTo_testPolar_iff_testClosure f (U := q.testPolar X)).1
    ((q.mapsTo_testPolar_iff f).2 h')
  rwa [← testClosure_eq_polar, hX] at h''

/-- A morphism that sends `U` into `V` sends `cl(U)` into `cl(V)`. -/
theorem mapsTo_closure_closure (f : R ⟶ S) {U : Set (I ⟶ R)} {V : Set (I ⟶ S)}
    (h : MapsTo (· ≫ f) U V) : MapsTo (· ≫ f) (q.closure U) (q.closure V) :=
  q.mapsTo_closure f (q.isClosed_closure V) (h.mono_right (q.subset_closure V))

/-- A morphism that pulls `Y` back into `X` pulls `cl(Y)` back into `cl(X)`. -/
theorem mapsTo_testClosure_testClosure (f : R ⟶ S) {X : Set (R ⟶ K)} {Y : Set (S ⟶ K)}
    (h : MapsTo (f ≫ ·) Y X) : MapsTo (f ≫ ·) (q.testClosure Y) (q.testClosure X) :=
  q.mapsTo_testClosure f (q.isTestClosed_testClosure X) (h.mono_right (q.subset_testClosure X))

end Focus

/-- **Transfer is the same as having a focus** (Paper III at 964c2c6a, the paragraph before
Section 3.3): if every object `R` carries a relation `r R` between its points and its tests such
that `f ∘ u` and `y` are related exactly when `u` and `y ∘ f` are, then these relations are the
orthogonality of the focus `s ↦ r I (𝟙 I) s`. -/
theorem Focus.orthogonal_of_transfer {I K : C} (r : ∀ R : C, (I ⟶ R) → (R ⟶ K) → Prop)
    (h : ∀ {R S : C} (f : R ⟶ S) (u : I ⟶ R) (y : S ⟶ K), r S (u ≫ f) y ↔ r R u (f ≫ y))
    {R : C} (u : I ⟶ R) (x : R ⟶ K) :
    r R u x ↔ Focus.Orthogonal (fun s : I ⟶ K => r I (𝟙 I) s) u x := by
  have := h u (𝟙 I) x
  rwa [Category.id_comp] at this

end Contraction.Logic
