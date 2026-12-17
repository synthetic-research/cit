import TranscendentalSyntaxMathlib.Connections.Observation

/-!
# No best closing

Paper III (Logic) at main bf83d994: Theorem 4.7 (no best closing, LOG-034), items 1, 2 and 3(a),
and the last sentence of Example 4.4 (an interval on one symbol, LOG-031).

Items 1 and 2 hold in any category with a focus `q : Focus I K` in which `false` is closed on the
points and on the tests of every object, the standing hypothesis of Theorem 4.7 (in `Prog`, a
focus that rejects an absorbing scalar, by Proposition 3.14(1), `Prog.isClosed_empty_of_not`):
* `CompatibleType.IntervalReflection` and `CompatibleType.IntervalCoreflection`: a reflection and a
  coreflection of a compatible type into the interval types;
* (1) if `(R, false, Y)` has a reflection, `Y` has a largest closed predicate below it
  (`CompatibleType.exists_greatest_of_reflection`); dually, if `(R, U, false)` has a
  coreflection, `U` has a largest closed predicate below it
  (`CompatibleType.exists_greatest_of_coreflection`);
* (2) if the inclusion of the interval types has a left adjoint, "`Y_i` for some `i`" is closed for
  every family of closed predicates `Y_i` on the tests of an object
  (`CompatibleType.isTestClosed_iUnion_of_isRightAdjoint`); if it has a right adjoint, the same
  holds on the points (`CompatibleType.isClosed_iUnion_of_isLeftAdjoint`). Paper III gets each
  claim from either adjoint by the duality of `Prog`, which sends the points of `R` to the tests
  of `R*`; here each adjoint gives one side.

Item 3(a), on the scalars of a category with commuting scalars that are zero-sum-free and
nontrivial: at a focus that rejects `ζ` and is not absorbing, `(I, false, {ζ} ∨ q)` has no
reflection and `(I, {ζ} ∨ q, false)` no coreflection, and the inclusion of the interval types has
neither a left nor a right adjoint (`CompatibleType.no_adjoint_of_not_isAbsorbing`). For `Prog`
over any model of the rules with a scalar `z ≠ ζ` that absorbs every scalar and zero-sum-free
scalars, the standing hypothesis follows (Proposition 3.12(1)): `Prog.no_adjoint_of_not_isAbsorbing`.

Example 4.4, last sentence: when `false` is closed on the points and the tests of `I`,
`(I, false, false) = ⟨false, true⟩` is an interval type that is not tight
(`CompatibleType.isInterval_ofTests_empty`, `CompatibleType.not_isTight_ofTests_empty`; for
`Prog`, `Prog.isInterval_not_isTight_ofTests_empty`).

It uses `CompatibleType`, `CompatibleType.IsInterval`, `CompatibleType.IsTight`, `IntervalType`,
`Focus.mapsTo_closure`, `Focus.mapsTo_testClosure`, `Focus.isTestClosed_absorbed`,
`Focus.isTestClosed_accepted`, `Focus.isClosed_absorbed` and `Focus.isClosed_accepted`
(`Types/`); `Focus.absorbed_eq_singleton_iff`, `Focus.not_isClosed_union`,
`Focus.not_isTestClosed_union`, `Prog.not_and_satisfiesU0_of_not_isAbsorbing` and
`Prog.isClosed_empty_of_not` (`Connections/`); and `Prog.scalar_comp_comm` (`ExecutionRules/`).
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

universe v u

namespace CompatibleType

variable {C : Type u} [Category.{v} C] {I K : C}

/-! ### The types `(R, false, Y)` and `(R, U, false)` -/

variable (q : Focus I K) in
/-- The compatible type `(R, false, Y)`: no point, and the tests `Y`. -/
def ofTests (R : C) (Y : Set (R ⟶ K)) : CompatibleType q := ⟨R, ∅, Y, empty_subset _⟩

variable (q : Focus I K) in
/-- The compatible type `(R, U, false)`: the points `U`, and no test. -/
def ofPoints (R : C) (U : Set (I ⟶ R)) : CompatibleType q :=
  ⟨R, U, ∅, fun _ _ _ hy => hy.elim⟩

variable {q : Focus I K}

/-- Every morphism is a map from a type without points to a type without tests. -/
theorem isMap_of_empty {A B : CompatibleType q} (hA : A.points = ∅) (hB : B.tests = ∅)
    (f : A.interface ⟶ B.interface) : IsMap A B f :=
  ⟨fun u hu => by rw [hA] at hu; exact hu.elim, fun y hy => by rw [hB] at hy; exact hy.elim⟩

/-! ### Reflections and coreflections -/

/-- A *reflection* of a compatible type `A` into the interval types (Theorem 4.7, LOG-034): an
interval type with a map from `A` through which every map from `A` to an interval type factors
uniquely. -/
structure IntervalReflection (A : CompatibleType q) where
  /-- The interval type. -/
  obj : CompatibleType q
  /-- It is an interval type. -/
  isInterval : IsInterval q obj
  /-- The map from `A`. -/
  unit : A ⟶ obj
  /-- Every map from `A` to an interval type factors uniquely through `unit`. -/
  bijective : ∀ D : CompatibleType q, IsInterval q D →
    Function.Bijective fun g : obj ⟶ D => unit ≫ g

/-- A *coreflection* of a compatible type `A` into the interval types: an interval type with a
map to `A` through which every map from an interval type to `A` factors uniquely. -/
structure IntervalCoreflection (A : CompatibleType q) where
  /-- The interval type. -/
  obj : CompatibleType q
  /-- It is an interval type. -/
  isInterval : IsInterval q obj
  /-- The map to `A`. -/
  counit : obj ⟶ A
  /-- Every map from an interval type to `A` factors uniquely through `counit`. -/
  bijective : ∀ D : CompatibleType q, IsInterval q D →
    Function.Bijective fun g : D ⟶ obj => g ≫ counit

/-- A left adjoint of the inclusion of the interval types gives every compatible type a
reflection. -/
def IntervalReflection.ofAdjunction {L : CompatibleType q ⥤ IntervalType q}
    (adj : L ⊣ (IsInterval q).ι) (A : CompatibleType q) : IntervalReflection A where
  obj := (L.obj A).obj
  isInterval := (L.obj A).property
  unit := adj.unit.app A
  bijective D hD := by
    have e : (fun g : (L.obj A).obj ⟶ D => adj.unit.app A ≫ g) =
        (adj.homEquiv A ⟨D, hD⟩) ∘ fun g => ObjectProperty.homMk g := by
      funext g
      rw [Function.comp_apply, Adjunction.homEquiv_unit]
      rfl
    rw [e]
    exact (adj.homEquiv A ⟨D, hD⟩).bijective.comp
      ⟨fun g g' h => congrArg (·.hom) h, fun f => ⟨f.hom, rfl⟩⟩

/-- A right adjoint of the inclusion of the interval types gives every compatible type a
coreflection. -/
def IntervalCoreflection.ofAdjunction {G : CompatibleType q ⥤ IntervalType q}
    (adj : (IsInterval q).ι ⊣ G) (A : CompatibleType q) : IntervalCoreflection A where
  obj := (G.obj A).obj
  isInterval := (G.obj A).property
  counit := adj.counit.app A
  bijective D hD := by
    have e : (fun g : D ⟶ (G.obj A).obj => g ≫ adj.counit.app A) =
        (adj.homEquiv ⟨D, hD⟩ A).symm ∘ fun g => ObjectProperty.homMk g := by
      funext g
      rw [Function.comp_apply, Adjunction.homEquiv_counit]
      rfl
    rw [e]
    exact (adj.homEquiv ⟨D, hD⟩ A).symm.bijective.comp
      ⟨fun g g' h => congrArg (·.hom) h, fun f => ⟨f.hom, rfl⟩⟩

/-! ### Theorem 4.7(1) -/

section Standing

variable (hF : ∀ S : C, q.IsClosed (∅ : Set (I ⟶ S)) ∧ q.IsTestClosed (∅ : Set (S ⟶ K)))
include hF

/-- **Theorem 4.7(1)** (Paper III (Logic) at main bf83d994, LOG-034): when `false` is closed on the
points and the tests of every object, if `(R, false, Y)` has a reflection into the interval types,
then there is a largest closed predicate below `Y`. As in Paper III's proof, the reflection is an
isomorphism of the underlying category, and its tests, carried back along it, are that
predicate. -/
theorem exists_greatest_of_reflection {R : C} {Y : Set (R ⟶ K)}
    (F : IntervalReflection (ofTests q R Y)) :
    ∃ W : Set (R ⟶ K), q.IsTestClosed W ∧ W ⊆ Y ∧
      ∀ W' : Set (R ⟶ K), q.IsTestClosed W' → W' ⊆ Y → W' ⊆ W := by
  have hB : ∀ S : C, IsInterval q (ofTests q S ∅) := fun S => ⟨(hF S).1, (hF S).2⟩
  obtain ⟨g, hg⟩ := (F.bijective _ (hB R)).2 (Hom.mk' (𝟙 R) (isMap_of_empty rfl rfl _))
  let η : R ⟶ F.obj.interface := F.unit.hom
  let k : F.obj.interface ⟶ R := g.hom
  -- (a) the reflection has no point
  have hU : F.obj.points = ∅ := eq_empty_iff_forall_notMem.2 fun u hu => g.map_points hu
  -- (b) its morphism `η` is an isomorphism, with the inverse `k`
  have hηk : η ≫ k = 𝟙 R := congrArg Hom.hom hg
  have hkη : k ≫ η = 𝟙 F.obj.interface := by
    have h := @(F.bijective _ (hB F.obj.interface)).1
      (Hom.mk' (k ≫ η) (isMap_of_empty hU rfl _))
      (Hom.mk' (𝟙 _) (isMap_of_empty hU rfl _)) (hom_ext (by
        change η ≫ k ≫ η = η ≫ 𝟙 _
        rw [reassoc_of% hηk, Category.comp_id]))
    exact congrArg Hom.hom h
  -- (c)-(e) the tests carried back along `η`
  refine ⟨{x | k ≫ x ∈ F.obj.tests}, ?_, fun x hx => ?_, fun W' hW' hW'Y x hx => ?_⟩
  · exact subset_antisymm (fun x hx => q.mapsTo_testClosure k F.isInterval.2
      (fun _ hy => hy) hx) (q.subset_testClosure _)
  · have h : η ≫ k ≫ x ∈ Y := F.unit.map_tests (show k ≫ x ∈ F.obj.tests from hx)
    rwa [reassoc_of% hηk] at h
  · obtain ⟨g', hg'⟩ := (F.bijective (ofTests q R W') ⟨(hF R).1, hW'⟩).2
      (Hom.mk' (𝟙 R) ⟨fun _ hu => hu.elim, fun (y : R ⟶ K) (hy : y ∈ W') =>
        show 𝟙 R ≫ y ∈ Y by rw [Category.id_comp]; exact hW'Y hy⟩)
    let k' : F.obj.interface ⟶ R := g'.hom
    have h1 : η ≫ k' = 𝟙 R := congrArg Hom.hom hg'
    have h2 : k' = k := by
      calc k' = (k ≫ η) ≫ k' := by rw [hkη, Category.id_comp]
        _ = k := by rw [Category.assoc, h1, Category.comp_id]
    have h : k' ≫ x ∈ F.obj.tests := g'.map_tests hx
    rw [h2] at h
    exact h

/-- **Theorem 4.7(1)**, dual form: when `false` is closed on the points and the tests of every
object, if `(R, U, false)` has a coreflection into the interval types, then there is a largest
closed predicate below `U`. -/
theorem exists_greatest_of_coreflection {R : C} {U : Set (I ⟶ R)}
    (G : IntervalCoreflection (ofPoints q R U)) :
    ∃ V : Set (I ⟶ R), q.IsClosed V ∧ V ⊆ U ∧
      ∀ V' : Set (I ⟶ R), q.IsClosed V' → V' ⊆ U → V' ⊆ V := by
  have hB : ∀ S : C, IsInterval q (ofTests q S ∅) := fun S => ⟨(hF S).1, (hF S).2⟩
  obtain ⟨g, hg⟩ := (G.bijective _ (hB R)).2 (Hom.mk' (𝟙 R) (isMap_of_empty rfl rfl _))
  let ε : G.obj.interface ⟶ R := G.counit.hom
  let k : R ⟶ G.obj.interface := g.hom
  -- the coreflection has no test
  have hX : G.obj.tests = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => g.map_tests hy
  -- its morphism `ε` is an isomorphism, with the inverse `k`
  have hkε : k ≫ ε = 𝟙 R := congrArg Hom.hom hg
  have hεk : ε ≫ k = 𝟙 G.obj.interface := by
    have h := @(G.bijective _ (hB G.obj.interface)).1
      (Hom.mk' (ε ≫ k) (isMap_of_empty rfl hX _))
      (Hom.mk' (𝟙 _) (isMap_of_empty rfl hX _)) (hom_ext (by
        change (ε ≫ k) ≫ ε = 𝟙 _ ≫ ε
        rw [Category.assoc, hkε, Category.comp_id, Category.id_comp]))
    exact congrArg Hom.hom h
  refine ⟨{u | u ≫ k ∈ G.obj.points}, ?_, fun u hu => ?_, fun V' hV' hV'U u hu => ?_⟩
  · exact subset_antisymm (fun u hu => q.mapsTo_closure k G.isInterval.1
      (fun _ hv => hv) hu) (q.subset_closure _)
  · have h : (u ≫ k) ≫ ε ∈ U := G.counit.map_points (show u ≫ k ∈ G.obj.points from hu)
    rwa [Category.assoc, hkε, Category.comp_id] at h
  · obtain ⟨g', hg'⟩ := (G.bijective (ofPoints q R V') ⟨hV', (hF R).2⟩).2
      (Hom.mk' (𝟙 R) ⟨fun (v : I ⟶ R) (hv : v ∈ V') =>
        show v ≫ 𝟙 R ∈ U by rw [Category.comp_id]; exact hV'U hv, fun _ hy => hy.elim⟩)
    let k' : R ⟶ G.obj.interface := g'.hom
    have h1 : k' ≫ ε = 𝟙 R := congrArg Hom.hom hg'
    have h2 : k' = k := by
      calc k' = k' ≫ ε ≫ k := by rw [hεk, Category.comp_id]
        _ = k := by rw [← Category.assoc, h1, Category.id_comp]
    have h : u ≫ k' ∈ G.obj.points := g'.map_points hu
    rw [h2] at h
    exact h

/-! ### Theorem 4.7(2) -/

/-- **Theorem 4.7(2)** (Paper III (Logic) at main bf83d994, LOG-034): when `false` is closed on the
points and the tests of every object, if the inclusion of the interval types has a left adjoint,
then "`Y_j` for some `j`" is closed for every family of closed predicates `Y_j` on the tests of an
object. -/
theorem isTestClosed_iUnion_of_isRightAdjoint (h : (IsInterval q).ι.IsRightAdjoint) {R : C}
    {J : Sort*} (Y : J → Set (R ⟶ K)) (hY : ∀ j, q.IsTestClosed (Y j)) :
    q.IsTestClosed (⋃ j, Y j) := by
  obtain ⟨L, ⟨adj⟩⟩ := h.exists_leftAdjoint
  obtain ⟨W, hW, hWY, hmax⟩ :=
    exists_greatest_of_reflection hF (IntervalReflection.ofAdjunction adj (ofTests q R (⋃ j, Y j)))
  rwa [subset_antisymm hWY (iUnion_subset fun j => hmax (Y j) (hY j) (subset_iUnion Y j))] at hW

/-- **Theorem 4.7(2)**, dual form: when `false` is closed on the points and the tests of every
object, if the inclusion of the interval types has a right adjoint, then "`U_j` for some `j`" is
closed for every family of closed predicates `U_j` on the points of an object. -/
theorem isClosed_iUnion_of_isLeftAdjoint (h : (IsInterval q).ι.IsLeftAdjoint) {R : C}
    {J : Sort*} (U : J → Set (I ⟶ R)) (hU : ∀ j, q.IsClosed (U j)) :
    q.IsClosed (⋃ j, U j) := by
  obtain ⟨G, ⟨adj⟩⟩ := h.exists_rightAdjoint
  obtain ⟨V, hV, hVU, hmax⟩ := exists_greatest_of_coreflection hF
    (IntervalCoreflection.ofAdjunction adj (ofPoints q R (⋃ j, U j)))
  rwa [subset_antisymm hVU (iUnion_subset fun j => hmax (U j) (hU j) (subset_iUnion U j))] at hV

/-- **Theorem 4.7(3)**, first step: if a union `Y ∪ Y'` of closed predicates on the tests is not
closed, then `(R, false, Y ∪ Y')` has no reflection into the interval types. -/
theorem isEmpty_reflection_of_not_isTestClosed_union {R : C} {Y Y' : Set (R ⟶ K)}
    (hY : q.IsTestClosed Y) (hY' : q.IsTestClosed Y') (hn : ¬ q.IsTestClosed (Y ∪ Y')) :
    IsEmpty (IntervalReflection (ofTests q R (Y ∪ Y'))) := by
  refine ⟨fun F => hn ?_⟩
  obtain ⟨W, hW, hWY, hmax⟩ := exists_greatest_of_reflection hF F
  rwa [subset_antisymm hWY (union_subset (hmax Y hY subset_union_left)
    (hmax Y' hY' subset_union_right))] at hW

/-- **Theorem 4.7(3)**, first step, dual form: if a union `U ∪ U'` of closed predicates on the
points is not closed, then `(R, U ∪ U', false)` has no coreflection into the interval types. -/
theorem isEmpty_coreflection_of_not_isClosed_union {R : C} {U U' : Set (I ⟶ R)}
    (hU : q.IsClosed U) (hU' : q.IsClosed U') (hn : ¬ q.IsClosed (U ∪ U')) :
    IsEmpty (IntervalCoreflection (ofPoints q R (U ∪ U'))) := by
  refine ⟨fun G => hn ?_⟩
  obtain ⟨V, hV, hVU, hmax⟩ := exists_greatest_of_coreflection hF G
  rwa [subset_antisymm hVU (union_subset (hmax U hU subset_union_left)
    (hmax U' hU' subset_union_right))] at hV

end Standing

/-! ### Theorem 4.7(3)(a) -/

/-- **Theorem 4.7(3)(a)** (Paper III (Logic) at main bf83d994, LOG-034), on the scalars of a
category with commuting scalars that are zero-sum-free and nontrivial, when `false` is closed on
the points and the tests of every object: at a focus that rejects `ζ` and is not absorbing,
`(I, false, {ζ} ∨ q)` has no reflection, `(I, {ζ} ∨ q, false)` has no coreflection, and the
inclusion of the interval types has neither a left nor a right adjoint. -/
theorem no_adjoint_of_not_isAbsorbing {q : Focus I I}
    (hF : ∀ S : C, q.IsClosed (∅ : Set (I ⟶ S)) ∧ q.IsTestClosed (∅ : Set (S ⟶ I)))
    (hcomm : ∀ s t : I ⟶ I, s ≫ t = t ≫ s) (hzsf : ∀ a b : I ⟶ I, a ≫ b = 𝟙 I → a = 𝟙 I)
    (hnt : ∃ a : I ⟶ I, a ≠ 𝟙 I) (hq1 : ¬ q (𝟙 I)) (h : ¬ q.IsAbsorbing) :
    IsEmpty (IntervalReflection (ofTests q I ({𝟙 I} ∪ q.accepted))) ∧
      IsEmpty (IntervalCoreflection (ofPoints q I ({𝟙 I} ∪ q.accepted))) ∧
      ¬ (IsInterval q).ι.IsRightAdjoint ∧ ¬ (IsInterval q).ι.IsLeftAdjoint := by
  have habs : q.absorbed = {𝟙 I} := (q.absorbed_eq_singleton_iff).2 h
  have hY0 : q.IsTestClosed {𝟙 I} := habs ▸ q.isTestClosed_absorbed
  have hY1 : q.IsTestClosed q.accepted := q.isTestClosed_accepted hcomm
  have hU0 : q.IsClosed {𝟙 I} := habs ▸ q.isClosed_absorbed hcomm
  have hU1 : q.IsClosed q.accepted := q.isClosed_accepted
  have hnT := q.not_isTestClosed_union hcomm hzsf hnt hq1 h
  have hnP := q.not_isClosed_union hzsf hnt hq1 h
  refine ⟨isEmpty_reflection_of_not_isTestClosed_union hF hY0 hY1 hnT,
    isEmpty_coreflection_of_not_isClosed_union hF hU0 hU1 hnP, fun hL => hnT ?_, fun hR => hnP ?_⟩
  · rw [union_eq_iUnion]
    exact isTestClosed_iUnion_of_isRightAdjoint hF hL _ fun b => by cases b <;> assumption
  · rw [union_eq_iUnion]
    exact isClosed_iUnion_of_isLeftAdjoint hF hR _ fun b => by cases b <;> assumption

/-! ### Example 4.4 -/

/-- **Example 4.4** (Paper III (Logic) at main bf83d994, LOG-031), last sentence: when `false` is
closed on the points and the tests of `I`, `(I, false, false)` is an interval type. -/
theorem isInterval_ofTests_empty {q : Focus I K} (h0 : q.IsClosed (∅ : Set (I ⟶ I)))
    (h0' : q.IsTestClosed (∅ : Set (I ⟶ K))) : IsInterval q (ofTests q I ∅) :=
  ⟨h0, h0'⟩

/-- **Example 4.4**, last sentence: `(I, false, false)` is not tight, as `I` has a point. -/
theorem not_isTight_ofTests_empty {q : Focus I K} : ¬ IsTight q (ofTests q I ∅) := fun h => by
  have h1 : (𝟙 I : I ⟶ I) ∈ (ofTests q I ∅).points := by
    rw [h.1]
    exact fun _ hy => hy.elim
  exact h1

end CompatibleType

/-! ### For `Prog` -/

namespace Prog

open CompatibleType

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable (q : Focus (𝟙_ (Prog Series)) (𝟙_ (Prog Series)))

/-- **Theorem 4.7(3)(a)** (Paper III (Logic) at main bf83d994, LOG-034) for `Prog`, over any model
of the rules with a scalar `z ≠ ζ` that absorbs every scalar (`s_∞`, Lemma 2.13(2)) and with
zero-sum-free scalars (Lemma 2.13(1)): at every focus that rejects `ζ` and is not absorbing,
`(I, false, {ζ} ∨ q)` has no reflection, `(I, {ζ} ∨ q, false)` has no coreflection, and the
inclusion of the interval types has neither a left nor a right adjoint. -/
theorem no_adjoint_of_not_isAbsorbing {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (hz1 : z ≠ 𝟙 _)
    (hzsf : ∀ a b : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series), a ≫ b = 𝟙 _ → a = 𝟙 _)
    (hq1 : ¬ q (𝟙 _)) (h : ¬ q.IsAbsorbing) :
    IsEmpty (IntervalReflection (ofTests q (𝟙_ (Prog Series)) ({𝟙 _} ∪ q.accepted))) ∧
      IsEmpty (IntervalCoreflection (ofPoints q (𝟙_ (Prog Series)) ({𝟙 _} ∪ q.accepted))) ∧
      ¬ (IsInterval q).ι.IsRightAdjoint ∧ ¬ (IsInterval q).ι.IsLeftAdjoint :=
  CompatibleType.no_adjoint_of_not_isAbsorbing
    (isClosed_empty_of_not q hz (not_and_satisfiesU0_of_not_isAbsorbing q hz hz1 h).1)
    scalar_comp_comm hzsf ⟨z, hz1⟩ hq1 h

/-- **Example 4.4** (LOG-031), last sentence, for `Prog`: at a focus that rejects a scalar that
absorbs every scalar, `(I, false, false) = ⟨false, true⟩` is an interval type that is not
tight. -/
theorem isInterval_not_isTight_ofTests_empty {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (hqz : ¬ q z) :
    IsInterval q (ofTests q (𝟙_ (Prog Series)) ∅) ∧
      ¬ IsTight q (ofTests q (𝟙_ (Prog Series)) ∅) :=
  ⟨isInterval_ofTests_empty (isClosed_empty_of_not q hz hqz _).1
    (isClosed_empty_of_not q hz hqz _).2, not_isTight_ofTests_empty⟩

end Prog

end Contraction.Logic
