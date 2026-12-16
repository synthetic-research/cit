import TranscendentalSyntaxMathlib.Types.Closing
import TranscendentalSyntaxMathlib.Types.Intervals
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Data.Set.Lattice.Image

/-!
# Tensors of closed predicates and of types

Paper III (Logic) at 964c2c6a: Proposition 3.6 (tensor and par of closed predicates, LOG-019),
items 1–3 for the tensor and item 4; Definition 4.9 (tensors, LOG-036) for the compatible and the interval
tensor and their units, and the unit of the par on `I`; Proposition 4.10 (the compatible tensor,
LOG-037), items 1 and 3 and, from item 4, the action of the tensor on maps; Theorem 4.11 (interval
formulas, LOG-038), item 1 for the tensor and its unit, and from item 3 the action on maps, the
tightness of tensors of tight types and its last sentence; Corollary 4.12 (LOG-039), item 2 for
the tensor and the absence of a map `1 ⟶ L(I)` from item 3; Proposition 4.13 (LOG-040), item 1
for the tensor; and Proposition 4.16 (units, LOG-043), its first sentence.

Here `C` is a monoidal category, its unit object `𝟙_ C` is Paper III's `I`, and the focus is a
predicate `q : Focus (𝟙_ C) K` on the morphisms `𝟙_ C ⟶ K`, for any object `K` (Paper III has
`K = I`, which only Proposition 4.16 needs here). Points are the morphisms `𝟙_ C ⟶ R` and tests
the morphisms `R ⟶ K` (`TranscendentalSyntaxMathlib.Types.Polars`). No duals and no symmetry are used, except a
braiding for `Focus.image_tensor_braiding`.

* `unit_scalars_commute`: the endomorphisms of the unit object commute (Kelly and Laplaza's
  argument), the hypothesis of the commutative parts of Proposition 3.10.
* `sumOfPoints u v`, the point `u + v` of `R ⊗ S`; `evalLeft z u` and `evalRight z v`, the tests
  `z ∘ u` of `S` and `v ∘ z` of `R` obtained from a test `z` of `R ⊗ S` (Paper III reads `z` as a
  morphism `R ⟶ S*`); staging: `sumOfPoints_comp`, `sumOfPoints_comp'`, `evalLeft_tensorHom`,
  `evalRight_tensorHom`; the laws `sumOfPoints_assoc`, `sumOfPoints_rightUnitor`,
  `sumOfPoints_braiding` and `sumOfPoints_tensorHom`.
* `pointSums E F`, the predicate `E + F` of the sums; `Focus.tensor q U V := cl(U + V)`.
* `sumOfTests x y` and `testSums X Y`, sums of tests into the unit object; the par
  `Focus.par q U V := pol(pol(U) + pol(V))`, and `Focus.testTensor`, `Focus.testPar` on tests.
* Proposition 3.6: (1) stability, `Focus.polar_pointSums_closure_left`,
  `Focus.polar_pointSums_closure_right`; (2) `Focus.image_tensor_associator`,
  `Focus.image_tensor_braiding` and the unit law `Focus.image_tensor_rightUnitor`, up to the
  structure isomorphisms of `C`, which `Focus.image_closure_of_iso` carries closures along;
  (3) `Focus.tensor_closure_iUnion_left`, `Focus.tensor_closure_iUnion_right`,
  `Focus.tensor_mono`, for the tensor; (4) `Focus.polar_tensor` and `Focus.polar_par`, for
  `K = I`. That the par preserves meets is not formalised.
* Definition 4.9: `CompatibleType.tensor A B := (R ⊗ S, U + V, C(A, B*))`, its tests
  `CompatibleType.tensorTests A B` written with partial evaluations, so that no dual object is
  needed; `CompatibleType.tensorUnit q := (I, {ζ}, q)`; `CompatibleType.intervalTensor A B :=
  clp(A ⊗c B)`; `CompatibleType.intervalUnit q := (I, pol(q), q)`; `CompatibleType.parUnit q :=
  (I, q, pol(q))`, the unit `⊥` of the par on `I`, for `K = I`.
* Proposition 4.10: (1) `A ⊗c B` is compatible (in `CompatibleType.tensor`); (3)
  `CompatibleType.tensorUnitIso : A ⊗c 1c ≅ A`, along the right unitor; (4), on maps:
  `CompatibleType.IsMap.tensor`.
* Theorem 4.11: (1) `CompatibleType.tensorTests_eq` (the tests of `A ⊗c B` are
  `pol(U + V') ∧ pol(U' + V)`), `CompatibleType.isTestClosed_tensorTests`,
  `CompatibleType.isInterval_intervalTensor`, `CompatibleType.intervalTensor_eq_ival`
  (`A ⊗ B = ⟨U ⊗ V, (U ⊗ V') ∨ (U' ⊗ V)⟩`), `CompatibleType.intervalUnit_eq_ival`; (3)
  `CompatibleType.IsMap.intervalTensor`, `CompatibleType.intervalTensor_eq_ival_of_isTight`,
  `CompatibleType.isTight_intervalTensor`, `CompatibleType.isTight_intervalUnit`, and the maps
  `1 ⟶ A` are the points of `A`: `CompatibleType.isMap_intervalUnit_iff`.
* Corollary 4.12: (2) for the tensor, `CompatibleType.allTests_tensor`,
  `CompatibleType.allTests_intervalTensor`, `CompatibleType.closedAllTests_intervalTensor`;
  (3) `CompatibleType.not_isMap_intervalUnit_allTests`,
  `CompatibleType.not_isMap_tensorUnit_allTests`.
* Proposition 4.13(1) for the tensor: `CompatibleType.low_intervalTensor`,
  `CompatibleType.testPolar_intervalTensor_tests_subset`,
  `CompatibleType.isMap_up_intervalTensor`.
* Proposition 4.16: `CompatibleType.intervalUnit_eq_ival_absorbed` (`1 = ⟨Stab(q), Stab(q)⟩`),
  `CompatibleType.parUnit_eq_ival` (`⊥ = ⟨q, q⟩`) and `CompatibleType.isTight_parUnit`.

It uses `Contraction.Logic.Focus` with its polars, closures and transfer
(`TranscendentalSyntaxMathlib.Types.Polars`), the scalars of `TranscendentalSyntaxMathlib.Types.Scalars` (`Focus.accepted`,
`Focus.absorbed` and Proposition 3.10(1)), the types of `TranscendentalSyntaxMathlib.Types.Types`,
`TranscendentalSyntaxMathlib.Types.Closing` (`CompatibleType.closePointsObj`) and `TranscendentalSyntaxMathlib.Types.Intervals`
(`CompatibleType.ival`), and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The scalars of a monoidal category, the endomorphisms of its unit object, commute (Kelly and
Laplaza's argument). With `I` the unit object, this is the hypothesis of the commutative parts
of Proposition 3.10 (Paper III at 964c2c6a, LOG-023). -/
theorem unit_scalars_commute (s t : 𝟙_ C ⟶ 𝟙_ C) : s ≫ t = t ≫ s := by
  have h := whisker_exchange s t
  rw [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal] at h
  simpa using h.symm

/-! ## Sums of points and partial evaluations -/

section Sums

variable {R S Q R' S' K : C}

/-- The sum `u + v` of a point `u` of `R` and a point `v` of `S`, a point of `R ⊗ S`
(Paper III at 964c2c6a, Section 3.3). -/
def sumOfPoints (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) : 𝟙_ C ⟶ R ⊗ S :=
  (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v)

/-- The partial evaluation `z ∘ u` of a test `z` of `R ⊗ S` at a point `u` of `R`: a test of `S`
(Definition 4.9, where `z` is read as a morphism `R ⟶ S*`). -/
def evalLeft (z : R ⊗ S ⟶ K) (u : 𝟙_ C ⟶ R) : S ⟶ K :=
  (λ_ S).inv ≫ u ▷ S ≫ z

/-- The partial evaluation `v ∘ z` of a test `z` of `R ⊗ S` at a point `v` of `S`: a test of `R`
(Definition 4.9). -/
def evalRight (z : R ⊗ S ⟶ K) (v : 𝟙_ C ⟶ S) : R ⟶ K :=
  (ρ_ R).inv ≫ R ◁ v ≫ z

/-- Staging: the outcome of `u + v` against `z` is that of `v` against `z ∘ u`. -/
theorem sumOfPoints_comp (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) (z : R ⊗ S ⟶ K) :
    sumOfPoints u v ≫ z = v ≫ evalLeft z u := by
  unfold sumOfPoints evalLeft
  rw [tensorHom_def']
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]

/-- Staging: the outcome of `u + v` against `z` is that of `u` against `v ∘ z`. -/
theorem sumOfPoints_comp' (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) (z : R ⊗ S ⟶ K) :
    sumOfPoints u v ≫ z = u ≫ evalRight z v := by
  unfold sumOfPoints evalRight
  rw [tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]

/-- The sum of points is associative, up to the associator. -/
theorem sumOfPoints_assoc (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) (w : 𝟙_ C ⟶ Q) :
    sumOfPoints (sumOfPoints u v) w ≫ (α_ R S Q).hom = sumOfPoints u (sumOfPoints v w) := by
  unfold sumOfPoints
  monoidal

/-- `u + ζ = u`, up to the right unitor. -/
theorem sumOfPoints_rightUnitor (u : 𝟙_ C ⟶ R) :
    sumOfPoints u (𝟙 (𝟙_ C)) ≫ (ρ_ R).hom = u := by
  unfold sumOfPoints
  monoidal

/-- The sum of points is commutative, up to the braiding. -/
theorem sumOfPoints_braiding [BraidedCategory C] (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) :
    sumOfPoints u v ≫ (β_ R S).hom = sumOfPoints v u := by
  unfold sumOfPoints
  rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← unitors_inv_equal]

/-- `(f ⊗ g) ∘ (u + v) = f ∘ u + g ∘ v`. -/
theorem sumOfPoints_tensorHom (u : 𝟙_ C ⟶ R) (v : 𝟙_ C ⟶ S) (f : R ⟶ R') (g : S ⟶ S') :
    sumOfPoints u v ≫ (f ⊗ₘ g) = sumOfPoints (u ≫ f) (v ≫ g) := by
  unfold sumOfPoints
  simp

/-- Staging with a map: `(z ∘ (f ⊗ g)) ∘ u = (z ∘ (f ∘ u)) ∘ g`. -/
theorem evalLeft_tensorHom (z : R' ⊗ S' ⟶ K) (u : 𝟙_ C ⟶ R) (f : R ⟶ R') (g : S ⟶ S') :
    evalLeft ((f ⊗ₘ g) ≫ z) u = g ≫ evalLeft z (u ≫ f) := by
  unfold evalLeft
  rw [tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- Staging with a map: `v ∘ (z ∘ (f ⊗ g)) = ((g ∘ v) ∘ z) ∘ f`. -/
theorem evalRight_tensorHom (z : R' ⊗ S' ⟶ K) (v : 𝟙_ C ⟶ S) (f : R ⟶ R') (g : S ⟶ S') :
    evalRight ((f ⊗ₘ g) ≫ z) v = f ≫ evalRight z (v ≫ g) := by
  unfold evalRight
  rw [tensorHom_def']
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The predicate `E + F` on the points of `R ⊗ S`: the sums `u + v` with `E(u)` and `F(v)`
(Section 3.3). -/
def pointSums (E : Set (𝟙_ C ⟶ R)) (F : Set (𝟙_ C ⟶ S)) : Set (𝟙_ C ⟶ R ⊗ S) :=
  image2 sumOfPoints E F

theorem sumOfPoints_mem_pointSums {E : Set (𝟙_ C ⟶ R)} {F : Set (𝟙_ C ⟶ S)} {u v}
    (hu : u ∈ E) (hv : v ∈ F) : sumOfPoints u v ∈ pointSums E F :=
  mem_image2_of_mem hu hv

theorem pointSums_mono {E E' : Set (𝟙_ C ⟶ R)} {F F' : Set (𝟙_ C ⟶ S)} (hE : E ⊆ E')
    (hF : F ⊆ F') : pointSums E F ⊆ pointSums E' F' :=
  image2_subset hE hF

end Sums

/-! ## Proposition 3.6: tensors of closed predicates -/

namespace Focus

variable {K : C} (q : Focus (𝟙_ C) K) {R S Q : C}

/-- A test `z` of `R ⊗ S` satisfies `pol(E + F)` exactly when `z ∘ u` satisfies `pol(F)` for every
point `u` satisfying `E`. -/
theorem mem_polar_pointSums {E : Set (𝟙_ C ⟶ R)} {F : Set (𝟙_ C ⟶ S)} {z : R ⊗ S ⟶ K} :
    z ∈ q.polar (pointSums E F) ↔ ∀ u ∈ E, evalLeft z u ∈ q.polar F := by
  simp only [mem_polar, pointSums, forall_mem_image2, sumOfPoints_comp]

/-- A test `z` of `R ⊗ S` satisfies `pol(E + F)` exactly when `v ∘ z` satisfies `pol(E)` for every
point `v` satisfying `F`. -/
theorem mem_polar_pointSums' {E : Set (𝟙_ C ⟶ R)} {F : Set (𝟙_ C ⟶ S)} {z : R ⊗ S ⟶ K} :
    z ∈ q.polar (pointSums E F) ↔ ∀ v ∈ F, evalRight z v ∈ q.polar E := by
  simp only [mem_polar, pointSums, forall_mem_image2, sumOfPoints_comp']
  exact ⟨fun h v hv u hu => h u hu v hv, fun h u hu v hv => h v hv u hu⟩

/-- **Proposition 3.6(1)** (stability, Paper III at 964c2c6a, LOG-019):
`pol(E + cl(F)) = pol(E + F)`. -/
theorem polar_pointSums_closure_right (E : Set (𝟙_ C ⟶ R)) (F : Set (𝟙_ C ⟶ S)) :
    q.polar (pointSums E (q.closure F)) = q.polar (pointSums E F) := by
  ext z
  rw [mem_polar_pointSums, mem_polar_pointSums, polar_closure]

/-- **Proposition 3.6(1)** (stability): `pol(cl(E) + F) = pol(E + F)`. -/
theorem polar_pointSums_closure_left (E : Set (𝟙_ C ⟶ R)) (F : Set (𝟙_ C ⟶ S)) :
    q.polar (pointSums (q.closure E) F) = q.polar (pointSums E F) := by
  ext z
  rw [mem_polar_pointSums', mem_polar_pointSums', polar_closure]

/-- Stability, with closures: `cl(E + cl(F)) = cl(E + F)`. -/
theorem closure_pointSums_closure_right (E : Set (𝟙_ C ⟶ R)) (F : Set (𝟙_ C ⟶ S)) :
    q.closure (pointSums E (q.closure F)) = q.closure (pointSums E F) := by
  rw [closure_eq_testPolar, polar_pointSums_closure_right, ← closure_eq_testPolar]

/-- Stability, with closures: `cl(cl(E) + F) = cl(E + F)`. -/
theorem closure_pointSums_closure_left (E : Set (𝟙_ C ⟶ R)) (F : Set (𝟙_ C ⟶ S)) :
    q.closure (pointSums (q.closure E) F) = q.closure (pointSums E F) := by
  rw [closure_eq_testPolar, polar_pointSums_closure_left, ← closure_eq_testPolar]

/-- The tensor `U ⊗ V := cl(U + V)` of predicates on the points of `R` and of `S` (Section 3.3),
the least closed predicate that all the sums satisfy. -/
def tensor (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) : Set (𝟙_ C ⟶ R ⊗ S) :=
  q.closure (pointSums U V)

theorem isClosed_tensor (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) : q.IsClosed (q.tensor U V) :=
  q.isClosed_closure _

/-- **Proposition 3.6(3)**: the tensor is monotone. -/
theorem tensor_mono {U U' : Set (𝟙_ C ⟶ R)} {V V' : Set (𝟙_ C ⟶ S)} (hU : U ⊆ U') (hV : V ⊆ V') :
    q.tensor U V ⊆ q.tensor U' V' :=
  q.closure_mono (pointSums_mono hU hV)

/-- **Proposition 3.6(3)** (Paper III at 964c2c6a, LOG-019): the tensor preserves all joins in
its first argument, the empty join included: `(⋁ᵢ Uᵢ) ⊗ V = ⋁ᵢ (Uᵢ ⊗ V)`, where
`⋁ᵢ Uᵢ = cl(Uᵢ for some i)`. -/
theorem tensor_closure_iUnion_left {ι : Sort*} (U : ι → Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) :
    q.tensor (q.closure (⋃ i, U i)) V = q.closure (⋃ i, q.tensor (U i) V) := by
  rw [tensor, closure_pointSums_closure_left, pointSums, image2_iUnion_left]
  exact (q.closure_iUnion_closure _).symm

/-- **Proposition 3.6(3)**: the tensor preserves all joins in its second argument. -/
theorem tensor_closure_iUnion_right {ι : Sort*} (U : Set (𝟙_ C ⟶ R)) (V : ι → Set (𝟙_ C ⟶ S)) :
    q.tensor U (q.closure (⋃ i, V i)) = q.closure (⋃ i, q.tensor U (V i)) := by
  rw [tensor, closure_pointSums_closure_right, pointSums, image2_iUnion_right]
  exact (q.closure_iUnion_closure _).symm

/-- Closure commutes with an isomorphism of interfaces, by transfer. -/
theorem image_closure_of_iso (e : R ≅ S) (E : Set (𝟙_ C ⟶ R)) :
    (· ≫ e.hom) '' q.closure E = q.closure ((· ≫ e.hom) '' E) := by
  apply subset_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact q.mapsTo_closure_closure e.hom (fun u hu => mem_image_of_mem _ hu) hu
  · intro p hp
    have hinv : MapsTo (· ≫ e.inv) ((· ≫ e.hom) '' E) E := by
      rintro _ ⟨u, hu, rfl⟩
      simpa using hu
    refine ⟨p ≫ e.inv, q.mapsTo_closure_closure e.inv hinv hp, by simp⟩

/-- **Proposition 3.6(2)** (Paper III at 964c2c6a, LOG-019): `(U ⊗ V) ⊗ W = U ⊗ (V ⊗ W)`, up to
the associator; both are `cl(U + V + W)`. -/
theorem image_tensor_associator (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S))
    (W : Set (𝟙_ C ⟶ Q)) :
    (· ≫ (α_ R S Q).hom) '' q.tensor (q.tensor U V) W = q.tensor U (q.tensor V W) := by
  have hsums : (· ≫ (α_ R S Q).hom) '' pointSums (pointSums U V) W =
      pointSums U (pointSums V W) := by
    ext p
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩, rfl⟩
      exact ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, (sumOfPoints_assoc u v w).symm⟩
    · rintro ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩, sumOfPoints_assoc u v w⟩
  rw [tensor, tensor, closure_pointSums_closure_left, image_closure_of_iso _ (α_ R S Q), hsums,
    tensor, tensor, closure_pointSums_closure_right]

/-- **Proposition 3.6(2)**: `U ⊗ V = V ⊗ U`, up to the braiding. -/
theorem image_tensor_braiding [BraidedCategory C] (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) :
    (· ≫ (β_ R S).hom) '' q.tensor U V = q.tensor V U := by
  have hsums : (· ≫ (β_ R S).hom) '' pointSums U V = pointSums V U := by
    ext p
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, u, hu, (sumOfPoints_braiding u v).symm⟩
    · rintro ⟨v, hv, u, hu, rfl⟩
      exact ⟨_, ⟨u, hu, v, hv, rfl⟩, sumOfPoints_braiding u v⟩
  rw [tensor, image_closure_of_iso _ (β_ R S), hsums, tensor]

/-- The point `ζ = 𝟙 I` of `I` satisfies `pol(q)`, and `pol{ζ} = q`. -/
theorem polar_singleton_unit : q.polar {𝟙 (𝟙_ C)} = q.accepted := by
  ext x
  simp [mem_polar]

/-- **Proposition 3.6(2)**: on the points of `I`, `pol(q) = cl{ζ}` is a unit: `U ⊗ pol(q) = U`
for closed `U`, up to the right unitor. -/
theorem image_tensor_rightUnitor {U : Set (𝟙_ C ⟶ R)} (hU : q.IsClosed U) :
    (· ≫ (ρ_ R).hom) '' q.tensor U (q.testPolar q.accepted) = U := by
  have hsums : (· ≫ (ρ_ R).hom) '' pointSums U {𝟙 (𝟙_ C)} = U := by
    ext p
    constructor
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      change sumOfPoints u (𝟙 _) ≫ (ρ_ R).hom ∈ U
      rwa [sumOfPoints_rightUnitor]
    · intro hp
      exact ⟨_, ⟨p, hp, _, rfl, rfl⟩, sumOfPoints_rightUnitor p⟩
  rw [← q.polar_singleton_unit, ← closure_eq_testPolar, tensor, closure_pointSums_closure_right,
    image_closure_of_iso _ (ρ_ R), hsums, hU]

end Focus

/-! ### Proposition 3.6(4): the par of closed predicates, for `K = I` -/

section Par

variable {R S : C}

/-- The sum `x + y` of a test `x` of `R` and a test `y` of `S`, a test of `R ⊗ S`, when the tests
are morphisms into the unit object (Section 3.3). -/
def sumOfTests (x : R ⟶ 𝟙_ C) (y : S ⟶ 𝟙_ C) : R ⊗ S ⟶ 𝟙_ C :=
  (x ⊗ₘ y) ≫ (λ_ (𝟙_ C)).hom

/-- The predicate `X + Y` on the tests of `R ⊗ S`: the sums `x + y` with `X(x)` and `Y(y)`. -/
def testSums (X : Set (R ⟶ 𝟙_ C)) (Y : Set (S ⟶ 𝟙_ C)) : Set (R ⊗ S ⟶ 𝟙_ C) :=
  image2 sumOfTests X Y

namespace Focus

variable (q : Focus (𝟙_ C) (𝟙_ C))

/-- The par `U ⅋ V := pol(pol(U) + pol(V))` of predicates on points (Section 3.3): the points
that pass every sum of a test of `pol(U)` and one of `pol(V)`. -/
def par (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) : Set (𝟙_ C ⟶ R ⊗ S) :=
  q.testPolar (testSums (q.polar U) (q.polar V))

/-- The tensor `X ⊗ Y := cl(X + Y)` of predicates on tests, the tensor on the points of the dual
interfaces. -/
def testTensor (X : Set (R ⟶ 𝟙_ C)) (Y : Set (S ⟶ 𝟙_ C)) : Set (R ⊗ S ⟶ 𝟙_ C) :=
  q.testClosure (testSums X Y)

/-- The par `X ⅋ Y := pol(pol(X) + pol(Y))` of predicates on tests, the par on the points of the
dual interfaces. -/
def testPar (X : Set (R ⟶ 𝟙_ C)) (Y : Set (S ⟶ 𝟙_ C)) : Set (R ⊗ S ⟶ 𝟙_ C) :=
  q.polar (pointSums (q.testPolar X) (q.testPolar Y))

/-- **Proposition 3.6(4)** (Paper III at 964c2c6a, LOG-019): `pol(U ⊗ V) = pol(U) ⅋ pol(V)` for
closed `U` and `V`. -/
theorem polar_tensor {U : Set (𝟙_ C ⟶ R)} {V : Set (𝟙_ C ⟶ S)} (hU : q.IsClosed U)
    (hV : q.IsClosed V) : q.polar (q.tensor U V) = q.testPar (q.polar U) (q.polar V) := by
  rw [tensor, polar_closure, testPar, ← closure_eq_testPolar, ← closure_eq_testPolar, hU, hV]

/-- **Proposition 3.6(4)**: `pol(U ⅋ V) = pol(U) ⊗ pol(V)`. -/
theorem polar_par (U : Set (𝟙_ C ⟶ R)) (V : Set (𝟙_ C ⟶ S)) :
    q.polar (q.par U V) = q.testTensor (q.polar U) (q.polar V) :=
  rfl

end Focus

end Par

/-! ## Definition 4.9: tensors of types -/

namespace CompatibleType

variable {K : C} {q : Focus (𝟙_ C) K}

/-- The tests `C(A, B*)` of `A ⊗c B` (Definition 4.9), the tests `z` of `R ⊗ S` with `Y(z ∘ u)`
whenever `U(u)` and `X(v ∘ z)` whenever `V(v)`: read as morphisms `R ⟶ S*`, the maps
`A ⟶ B*`. -/
def tensorTests (A B : CompatibleType q) : Set (A.interface ⊗ B.interface ⟶ K) :=
  {z | (∀ u ∈ A.points, evalLeft z u ∈ B.tests) ∧ (∀ v ∈ B.points, evalRight z v ∈ A.tests)}

/-- The compatible tensor `A ⊗c B := (R ⊗ S, U + V, C(A, B*))` (Paper III at 964c2c6a,
Definition 4.9, LOG-036). It is compatible: **Proposition 4.10(1)** (LOG-037). -/
def tensor (A B : CompatibleType q) : CompatibleType q :=
  ⟨A.interface ⊗ B.interface, pointSums A.points B.points, tensorTests A B, by
    rintro _ ⟨u, hu, v, hv, rfl⟩ z hz
    change q (sumOfPoints u v ≫ z)
    rw [sumOfPoints_comp]
    exact B.compatible hv (hz.1 u hu)⟩

@[simp] theorem tensor_interface (A B : CompatibleType q) :
    (tensor A B).interface = A.interface ⊗ B.interface := rfl

@[simp] theorem tensor_points (A B : CompatibleType q) :
    (tensor A B).points = pointSums A.points B.points := rfl

@[simp] theorem tensor_tests (A B : CompatibleType q) : (tensor A B).tests = tensorTests A B :=
  rfl

variable (q) in
/-- The unit `1c := (I, {ζ}, q)` of the compatible tensor (Definition 4.9). -/
def tensorUnit : CompatibleType q :=
  ⟨𝟙_ C, {𝟙 (𝟙_ C)}, q.accepted, by
    rintro _ rfl x hx
    change q (𝟙 _ ≫ x)
    rwa [Category.id_comp]⟩

/-- The interval tensor `A ⊗ B := clp(A ⊗c B)` (Definition 4.9), for interval types. -/
def intervalTensor (A B : CompatibleType q) : CompatibleType q :=
  closePointsObj q (tensor A B)

variable (q) in
/-- The unit `1 := (I, pol(q), q)` of the interval tensor (Definition 4.9). -/
def intervalUnit : CompatibleType q :=
  ⟨𝟙_ C, q.testPolar q.accepted, q.accepted, subset_rfl⟩

/-! ### Proposition 4.10(4): the tensor on maps -/

/-- **Proposition 4.10(4)** (Paper III at 964c2c6a, LOG-037): on maps `f : A ⟶ A'` and
`g : B ⟶ B'`, the compatible tensor acts as `f ⊗ g`. -/
theorem IsMap.tensor {A A' B B' : CompatibleType q} {f : A.interface ⟶ A'.interface}
    {g : B.interface ⟶ B'.interface} (hf : IsMap A A' f) (hg : IsMap B B' g) :
    IsMap (tensor A B) (tensor A' B') (f ⊗ₘ g) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    change sumOfPoints u v ≫ (f ⊗ₘ g) ∈ pointSums A'.points B'.points
    rw [sumOfPoints_tensorHom]
    exact sumOfPoints_mem_pointSums (hf.1 hu) (hg.1 hv)
  · intro (z : A'.interface ⊗ B'.interface ⟶ K) hz
    refine ⟨fun (u : 𝟙_ C ⟶ A.interface) hu => ?_, fun (v : 𝟙_ C ⟶ B.interface) hv => ?_⟩
    · show evalLeft ((f ⊗ₘ g) ≫ z) u ∈ B.tests
      rw [evalLeft_tensorHom]
      exact hg.2 (hz.1 _ (hf.1 hu))
    · show evalRight ((f ⊗ₘ g) ≫ z) v ∈ A.tests
      rw [evalRight_tensorHom]
      exact hf.2 (hz.2 _ (hg.1 hv))

/-- The interval tensor acts on maps as `f ⊗ g` (Theorem 4.11(3), on maps). -/
theorem IsMap.intervalTensor {A A' B B' : CompatibleType q} {f : A.interface ⟶ A'.interface}
    {g : B.interface ⟶ B'.interface} (hf : IsMap A A' f) (hg : IsMap B B' g) :
    IsMap (intervalTensor A B) (intervalTensor A' B') (f ⊗ₘ g) :=
  (hf.tensor hg).closePointsObj

/-! ### Proposition 4.10(3): the unit -/

/-- `(z ∘ ρ) ∘ u = z ∘ u` for a test `z` of `R` and a point `u` of `R`. -/
theorem evalLeft_rightUnitor {R : C} (x : R ⟶ K) (u : 𝟙_ C ⟶ R) :
    evalLeft ((ρ_ R).hom ≫ x) u = u ≫ x := by
  unfold evalLeft
  rw [whiskerRight_id, ← unitors_equal]
  simp

theorem evalRight_id {R : C} (z : R ⊗ 𝟙_ C ⟶ K) : evalRight z (𝟙 (𝟙_ C)) = (ρ_ R).inv ≫ z := by
  simp [evalRight]

/-- **Proposition 4.10(3)** (Paper III at 964c2c6a, LOG-037): `A ⊗c 1c = A`, up to the right
unitor of `C`, which is a map in both directions. -/
def tensorUnitIso (A : CompatibleType q) : tensor A (tensorUnit q) ≅ A where
  hom := Hom.mk' (ρ_ A.interface).hom
    ⟨by
      rintro _ ⟨u, hu, _, rfl, rfl⟩
      change sumOfPoints u (𝟙 _) ≫ (ρ_ A.interface).hom ∈ A.points
      rwa [sumOfPoints_rightUnitor],
    fun (x : A.interface ⟶ K) hx =>
      ⟨fun u hu => by
        change q (evalLeft ((ρ_ A.interface).hom ≫ x) u)
        rw [evalLeft_rightUnitor]
        exact A.compatible hu hx,
      by
        rintro _ rfl
        change evalRight ((ρ_ A.interface).hom ≫ x) (𝟙 _) ∈ A.tests
        rwa [evalRight_id, Iso.inv_hom_id_assoc]⟩⟩
  inv := Hom.mk' (ρ_ A.interface).inv
    ⟨fun (u : 𝟙_ C ⟶ A.interface) hu => by
      refine ⟨u, hu, 𝟙 _, rfl, ?_⟩
      show sumOfPoints u (𝟙 (𝟙_ C)) = u ≫ (ρ_ A.interface).inv
      exact (Iso.eq_comp_inv _).2 (sumOfPoints_rightUnitor u),
    fun (z : A.interface ⊗ 𝟙_ C ⟶ K) hz => by
      have : evalRight z (𝟙 (𝟙_ C)) ∈ A.tests := hz.2 (𝟙 _) rfl
      rw [evalRight_id] at this
      exact this⟩
  hom_inv_id := by
    ext
    exact (ρ_ A.interface).hom_inv_id
  inv_hom_id := by
    ext
    exact (ρ_ A.interface).inv_hom_id

/-! ### Theorem 4.11(1): interval formulas -/

/-- **Theorem 4.11(1)** (Paper III at 964c2c6a, LOG-038): for types with closed tests, the tests
of `A ⊗c B` are `pol(U + V') ∧ pol(U' + V)`, with `U' = pol(X)` and `V' = pol(Y)`. -/
theorem tensorTests_eq {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) :
    tensorTests A B = q.polar (pointSums A.points (q.testPolar B.tests)) ∩
      q.polar (pointSums (q.testPolar A.tests) B.points) := by
  ext z
  rw [mem_inter_iff, q.mem_polar_pointSums, q.mem_polar_pointSums', ← Focus.testClosure_eq_polar,
    ← Focus.testClosure_eq_polar, hX, hY]
  rfl

/-- **Theorem 4.11(1)**: the tests of `A ⊗c B` are closed, for types with closed tests. -/
theorem isTestClosed_tensorTests {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) : q.IsTestClosed (tensorTests A B) := by
  rw [tensorTests_eq hX hY, ← Focus.polar_union]
  exact q.isTestClosed_polar _

/-- **Theorem 4.11(1)**: `A ⊗ B` is an interval type (Definition 4.9). -/
theorem isInterval_intervalTensor {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) : IsInterval q (intervalTensor A B) :=
  ⟨q.isClosed_closure _, isTestClosed_tensorTests hX hY⟩

/-- **Theorem 4.11(1)** (Paper III at 964c2c6a, LOG-038):
`A ⊗ B = ⟨U ⊗ V, (U ⊗ V') ∨ (U' ⊗ V)⟩`, with `U' = pol(X)` and `V' = pol(Y)`, the join of closed
predicates being the closure of their union. -/
theorem intervalTensor_eq_ival {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hY : q.IsTestClosed B.tests) :
    intervalTensor A B = ival q (q.tensor A.points B.points)
      (q.closure (q.tensor A.points (q.testPolar B.tests) ∪
        q.tensor (q.testPolar A.tests) B.points))
      ((q.tensor_mono subset_rfl B.compatible).trans
        ((subset_union_left).trans (q.subset_closure _))) := by
  change (⟨_, _, tensorTests A B, _⟩ : CompatibleType q) = ⟨_, _, _, _⟩
  congr 1
  rw [Focus.polar_closure, Focus.polar_union, Focus.tensor, Focus.tensor, Focus.polar_closure,
    Focus.polar_closure, tensorTests_eq hX hY]

/-- **Theorem 4.11(1)**: `1 = ⟨pol(q), pol(q)⟩`, a tight type. -/
theorem intervalUnit_eq_ival :
    intervalUnit q = ival q (q.testPolar q.accepted) (q.testPolar q.accepted) subset_rfl := by
  change (⟨_, _, q.accepted, _⟩ : CompatibleType q) = ⟨_, _, q.polar (q.testPolar q.accepted), _⟩
  congr 1
  exact ((q.isTestClosed_iff_exists).2 ⟨{𝟙 (𝟙_ C)}, q.polar_singleton_unit⟩).symm

/-- **Theorem 4.11(1)**: the unit `1` is tight. -/
theorem isTight_intervalUnit : IsTight q (intervalUnit q) := by
  rw [intervalUnit_eq_ival]
  exact isTight_ival_self (q.isClosed_testPolar _)

/-- **Theorem 4.11(3)**, last sentence (Paper III at 964c2c6a, LOG-038): for an interval type `A`,
the maps `1 ⟶ A` are the points of `A`. -/
theorem isMap_intervalUnit_iff {A : CompatibleType q} (hA : IsInterval q A)
    (f : 𝟙_ C ⟶ A.interface) : IsMap (intervalUnit q) A f ↔ f ∈ A.points := by
  have h1 : 𝟙 (𝟙_ C) ∈ q.testPolar q.accepted := fun s hs => by
    change q (𝟙 _ ≫ s)
    rwa [Category.id_comp]
  refine ⟨fun h => ?_, fun hf => ⟨fun (c : 𝟙_ C ⟶ 𝟙_ C) hc => ?_,
    fun (x : A.interface ⟶ K) hx => ?_⟩⟩
  · have := h.1 h1
    change 𝟙 (𝟙_ C) ≫ f ∈ A.points at this
    rwa [Category.id_comp] at this
  · change c ≫ f ∈ A.points
    rw [← hA.1]
    intro x hx
    change q ((c ≫ f) ≫ x)
    rw [Category.assoc]
    exact hc (show q (f ≫ x) from hx hf)
  · exact (A.compatible hf hx : q (f ≫ x))

/-! ### Corollary 4.12: the adjoints and the tensor -/

/-- **Corollary 4.12(2)** (Paper III at 964c2c6a, LOG-039), for compatible types:
`L(R) ⊗c B = L(R ⊗ S)`. -/
theorem allTests_tensor (R : C) (B : CompatibleType q) :
    tensor (allTests q R) B = allTests q (R ⊗ B.interface) := by
  change (⟨_, pointSums ∅ B.points, tensorTests (allTests q R) B, _⟩ : CompatibleType q) =
    ⟨_, ∅, univ, _⟩
  congr 1
  · exact image2_empty_left
  · exact eq_univ_of_forall fun z => ⟨fun u hu => False.elim hu, fun _ _ => mem_univ _⟩

/-- **Corollary 4.12(2)** for interval types: `L(R) ⊗ B = L(R ⊗ S)` when `false` is closed on the
points of `R ⊗ S` (in `Prog`, when `q` rejects `s_∞`). -/
theorem allTests_intervalTensor (R : C) (B : CompatibleType q)
    (h : q.IsClosed (∅ : Set (𝟙_ C ⟶ R ⊗ B.interface))) :
    intervalTensor (allTests q R) B = allTests q (R ⊗ B.interface) := by
  rw [intervalTensor, allTests_tensor]
  change (⟨_, q.closure ∅, univ, _⟩ : CompatibleType q) = ⟨_, ∅, univ, _⟩
  congr 1

/-- A point satisfying `cl(false)` passes every test, so its sums with any points do. -/
theorem pointSums_closure_empty_subset {R S : C} (W : Set (𝟙_ C ⟶ S)) :
    pointSums (q.closure (∅ : Set (𝟙_ C ⟶ R))) W ⊆ q.closure (∅ : Set (𝟙_ C ⟶ R ⊗ S)) := by
  rintro _ ⟨x, hx, w, -, rfl⟩ z -
  rw [Focus.closure_eq_testPolar, Focus.polar_empty] at hx
  change q (sumOfPoints x w ≫ z)
  rw [sumOfPoints_comp']
  exact hx (mem_univ _)

/-- **Corollary 4.12(2)** for interval types, at every focus: `L'(R) ⊗ B = L'(R ⊗ S)`. -/
theorem closedAllTests_intervalTensor (R : C) {B : CompatibleType q}
    (hY : q.IsTestClosed B.tests) :
    intervalTensor (closedAllTests q R) B = closedAllTests q (R ⊗ B.interface) := by
  change (⟨_, q.closure (pointSums (q.closure ∅) B.points),
    tensorTests (closedAllTests q R) B, _⟩ : CompatibleType q) = ⟨_, q.closure ∅, univ, _⟩
  congr 1
  · apply subset_antisymm
    · exact (q.closure_subset_iff (q.isClosed_closure _)).2
        (pointSums_closure_empty_subset (R := R) B.points)
    · exact q.closure_mono (empty_subset _)
  · refine eq_univ_of_forall fun z => ⟨fun u hu => ?_, fun _ _ => mem_univ _⟩
    rw [← hY]
    intro v hv
    change q (v ≫ evalLeft z u)
    rw [← sumOfPoints_comp, sumOfPoints_comp']
    change u ∈ q.closure ∅ at hu
    rw [Focus.closure_eq_testPolar, Focus.polar_empty] at hu
    exact hu (mem_univ _)

/-- **Corollary 4.12(3)** (Paper III at 964c2c6a, LOG-039): there is no map `1 ⟶ L(I)`, as `1`
has the point `ζ` and `L(I)` has none; so the unit comparison of `L` is not invertible. -/
theorem not_isMap_intervalUnit_allTests (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsMap (intervalUnit q) (allTests q (𝟙_ C)) f := fun h =>
  (h.1 (show 𝟙 (𝟙_ C) ∈ q.testPolar q.accepted from fun s hs => by
    change q (𝟙 _ ≫ s)
    rwa [Category.id_comp])).elim

/-- **Corollary 4.12(3)** for compatible types: there is no map `1c ⟶ L(I)`. -/
theorem not_isMap_tensorUnit_allTests (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsMap (tensorUnit q) (allTests q (𝟙_ C)) f := fun h =>
  (h.1 (mem_singleton (𝟙 (𝟙_ C)))).elim

/-! ### Proposition 4.13(1): the ends of a tensor -/

/-- **Theorem 4.11(1)** with `U = U'` and `V = V'`: the tensor of tight types is
`⟨U ⊗ V, U ⊗ V⟩`, a tight type. -/
theorem intervalTensor_eq_ival_of_isTight {A B : CompatibleType q} (hA : IsTight q A)
    (hB : IsTight q B) :
    intervalTensor A B = ival q (q.tensor A.points B.points) (q.tensor A.points B.points)
      subset_rfl := by
  rw [intervalTensor_eq_ival (isTight_le_isInterval A hA).2 (isTight_le_isInterval B hB).2]
  refine ival_congr rfl ?_
  rw [← hA.1, ← hB.1, union_self, Focus.polar_closure]

/-- **Theorem 4.11(3)**: the tensor of tight types is tight. -/
theorem isTight_intervalTensor {A B : CompatibleType q} (hA : IsTight q A) (hB : IsTight q B) :
    IsTight q (intervalTensor A B) := by
  rw [intervalTensor_eq_ival_of_isTight hA hB]
  exact isTight_ival_self (q.isClosed_tensor _ _)

/-- **Proposition 4.13(1)** (Paper III at 964c2c6a, LOG-040): `low(A ⊗ B) = low A ⊗ low B`; both
are `⟨U ⊗ V, U ⊗ V⟩`. -/
theorem low_intervalTensor {A B : CompatibleType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    ival q (intervalTensor A B).points (intervalTensor A B).points subset_rfl =
      intervalTensor (ival q A.points A.points subset_rfl) (ival q B.points B.points subset_rfl) := by
  rw [intervalTensor_eq_ival_of_isTight (isTight_ival_self hA.1) (isTight_ival_self hB.1)]
  rfl

/-- **Proposition 4.13(1)**: the upper end `(U ⊗ V') ∨ (U' ⊗ V)` of `A ⊗ B` lies below `U' ⊗ V'`,
by monotonicity. -/
theorem testPolar_intervalTensor_tests_subset {A B : CompatibleType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    q.testPolar (intervalTensor A B).tests ⊆ q.tensor (q.testPolar A.tests) (q.testPolar B.tests) := by
  change q.testPolar (tensorTests A B) ⊆ _
  rw [tensorTests_eq hA.2 hB.2, ← Focus.polar_union, ← Focus.closure_eq_testPolar]
  exact q.closure_mono (union_subset (pointSums_mono A.compatible subset_rfl)
    (pointSums_mono subset_rfl B.compatible))

/-- **Proposition 4.13(1)**: the identity is a map `up(A ⊗ B) ⟶ up A ⊗ up B`, so `up` is oplax
for the tensor. -/
theorem isMap_up_intervalTensor {A B : CompatibleType q} (hA : IsInterval q A)
    (hB : IsInterval q B) :
    IsMap
      (ival q (q.testPolar (intervalTensor A B).tests) (q.testPolar (intervalTensor A B).tests)
        subset_rfl)
      (intervalTensor (ival q (q.testPolar A.tests) (q.testPolar A.tests) subset_rfl)
        (ival q (q.testPolar B.tests) (q.testPolar B.tests) subset_rfl))
      (𝟙 (A.interface ⊗ B.interface)) := by
  refine (isMap_iff_of_isTight (isTight_ival_self (q.isClosed_testPolar _))
    (isTight_intervalTensor (isTight_ival_self (q.isClosed_testPolar _))
      (isTight_ival_self (q.isClosed_testPolar _))) _).2
    fun (u : 𝟙_ C ⟶ A.interface ⊗ B.interface) hu => ?_
  show u ≫ 𝟙 _ ∈ q.tensor (q.testPolar A.tests) (q.testPolar B.tests)
  rw [Category.comp_id]
  exact testPolar_intervalTensor_tests_subset hA hB hu

/-! ### Proposition 4.16: the units -/

section Units

variable {q : Focus (𝟙_ C) (𝟙_ C)}

variable (q) in
/-- The unit `⊥ := 1* = (I, q, pol(q))` of the par (Definition 4.9), on `I`, whose tests are
its points. -/
def parUnit : CompatibleType q :=
  ⟨𝟙_ C, q.accepted, q.absorbed, by rw [q.testPolar_absorbed]⟩

/-- **Proposition 4.16** (Paper III at 964c2c6a, LOG-043): `1 = ⟨Stab(q), Stab(q)⟩` at every
focus. -/
theorem intervalUnit_eq_ival_absorbed :
    intervalUnit q = ival q q.absorbed q.absorbed subset_rfl := by
  rw [intervalUnit_eq_ival]
  exact ival_congr (q.testPolar_accepted_of_comm unit_scalars_commute)
    (by rw [q.testPolar_accepted_of_comm unit_scalars_commute])

/-- **Proposition 4.16**: `⊥ = ⟨q, q⟩` at every focus. -/
theorem parUnit_eq_ival : parUnit q = ival q q.accepted q.accepted subset_rfl := rfl

/-- **Proposition 4.16**: `⊥` is tight. -/
theorem isTight_parUnit : IsTight q (parUnit q) :=
  ⟨q.testPolar_absorbed.symm, rfl⟩

end Units

end CompatibleType

end Contraction.Logic
