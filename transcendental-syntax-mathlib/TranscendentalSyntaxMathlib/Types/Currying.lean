import TranscendentalSyntaxMathlib.Types.Closing
import TranscendentalSyntaxMathlib.Types.Tensor
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Currying

Paper III (Logic) at 964c2c6a: Proposition 4.10 (the compatible tensor, LOG-037), item 2
(currying) and, from item 1, that the points of `A* ⅋c B` are the maps `A ⟶ B`; and Theorem 4.11
(interval formulas, LOG-038), item 2 for the maps of interval types and, from item 3, currying for
interval types.

In Paper III's compact closed category, the par `A* ⅋c B`, on the interface `R* ⊗ S`, is the
internal hom from `A` to `B`. Here `C` is a monoidal closed category: Mathlib's `MonoidalClosed`,
whose internal hom `R ⟶[C] S` is right adjoint to `R ⊗ -`. No dual object and no symmetry is
used, and the internal hom of types is defined directly.

* `pointHom g : R ⟶ S`, the morphism named by a point `g` of `R ⟶[C] S`, with its inverse
  `homPoint` (`pointHomEquiv`); `evalTest u y`, the test `u + y` of `R ⟶[C] S` given by a point
  `u` of `R` and a test `y` of `S`; staging: `point_comp_evalTest`, `comp_evalTest`,
  `pointHom_comp_curry`.
* `CompatibleType.linearHom A B := (R ⟶[C] S, C(A, B), U + Y)`, Paper III's `A* ⅋c B`: its points
  name the maps `A ⟶ B` (Proposition 4.10(1), `CompatibleType.mem_linearHom_points`), and its
  tests are the sums `u + y`.
* Proposition 4.10(2): `CompatibleType.isMap_tensor_iff`, the conditions (i), (ii) and (iii), and
  `CompatibleType.isMap_curry_iff`: `C(A ⊗c B, D) = C(B, A ⊸ D)` through `curry`.
* Theorem 4.11(2): `CompatibleType.setOf_isMap_eq` and `CompatibleType.linearHom_points_eq`, the
  maps `A ⟶ B` from a type with closed tests `X` to one with closed points `V` are
  `pol(U + pol(V)) ∧ pol(pol(X) + Y)`, a closed predicate.
* Theorem 4.11(3), currying: `CompatibleType.intervalHom A B := clt(A ⊸ B)`, an interval type
  (`CompatibleType.isInterval_intervalHom`), and `CompatibleType.isMap_curry_iff_intervalTensor`:
  `I(A ⊗ B, D) = I(B, A ⊸ D)`.

It uses `Contraction.Logic.Focus` with its polars (`TranscendentalSyntaxMathlib.Types.Polars`), the types and maps
of `TranscendentalSyntaxMathlib.Types.Types`, `CompatibleType.closePointsObj` and `CompatibleType.closeTestsObj`
with their adjunction lemmas (`TranscendentalSyntaxMathlib.Types.Closing`), the sums of points, the partial
evaluations and the tensors of `TranscendentalSyntaxMathlib.Types.Tensor`, and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory MonoidalClosed Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

section InternalHom

variable {R S T K : C}

/-- The morphism `R ⟶ S` named by a point `g` of the internal hom `R ⟶[C] S`. -/
def pointHom (g : 𝟙_ C ⟶ (ihom R).obj S) : R ⟶ S :=
  (ρ_ R).inv ≫ uncurry g

/-- The point of the internal hom `R ⟶[C] S` that names a morphism `f : R ⟶ S`. -/
def homPoint (f : R ⟶ S) : 𝟙_ C ⟶ (ihom R).obj S :=
  curry ((ρ_ R).hom ≫ f)

@[simp] theorem pointHom_homPoint (f : R ⟶ S) : pointHom (homPoint f) = f := by
  simp [pointHom, homPoint]

@[simp] theorem homPoint_pointHom (g : 𝟙_ C ⟶ (ihom R).obj S) : homPoint (pointHom g) = g := by
  simp [pointHom, homPoint]

/-- The points of `R ⟶[C] S` name the morphisms `R ⟶ S`. -/
@[simps]
def pointHomEquiv : (𝟙_ C ⟶ (ihom R).obj S) ≃ (R ⟶ S) where
  toFun := pointHom
  invFun := homPoint
  left_inv := homPoint_pointHom
  right_inv := pointHom_homPoint

/-- The test `u + y` of `R ⟶[C] S`, for a point `u` of `R` and a test `y` of `S`: evaluate at
`u`, then apply `y`. -/
def evalTest (u : 𝟙_ C ⟶ R) (y : S ⟶ K) : (ihom R).obj S ⟶ K :=
  (λ_ _).inv ≫ u ▷ _ ≫ (ihom.ev R).app S ≫ y

/-- Staging: evaluating at `u` after `h` is the partial evaluation at `u` of the uncurried `h`. -/
theorem comp_evalTest (h : T ⟶ (ihom R).obj S) (u : 𝟙_ C ⟶ R) (y : S ⟶ K) :
    h ≫ evalTest u y = evalLeft (uncurry h ≫ y) u := by
  unfold evalTest evalLeft
  rw [uncurry_eq, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [Category.assoc]

/-- The outcome of a point `g` of `R ⟶[C] S` against the test `u + y` is the outcome of `u`
against `y ∘ f`, where `g` names `f`. -/
theorem point_comp_evalTest (g : 𝟙_ C ⟶ (ihom R).obj S) (u : 𝟙_ C ⟶ R) (y : S ⟶ K) :
    g ≫ evalTest u y = u ≫ pointHom g ≫ y := by
  rw [comp_evalTest, evalLeft, pointHom, Category.assoc, rightUnitor_inv_naturality_assoc,
    unitors_inv_equal]

/-- The point `v` of `T` sent along `curry f` names the partial evaluation of `f` at `v`. -/
theorem pointHom_comp_curry (v : 𝟙_ C ⟶ T) (f : R ⊗ T ⟶ S) :
    pointHom (v ≫ curry f) = evalRight f v := by
  rw [pointHom, uncurry_natural_left, uncurry_curry, evalRight]

omit [MonoidalClosed C] in
theorem evalRight_comp (f : R ⊗ T ⟶ S) (y : S ⟶ K) (v : 𝟙_ C ⟶ T) :
    evalRight (f ≫ y) v = evalRight f v ≫ y := by
  simp [evalRight]

end InternalHom

namespace CompatibleType

variable {K : C} {q : Focus (𝟙_ C) K}

/-- The internal hom `A ⊸ B` of compatible types, Paper III's `A* ⅋c B` (Paper III at 964c2c6a,
Definition 4.9, LOG-036), on the internal hom `R ⟶[C] S`: its points name the maps `A ⟶ B`, and
its tests are the sums `u + y` of a point of `A` and a test of `B`. It is compatible. -/
def linearHom (A B : CompatibleType q) : CompatibleType q :=
  ⟨(ihom A.interface).obj B.interface, {g | IsMap A B (pointHom g)},
    image2 evalTest A.points B.tests, by
    rintro g hg _ ⟨u, hu, y, hy, rfl⟩
    change q (g ≫ evalTest u y)
    rw [point_comp_evalTest, ← Category.assoc]
    exact B.compatible (hg.1 hu) hy⟩

@[simp] theorem linearHom_interface (A B : CompatibleType q) :
    (linearHom A B).interface = (ihom A.interface).obj B.interface := rfl

@[simp] theorem linearHom_tests (A B : CompatibleType q) :
    (linearHom A B).tests = image2 evalTest A.points B.tests := rfl

/-- **Proposition 4.10(1)** (Paper III at 964c2c6a, LOG-037): the points of `A ⊸ B`, Paper III's
`A* ⅋c B`, are the maps `A ⟶ B`. -/
theorem mem_linearHom_points {A B : CompatibleType q} {g : 𝟙_ C ⟶ (ihom A.interface).obj B.interface} :
    g ∈ (linearHom A B).points ↔ IsMap A B (pointHom g) :=
  Iff.rfl

theorem homPoint_mem_linearHom_points {A B : CompatibleType q} {f : A.interface ⟶ B.interface} :
    homPoint f ∈ (linearHom A B).points ↔ IsMap A B f := by
  rw [mem_linearHom_points, pointHom_homPoint]

omit [MonoidalClosed C] in
/-- **Proposition 4.10(2)** (Paper III at 964c2c6a, LOG-037), conditions (i)–(iii): a morphism
`f : R ⊗ S ⟶ Q` is a map `A ⊗c B ⟶ D` exactly when (i) `W(f ∘ (u + v))` for `U(u)` and `V(v)`,
(ii) `Y((z ∘ f) ∘ u)` for `U(u)` and `Z(z)`, and (iii) `X(v ∘ (z ∘ f))` for `V(v)` and `Z(z)`. -/
theorem isMap_tensor_iff {A B D : CompatibleType q}
    (f : A.interface ⊗ B.interface ⟶ D.interface) :
    IsMap (tensor A B) D f ↔
      (∀ u ∈ A.points, ∀ v ∈ B.points, sumOfPoints u v ≫ f ∈ D.points) ∧
      (∀ u ∈ A.points, ∀ z ∈ D.tests, evalLeft (f ≫ z) u ∈ B.tests) ∧
      (∀ v ∈ B.points, ∀ z ∈ D.tests, evalRight (f ≫ z) v ∈ A.tests) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun u hu v hv => h1 (sumOfPoints_mem_pointSums hu hv),
      fun u hu z hz => (h2 hz).1 u hu, fun v hv z hz => (h2 hz).2 v hv⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun z hz => ⟨fun u hu => h2 u hu z hz, fun v hv => h3 v hv z hz⟩⟩
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact h1 u hu v hv

/-- **Proposition 4.10(2)** (Paper III at 964c2c6a, LOG-037), currying: `C(A ⊗c B, D) = C(B, A ⊸ D)`
through `curry`, the bijection between the morphisms `R ⊗ S ⟶ Q` and `S ⟶ (R ⟶[C] Q)`. Paper III
curries the first factor, `C(A ⊗c B, D) = C(A, B* ⅋c D)`; with Mathlib's internal hom, right
adjoint to `R ⊗ -`, the second factor is curried, and no symmetry is needed. -/
theorem isMap_curry_iff {A B D : CompatibleType q} (f : A.interface ⊗ B.interface ⟶ D.interface) :
    IsMap B (linearHom A D) (curry f) ↔ IsMap (tensor A B) D f := by
  rw [isMap_tensor_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu v hv => ?_, fun u hu z hz => ?_, fun v hv z hz => ?_⟩
    · have h : u ≫ pointHom (v ≫ curry f) ∈ D.points := (h1 hv).1 hu
      rwa [pointHom_comp_curry, ← sumOfPoints_comp'] at h
    · have h : curry f ≫ evalTest u z ∈ B.tests :=
        h2 (x := evalTest u z) (mem_image2_of_mem hu hz)
      rwa [comp_evalTest, uncurry_curry] at h
    · have h : pointHom (v ≫ curry f) ≫ z ∈ A.tests := (h1 hv).2 hz
      rwa [pointHom_comp_curry, ← evalRight_comp] at h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => ⟨fun u hu => ?_, fun z hz => ?_⟩, ?_⟩
    · change u ≫ pointHom (v ≫ curry f) ∈ D.points
      rw [pointHom_comp_curry, ← sumOfPoints_comp']
      exact h1 u hu v hv
    · change pointHom (v ≫ curry f) ≫ z ∈ A.tests
      rw [pointHom_comp_curry, ← evalRight_comp]
      exact h3 v hv z hz
    · rintro _ ⟨u, hu, z, hz, rfl⟩
      change curry f ≫ evalTest u z ∈ B.tests
      rw [comp_evalTest, uncurry_curry]
      exact h2 u hu z hz

/-- **Theorem 4.11(2)** (Paper III at 964c2c6a, LOG-038): when `A` has closed tests `X` and `B`
has closed points `V`, the maps `A ⟶ B` are `pol(U + pol(V)) ∧ pol(pol(X) + Y)`, Paper III's
`(pol(U) ⅋ V) ∧ (pol(U') ⅋ V')`, with `U' = pol(X)` and `V' = pol(Y)`. So they form a closed
predicate on the points of `R ⟶[C] S`. -/
theorem setOf_isMap_eq {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hV : q.IsClosed B.points) :
    {g : 𝟙_ C ⟶ (ihom A.interface).obj B.interface | IsMap A B (pointHom g)} =
      q.testPolar (image2 evalTest A.points (q.polar B.points) ∪
        image2 evalTest (q.testPolar A.tests) B.tests) := by
  ext g
  rw [Focus.testPolar_union, mem_inter_iff, mem_ofPred_eq]
  simp only [Focus.mem_testPolar, forall_mem_image2, point_comp_evalTest]
  refine ⟨fun h => ⟨fun u hu y hy => ?_, fun u hu y hy => ?_⟩, fun h => ⟨fun u hu => ?_,
    fun y hy => ?_⟩⟩
  · rw [← Category.assoc]
    exact hy (h.1 hu)
  · exact hu _ (h.2 hy)
  · change u ≫ pointHom g ∈ B.points
    rw [← hV]
    intro y hy
    change q ((u ≫ pointHom g) ≫ y)
    rw [Category.assoc]
    exact h.1 u hu y hy
  · change pointHom g ≫ y ∈ A.tests
    rw [← hX]
    intro u hu
    change q (u ≫ pointHom g ≫ y)
    exact h.2 u hu y hy

/-- **Theorem 4.11(2)**: the points of `A ⊸ B`, for `A` with closed tests and `B` with closed
points, are `pol(U + pol(V)) ∧ pol(pol(X) + Y)`. -/
theorem linearHom_points_eq {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hV : q.IsClosed B.points) :
    (linearHom A B).points = q.testPolar (image2 evalTest A.points (q.polar B.points) ∪
      image2 evalTest (q.testPolar A.tests) B.tests) :=
  setOf_isMap_eq hX hV

/-- The internal hom `clt(A ⊸ B)` of interval types, Paper III's `A* ⅋ B` (Definition 4.9): the
internal hom of compatible types with its tests closed. -/
def intervalHom (A B : CompatibleType q) : CompatibleType q :=
  closeTestsObj q (linearHom A B)

/-- **Theorem 4.11(2)**: `clt(A ⊸ B)` is an interval type when `A` has closed tests and `B` closed
points, as its points, the maps `A ⟶ B`, form a closed predicate. -/
theorem isInterval_intervalHom {A B : CompatibleType q} (hX : q.IsTestClosed A.tests)
    (hV : q.IsClosed B.points) : IsInterval q (intervalHom A B) := by
  refine ⟨?_, q.isTestClosed_testClosure _⟩
  change q.IsClosed (linearHom A B).points
  rw [linearHom_points_eq hX hV]
  exact q.isClosed_testPolar _

/-- **Theorem 4.11(3)** (Paper III at 964c2c6a, LOG-038), currying for interval types:
`I(A ⊗ B, D) = I(B, A ⊸ D)`, through `curry`, when `B` has closed tests and `D` closed points;
`A` may be any compatible type. -/
theorem isMap_curry_iff_intervalTensor {A B D : CompatibleType q} (hY : q.IsTestClosed B.tests)
    (hW : q.IsClosed D.points) (f : A.interface ⊗ B.interface ⟶ D.interface) :
    IsMap B (intervalHom A D) (curry f) ↔ IsMap (intervalTensor A B) D f := by
  change IsMap B (closeTestsObj q (linearHom A D)) (curry f) ↔
    IsMap (closePointsObj q (tensor A B)) D f
  exact (isMap_closeTestsObj_iff (B := linearHom A D) hY (curry f)).trans
    ((isMap_curry_iff f).trans (isMap_closePointsObj_iff (A := tensor A B) hW f).symm)

end CompatibleType

end Contraction.Logic
