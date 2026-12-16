import TranscendentalSyntaxMathlib.Logic.Intervals
import Mathlib.CategoryTheory.Opposites

/-!
# The dual type

Paper III (Logic) at 964c2c6a: Definition 4.1(4) (the dual `A* := (R*, X, U)`, LOG-028), the
paragraph after Definition 4.1 (a map `A ⟶ B` is a map `B* ⟶ A*`, so the dual is a contravariant
functor), Theorem 4.3(3) (`⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`, LOG-030) and the sentence on duals of
Theorem 4.8 (`low(A*) = (up A)*` and `up(A*) = (low A)*`, LOG-035).

Paper III takes the dual interface `R*` in its compact closed category `Prog`. Here the dual of
a type over `C` is a type over the opposite category `Cᵒᵖ`, with the focus `Focus.op q` on the
morphisms `op K ⟶ op I`, which are the morphisms `I ⟶ K`: the points of `op R` are the tests of
`R`, and its tests are the points of `R`. So the dual needs no dual objects in `C`; a compact closed
structure is needed only to bring `A*` back into the types over `C`.

* `Focus.op q`, with `Focus.polar_op_image` and `Focus.testPolar_op_image`: the polars of `Cᵒᵖ`
  are those of `C`, exchanged.
* `CompatibleType.dual A`, and `CompatibleType.isMap_dual_iff`: `f` is a map `A ⟶ B` exactly when
  `f.op` is a map `B* ⟶ A*`; `CompatibleType.dualFunctor`, contravariant.
* `CompatibleType.isInterval_dual_iff`, `CompatibleType.isTight_dual_iff`: the dual keeps the
  kind.
* Theorem 4.3(3): `CompatibleType.dual_ival`.
* Theorem 4.8, sentence on duals: `CompatibleType.low_dual` and `CompatibleType.up_dual`.

It uses `Contraction.Logic.Focus` with its polars (`TranscendentalSyntaxMathlib.Logic.Polars`), the types of
`TranscendentalSyntaxMathlib.Logic.Types` and the intervals of `TranscendentalSyntaxMathlib.Logic.Intervals`, and no declaration
of the core.
-/

namespace Contraction.Logic

open CategoryTheory Opposite Set

universe v u

variable {C : Type u} [Category.{v} C] {I K : C}

namespace Focus

/-- The focus on `Cᵒᵖ` given by a focus `q` on `C`: the morphisms `op K ⟶ op I` are the morphisms
`I ⟶ K`. -/
def op (q : Focus I K) : Focus (Opposite.op K) (Opposite.op I) := fun s => q s.unop

variable (q : Focus I K) {R : C}

@[simp] theorem op_apply (s : Opposite.op K ⟶ Opposite.op I) : q.op s ↔ q s.unop := Iff.rfl

end Focus

theorem mem_image_op_iff {X Y : C} {E : Set (X ⟶ Y)} {p : Opposite.op Y ⟶ Opposite.op X} :
    p ∈ Quiver.Hom.op '' E ↔ p.unop ∈ E :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨p.unop, h, rfl⟩⟩

theorem image_op_injective {X Y : C} : Function.Injective (Quiver.Hom.op '' · : Set (X ⟶ Y) → _) :=
  image_injective.2 fun _ _ h => Quiver.Hom.op_inj h

namespace Focus

variable (q : Focus I K) {R : C}

/-- The polar in `Cᵒᵖ` of a predicate on the tests of `R`, read as points of `op R`, is its polar
in `C`, on the points of `R`. -/
theorem polar_op_image (X : Set (R ⟶ K)) :
    q.op.polar (Quiver.Hom.op '' X) = Quiver.Hom.op '' q.testPolar X := by
  ext t
  rw [mem_image_op_iff]
  refine ⟨fun h x hx => ?_, fun h p hp => ?_⟩
  · have := h (mem_image_of_mem Quiver.Hom.op hx)
    simpa [Orthogonal] using this
  · rw [mem_image_op_iff] at hp
    have := h hp
    simpa [Orthogonal] using this

/-- The polar in `Cᵒᵖ` of a predicate on the points of `R`, read as tests of `op R`, is its polar
in `C`, on the tests of `R`. -/
theorem testPolar_op_image (U : Set (I ⟶ R)) :
    q.op.testPolar (Quiver.Hom.op '' U) = Quiver.Hom.op '' q.polar U := by
  ext p
  rw [mem_image_op_iff]
  refine ⟨fun h u hu => ?_, fun h t ht => ?_⟩
  · have := h (mem_image_of_mem Quiver.Hom.op hu)
    simpa [Orthogonal] using this
  · rw [mem_image_op_iff] at ht
    have := h ht
    simpa [Orthogonal] using this

theorem isClosed_op_image_iff (X : Set (R ⟶ K)) :
    q.op.IsClosed (Quiver.Hom.op '' X) ↔ q.IsTestClosed X := by
  rw [IsClosed, closure_eq_testPolar, polar_op_image, testPolar_op_image, IsTestClosed,
    testClosure_eq_polar]
  exact image_op_injective.eq_iff

theorem isTestClosed_op_image_iff (U : Set (I ⟶ R)) :
    q.op.IsTestClosed (Quiver.Hom.op '' U) ↔ q.IsClosed U := by
  rw [IsTestClosed, testClosure_eq_polar, testPolar_op_image, polar_op_image, IsClosed,
    closure_eq_testPolar]
  exact image_op_injective.eq_iff

end Focus

namespace CompatibleType

variable {q : Focus I K}

/-- The dual `A* := (R*, X, U)` (Paper III at 964c2c6a, Definition 4.1(4), LOG-028), over `Cᵒᵖ`:
its points are the tests of `A` and its tests are the points of `A`. -/
def dual (A : CompatibleType q) : CompatibleType q.op :=
  ⟨Opposite.op A.interface, Quiver.Hom.op '' A.tests, Quiver.Hom.op '' A.points, by
    rw [q.testPolar_op_image]
    exact image_mono A.tests_subset_polar⟩

@[simp] theorem dual_interface (A : CompatibleType q) :
    (dual A).interface = Opposite.op A.interface := rfl

@[simp] theorem dual_points (A : CompatibleType q) :
    (dual A).points = Quiver.Hom.op '' A.tests := rfl

@[simp] theorem dual_tests (A : CompatibleType q) :
    (dual A).tests = Quiver.Hom.op '' A.points := rfl

/-- The paragraph after Definition 4.1 (Paper III at 964c2c6a): a morphism `f` is a map `A ⟶ B`
exactly when it is a map `B* ⟶ A*`, the two conditions being exchanged. -/
theorem isMap_dual_iff {A B : CompatibleType q} (f : A.interface ⟶ B.interface) :
    IsMap (dual B) (dual A) f.op ↔ IsMap A B f := by
  refine ⟨fun h => ⟨fun u hu => ?_, fun y hy => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have h' : f.op ≫ u.op ∈ Quiver.Hom.op '' B.points := h.2 (mem_image_of_mem Quiver.Hom.op hu)
    rw [← op_comp, mem_image_op_iff, Quiver.Hom.unop_op] at h'
    exact h'
  · have h' : y.op ≫ f.op ∈ Quiver.Hom.op '' A.tests := h.1 (mem_image_of_mem Quiver.Hom.op hy)
    rw [← op_comp, mem_image_op_iff, Quiver.Hom.unop_op] at h'
    exact h'
  · rintro _ ⟨y, hy, rfl⟩
    show y.op ≫ f.op ∈ Quiver.Hom.op '' A.tests
    rw [← op_comp]
    exact mem_image_of_mem _ (h.2 hy)
  · rintro _ ⟨u, hu, rfl⟩
    show f.op ≫ u.op ∈ Quiver.Hom.op '' B.points
    rw [← op_comp]
    exact mem_image_of_mem _ (h.1 hu)

variable (q) in
/-- The dual as a contravariant functor, acting on maps as the identity on series. -/
@[simps obj]
def dualFunctor : (CompatibleType q)ᵒᵖ ⥤ CompatibleType q.op where
  obj A := dual A.unop
  map f := Hom.mk' f.unop.hom.op ((isMap_dual_iff _).2 f.unop.isMap)

/-- The dual of an interval type is an interval type, and conversely. -/
theorem isInterval_dual_iff {A : CompatibleType q} : IsInterval q.op (dual A) ↔ IsInterval q A :=
  (and_congr (q.isClosed_op_image_iff _) (q.isTestClosed_op_image_iff _)).trans and_comm

/-- The dual of a tight type is a tight type, and conversely. -/
theorem isTight_dual_iff {A : CompatibleType q} : IsTight q.op (dual A) ↔ IsTight q A := by
  change Quiver.Hom.op '' A.tests = q.op.testPolar (Quiver.Hom.op '' A.points) ∧
      Quiver.Hom.op '' A.points = q.op.polar (Quiver.Hom.op '' A.tests) ↔ _
  rw [q.testPolar_op_image, q.polar_op_image, image_op_injective.eq_iff,
    image_op_injective.eq_iff, and_comm]
  exact Iff.rfl

/-- **Theorem 4.3(3)** (Paper III at 964c2c6a, LOG-030): `⟨U, U'⟩* = ⟨pol(U'), pol(U)⟩`, for
closed `U`. -/
theorem dual_ival {R : C} {U U' : Set (I ⟶ R)} (h : U ⊆ U') (hU : q.IsClosed U) :
    dual (ival q U U' h) = ival q.op (Quiver.Hom.op '' q.polar U')
      (Quiver.Hom.op '' q.polar U) (image_mono (q.polar_anti h)) := by
  change (⟨_, _, Quiver.Hom.op '' U, _⟩ : CompatibleType q.op) =
    ⟨_, _, q.op.polar (Quiver.Hom.op '' q.polar U), _⟩
  congr 1
  rw [q.polar_op_image, ← Focus.closure_eq_testPolar, hU]

/-- **Theorem 4.8**, sentence on duals (Paper III at 964c2c6a, LOG-035): `low(A*) = (up A)*`,
where `up A = (R, pol(X), X)`. -/
theorem low_dual (A : CompatibleType q) :
    ival q.op (dual A).points (dual A).points subset_rfl =
      dual ⟨A.interface, q.testPolar A.tests, A.tests, subset_rfl⟩ := by
  change (⟨_, _, q.op.polar (Quiver.Hom.op '' A.tests), _⟩ : CompatibleType q.op) =
    ⟨_, _, Quiver.Hom.op '' q.testPolar A.tests, _⟩
  congr 1
  exact q.polar_op_image _

/-- **Theorem 4.8**, sentence on duals: `up(A*) = (low A)*`, where `low A = ⟨U, U⟩`. -/
theorem up_dual (A : CompatibleType q) :
    (⟨Opposite.op A.interface, q.op.testPolar (dual A).tests, (dual A).tests, subset_rfl⟩ :
      CompatibleType q.op) = dual (ival q A.points A.points subset_rfl) := by
  change (⟨_, q.op.testPolar (Quiver.Hom.op '' A.points), _, _⟩ : CompatibleType q.op) =
    ⟨_, Quiver.Hom.op '' q.polar A.points, _, _⟩
  congr 1
  exact q.testPolar_op_image _

end CompatibleType

end Contraction.Logic
