import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries

/-!
# Fibred cardinality

Paper I (Structure), Section "Fibred cardinality": Lemma "Fibred cardinality" (STR-100).

HEADER TO BE WRITTEN.
-/

namespace Contraction

open CategoryTheory MulAction

open scoped ENNReal

universe u v u' v'

section Lifting

variable {A : Type u} [Groupoid.{v} A] {C : Type u'} [Groupoid.{v'} C] (π : A ⥤ C)

/-- `π` **lifts every morphism to every object over its source**: for every object `a` of `A`
and every morphism `γ : π(a) ⟶ c` of `C`, some morphism `α : a ⟶ a'` of `A` lies over `γ`
(Mathlib's `Functor.IsHomLift`). -/
class LiftsMorphisms : Prop where
  /-- Every morphism out of the image of an object lifts to a morphism out of that object. -/
  exists_lift : ∀ (a : A) {c : C} (γ : π.obj a ⟶ c), ∃ (a' : A) (α : a ⟶ a'), π.IsHomLift γ α

/-- The fibre `π⁻¹(c)` of a functor of groupoids (Mathlib's `Functor.Fiber`: the objects over `c`
and the morphisms over `𝟙 c`) is a groupoid. -/
instance fiberGroupoid (c : C) : Groupoid (π.Fiber c) :=
  { Functor.Fiber.fiberCategory with
    inv := fun φ => ⟨Groupoid.inv φ.1, by
      rw [Groupoid.inv_eq_inv]
      have := φ.2
      infer_instance⟩
    inv_comp := fun φ => Functor.Fiber.hom_ext (by exact Groupoid.inv_comp φ.1)
    comp_inv := fun φ => Functor.Fiber.hom_ext (by exact Groupoid.comp_inv φ.1) }

variable {π}

/-- The endomorphism of `c` that a morphism `α : a ⟶ b` of `A` between objects over `c` lies over:
`π(α)`, read at `c`. -/
def overHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) : c ⟶ c :=
  eqToHom a.2.symm ≫ π.map α ≫ eqToHom b.2

/-- A morphism between objects over `c` lies over `γ` exactly when `overHom` gives `γ`. -/
theorem isHomLift_iff_overHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) (γ : c ⟶ c) :
    π.IsHomLift γ α ↔ overHom α = γ := by
  constructor
  · intro h
    exact (IsHomLift.fac π γ α).symm
  · intro h
    exact IsHomLift.of_fac π γ α a.2 b.2 h.symm

/-- The identity lies over the identity. -/
@[simp] theorem overHom_id {c : C} (a : π.Fiber c) : overHom (𝟙 a.1) = 𝟙 c := by
  simp [overHom]

/-- `overHom` sends composites to composites. -/
theorem overHom_comp {c : C} {a b e : π.Fiber c} (α : a.1 ⟶ b.1) (β : b.1 ⟶ e.1) :
    overHom (α ≫ β) = overHom α ≫ overHom β := by
  simp [overHom]

/-- `overHom` sends inverses to inverses. -/
theorem overHom_inv {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) :
    overHom (Groupoid.inv α) = Groupoid.inv (overHom α) := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv]
  exact (IsIso.inv_eq_of_hom_inv_id (by rw [← overHom_comp, IsIso.hom_inv_id, overHom_id])).symm

/-- A morphism of the fibre lies over the identity. -/
theorem overHom_fiberHom {c : C} {a b : π.Fiber c} (φ : a ⟶ b) : overHom φ.1 = 𝟙 c :=
  (isHomLift_iff_overHom φ.1 (𝟙 c)).1 φ.2

/-- The morphism of the fibre given by a morphism of `A` over the identity. -/
def fiberHomOfOverHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) (h : overHom α = 𝟙 c) : a ⟶ b :=
  ⟨α, (isHomLift_iff_overHom α (𝟙 c)).2 h⟩

/-- The homomorphism `Aut_A(a) → Aut(c)` of an object `a` over `c`: `g ↦ π(g)`, read at `c`. -/
def autOver {c : C} (a : π.Fiber c) : Aut a.1 →* Aut c :=
  (Aut.autMulEquivOfIso (eqToIso a.2)).toMonoidHom.comp (π.mapAut a.1)

/-- `autOver` is `overHom` on the underlying morphisms. -/
theorem autOver_asIso_hom {c : C} (a : π.Fiber c) (g : Aut a.1) :
    (autOver a g).asIso.hom = overHom g.asIso.hom := by
  simp [autOver, overHom]

/-- `b` is reached from `a` over `γ`: some morphism of `A` from `a` to `b` lies over `γ`. -/
def LiftsTo {c : C} (γ : Aut c) (a b : π.Fiber c) : Prop :=
  ∃ α : a.1 ⟶ b.1, overHom α = γ.asIso.hom

/-- Every object is reached from itself over the identity. -/
theorem liftsTo_one {c : C} (a : π.Fiber c) : LiftsTo 1 a a :=
  ⟨𝟙 a.1, by simp⟩

/-- Reaching over `δ` and then over `γ` reaches over `γ * δ`. -/
theorem LiftsTo.mul {c : C} {γ δ : Aut c} {a b e : π.Fiber c} (h : LiftsTo δ a b)
    (h' : LiftsTo γ b e) : LiftsTo (γ * δ) a e := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨α ≫ β, by rw [overHom_comp, hα, hβ]; rfl⟩

/-- Reaching is compatible with the morphisms of the fibre at the target. -/
theorem LiftsTo.comp_fiberHom {c : C} {γ : Aut c} {a b b' : π.Fiber c} (h : LiftsTo γ a b)
    (φ : b ⟶ b') : LiftsTo γ a b' := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α ≫ φ.1, by rw [overHom_comp, hα, overHom_fiberHom, Category.comp_id]⟩

/-- Reaching is compatible with the morphisms of the fibre at the source. -/
theorem LiftsTo.fiberHom_comp {c : C} {γ : Aut c} {a a' b : π.Fiber c} (φ : a' ⟶ a)
    (h : LiftsTo γ a b) : LiftsTo γ a' b := by
  obtain ⟨α, hα⟩ := h
  exact ⟨φ.1 ≫ α, by rw [overHom_comp, hα, overHom_fiberHom, Category.id_comp]⟩

/-- Two objects reached from `a` over one `γ` are isomorphic in the fibre. -/
theorem LiftsTo.nonempty_hom {c : C} {γ : Aut c} {a b b' : π.Fiber c} (h : LiftsTo γ a b)
    (h' : LiftsTo γ a b') : Nonempty (b ⟶ b') := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  refine ⟨fiberHomOfOverHom (Groupoid.inv α ≫ α') ?_⟩
  rw [overHom_comp, overHom_inv, hα, hα', Groupoid.inv_eq_inv]
  exact IsIso.inv_hom_id _

/-- Lifting reaches, from every object over `c` and over every `γ ∈ Aut(c)`, an object over `c`. -/
theorem exists_liftsTo [LiftsMorphisms π] {c : C} (γ : Aut c) (a : π.Fiber c) :
    ∃ b : π.Fiber c, LiftsTo γ a b := by
  obtain ⟨a', α, hα⟩ := LiftsMorphisms.exists_lift (π := π) a.1 (eqToHom a.2 ≫ γ.asIso.hom)
  refine ⟨⟨a', IsHomLift.codomain_eq π (eqToHom a.2 ≫ γ.asIso.hom) α⟩, α, ?_⟩
  have h := IsHomLift.fac π (eqToHom a.2 ≫ γ.asIso.hom) α
  rw [eqToHom_refl, Category.id_comp] at h
  change eqToHom a.2.symm ≫ π.map α ≫ eqToHom _ = _
  rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable [LiftsMorphisms π]

/-- An object reached over `γ` from the chosen object of a class, chosen by `Classical.choice`. -/
noncomputable def liftOut {c : C} (γ : Aut c) (μ : IsoClasses (π.Fiber c)) : π.Fiber c :=
  (exists_liftsTo γ μ.out).choose

/-- `liftOut γ μ` is reached from the chosen object of `μ` over `γ`. -/
theorem liftsTo_liftOut {c : C} (γ : Aut c) (μ : IsoClasses (π.Fiber c)) :
    LiftsTo γ μ.out (liftOut γ μ) :=
  (exists_liftsTo γ μ.out).choose_spec

/-- The class of `liftOut γ [a]` is the class of every object reached from `a` over `γ`. -/
theorem isoClass_liftOut_eq_iff {c : C} (γ : Aut c) (a b : π.Fiber c) :
    isoClass (liftOut γ (isoClass a)) = isoClass b ↔ LiftsTo γ a b := by
  obtain ⟨φ⟩ := nonempty_hom_out a
  rw [isoClass_eq_iff]
  constructor
  · rintro ⟨ψ⟩
    exact ((liftsTo_liftOut γ (isoClass a)).comp_fiberHom ψ).fiberHom_comp (Groupoid.inv φ)
  · intro h
    exact (liftsTo_liftOut γ (isoClass a)).nonempty_hom (h.fiberHom_comp φ)

/-- **The action of `Aut(c)` on the classes of the fibre**, by lifting: `γ` sends the class of `a`
to the class of an object reached from `a` over `γ`. -/
noncomputable instance liftAction (c : C) : MulAction (Aut c) (IsoClasses (π.Fiber c)) where
  smul γ μ := isoClass (liftOut γ μ)
  one_smul μ := by
    obtain ⟨a, rfl⟩ : ∃ a, isoClass a = μ := ⟨μ.out, isoClass_out μ⟩
    exact (isoClass_liftOut_eq_iff 1 a a).2 (liftsTo_one a)
  mul_smul γ δ μ := by
    obtain ⟨a, rfl⟩ : ∃ a, isoClass a = μ := ⟨μ.out, isoClass_out μ⟩
    have hδ := (isoClass_liftOut_eq_iff δ a (liftOut δ (isoClass a))).1 rfl
    have hγ := (isoClass_liftOut_eq_iff γ (liftOut δ (isoClass a))
      (liftOut γ (isoClass (liftOut δ (isoClass a))))).1 rfl
    exact (isoClass_liftOut_eq_iff (γ * δ) a _).2 (hδ.mul hγ)

/-- `γ` sends the class of `a` to the class of `b` exactly when `b` is reached from `a` over `γ`. -/
theorem smul_isoClass_eq_iff {c : C} (γ : Aut c) (a b : π.Fiber c) :
    γ • isoClass a = isoClass b ↔ LiftsTo γ a b :=
  isoClass_liftOut_eq_iff γ a b

/-- **Orbits are classes of `A`**: two objects over `c` have classes in one orbit of `Aut(c)`
exactly when they are isomorphic in `A`. -/
theorem isoClass_mem_orbit_iff {c : C} (a b : π.Fiber c) :
    isoClass b ∈ orbit (Aut c) (isoClass a) ↔ Nonempty (a.1 ⟶ b.1) := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨α, -⟩ := (smul_isoClass_eq_iff γ a b).1 hγ
    exact ⟨α⟩
  · rintro ⟨α⟩
    exact ⟨Aut.of ((Groupoid.isoEquivHom c c).symm (overHom α)),
      (smul_isoClass_eq_iff _ a b).2 ⟨α, rfl⟩⟩

/-- **Stabilisers**: the stabiliser of the class of `a` is the image of `Aut_A(a)` in `Aut(c)`. -/
theorem stabilizer_isoClass {c : C} (a : π.Fiber c) :
    stabilizer (Aut c) (isoClass a) = (autOver a).range := by
  ext γ
  rw [mem_stabilizer_iff, smul_isoClass_eq_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨Aut.of (asIso α), Aut.ext (Iso.ext (by rw [autOver_asIso_hom]; exact hα))⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.asIso.hom, (autOver_asIso_hom a g).symm⟩

end Lifting

end Contraction
