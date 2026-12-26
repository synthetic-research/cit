import Mathlib.CategoryTheory.Elements
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.Data.Fintype.EquivFin

/-!
# Polynomials over groupoids

Paper I (Structure) at main 67ceca11, Definition 5.3 (STR-087): a polynomial
`F = (I ← Lf → Sh → J)` from a groupoid `I` to a groupoid `J`, whose middle functor
`polsh : Lf → Sh` is a finite covering; and the polynomial `F_k` of Lemma 5.5(3) (STR-089), with
the shapes of a full subgroupoid of `Sh`, their leaves, and the restrictions of `polin`, `polsh`
and `polout`. The extension of a polynomial and Lemma 5.5 are in
`Algebra/PolynomialExtensions.lean`.

A polynomial is given here by the fibre functor of its covering: the leaves of each shape, with
the bijections `β_*` between them, and the input of each leaf.

* `GroupoidPolynomial I J`: a groupoid `Shape` of shapes; a functor `leaves` from the shapes to
  types, with finite values, the leaves `Lf_b` of each shape `b` and the bijections `β_*`; a functor
  `input` on the category of elements of `leaves` (Mathlib's `Functor.Elements`), whose objects
  are the leaves `(b, s)`; and a functor `output` on the shapes. `liftTo β h`: the lift
  `β_s : (b, s) → (b', t)` of `β : b → b'` at the leaf `s`, for `t = β_* s`; `leavesEquiv β`: the
  bijection `β_*`.
* `IsFiniteCovering`: the finite coverings of Definition 5.3, functors of groupoids whose fibres
  are finite and whose morphisms lift uniquely from each object above their source, that is,
  Mathlib's map `Prefunctor.star` of stars of quivers is bijective at every object.
  `IsFiniteCovering.lift`, `IsFiniteCovering.map_lift`, `IsFiniteCovering.lift_eq`: the lift
  `β_u`, which lies over `β`, and is the only morphism with source `u` that does.
* `covering`, `isFiniteCovering_covering`: the projection of the elements of the leaves onto the
  shapes, a finite covering; so a `GroupoidPolynomial` is a polynomial of Definition 5.3.
* `ofCovering`: conversely, the polynomial of a finite covering `polsh : Lf → Sh` with functors
  `polin : Lf → I` and `polout : Sh → J`: its leaves of a shape `b` are the objects of the fibre
  `Lf_b` (`IsFiniteCovering.fibres`, `ofCovering_leaves_obj`), the input of a leaf `u` is
  `polin(u)` (`ofCovering_input_obj`), and that of the lift of `β` at `u` is `polin(β_u)`
  (`ofCovering_input_map_liftTo`). The input is `polin` after `IsFiniteCovering.ofElements`, which
  reads a leaf `(b, u)` as the object `u` of `Lf` and the lift of `β` at `u` as `β_u`; it is a
  functor because lifts compose, by their uniqueness (`IsFiniteCovering.lift_eq`).
* `restrict P`: the polynomial with the shapes that have a property `P`, as a full subgroupoid
  (Mathlib's `InducedCategory`), their leaves, and the restrictions of the input and the output.

No package or core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v'

/-- **A polynomial from `I` to `J`** (Paper I, Definition 5.3), given by the fibre functor of its
finite covering: the shapes, the finite set of leaves of each shape, with the bijections `β_*`
between them, the inputs of the leaves and the outputs of the shapes. -/
structure GroupoidPolynomial (I : Type u₁) [Groupoid.{v₁} I] (J : Type u₂) [Groupoid.{v₂} J] where
  /-- The groupoid `Sh` of shapes. -/
  Shape : Type u
  [groupoid : Groupoid.{v} Shape]
  /-- The leaves `Lf_b` of each shape `b`, and the bijections `β_*` of the morphisms `β`. -/
  leaves : Shape ⥤ Type w
  [fintype : ∀ b, Fintype (leaves.obj b)]
  /-- The input functor `polin`, on the leaves `(b, s)`. -/
  input : leaves.Elements ⥤ I
  /-- The output functor `polout`, on the shapes. -/
  output : Shape ⥤ J

namespace GroupoidPolynomial

attribute [instance] groupoid fintype

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  (F : GroupoidPolynomial.{u, v, w} I J)

/-- The leaf `(b, s)`. -/
abbrev leaf (b : F.Shape) (s : F.leaves.obj b) : F.leaves.Elements :=
  F.leaves.elementsMk b s

/-- The lift `β_s : (b, s) → (b', t)` of `β` at the leaf `s`, for `t = β_* s`. -/
abbrev liftTo {b b' : F.Shape} (β : b ⟶ b') {s : F.leaves.obj b} {t : F.leaves.obj b'}
    (h : F.leaves.map β s = t) : F.leaf b s ⟶ F.leaf b' t :=
  Functor.Elements.homMk β h

theorem eq_of_map_id {b : F.Shape} {s t : F.leaves.obj b} (h : F.leaves.map (𝟙 b) s = t) :
    s = t := by
  simpa using h

/-- The lift of an identity is an identity. -/
theorem liftTo_id {b : F.Shape} {s t : F.leaves.obj b} (h : F.leaves.map (𝟙 b) s = t) :
    F.liftTo (𝟙 b) h = eqToHom (congrArg (F.leaf b) (F.eq_of_map_id h)) := by
  obtain rfl : s = t := F.eq_of_map_id h
  exact Functor.Elements.hom_ext (by simp)

/-- The lift of an identity at a leaf that it fixes is the identity. -/
theorem liftTo_id_self {b : F.Shape} {s : F.leaves.obj b} (h : F.leaves.map (𝟙 b) s = s) :
    F.liftTo (𝟙 b) h = 𝟙 _ :=
  Functor.Elements.hom_ext rfl

/-- The input of the lift of an identity at a leaf that it fixes acts as the identity. -/
theorem input_map_liftTo_id_comp {b : F.Shape} {s : F.leaves.obj b}
    (h : F.leaves.map (𝟙 b) s = s) {y : I} (f : F.input.obj (F.leaf b s) ⟶ y) :
    F.input.map (F.liftTo (𝟙 b) h) ≫ f = f := by
  rw [F.liftTo_id_self h, F.input.map_id, Category.id_comp]

/-- Lifts compose: `(β'β)_s = β'_{β_* s} β_s`. -/
theorem liftTo_comp {b b' b'' : F.Shape} (β : b ⟶ b') (β' : b' ⟶ b'') {s : F.leaves.obj b}
    {t : F.leaves.obj b'} {r : F.leaves.obj b''} (h : F.leaves.map β s = t)
    (h' : F.leaves.map β' t = r) (h'' : F.leaves.map (β ≫ β') s = r) :
    F.liftTo β h ≫ F.liftTo β' h' = F.liftTo (β ≫ β') h'' := rfl

/-- The bijection `β_* : Lf_b → Lf_b'`, with inverse `(β⁻¹)_*`. -/
def leavesEquiv {b b' : F.Shape} (β : b ⟶ b') : F.leaves.obj b ≃ F.leaves.obj b' where
  toFun := F.leaves.map β
  invFun := F.leaves.map (Groupoid.inv β)
  left_inv s := by
    change F.leaves.map (Groupoid.inv β) (F.leaves.map β s) = s
    rw [← Functor.map_comp_apply]
    simp
  right_inv t := by
    change F.leaves.map β (F.leaves.map (Groupoid.inv β) t) = t
    rw [← Functor.map_comp_apply]
    simp

theorem leavesEquiv_apply {b b' : F.Shape} (β : b ⟶ b') (s : F.leaves.obj b) :
    F.leavesEquiv β s = F.leaves.map β s := rfl

/-! ## Finite coverings -/

section Coverings

variable {L : Type u'} [Groupoid.{v'} L] {S : Type u} [Groupoid.{v} S]

/-- **A finite covering** `polsh : Lf → Sh` (Paper I, Definition 5.3): every morphism
`β : polsh(u) → b'` of `Sh` lifts to exactly one morphism of `Lf` with source `u`, that is,
Mathlib's map `Prefunctor.star` of stars of quivers is bijective at every object, and every fibre
`Lf_b = {u : polsh(u) = b}` is finite. For a functor of groupoids, a bijective star at every object
gives a bijective costar at every object, by lifting `β⁻¹` and inverting, so the underlying
prefunctor of a finite covering is a covering of quivers in the sense of Mathlib's
`Prefunctor.IsCovering`. -/
structure IsFiniteCovering (π : L ⥤ S) : Prop where
  /-- Every morphism lifts uniquely from every object above its source. -/
  star_bijective : ∀ u, Function.Bijective (π.toPrefunctor.star u)
  /-- Every fibre is finite. -/
  finite_fibre : ∀ b, Finite {u : L // π.obj u = b}

namespace IsFiniteCovering

variable {π : L ⥤ S} (hπ : IsFiniteCovering π)

/-- The lift `β_u : u → β_* u` of `β : polsh(u) → b'`, as an arrow with source `u`. -/
noncomputable def lift (u : L) {b' : S} (β : π.obj u ⟶ b') : Quiver.Star u :=
  (Equiv.ofBijective _ (hπ.star_bijective u)).symm ⟨b', β⟩

theorem star_lift (u : L) {b' : S} (β : π.obj u ⟶ b') :
    π.toPrefunctor.star u (hπ.lift u β) = ⟨b', β⟩ :=
  (Equiv.ofBijective _ (hπ.star_bijective u)).apply_symm_apply _

/-- The target `β_* u` of the lift lies over `b'`. -/
theorem obj_lift (u : L) {b' : S} (β : π.obj u ⟶ b') : π.obj (hπ.lift u β).1 = b' :=
  congrArg Sigma.fst (hπ.star_lift u β)

theorem map_eq_of_star_eq {u : L} {b' : S} {β : π.obj u ⟶ b'} {x : Quiver.Star u}
    (h : π.toPrefunctor.star u x = ⟨b', β⟩) :
    π.map x.2 = β ≫ eqToHom (congrArg Sigma.fst h).symm := by
  obtain ⟨v, g⟩ := x
  change (⟨π.obj v, π.map g⟩ : Quiver.Star (π.obj u)) = ⟨b', β⟩ at h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  subst h₁
  obtain rfl := eq_of_heq h₂
  simp

/-- The lift lies over `β`. -/
theorem map_lift (u : L) {b' : S} (β : π.obj u ⟶ b') :
    π.map (hπ.lift u β).2 = β ≫ eqToHom (hπ.obj_lift u β).symm :=
  map_eq_of_star_eq (hπ.star_lift u β)

/-- The lift is the only morphism with source `u` that lies over `β`. -/
theorem lift_eq {u v : L} {b' : S} (β : π.obj u ⟶ b') (g : u ⟶ v) (h : π.obj v = b')
    (hg : π.map g = β ≫ eqToHom h.symm) : hπ.lift u β = ⟨v, g⟩ := by
  apply (hπ.star_bijective u).1
  rw [hπ.star_lift]
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hg
  subst hg
  rfl

theorem snd_comp_eqToHom {u v : L} {x : Quiver.Star u} {g : u ⟶ v} (h : x = ⟨v, g⟩) :
    x.2 ≫ eqToHom (congrArg Sigma.fst h) = g := by
  subst h
  simp

/-- The fibres `Lf_b` of the covering, with the bijections `β_*` between them. -/
noncomputable abbrev fibres : S ⥤ Type u' where
  obj b := {u : L // π.obj u = b}
  map {b b'} β := ↾fun s => ⟨(hπ.lift s.1 (eqToHom s.2 ≫ β)).1, hπ.obj_lift _ _⟩
  map_id b := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
    (congrArg Sigma.fst (hπ.lift_eq _ (𝟙 s.1) s.2 (by simp)))
  map_comp {b b' b''} β β' := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
    (congrArg Sigma.fst (hπ.lift_eq _ ((hπ.lift s.1 (eqToHom s.2 ≫ β)).2 ≫
      (hπ.lift _ (eqToHom (hπ.obj_lift _ _) ≫ β')).2) (hπ.obj_lift _ _)
      (by simp [hπ.map_lift])))

/-- The lift `β_u` of a morphism `β` of elements from `(b, u)` to `(b', u')`, with
`u' = β_* u`. -/
noncomputable def liftHom {e e' : hπ.fibres.Elements} (f : e ⟶ e') : e.val.1 ⟶ e'.val.1 :=
  (hπ.lift e.val.1 (eqToHom e.val.2 ≫ f.hom)).2 ≫ eqToHom (congrArg Subtype.val f.map_val)

theorem map_liftHom {e e' : hπ.fibres.Elements} (f : e ⟶ e') :
    π.map (hπ.liftHom f) = eqToHom e.val.2 ≫ f.hom ≫ eqToHom e'.val.2.symm := by
  rw [liftHom, Functor.map_comp, hπ.map_lift, eqToHom_map]
  simp

/-- The leaves of the covering, read from the elements of its fibre functor: `(b, u) ↦ u`, and a
morphism `β` from `(b, u)` to `(b', β_* u)` goes to the lift `β_u`. -/
@[simps]
noncomputable def ofElements : hπ.fibres.Elements ⥤ L where
  obj e := e.val.1
  map f := hπ.liftHom f
  map_id e := snd_comp_eqToHom (hπ.lift_eq _ (𝟙 _) e.val.2 (by simp))
  map_comp {e e' e''} f f' := snd_comp_eqToHom (hπ.lift_eq _ (hπ.liftHom f ≫ hπ.liftHom f')
    e''.val.2 (by rw [Functor.map_comp, hπ.map_liftHom, hπ.map_liftHom]; simp))

end IsFiniteCovering

variable (π : L ⥤ S) (hπ : IsFiniteCovering π) (polin : L ⥤ I) (polout : S ⥤ J)

/-- **The polynomial `I ← Lf → Sh → J` of a finite covering `polsh`** (Paper I, Definition 5.3),
read through its fibre functor: the leaves of a shape `b` are the objects of the fibre `Lf_b`, the
input of a leaf `u` is `polin(u)`, that of the lift of `β` at `u` is `polin(β_u)`, and the output
is `polout`. -/
noncomputable def ofCovering : GroupoidPolynomial.{u, v, u'} I J where
  Shape := S
  leaves := hπ.fibres
  fintype b := @Fintype.ofFinite _ (hπ.finite_fibre b)
  input := hπ.ofElements ⋙ polin
  output := polout

/-- The leaves of a shape `b` are the objects of the fibre `Lf_b`. -/
theorem ofCovering_leaves_obj (b : S) :
    (ofCovering π hπ polin polout).leaves.obj b = {u : L // π.obj u = b} := rfl

/-- The bijection `β_*` sends a leaf `u` to the target of the lift `β_u`. -/
theorem ofCovering_leaves_map {b b' : S} (β : b ⟶ b') (s : {u : L // π.obj u = b}) :
    ((ofCovering π hπ polin polout).leaves.map β s).1 = (hπ.lift s.1 (eqToHom s.2 ≫ β)).1 :=
  rfl

/-- The input of a leaf `u` is `polin(u)`. -/
theorem ofCovering_input_obj (b : S) (s : {u : L // π.obj u = b}) :
    (ofCovering π hπ polin polout).input.obj ((ofCovering π hπ polin polout).leaf b s) =
      polin.obj s.1 := rfl

/-- The input of the lift of `β` at a leaf `u` is `polin(β_u)`. -/
theorem ofCovering_input_map_liftTo {b b' : S} (β : b ⟶ b') (s : {u : L // π.obj u = b}) :
    (ofCovering π hπ polin polout).input.map ((ofCovering π hπ polin polout).liftTo β rfl) =
      polin.map (hπ.lift s.1 (eqToHom s.2 ≫ β)).2 :=
  congrArg polin.map (Category.comp_id _)

theorem ofCovering_output : (ofCovering π hπ polin polout).output = polout := rfl

end Coverings

/-- The middle functor `polsh : Lf → Sh` of a polynomial: the projection of the elements of its
leaves functor onto the shapes. -/
abbrev covering : F.leaves.Elements ⥤ F.Shape :=
  Functor.Elements.π F.leaves

/-- **The middle functor of a polynomial is a finite covering** (Paper I, Definition 5.3). -/
theorem isFiniteCovering_covering : IsFiniteCovering F.covering where
  star_bijective e := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨@⟨b₁, t₁⟩, f₁⟩ ⟨@⟨b₂, t₂⟩, f₂⟩ h
      change (⟨b₁, f₁.hom⟩ : Quiver.Star e.obj) = ⟨b₂, f₂.hom⟩ at h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : t₁ = t₂ := f₁.map_val.symm.trans ((eq_of_heq h) ▸ f₂.map_val)
      obtain rfl : f₁ = f₂ := Functor.Elements.hom_ext (eq_of_heq h)
      rfl
    · obtain ⟨b', β⟩ := x
      exact ⟨⟨F.leaves.elementsMk b' (F.leaves.map β e.val), Functor.Elements.homMk β rfl⟩, rfl⟩
  finite_fibre b := Finite.of_surjective
    (fun s : F.leaves.obj b => (⟨F.leaves.elementsMk b s, rfl⟩ :
      {e : F.leaves.Elements // F.covering.obj e = b}))
    (by rintro ⟨@⟨b', s⟩, rfl⟩; exact ⟨s, rfl⟩)

/-! ## Restriction to a full subgroupoid of shapes -/

section Restriction

variable (P : F.Shape → Prop)

/-- **The restriction of a polynomial** to the shapes with a property `P` (Paper I, Lemma
5.5(3)): the full subgroupoid `Sh_P` of these shapes, their leaves, and the restrictions of
`polin`, `polsh` and `polout`. -/
def restrict : GroupoidPolynomial.{u, v, w} I J where
  Shape := InducedCategory F.Shape (Subtype.val : {b // P b} → F.Shape)
  leaves := inducedFunctor _ ⋙ F.leaves
  fintype b := inferInstanceAs (Fintype (F.leaves.obj b.1))
  input := Functor.Elements.precomp (inducedFunctor _) F.leaves ⋙ F.input
  output := inducedFunctor _ ⋙ F.output

end Restriction

end GroupoidPolynomial

end Contraction
