import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Categories of elements: automorphisms and discrete opfibrations

Category theory for Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*, with no
programme: the categories of elements of functors to sets (Mathlib's `Functor.Elements`), which
Theorem 6.7 (ALG-078) reads in `Lists/ConfigurationAlgebra/Grounding.lean` and
`Lists/ConfigurationAlgebra/HiddenParameters.lean`, and the discrete opfibrations, which on
groupoids are the discrete fibrations of the paper.

* `autMulAction`, a local instance: the action `α • s := G(α)(s)` of the automorphisms of an
  object `c` on `G(c)`, for a functor `G` to sets (`autMulAction_smul`).
* `isIsomorphic_elementsMk_iff`, `exists_isIsomorphic_elementsMk` and `autElementsMkMulEquiv`: two
  elements over `c` are isomorphic exactly when one orbit of `Aut c` holds both, an element over an
  object isomorphic to `c` is isomorphic to an element over `c`, and the automorphisms of `(c, s)`
  form the stabiliser of `s`.
* `IsDiscreteOpfibration`: the functors along which every morphism out of the image of an object
  has exactly one lift out of that object, read with Mathlib's `Functor.IsHomLift`; their fibres
  are Mathlib's `Functor.Fiber`. The paper (Section 6.2, before Theorem 6.7) asks this of functors
  of groupoids and calls them discrete fibrations; on groupoids the lifts out of and into the
  image of an object agree.
* `isHomLift_iff_star_eq`, `isDiscreteOpfibration_iff_bijective_star` and
  `isDiscreteOpfibration_iff_isCovering`: the discrete opfibrations are the functors whose maps on
  stars (Mathlib's `Prefunctor.star`) are bijective, and on groupoids Mathlib's coverings
  (`Prefunctor.IsCovering`).
* `IsDiscreteOpfibration.comp`, `isDiscreteOpfibration_of_isIso`, `isDiscreteOpfibration_isoCat`
  and `fibreCompEquiv`: a composite of discrete opfibrations is one, and so is an isomorphism of
  categories, whose composite with a functor has the fibres of that functor.
* `isDiscreteOpfibration_mapElements` and `fibreMapElementsEquiv`: the functor `∫φ` that a natural
  transformation `φ : F ⟶ G` of functors to sets induces on the categories of elements is a
  discrete opfibration, whose fibre over `(c, y)` is the set of the `x ∈ F(c)` with `φ_c(x) = y`.

No package or core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe w v u

/-! ## Automorphisms of the objects of a category of elements -/

section ElementsAut

variable {C : Type u} [Category.{v} C] (G : C ⥤ Type w)

/-- **The action of the automorphisms of an object `c` on `G(c)`**, for a functor `G` to sets:
`α • s := G(α)(s)`. Used as a local instance. Mathlib's
`CategoryTheory.PreGaloisCategory.autMulFiber` has the same formula for functors to `FintypeCat`.
-/
abbrev autMulAction (c : C) : MulAction (Aut c) (G.obj c) where
  smul α s := G.map α.asIso.hom s
  one_smul s := by
    show G.map (Aut.asIso 1).hom s = s
    rw [Aut.one_asIso, Iso.refl_hom, Functor.map_id_apply]
  mul_smul α β s := by
    show G.map (α * β).asIso.hom s = G.map α.asIso.hom (G.map β.asIso.hom s)
    rw [Aut.mul_asIso, Iso.trans_hom, Functor.map_comp_apply]

attribute [local instance] autMulAction

theorem autMulAction_smul {c : C} (α : Aut c) (s : G.obj c) : α • s = G.map α.asIso.hom s :=
  rfl

/-- Two elements over the same object `c` are isomorphic exactly when an automorphism of `c`
carries one to the other: they lie in one orbit of `Aut c`. -/
theorem isIsomorphic_elementsMk_iff {c : C} {s s' : G.obj c} :
    IsIsomorphic (G.elementsMk c s) (G.elementsMk c s') ↔ s' ∈ MulAction.orbit (Aut c) s := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨Aut.of ((Functor.Elements.π G).mapIso e), e.hom.map_val⟩
  · rintro ⟨α, h⟩
    exact ⟨Functor.Elements.isoMk α.asIso h⟩

/-- An element over an object isomorphic to `c` is isomorphic to an element over `c`. -/
theorem exists_isIsomorphic_elementsMk {c : C} (b : G.Elements) (h : IsIsomorphic b.obj c) :
    ∃ s : G.obj c, IsIsomorphic b (G.elementsMk c s) := by
  obtain ⟨e⟩ := h
  exact ⟨G.map e.hom b.val, ⟨Functor.Elements.isoMk e rfl⟩⟩

/-- **The automorphisms of an element `(c, s)` are the stabiliser of `s` in `Aut c`.** This
generalises Mathlib's `CategoryTheory.ActionCategory.stabilizerIsoEnd` from action categories to
categories of elements. -/
def autElementsMkMulEquiv (c : C) (s : G.obj c) :
    Aut (G.elementsMk c s) ≃* MulAction.stabilizer (Aut c) s where
  toFun β := ⟨Aut.of ((Functor.Elements.π G).mapIso β.asIso), β.asIso.hom.map_val⟩
  invFun α := Aut.of (Functor.Elements.isoMk α.1.asIso α.2)
  left_inv _ := Aut.ext (Iso.ext (Functor.Elements.hom_ext rfl))
  right_inv _ := Subtype.ext (Aut.ext (Iso.ext rfl))
  map_mul' β γ := Subtype.ext (Aut.ext (Iso.ext (by
    rw [Subgroup.coe_mul, Aut.mul_asIso, Aut.mul_asIso]
    rfl)))

end ElementsAut

/-! ## Discrete opfibrations -/

section DiscreteOpfibrations

universe w₁ v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒴 : Type u₂} [Category.{v₂} 𝒴]
  {𝒮 : Type u₃} [Category.{v₃} 𝒮]

/-- **A discrete opfibration**: a functor `p : 𝒳 ⥤ 𝒮` such that every morphism `f : p(a) ⟶ S` has
exactly one lift out of `a`, a morphism `φ : a ⟶ b` over `f` (Mathlib's `Functor.IsHomLift`),
unique with its target `b`. Its fibre over `S` is Mathlib's `Functor.Fiber p S`, the objects over
`S`. The paper (Paper II, Section 6.2, before Theorem 6.7) asks this of functors of groupoids and
calls them discrete fibrations. On arbitrary categories the lifts out of `p(a)` make a discrete
opfibration, and a discrete fibration lifts the morphisms into `p(a)`; on groupoids the two agree,
since the lifts of `f` and of `f⁻¹` correspond by inverses. As `IsHomLift f φ` holds exactly when
`(p(b), p(φ)) = (S, f)` (`isHomLift_iff_star_eq`), a discrete opfibration is a functor whose maps
on stars, Mathlib's `Prefunctor.star`, are bijective (`isDiscreteOpfibration_iff_bijective_star`),
and on groupoids it is a covering, Mathlib's `Prefunctor.IsCovering`
(`isDiscreteOpfibration_iff_isCovering`). Mathlib's fibred categories ask for cartesian lifts of
the morphisms into `p(a)` (`Functor.IsCartesian`, `Functor.IsPreFibered`, `Functor.IsFibered`), and
its cocartesian lifts (`Functor.IsCocartesian`) lift the morphisms out of `p(a)`; neither need be
unique. The definition keeps the lifts of the paper. -/
def IsDiscreteOpfibration (p : 𝒳 ⥤ 𝒮) : Prop :=
  ∀ (a : 𝒳) {S : 𝒮} (f : p.obj a ⟶ S), ∃! b : Σ b : 𝒳, a ⟶ b, p.IsHomLift f b.2

/-- A morphism `φ : a ⟶ b` lies over `f : p(a) ⟶ S` exactly when `p` carries the element `(b, φ)`
of the star of `a` to the element `(S, f)` of the star of `p(a)` (Mathlib's `Prefunctor.star`). -/
theorem isHomLift_iff_star_eq (p : 𝒳 ⥤ 𝒮) {a b : 𝒳} {S : 𝒮} (f : p.obj a ⟶ S) (φ : a ⟶ b) :
    p.IsHomLift f φ ↔ p.toPrefunctor.star a (Quiver.Star.mk φ) = Quiver.Star.mk f := by
  constructor
  · intro h
    obtain rfl := IsHomLift.codomain_eq p f φ
    obtain rfl := IsHomLift.eq_of_isHomLift p f φ
    rfl
  · intro h
    rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    exact Functor.IsHomLift.map (p := p) φ

/-- **A discrete opfibration is a functor whose maps on stars are bijective** (Mathlib's
`Prefunctor.star`): at each object `a`, `(b, φ) ↦ (p(b), p(φ))` is a bijection from the morphisms
out of `a` onto those out of `p(a)`. -/
theorem isDiscreteOpfibration_iff_bijective_star (p : 𝒳 ⥤ 𝒮) :
    IsDiscreteOpfibration p ↔ ∀ a, Function.Bijective (p.toPrefunctor.star a) := by
  refine ⟨fun hp a => (Function.bijective_iff_existsUnique _).2 fun ⟨S, f⟩ => ?_,
    fun h a S f => ?_⟩
  · obtain ⟨⟨b, φ⟩, hφ, hu⟩ := hp a f
    exact ⟨⟨b, φ⟩, (isHomLift_iff_star_eq p f φ).1 hφ,
      fun ⟨c, ψ⟩ hψ => hu ⟨c, ψ⟩ ((isHomLift_iff_star_eq p f ψ).2 hψ)⟩
  · obtain ⟨⟨b, φ⟩, hφ, hu⟩ := (Function.bijective_iff_existsUnique _).1 (h a) ⟨S, f⟩
    exact ⟨⟨b, φ⟩, (isHomLift_iff_star_eq p f φ).2 hφ,
      fun ⟨c, ψ⟩ hψ => hu ⟨c, ψ⟩ ((isHomLift_iff_star_eq p f ψ).1 hψ)⟩

/-- **On groupoids, the discrete opfibrations are Mathlib's coverings** (`Prefunctor.IsCovering`),
and they are the discrete fibrations of the paper: for a functor of groupoids, the maps on stars
are bijective exactly when those on costars are (`Prefunctor.isCovering_of_bijective_star`). -/
theorem isDiscreteOpfibration_iff_isCovering {𝒢 : Type u₁} [Groupoid.{v₁} 𝒢] {ℋ : Type u₂}
    [Groupoid.{v₂} ℋ] (p : 𝒢 ⥤ ℋ) : IsDiscreteOpfibration p ↔ p.toPrefunctor.IsCovering :=
  (isDiscreteOpfibration_iff_bijective_star p).trans
    ⟨Prefunctor.isCovering_of_bijective_star _, fun h => h.star_bijective⟩

/-- A composite of discrete opfibrations is a discrete opfibration. -/
theorem IsDiscreteOpfibration.comp {p : 𝒳 ⥤ 𝒴} {q : 𝒴 ⥤ 𝒮} (hp : IsDiscreteOpfibration p)
    (hq : IsDiscreteOpfibration q) : IsDiscreteOpfibration (p ⋙ q) := by
  intro a S f
  obtain ⟨⟨b', ψ⟩, hψ, hψu⟩ := hq (p.obj a) f
  obtain ⟨⟨b, χ⟩, hχ, hχu⟩ := hp a ψ
  refine ⟨⟨b, χ⟩, ?_, ?_⟩
  · obtain rfl := IsHomLift.codomain_eq p ψ χ
    obtain rfl := IsHomLift.eq_of_isHomLift p ψ χ
    obtain rfl := IsHomLift.codomain_eq q f (p.map χ)
    obtain rfl := IsHomLift.eq_of_isHomLift q f (p.map χ)
    exact Functor.IsHomLift.map (p := p ⋙ q) χ
  · rintro ⟨c, ω⟩ hω
    obtain rfl := IsHomLift.codomain_eq (p ⋙ q) f ω
    obtain rfl := IsHomLift.eq_of_isHomLift (p ⋙ q) f ω
    obtain ⟨⟩ := hψu ⟨p.obj c, p.map ω⟩ (Functor.IsHomLift.map (p := q) (p.map ω))
    exact hχu ⟨c, ω⟩ (Functor.IsHomLift.map (p := p) ω)

/-- A functor that is an isomorphism of categories (Mathlib's `Functor.IsIso`) is a discrete
opfibration. -/
theorem isDiscreteOpfibration_of_isIso (F : 𝒳 ⥤ 𝒴) [F.IsIso] : IsDiscreteOpfibration F := by
  intro a S f
  refine ⟨⟨F.objEquiv.symm S, F.preimage (f ≫ eqToHom (F.objEquiv_apply_symm_apply S).symm)⟩,
    IsHomLift.of_fac F _ _ rfl (F.objEquiv_apply_symm_apply S) (by simp), ?_⟩
  rintro ⟨b, χ⟩ hχ
  obtain rfl := IsHomLift.codomain_eq F f χ
  obtain rfl := IsHomLift.eq_of_isHomLift F f χ
  have key : ∀ (b' : 𝒳) (h : b = b'), (⟨b, χ⟩ : Σ b : 𝒳, a ⟶ b) =
      ⟨b', F.preimage (F.map χ ≫ eqToHom (congrArg F.obj h))⟩ := by
    rintro b' rfl
    simp
  exact key _ (F.objEquiv_symm_apply_apply b).symm

/-- The functor of an isomorphism of categories is a discrete opfibration. -/
theorem isDiscreteOpfibration_isoCat (e : IsoCat 𝒳 𝒴) : IsDiscreteOpfibration e.functor :=
  isDiscreteOpfibration_of_isIso e.functor

/-- The fibres of `e ⋙ p`, for an isomorphism of categories `e`, are those of `p`. -/
def fibreCompEquiv (e : IsoCat 𝒳 𝒴) (p : 𝒴 ⥤ 𝒮) (S : 𝒮) :
    (e.functor ⋙ p).Fiber S ≃ p.Fiber S :=
  e.objEquiv.subtypeEquiv fun _ => Iff.rfl

variable {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type w₁}

/-- **The functor `∫φ` that a natural transformation `φ : F ⟶ G` of functors to sets induces on the
categories of elements is a discrete opfibration**: a morphism `g : (c, φ_c(x)) → (c', y)` lifts
to `g : (c, x) → (c', F(g)(x))`, and to nothing else. -/
theorem isDiscreteOpfibration_mapElements (φ : F ⟶ G) : IsDiscreteOpfibration φ.mapElements := by
  intro a S f
  have hb : φ.mapElements.obj (Functor.elementsMk F S.obj (F.map f.hom a.val)) = S :=
    Functor.Elements.ext _ _ rfl (by simpa using f.map_val)
  refine ⟨⟨Functor.elementsMk F S.obj (F.map f.hom a.val), Functor.Elements.homMk f.hom rfl⟩,
    IsHomLift.of_fac φ.mapElements _ _ rfl hb (by ext; simp), ?_⟩
  rintro ⟨b, χ⟩ hχ
  obtain rfl := IsHomLift.codomain_eq φ.mapElements f χ
  obtain rfl := IsHomLift.eq_of_isHomLift φ.mapElements f χ
  show (⟨b, χ⟩ : Σ b : F.Elements, a ⟶ b) =
    ⟨Functor.elementsMk F b.obj (F.map χ.hom a.val), Functor.Elements.homMk χ.hom rfl⟩
  have hb₀ : b = Functor.elementsMk F b.obj (F.map χ.hom a.val) :=
    Functor.Elements.ext _ _ rfl (by simp)
  have key : ∀ (b' : F.Elements) (h : b = b'),
      (⟨b, χ⟩ : Σ b : F.Elements, a ⟶ b) = ⟨b', χ ≫ eqToHom h⟩ := by
    rintro b' rfl
    simp
  rw [key _ hb₀]
  congr 1
  ext
  simp

/-- **The fibre of `∫φ` over an element `(c, y)`** of `G`: the elements `x ∈ F(c)` with
`φ_c(x) = y`. -/
noncomputable def fibreMapElementsEquiv (φ : F ⟶ G) (y : G.Elements) :
    {x : F.obj y.obj // φ.app y.obj x = y.val} ≃ φ.mapElements.Fiber y :=
  Equiv.ofBijective
    (fun x => ⟨Functor.elementsMk F y.obj x.1, Functor.Elements.ext _ _ rfl (by simpa using x.2)⟩)
    ⟨fun x x' h => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨x', hx'⟩ := x'
      have h' := congrArg Subtype.val h
      cases h'
      rfl,
    fun a => by
      obtain ⟨v⟩ := y
      obtain ⟨⟨v'⟩, ha⟩ := a
      cases ha
      exact ⟨⟨v', rfl⟩, rfl⟩⟩

end DiscreteOpfibrations

end Contraction
