import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.CategoryTheory.Sums.Basic
import Mathlib.Data.Fintype.BigOperators
import TranscendentalSyntaxMathlib.Algebra.GroupoidPolynomials
import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# The extension of a polynomial

Paper I (Structure) at main 67ceca11, Definitions 5.2 (STR-086) and 5.4 (STR-088) and Lemma 5.5
(STR-089), for every polynomial `F` from `I` to `J` (`Algebra/GroupoidPolynomials.lean`) and every
groupoid `X` over `I`, given by its functor `p : X ⥤ I`.

* `Extension F p`: the objects `(b, x)` of the extension `Ext_F(X)`, a shape `b` with an object
  `x_s` of `X` and a frame `ω_s : polin(b, s) → p(x_s)` at each leaf `s`. `Extension.Hom`: the
  morphisms `(β, ξ)`, a morphism `β : b → b'` of shapes with morphisms `ξ_s : x_s → x'_t` for
  `t = β_* s` that satisfy condition (†), `p(ξ_s) ω_s = ω'_t polin(β_s)`. `Extension.instGroupoid`:
  they form a groupoid, composed by `(β'β, (ξ'_{β_* s} ξ_s)_s)`, with the identities
  `(id_b, (id_{x_s})_s)` and the inverses `(β⁻¹, (ξ⁻¹_{β⁻¹_* t})_t)`. `Extension.finite_hom`: its
  hom-sets are finite when those of the shapes and of `X` are. `Extension.proj`: the
  projection `(b, x) ↦ polout(b)`, `(β, ξ) ↦ polout(β)`, which makes it a groupoid over `J`.
* `Extension.mapFunctor F G a`: the extension `Ext_F(G, a)` of a map `(G, a)` over `I`,
  `(b, x) ↦ (b, (G x_s, a_{x_s} ω_s)_s)` and `(β, ξ) ↦ (β, (G ξ_s)_s)`, a map over `J` with the
  identity natural isomorphism (`Extension.mapFunctor_comp_proj`). It preserves identities and
  composites (`Extension.mapFunctor_id`, `Extension.mapFunctor_comp`), and it is faithful, full,
  essentially surjective or an equivalence when `G` is (`Extension.isEquivalence_mapFunctor`).
  This is Lemma 5.5(1).
* `Extension.eta F`: the functor `η_F : Sh → Ext_F(I)`, `b ↦ (b, (polin(b, s), id)_s)` and
  `β ↦ (β, (polin(β_s))_s)`, over `J` with the identity natural isomorphism
  (`Extension.eta_comp_proj`), an equivalence (`Extension.isEquivalence_eta`): Lemma 5.5(2).
* `Extension.inclusion P`: the inclusion of `Ext_{F_P}(X)` into `Ext_F(X)`, for the restriction
  `F_P` of `F` to the shapes with a property `P`; over `J` with the identity natural isomorphism
  (`Extension.inclusion_comp_proj`), fully faithful (`Extension.fullyFaithfulInclusion`),
  injective on objects (`Extension.injective_inclusion_obj`), and respected by the extensions of
  maps (`Extension.inclusion_comp_mapFunctor`). `Extension.sumInclusion P`: the functor from the
  disjoint union of `Ext_{F_P}(X)` and `Ext_{F_{¬P}}(X)`, Mathlib's sum of categories, which is
  bijective on objects (`Extension.bijective_sumInclusion_obj`) and, when no morphism of shapes
  joins a shape with `P` to one without, fully faithful (`Extension.fullyFaithfulSumInclusion`), so
  an isomorphism of groupoids and an equivalence (`Extension.isEquivalence_sumInclusion`): Lemma
  5.5(3).
* With weights in a commutative monoid, for a groupoid `X` over `I` with weights and degrees
  (`GroupoidOver`): `Extension.over F X`, the extension as a groupoid over `J` with the weight
  `∏_s w(x_s)` and the degree `∑_s n(x_s)` of an object, as Definition 5.10(5) gives them for the
  polynomial of execution; `Extension.map F φ`, the map over `J` of a map `φ` over `I` (`MapOver`),
  which keeps weights and degrees when `φ` does (`Extension.map_keeps`), preserves identities and
  composites (`Extension.map_id`, `Extension.map_comp`), and is an equivalence when `φ` is
  (`Extension.isEquivalence_map`).

A morphism `(β, ξ)` indexes `ξ` by the graph of `β_*`: `ξ s t h : x_s ⟶ x'_t` for each proof
`h : β_* s = t`, a family that the value at `t = β_* s` determines (`Extension.Hom.ext`,
`Extension.Hom.ext'`). So composition needs no transport along `(β'β)_* = β'_* β_*`, which holds
only up to equality. A map `(G, a)` over `I` is given by a natural transformation
`a : p ⟶ G ⋙ p'`, which is a natural isomorphism since `I` is a groupoid. Identities and
composites are preserved as equalities of functors, and, with weights, as equalities of maps over
`J` (`MapOver.ext`).

The package declarations used are `GroupoidPolynomial` with `leaf`, `liftTo`, `eq_of_map_id`,
`liftTo_id`, `input_map_liftTo_id_comp`, `leavesEquiv` and `restrict`
(`Algebra/GroupoidPolynomials.lean`), and `GroupoidOver`, `MapOver`, `MapOver.id`,
`MapOver.comp`, `MapOver.ext` and `MapOver.Keeps` (`Algebra/GroupoidsOver.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' u'' v'' u''' v''' w'

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  (F : GroupoidPolynomial.{u, v, w} I J)

variable {Y : Type u'} [Groupoid.{v'} Y]

/-- **An object of the extension** `Ext_F(X)` (Paper I, Definition 5.4). -/
structure Extension (p : Y ⥤ I) where
  /-- The shape `b`. -/
  shape : F.Shape
  /-- The objects `x_s` at the leaves. -/
  obj : F.leaves.obj shape → Y
  /-- The frames `ω_s : polin(b, s) → p(x_s)`. -/
  frame : ∀ s, F.input.obj (F.leaf shape s) ⟶ p.obj (obj s)

namespace Extension

variable {F} {p : Y ⥤ I}

/-- **A morphism `(β, ξ)` of the extension** (Paper I, Definition 5.4). -/
structure Hom (e e' : F.Extension p) where
  /-- The morphism `β` of shapes. -/
  shape : e.shape ⟶ e'.shape
  /-- The morphisms `ξ_s : x_s → x'_t` at the leaves, for `t = β_* s`. -/
  obj : ∀ s t, F.leaves.map shape s = t → (e.obj s ⟶ e'.obj t)
  /-- Condition (†): `p(ξ_s) ∘ ω_s = ω'_t ∘ polin(β_s)`. -/
  frame_comp : ∀ s t (h : F.leaves.map shape s = t),
    e.frame s ≫ p.map (obj s t h) = F.input.map (F.liftTo shape h) ≫ e'.frame t

namespace Hom

variable {e e' e'' e''' : F.Extension p}

theorem ext {f g : Hom e e'} (h : f.shape = g.shape)
    (h' : ∀ s, f.obj s _ rfl = g.obj s _ (by rw [h])) : f = g := by
  obtain ⟨β, ξ, c⟩ := f
  obtain ⟨β', ξ', c'⟩ := g
  obtain rfl : β = β' := h
  obtain rfl : ξ = ξ' := funext fun s => funext fun t => funext fun ht => by
    subst ht
    exact h' s
  rfl

/-- Two morphisms of an extension are equal when their morphisms of shapes are and their
morphisms at the leaves agree, at every pair `(s, t)` with `t = β_* s`. -/
theorem ext' {f g : Hom e e'} (h : f.shape = g.shape)
    (h' : ∀ s t (hg : F.leaves.map g.shape s = t), f.obj s t (h ▸ hg) = g.obj s t hg) :
    f = g :=
  ext h fun s => h' s _ _

theorem congr_obj {f g : Hom e e'} (h : f = g) (s t) (hf : F.leaves.map f.shape s = t)
    (hg : F.leaves.map g.shape s = t) : f.obj s t hf = g.obj s t hg := by
  subst h
  rfl

theorem obj_congr (f : Hom e e') {s t t'} (h : F.leaves.map f.shape s = t) (ht : t = t') :
    f.obj s t' (h.trans ht) = f.obj s t h ≫ eqToHom (congrArg e'.obj ht) := by
  subst ht
  simp

theorem eqToHom_comp_obj (f : Hom e e') {s s'} (hs : s = s') {t}
    (h : F.leaves.map f.shape s' = t) :
    eqToHom (congrArg e.obj hs) ≫ f.obj s' t h = f.obj s t (hs ▸ h) := by
  subst hs
  simp

theorem obj_eq_comp_eqToHom (f : Hom e e') {s t t'} (h : F.leaves.map f.shape s = t)
    (h' : F.leaves.map f.shape s = t') :
    f.obj s t' h' = f.obj s t h ≫ eqToHom (congrArg e'.obj (h.symm.trans h')) := by
  subst h
  subst h'
  simp

theorem comp_obj_congr (f : Hom e' e'') (g : Hom e'' e''') {a t₁ t₂ r} (ht : t₁ = t₂)
    (h₁ : F.leaves.map f.shape a = t₁) (h₂ : F.leaves.map g.shape t₁ = r)
    (h₃ : F.leaves.map f.shape a = t₂) (h₄ : F.leaves.map g.shape t₂ = r) :
    f.obj a t₁ h₁ ≫ g.obj t₁ r h₂ = f.obj a t₂ h₃ ≫ g.obj t₂ r h₄ := by
  subst ht
  rfl

/-- The identity `(id_b, (id_{x_s})_s)`. -/
def id (e : F.Extension p) : Hom e e where
  shape := 𝟙 e.shape
  obj s t h := eqToHom (congrArg e.obj (F.eq_of_map_id h))
  frame_comp s t h := by
    obtain rfl : s = t := F.eq_of_map_id h
    simp [liftTo_id]

/-- The composite `(β'β, (ξ'_{β_* s} ξ_s)_s)`. -/
def comp (f : Hom e e') (g : Hom e' e'') : Hom e e'' where
  shape := f.shape ≫ g.shape
  obj s t h := f.obj s _ rfl ≫ g.obj _ t (by rw [← h, Functor.map_comp_apply])
  frame_comp s t h := by
    rw [p.map_comp, ← Category.assoc, f.frame_comp, Category.assoc, g.frame_comp,
      ← Category.assoc, ← F.input.map_comp]
    rfl

end Hom

theorem Hom.id_comp {e e' : F.Extension p} (f : Hom e e') : (Hom.id e).comp f = f :=
  Hom.ext (Category.id_comp _) fun s => Hom.eqToHom_comp_obj f (by simp [Hom.id]) _

theorem Hom.comp_id {e e' : F.Extension p} (f : Hom e e') : f.comp (Hom.id e') = f :=
  Hom.ext (Category.comp_id _) fun s => (Hom.obj_congr f rfl (by simp [Hom.comp, Hom.id])).symm

theorem Hom.assoc {e e' e'' e''' : F.Extension p} (f : Hom e e') (g : Hom e' e'')
    (k : Hom e'' e''') : (f.comp g).comp k = f.comp (g.comp k) :=
  Hom.ext (Category.assoc _ _ _) fun s =>
    (Category.assoc _ _ _).trans (congrArg (f.obj s _ rfl ≫ ·)
      (Hom.comp_obj_congr g k (Functor.map_comp_apply F.leaves f.shape g.shape s) _ _ _ _))

/-- The inverse `(β⁻¹, (ξ⁻¹_{β⁻¹_* t})_t)`. -/
def Hom.inv {e e' : F.Extension p} (f : Hom e e') : Hom e' e where
  shape := Groupoid.inv f.shape
  obj t s h := Groupoid.inv (f.obj s t (by rw [← h, ← Functor.map_comp_apply]; simp))
  frame_comp t s h := by
    have hst : F.leaves.map f.shape s = t := by rw [← h, ← Functor.map_comp_apply]; simp
    have c := f.frame_comp s t hst
    rw [← cancel_epi (F.input.map (F.liftTo f.shape hst)), ← Category.assoc, ← c,
      ← Category.assoc, ← F.input.map_comp, Category.assoc, ← p.map_comp]
    have : F.liftTo f.shape hst ≫ F.liftTo (Groupoid.inv f.shape) h = 𝟙 _ :=
      Functor.Elements.hom_ext (by simp)
    rw [this]
    simp

theorem Hom.inv_comp {e e' : F.Extension p} (f : Hom e e') :
    (Hom.inv f).comp f = Hom.id e' := by
  refine Hom.ext (by simp [Hom.inv, Hom.comp, Hom.id]) fun t => ?_
  have h₃ : F.leaves.map f.shape (F.leaves.map (Groupoid.inv f.shape) t) = t := by
    rw [← Functor.map_comp_apply]; simp
  dsimp only [Hom.comp, Hom.id, Hom.inv]
  rw [Hom.obj_eq_comp_eqToHom f h₃ (t' := F.leaves.map (Groupoid.inv f.shape ≫ f.shape) t)]
  simp

theorem Hom.comp_inv {e e' : F.Extension p} (f : Hom e e') :
    f.comp (Hom.inv f) = Hom.id e := by
  refine Hom.ext (by simp [Hom.inv, Hom.comp, Hom.id]) fun s => ?_
  have hs : F.leaves.map (f.shape ≫ Groupoid.inv f.shape) s = s := by simp
  dsimp only [Hom.comp, Hom.id, Hom.inv]
  rw [← Hom.eqToHom_comp_obj f hs rfl]
  simp

/-- **The extension is a groupoid** (Paper I, Lemma 5.5(1)). -/
instance instGroupoid : Groupoid (F.Extension p) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  inv := Hom.inv
  inv_comp := Hom.inv_comp
  comp_inv := Hom.comp_inv

@[simp]
theorem id_shape (e : F.Extension p) : (𝟙 e : e ⟶ e).shape = 𝟙 e.shape := rfl

@[simp]
theorem comp_shape {e e' e'' : F.Extension p} (f : e ⟶ e') (g : e' ⟶ e'') :
    (f ≫ g).shape = f.shape ≫ g.shape := rfl

theorem id_obj (e : F.Extension p) (s t) (h : F.leaves.map (𝟙 e : e ⟶ e).shape s = t) :
    (𝟙 e : e ⟶ e).obj s t h = eqToHom (congrArg e.obj (F.eq_of_map_id h)) := rfl

theorem comp_obj {e e' e'' : F.Extension p} (f : e ⟶ e') (g : e' ⟶ e'') (s t)
    (h : F.leaves.map (f ≫ g).shape s = t) :
    (f ≫ g).obj s t h =
      f.obj s _ rfl ≫ g.obj _ t (by rw [← h, comp_shape, Functor.map_comp_apply]) := rfl

@[simp]
theorem eqToHom_shape {e e' : F.Extension p} (h : e = e') :
    (eqToHom h).shape = eqToHom (congrArg Extension.shape h) := by
  subst h
  rfl

/-- Morphisms with the same shape and leaf morphisms, between objects that differ only in their
frames, are equal up to the frames. -/
theorem Hom.heq_of_frame {b b' : F.Shape} {x : F.leaves.obj b → Y} {x' : F.leaves.obj b' → Y}
    {ω₁ ω₂ : ∀ s, F.input.obj (F.leaf b s) ⟶ p.obj (x s)}
    {ω₁' ω₂' : ∀ s, F.input.obj (F.leaf b' s) ⟶ p.obj (x' s)} (h : ω₁ = ω₂) (h' : ω₁' = ω₂')
    (f : Hom (⟨b, x, ω₁⟩ : F.Extension p) ⟨b', x', ω₁'⟩)
    (g : Hom (⟨b, x, ω₂⟩ : F.Extension p) ⟨b', x', ω₂'⟩)
    (hs : f.shape = g.shape) (ho : ∀ s, f.obj s _ rfl = g.obj s _ (by rw [hs])) :
    HEq f g := by
  subst h h'
  exact heq_of_eq (Hom.ext hs ho)

/-- Objects that differ only in their frames are equal when their frames are. -/
theorem mk_eq_mk_of_frame {b : F.Shape} {x : F.leaves.obj b → Y}
    {ω ω' : ∀ s, F.input.obj (F.leaf b s) ⟶ p.obj (x s)} (h : ∀ s, ω s = ω' s) :
    (⟨b, x, ω⟩ : F.Extension p) = ⟨b, x, ω'⟩ := by
  rw [funext h]

/-- The extension has finite hom-sets when the shapes and `Y` have. -/
theorem finite_hom (hY : ∀ y y' : Y, Finite (y ⟶ y')) (hS : ∀ b b' : F.Shape, Finite (b ⟶ b'))
    (e e' : F.Extension p) : Finite (e ⟶ e') := by
  have := hS e.shape e'.shape
  have := hY
  exact Finite.of_injective (fun f : Hom e e' =>
      (⟨f.shape, fun s => f.obj s _ rfl⟩ :
        Σ β : e.shape ⟶ e'.shape, ∀ s, e.obj s ⟶ e'.obj (F.leaves.map β s)))
    fun f g h => by
      obtain ⟨β, ξ, c⟩ := f
      obtain ⟨β', ξ', c'⟩ := g
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
      exact Hom.ext rfl fun s => congrFun (eq_of_heq h') s

variable (F p) in
/-- **The projection** `Ext_F(X) → J`, `(b, x) ↦ polout(b)` and `(β, ξ) ↦ polout(β)`
(Paper I, Definition 5.4). -/
@[simps]
def proj : F.Extension p ⥤ J where
  obj e := F.output.obj e.shape
  map f := F.output.map f.shape
  map_id e := F.output.map_id e.shape
  map_comp f g := F.output.map_comp f.shape g.shape

section Weights

variable {W : Type w'} [CommMonoid W]

variable (F) in
/-- **The extension as a groupoid over `J`**, with the weight `∏_s w(x_s)` and the degree
`∑_s n(x_s)`. -/
def over (X : GroupoidOver I W Y) : GroupoidOver J W (F.Extension X.proj) where
  proj := proj F X.proj
  weight e := ∏ s, X.weight (e.obj s)
  degree e := ∑ s, X.degree (e.obj s)
  weight_eq_of_hom f := (Fintype.prod_equiv (F.leavesEquiv f.shape) _ _
    fun s => (X.weight_eq_of_hom (f.obj s _ rfl)).symm).symm
  degree_eq_of_hom f := (Fintype.sum_equiv (F.leavesEquiv f.shape) _ _
    fun s => (X.degree_eq_of_hom (f.obj s _ rfl)).symm).symm

end Weights

section Maps

variable {Y' : Type u''} [Groupoid.{v''} Y'] {p' : Y' ⥤ I}

variable (F) in
/-- **The extension of a map** `(G, a)` over `I`: `(b, x) ↦ (b, (G x_s, a_{x_s} ω_s)_s)` and
`(β, ξ) ↦ (β, (G ξ_s)_s)` (Paper I, Definition 5.4). -/
@[simps]
def mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') : F.Extension p ⥤ F.Extension p' where
  obj e := ⟨e.shape, fun s => G.obj (e.obj s), fun s => e.frame s ≫ a.app (e.obj s)⟩
  map {e e'} f := ⟨f.shape, fun s t h => G.map (f.obj s t h), fun s t h => by
    have n := a.naturality (f.obj s t h)
    dsimp only [Functor.comp_map] at n
    dsimp only
    rw [Category.assoc, ← n, ← Category.assoc, f.frame_comp, Category.assoc]⟩
  map_id e := Hom.ext rfl fun s => eqToHom_map G (congrArg e.obj (F.eq_of_map_id rfl))
  map_comp {e e' e''} f g := Hom.ext rfl fun s =>
    G.map_comp (f.obj s _ rfl) (g.obj _ _ (Functor.map_comp_apply F.leaves f.shape g.shape s).symm)

/-- The extension of a map lies over `J` with the identity natural isomorphism. -/
theorem mapFunctor_comp_proj (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') :
    mapFunctor F G a ⋙ proj F p' = proj F p := rfl

/-- The extension of a faithful functor is faithful. -/
theorem faithful_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') [G.Faithful] :
    (mapFunctor F G a).Faithful where
  map_injective {e e'} f g hfg := by
    have hs := congrArg Hom.shape hfg
    exact Hom.ext hs fun s => G.map_injective (Hom.congr_obj hfg s _ rfl _)

/-- The extension of a full functor is full: condition (†) for the preimages follows from that
for the images, as each `a_x` is invertible. -/
theorem full_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') [G.Full] :
    (mapFunctor F G a).Full where
  map_surjective {e e'} k := ⟨⟨k.shape, fun s t h => G.preimage (k.obj s t h), fun s t h => by
      have c : (e.frame s ≫ a.app (e.obj s)) ≫ p'.map (k.obj s t h) =
          F.input.map (F.liftTo k.shape h) ≫ e'.frame t ≫ a.app (e'.obj t) := k.frame_comp s t h
      have n := a.naturality (G.preimage (k.obj s t h))
      dsimp only [Functor.comp_map] at n
      rw [G.map_preimage (k.obj s t h)] at n
      rw [← cancel_mono (a.app (e'.obj t)), Category.assoc, n, ← Category.assoc]
      exact c.trans (Category.assoc _ _ _).symm⟩,
    Hom.ext rfl fun s => G.map_preimage _⟩

/-- The extension of an essentially surjective functor is essentially surjective: an object
`(b, (y_s, ω_s)_s)` is the image of `(b, (x_s, a_{x_s}⁻¹ p(ξ_s)⁻¹ ω_s)_s)` for chosen
isomorphisms `ξ_s : G x_s → y_s`, by `(id_b, ξ)`. -/
theorem essSurj_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') [G.EssSurj] :
    (mapFunctor F G a).EssSurj where
  mem_essImage e := ⟨⟨e.shape, fun s => G.objPreimage (e.obj s), fun s =>
      e.frame s ≫ p'.map (G.objObjPreimageIso (e.obj s)).inv ≫
        Groupoid.inv (a.app (G.objPreimage (e.obj s)))⟩,
    ⟨asIso ⟨𝟙 e.shape, fun s t h =>
      (G.objObjPreimageIso (e.obj s)).hom ≫ eqToHom (congrArg e.obj (F.eq_of_map_id h)),
      fun s t h => by
        obtain rfl : s = t := F.eq_of_map_id h
        dsimp only [mapFunctor]
        simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id, ← p'.map_comp,
          Iso.inv_hom_id, eqToHom_refl, p'.map_id]
        exact (F.input_map_liftTo_id_comp h _).symm⟩⟩⟩

/-- **The extension of an equivalence is an equivalence** (Paper I, Lemma 5.5(1)). -/
theorem isEquivalence_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') [G.IsEquivalence] :
    (mapFunctor F G a).IsEquivalence where
  faithful := faithful_mapFunctor G a
  full := full_mapFunctor G a
  essSurj := essSurj_mapFunctor G a

variable (p) in
/-- **The extension of the identity is the identity** (Paper I, Lemma 5.5(1)). -/
theorem mapFunctor_id : mapFunctor F (𝟭 Y) (Functor.leftUnitor p).inv = 𝟭 (F.Extension p) := by
  refine Functor.hext (fun e => ?_) fun e e' f => ?_
  · obtain ⟨b, x, ω⟩ := e
    exact mk_eq_mk_of_frame fun s => Category.comp_id (ω s)
  · obtain ⟨b, x, ω⟩ := e
    obtain ⟨b', x', ω'⟩ := e'
    exact Hom.heq_of_frame (funext fun s => Category.comp_id (ω s))
      (funext fun s => Category.comp_id (ω' s)) _ _ rfl fun s => rfl

variable {Y'' : Type u'''} [Groupoid.{v'''} Y''] {p'' : Y'' ⥤ I}

/-- **The extension preserves composites** (Paper I, Lemma 5.5(1)): the extension of
`(G', a') ∘ (G, a) = (G'G, (a'_{G x} a_x)_x)` is `Ext_F(G', a') ∘ Ext_F(G, a)`. -/
theorem mapFunctor_comp (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') (G' : Y' ⥤ Y'') (a' : p' ⟶ G' ⋙ p'') :
    mapFunctor F (G ⋙ G') (a ≫ Functor.whiskerLeft G a' ≫ (Functor.associator G G' p'').inv) =
      mapFunctor F G a ⋙ mapFunctor F G' a' := by
  have h : ∀ {e : F.Extension p} (s : F.leaves.obj e.shape),
      e.frame s ≫ (a ≫ Functor.whiskerLeft G a' ≫ (Functor.associator G G' p'').inv).app
        (e.obj s) = (e.frame s ≫ a.app (e.obj s)) ≫ a'.app (G.obj (e.obj s)) := fun s => by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Category.comp_id, Category.assoc]
  refine Functor.hext (fun e => ?_) fun e e' f => ?_
  · obtain ⟨b, x, ω⟩ := e
    exact mk_eq_mk_of_frame fun s => h (e := ⟨b, x, ω⟩) s
  · obtain ⟨b, x, ω⟩ := e
    obtain ⟨b', x', ω'⟩ := e'
    refine Hom.heq_of_frame (p := p'') (funext fun s => h (e := ⟨b, x, ω⟩) s)
      (funext fun s => h (e := ⟨b', x', ω'⟩) s) _ _ ?_ fun _ => ?_ <;> rfl

end Maps

variable (F) in
/-- **The functor `η_F : Sh → Ext_F(I)`**, `b ↦ (b, (polin(b, s), id)_s)` and
`β ↦ (β, (polin(β_s))_s)` (Paper I, Lemma 5.5(2)), for `I` over itself by the identity. -/
@[simps]
def eta : F.Shape ⥤ F.Extension (𝟭 I) where
  obj b := ⟨b, fun s => F.input.obj (F.leaf b s), fun _ => 𝟙 _⟩
  map β := ⟨β, fun s t h => F.input.map (F.liftTo β h), fun s t h => by simp⟩
  map_id b := Hom.ext rfl fun s =>
    (congrArg F.input.map (F.liftTo_id rfl)).trans (eqToHom_map F.input _)
  map_comp β β' := Hom.ext rfl fun s =>
    F.input.map_comp (F.liftTo β rfl) (F.liftTo β' (Functor.map_comp_apply F.leaves β β' s).symm)

/-- `η_F` lies over `J` with the identity natural isomorphism (Paper I, Lemma 5.5(2)). -/
theorem eta_comp_proj : eta F ⋙ proj F (𝟭 I) = F.output := rfl

/-- **`η_F` is an equivalence** (Paper I, Lemma 5.5(2)): an object `(b, (i_s, ω_s)_s)` of
`Ext_F(I)` receives the isomorphism `(id_b, (ω_s)_s)` from `η_F(b)`. -/
theorem isEquivalence_eta : (eta F).IsEquivalence where
  faithful := ⟨fun {b b'} β β' hfg => by
    have hs := congrArg Hom.shape hfg
    exact hs⟩
  full := ⟨fun {b b'} k => ⟨k.shape, Hom.ext rfl fun s => by
    have c := k.frame_comp s _ rfl
    dsimp only [eta] at c ⊢
    simpa using c.symm⟩⟩
  essSurj := ⟨fun e => ⟨e.shape, ⟨asIso (⟨𝟙 e.shape,
    fun s t h => e.frame s ≫ eqToHom (congrArg e.obj (F.eq_of_map_id h)), fun s t h => by
      obtain rfl : s = t := F.eq_of_map_id h
      dsimp only [eta]
      simp only [Category.id_comp, eqToHom_refl, Category.comp_id, Functor.id_map]
      exact (F.input_map_liftTo_id_comp h _).symm⟩ : Hom ((eta F).obj e.shape) e)⟩⟩⟩

section MapsOver

variable {W : Type w'} [CommMonoid W] {Y' : Type u''} [Groupoid.{v''} Y']
  {Y'' : Type u'''} [Groupoid.{v'''} Y''] {X : GroupoidOver I W Y} {X' : GroupoidOver I W Y'}
  {X'' : GroupoidOver I W Y''}

variable (F) in
/-- **The extension of a map over `I`** `(G, a)`: the map `Ext_F(G, a)` over `J`, with the
identity natural isomorphism (Paper I, Definition 5.4). -/
def map (φ : MapOver X X') : MapOver (over F X) (over F X') where
  functor := mapFunctor F φ.functor φ.iso.hom
  iso := Iso.refl _

theorem map_functor (φ : MapOver X X') : (map F φ).functor = mapFunctor F φ.functor φ.iso.hom :=
  rfl

/-- The extension of a map that keeps weights and degrees keeps them. -/
theorem map_keeps {φ : MapOver X X'} (h : φ.Keeps) : (map F φ).Keeps where
  weight e := Fintype.prod_congr _ _ fun s => h.weight (e.obj s)
  degree e := Fintype.sum_congr _ _ fun s => h.degree (e.obj s)

/-- **The extension preserves identities** (Paper I, Lemma 5.5(1)). -/
theorem map_id : map F (MapOver.id X) = MapOver.id (over F X) :=
  MapOver.ext (mapFunctor_id X.proj) fun _ =>
    (Category.id_comp _).trans ((eqToHom_map _ _).trans rfl)

/-- **The extension preserves composites** (Paper I, Lemma 5.5(1)). -/
theorem map_comp (φ : MapOver X X') (ψ : MapOver X' X'') :
    map F (φ.comp ψ) = (map F φ).comp (map F ψ) :=
  MapOver.ext (mapFunctor_comp φ.functor φ.iso.hom ψ.functor ψ.iso.hom) fun _ =>
    (Category.id_comp _).trans ((eqToHom_map _ _).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm)

/-- **The extension of an equivalence over `I` is an equivalence over `J`** (Paper I, Lemma
5.5(1)). -/
theorem isEquivalence_map (φ : MapOver X X') [φ.functor.IsEquivalence] :
    (map F φ).functor.IsEquivalence :=
  isEquivalence_mapFunctor φ.functor φ.iso.hom

end MapsOver

section Sums

variable (P : F.Shape → Prop)

/-- The inclusion `Ext_{F_P}(X) → Ext_F(X)`: `((b, h), x) ↦ (b, x)`. -/
@[simps]
def inclusion : (F.restrict P).Extension p ⥤ F.Extension p where
  obj e := ⟨e.shape.1, e.obj, e.frame⟩
  map f := ⟨f.shape.hom, f.obj, f.frame_comp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion lies over `J` with the identity natural isomorphism. -/
theorem inclusion_comp_proj : inclusion P ⋙ proj F p = proj (F.restrict P) p := rfl

/-- **The extensions of maps respect the restriction** (Paper I, Lemma 5.5(3)). -/
theorem inclusion_comp_mapFunctor {Y' : Type u''} [Groupoid.{v''} Y'] {p' : Y' ⥤ I}
    (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') :
    inclusion P ⋙ mapFunctor F G a = mapFunctor (F.restrict P) G a ⋙ inclusion P := rfl

/-- The inclusion is fully faithful. -/
def fullyFaithfulInclusion : (inclusion (p := p) P).FullyFaithful where
  preimage f := ⟨InducedCategory.homMk f.shape, f.obj, f.frame_comp⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inclusion is injective on objects. -/
theorem injective_inclusion_obj : Function.Injective (inclusion (p := p) P).obj := by
  rintro ⟨⟨b, hb⟩, x, ω⟩ ⟨⟨b', hb'⟩, x', ω'⟩ h
  change (⟨b, x, ω⟩ : F.Extension p) = ⟨b', x', ω'⟩ at h
  obtain ⟨rfl, h₁, h₂⟩ := Extension.mk.inj h
  cases h₁
  cases h₂
  rfl

/-- The disjoint union `Ext_{F_P}(X) + Ext_{F_{¬P}}(X) → Ext_F(X)` of the two inclusions. -/
def sumInclusion :
    (F.restrict P).Extension p ⊕ (F.restrict fun b => ¬P b).Extension p ⥤ F.Extension p :=
  (inclusion P).sum' (inclusion fun b => ¬P b)

/-- **Every object of `Ext_F(X)` comes from exactly one object of the disjoint union**
(Paper I, Lemma 5.5(3)). -/
theorem bijective_sumInclusion_obj : Function.Bijective (sumInclusion (p := p) P).obj := by
  classical
  refine ⟨?_, fun e => ?_⟩
  · rintro (e₁ | e₁) (e₂ | e₂) h
    · exact congrArg Sum.inl (injective_inclusion_obj P h)
    · have h₁ : e₁.shape.1 = e₂.shape.1 := congrArg Extension.shape h
      exact absurd (h₁ ▸ e₁.shape.2) e₂.shape.2
    · have h₁ : e₁.shape.1 = e₂.shape.1 := congrArg Extension.shape h
      exact absurd (h₁ ▸ e₂.shape.2) e₁.shape.2
    · exact congrArg Sum.inr (injective_inclusion_obj _ h)
  · by_cases hb : P e.shape
    · exact ⟨Sum.inl ⟨⟨e.shape, hb⟩, e.obj, e.frame⟩, rfl⟩
    · exact ⟨Sum.inr ⟨⟨e.shape, hb⟩, e.obj, e.frame⟩, rfl⟩

variable {P}

/-- **`Ext_F(X)` is the disjoint union of `Ext_{F_P}(X)` and `Ext_{F_{¬P}}(X)`** when no morphism
of shapes joins a shape with `P` to one without (Paper I, Lemma 5.5(3)): the disjoint union of
the two inclusions is fully faithful. -/
def fullyFaithfulSumInclusion (hP : ∀ ⦃b b' : F.Shape⦄, (b ⟶ b') → (P b ↔ P b')) :
    (sumInclusion (p := p) P).FullyFaithful where
  preimage {a₁ a₂} f := by
    rcases a₁ with e₁ | e₁ <;> rcases a₂ with e₂ | e₂
    · exact (Sum.inl_ _ _).map ((fullyFaithfulInclusion P).preimage f)
    · exact (e₂.shape.2 ((hP f.shape).1 e₁.shape.2)).elim
    · exact (e₁.shape.2 ((hP f.shape).2 e₂.shape.2)).elim
    · exact (Sum.inr_ _ _).map ((fullyFaithfulInclusion _).preimage f)
  map_preimage {a₁ a₂} f := by
    rcases a₁ with e₁ | e₁ <;> rcases a₂ with e₂ | e₂
    · rfl
    · exact (e₂.shape.2 ((hP f.shape).1 e₁.shape.2)).elim
    · exact (e₁.shape.2 ((hP f.shape).2 e₂.shape.2)).elim
    · rfl
  preimage_map {a₁ a₂} g := by
    induction g with
    | inl e₁ e₂ g => rfl
    | inr e₁ e₂ g => rfl

/-- **The disjoint union of the inclusions is an equivalence** (Paper I, Lemma 5.5(3)). -/
theorem isEquivalence_sumInclusion (hP : ∀ ⦃b b' : F.Shape⦄, (b ⟶ b') → (P b ↔ P b')) :
    (sumInclusion (p := p) P).IsEquivalence where
  faithful := (fullyFaithfulSumInclusion hP).faithful
  full := (fullyFaithfulSumInclusion hP).full
  essSurj := ⟨fun e => by
    obtain ⟨a, ha⟩ := (bijective_sumInclusion_obj P).2 e
    exact ⟨a, ⟨eqToIso ha⟩⟩⟩

end Sums

end Extension

end GroupoidPolynomial

end Contraction
