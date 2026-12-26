import TranscendentalSyntaxMathlib.Algebra.PolynomialExtensions

/-!
# Cartesian morphisms of polynomials

Paper I (Structure) at main 67ceca11, Definition 5.8 (STR-092) and Lemma 5.9 (STR-093), for
polynomials `F'` and `F` from `I` to `J` (`Algebra/GroupoidPolynomials.lean`) and every groupoid
`X` over `I`, given by its functor `p : X ⥤ I`. The leaves of `F'` and `F` lie in one universe, as
the maps of fibres of `α̂` form a natural transformation between their functors of leaves; the
paper, with one universe of sets, does not see this restriction.

* `leafMap α θ`: the functor `α̂ : Lf' → Lf` of a functor `α : Sh' → Sh` and maps
  `θ_b : Lf'_b → Lf_{α b}` of fibres, natural in `b`: the leaf `(b, s)` goes to `(α b, θ_b s)` and
  the lift of `β` at `s` to the lift of `α β` at `θ_b s` (`leafMap_map_liftTo`), so that
  `polsh ∘ α̂ = α ∘ polsh'` (`leafMap_comp_covering`). Conversely, a functor `α̂ : Lf' → Lf` with
  `polsh ∘ α̂ = α ∘ polsh'` has maps of fibres (`fibreMap`), and it is the functor of them
  (`leafMap_fibreMap`); the maps of fibres of `leafMap α θ` are the maps `θ_b` (`fibreMap_leafMap`).
* `Pullback F α`: the pullback of `α` and `polsh`, with the pairs `(b', u)` with `α b' = polsh(u)`
  and the pairs `(β', μ)` with `α β' = polsh(μ)`; `toPullback α θ`, the functor
  `u' ↦ (polsh'(u'), α̂(u'))` to it. For a cartesian morphism it is bijective on objects and
  fully faithful (`CartesianMorphism.bijective_toPullback_obj`,
  `CartesianMorphism.fullyFaithfulToPullback`): the middle square is a pullback, as the paragraph
  after Definition 5.8 says.
* `CartesianMorphism F' F`: a cartesian morphism `(α, α̂, a^out) : F' → F` of Definition 5.8: the
  functor `α`; the functor `α̂`, given by its maps of fibres, each a bijection `Lf'_b → Lf_{α b}`;
  the condition `polin ∘ α̂ = polin'`, an equality of functors as in the definition; and the natural
  isomorphism `a^out : polout' ⇒ polout ∘ α`. `CartesianMorphism.ofFunctor`: the cartesian morphism
  of the data of the definition, a functor `α̂` with the two equalities, bijective on each fibre,
  and `a^out`; its functor of leaves is `α̂` (`CartesianMorphism.leafMap_ofFunctor`).
* `CartesianMorphism.induced c p`: the functor `α_X : Ext_{F'}(X) → Ext_F(X)`,
  `(b', x) ↦ (α b', (x_{α̂⁻¹ u}, ω_{α̂⁻¹ u})_u)` and `(β', ξ) ↦ (α β', (ξ_{α̂⁻¹ u})_u)`, with the
  natural isomorphism `a^out` (`CartesianMorphism.inducedIso`), a map over `J`, for every groupoid
  `X` over `I`. It commutes with the extensions of every map `(G, a)` over `I`
  (`CartesianMorphism.mapFunctor_comp_induced`), and the natural isomorphisms of the two sides are
  both `a^out` (`CartesianMorphism.inducedIso_app_mapFunctor`), those of the extensions of maps
  being identities: Lemma 5.9 for groupoids over `I` without weights. The key, as in
  the paper, is that `α̂` carries lifts to lifts, so that `polin ∘ α̂ = polin'` turns condition (†)
  for `F'` into (†) for `F` (`CartesianMorphism.input_map_liftTo`). The frame of `α_X(b', x)` at
  `u` is `ω_{α̂⁻¹ u}` after the identity `polin(u) = polin'(α̂⁻¹ u)` that `polin ∘ α̂ = polin'`
  gives (`CartesianMorphism.input_obj_eq`).
* With weights in a commutative monoid, for a groupoid `X` over `I` with weights and degrees
  (`GroupoidOver`): `CartesianMorphism.inducedMap c X`, the map `α_X` over `J` of Lemma 5.9, which
  keeps weights and degrees since `α̂` is bijective on each fibre
  (`CartesianMorphism.inducedMap_keeps`); and `CartesianMorphism.map_comp_inducedMap`:
  `α_Y ∘ Ext_{F'}(G, a) = Ext_F(G, a) ∘ α_X` as maps over `J`, for every map `(G, a) : X → Y` over
  `I`, Lemma 5.9 with weights.

The package declarations used are `GroupoidPolynomial` with `leaf`, `liftTo` and `covering`
(`Algebra/GroupoidPolynomials.lean`); `Extension` and `Extension.Hom`, with `Extension.Hom.ext`,
`Extension.Hom.comp_obj_congr`, `Extension.Hom.heq_of_frame`, `Extension.comp_obj`,
`Extension.eqToHom_shape`, `Extension.mk_eq_mk_of_frame`, `Extension.proj`, `Extension.proj_map`,
`Extension.mapFunctor`, `Extension.over` and `Extension.map` (`Algebra/PolynomialExtensions.lean`);
and `GroupoidOver`, `MapOver`, `MapOver.comp`, `MapOver.ext` and `MapOver.Keeps`
(`Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' u'' v'' u''' v''' w'

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]

section LeafMaps

variable {F' : GroupoidPolynomial.{u', v', w} I J} {F : GroupoidPolynomial.{u, v, w} I J}

/-- **The functor `α̂ : Lf' → Lf` of maps of fibres** `θ_b : Lf'_b → Lf_{α b}`, natural in `b`, over
a functor `α : Sh' → Sh`: the leaf `(b, s)` goes to `(α b, θ_b s)`, and the lift of `β` at `s` to
the lift of `α β` at `θ_b s`. -/
def leafMap (α : F'.Shape ⥤ F.Shape) (θ : F'.leaves ⟶ α ⋙ F.leaves) :
    F'.leaves.Elements ⥤ F.leaves.Elements :=
  NatTrans.mapElements θ ⋙ Functor.Elements.precomp α F.leaves

/-- `polsh ∘ α̂ = α ∘ polsh'`, by definition of `α̂`. -/
theorem leafMap_comp_covering (α : F'.Shape ⥤ F.Shape) (θ : F'.leaves ⟶ α ⋙ F.leaves) :
    leafMap α θ ⋙ F.covering = F'.covering ⋙ α :=
  rfl

theorem leafMap_obj (α : F'.Shape ⥤ F.Shape) (θ : F'.leaves ⟶ α ⋙ F.leaves) (b : F'.Shape)
    (s : F'.leaves.obj b) : (leafMap α θ).obj (F'.leaf b s) = F.leaf (α.obj b) (θ.app b s) :=
  rfl

/-- **`α̂` carries lifts to lifts**: the lift of `β` at `s` goes to the lift of `α β` at `θ_b s`. -/
theorem leafMap_map_liftTo (α : F'.Shape ⥤ F.Shape) (θ : F'.leaves ⟶ α ⋙ F.leaves)
    {b b' : F'.Shape} (β : b ⟶ b') {s : F'.leaves.obj b} {t : F'.leaves.obj b'}
    (h : F'.leaves.map β s = t) :
    (leafMap α θ).map (F'.liftTo β h) =
      F.liftTo (α.map β) ((NatTrans.naturality_apply θ β s).symm.trans (congrArg (θ.app b') h)) :=
  rfl

variable {α : F'.Shape ⥤ F.Shape} (αLf : F'.leaves.Elements ⥤ F.leaves.Elements)
  (h : αLf ⋙ F.covering = F'.covering ⋙ α)

/-- **The maps of fibres** `Lf'_b → Lf_{α b}` of a functor `α̂ : Lf' → Lf` with
`polsh ∘ α̂ = α ∘ polsh'`: `s` goes to the leaf of `α̂ (b, s)`, a leaf of `α b`. -/
def fibreMap : F'.leaves ⟶ α ⋙ F.leaves where
  app b := ↾fun s =>
    F.leaves.map (eqToHom (Functor.congr_obj h (F'.leaf b s))) (αLf.obj (F'.leaf b s)).val
  naturality b b' β := ConcreteCategory.hom_ext _ _ fun s => by
    change F.leaves.map (eqToHom _) (αLf.obj (F'.leaf b' (F'.leaves.map β s))).val =
      F.leaves.map (α.map β) (F.leaves.map (eqToHom _) (αLf.obj (F'.leaf b s)).val)
    have hv := (αLf.map (F'.liftTo (s := s) β rfl)).map_val
    have hh := Functor.congr_hom h (F'.liftTo (s := s) β rfl)
    simp only [Functor.comp_map, covering, Functor.Elements.π_map] at hh
    rw [← hv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hh]
    simp

private theorem map_eqToHom_self {C : Type u''} [Category.{v''} C] {K : C ⥤ Type w'} {A : C}
    (p : A = A) (x : K.obj A) : K.map (eqToHom p) x = x := by
  simp

private theorem map_eqToHom_map_eqToHom {C : Type u''} [Category.{v''} C] {K : C ⥤ Type w'}
    {A B : C} (p : A = B) (q : B = A) (x : K.obj A) :
    K.map (eqToHom q) (K.map (eqToHom p) x) = x := by
  subst p
  simp

/-- Two morphisms of elements are equal, up to equalities of their sources and targets, when their
morphisms of the base are. -/
private theorem elementsHom_heq {C : Type u''} [Category.{v''} C] {K : C ⥤ Type w'}
    {x y x' y' : K.Elements} (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (hfg : f.hom ≍ g.hom) : f ≍ g := by
  subst hx hy
  exact heq_of_eq (Functor.Elements.hom_ext (eq_of_heq hfg))

/-- **Every functor `α̂ : Lf' → Lf` with `polsh ∘ α̂ = α ∘ polsh'` is the functor of its maps of
fibres.** -/
theorem leafMap_fibreMap : leafMap α (fibreMap αLf h) = αLf := by
  have hobj : ∀ e, (leafMap α (fibreMap αLf h)).obj e = αLf.obj e := fun e => by
    rcases e with ⟨s⟩
    refine Functor.Elements.ext _ _ (Functor.congr_obj h _).symm ?_
    exact map_eqToHom_map_eqToHom _ _ _
  refine Functor.hext hobj fun e e' f => ?_
  have hh := Functor.congr_hom h f
  simp only [Functor.comp_map, covering, Functor.Elements.π_map] at hh
  exact elementsHom_heq (hobj e) (hobj e')
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj h e) (Functor.congr_obj h e')).1 hh).symm

/-- The maps of fibres of the functor `leafMap α θ` are the maps `θ_b`. -/
theorem fibreMap_leafMap (θ : F'.leaves ⟶ α ⋙ F.leaves) :
    fibreMap (leafMap α θ) (leafMap_comp_covering α θ) = θ :=
  NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun s => by
    change F.leaves.map (eqToHom _) (θ.app b s) = θ.app b s
    exact map_eqToHom_self _ _)

variable (F) in
/-- **The pullback of `α : Sh' → Sh` and `polsh : Lf → Sh`**: the pairs `(b', u)` of a shape `b'`
of `F'` and a leaf `u` of `F` with `α b' = polsh(u)`. -/
structure Pullback (α : F'.Shape ⥤ F.Shape) where
  /-- The shape `b'` of `F'`. -/
  shape : F'.Shape
  /-- The leaf `u` of `F`. -/
  leaf : F.leaves.Elements
  /-- `α b' = polsh(u)`. -/
  over : α.obj shape = F.covering.obj leaf

namespace Pullback

variable {α : F'.Shape ⥤ F.Shape}

/-- The morphisms `(β', μ)` of the pullback, with `α β' = polsh(μ)`, an equality of morphisms
between equal objects. -/
@[ext]
structure Hom (P Q : Pullback F α) where
  /-- The morphism `β'` of shapes of `F'`. -/
  shape : P.shape ⟶ Q.shape
  /-- The morphism `μ` of leaves of `F`. -/
  leaf : P.leaf ⟶ Q.leaf
  /-- `α β' = polsh(μ)`. -/
  over : α.map shape ≍ F.covering.map leaf

instance : Category (Pullback F α) where
  Hom := Hom
  id P := ⟨𝟙 P.shape, 𝟙 P.leaf, by rw [α.map_id, F.covering.map_id, P.over]⟩
  comp {P Q R} f g := ⟨f.shape ≫ g.shape, f.leaf ≫ g.leaf, by
    rw [α.map_comp, F.covering.map_comp]
    exact heq_comp P.over Q.over R.over f.over g.over⟩
  id_comp f := Hom.ext (Category.id_comp f.shape) (Category.id_comp f.leaf)
  comp_id f := Hom.ext (Category.comp_id f.shape) (Category.comp_id f.leaf)
  assoc f g h := Hom.ext (Category.assoc f.shape g.shape h.shape)
    (Category.assoc f.leaf g.leaf h.leaf)

end Pullback

/-- **The functor `u' ↦ (polsh'(u'), α̂(u'))` from `Lf'` to the pullback** of `α` and `polsh`, for
the functor `α̂` of the maps of fibres `θ`. -/
def toPullback (α : F'.Shape ⥤ F.Shape) (θ : F'.leaves ⟶ α ⋙ F.leaves) :
    F'.leaves.Elements ⥤ Pullback F α where
  obj u := ⟨F'.covering.obj u, (leafMap α θ).obj u, rfl⟩
  map f := ⟨F'.covering.map f, (leafMap α θ).map f, HEq.rfl⟩
  map_id u := Pullback.Hom.ext (F'.covering.map_id u) ((leafMap α θ).map_id u)
  map_comp f g := Pullback.Hom.ext (F'.covering.map_comp f g) ((leafMap α θ).map_comp f g)

end LeafMaps

/-- **A cartesian morphism** `(α, α̂, a^out) : F' → F` of polynomials from `I` to `J` (Paper I,
Definition 5.8): a functor `α : Sh' → Sh`; the functor `α̂ : Lf' → Lf`, given by its maps of fibres
`Lf'_b → Lf_{α b}`, natural in `b`, each a bijection, so that `polsh ∘ α̂ = α ∘ polsh'`
(`leafMap_comp_covering`); the equality `polin ∘ α̂ = polin'` of functors; and a natural
isomorphism `a^out : polout' ⇒ polout ∘ α`. -/
structure CartesianMorphism (F' : GroupoidPolynomial.{u', v', w} I J)
    (F : GroupoidPolynomial.{u, v, w} I J) where
  /-- The functor `α : Sh' → Sh`. -/
  shape : F'.Shape ⥤ F.Shape
  /-- The maps of fibres `Lf'_b → Lf_{α b}` of `α̂`. -/
  leaves : F'.leaves ⟶ shape ⋙ F.leaves
  /-- `α̂` maps each fibre `Lf'_b` bijectively onto `Lf_{α b}`. -/
  bijective : ∀ b, Function.Bijective (leaves.app b)
  /-- `polin ∘ α̂ = polin'`. -/
  input_eq : leafMap shape leaves ⋙ F.input = F'.input
  /-- The natural isomorphism `a^out : polout' ⇒ polout ∘ α`. -/
  output : F'.output ≅ shape ⋙ F.output

namespace CartesianMorphism

variable {F' : GroupoidPolynomial.{u', v', w} I J} {F : GroupoidPolynomial.{u, v, w} I J}

section OfFunctor

variable (α : F'.Shape ⥤ F.Shape) (αLf : F'.leaves.Elements ⥤ F.leaves.Elements)
  (hsh : αLf ⋙ F.covering = F'.covering ⋙ α) (hin : αLf ⋙ F.input = F'.input)
  (hbij : ∀ b, Function.Bijective ((fibreMap αLf hsh).app b)) (aout : F'.output ≅ α ⋙ F.output)

/-- **The cartesian morphism of the data of Definition 5.8**: functors `α` and `α̂ : Lf' → Lf` with
`polsh ∘ α̂ = α ∘ polsh'` and `polin ∘ α̂ = polin'`, `α̂` bijective on each fibre, and a natural
isomorphism `a^out`. -/
def ofFunctor : CartesianMorphism F' F where
  shape := α
  leaves := fibreMap αLf hsh
  bijective := hbij
  input_eq := by rw [leafMap_fibreMap]; exact hin
  output := aout

/-- The functor of leaves of `ofFunctor α α̂ ...` is `α̂`. -/
theorem leafMap_ofFunctor : leafMap α (ofFunctor α αLf hsh hin hbij aout).leaves = αLf :=
  leafMap_fibreMap αLf hsh

end OfFunctor

variable (c : CartesianMorphism F' F)

/-- `α̂` on the fibre over `b`, a bijection `Lf'_b ≃ Lf_{α b}`. -/
noncomputable def fibreEquiv (b : F'.Shape) : F'.leaves.obj b ≃ F.leaves.obj (c.shape.obj b) :=
  Equiv.ofBijective _ (c.bijective b)

/-- The inverse `α̂⁻¹ : Lf_{α b} → Lf'_b` of `α̂` on the fibre over `b`. -/
noncomputable def leavesInv (b : F'.Shape) : F.leaves.obj (c.shape.obj b) → F'.leaves.obj b :=
  (c.fibreEquiv b).symm

theorem leaves_leavesInv (b : F'.Shape) (u : F.leaves.obj (c.shape.obj b)) :
    c.leaves.app b (c.leavesInv b u) = u :=
  (c.fibreEquiv b).apply_symm_apply u

theorem leavesInv_leaves (b : F'.Shape) (s : F'.leaves.obj b) :
    c.leavesInv b (c.leaves.app b s) = s :=
  (c.fibreEquiv b).symm_apply_apply s

/-- `α̂⁻¹` commutes with the bijections `β_*`. -/
theorem leaves_map_leavesInv {b b' : F'.Shape} (β : b ⟶ b') {u : F.leaves.obj (c.shape.obj b)}
    {t : F.leaves.obj (c.shape.obj b')} (h : F.leaves.map (c.shape.map β) u = t) :
    F'.leaves.map β (c.leavesInv b u) = c.leavesInv b' t := by
  apply (c.bijective b').1
  rw [c.leaves_leavesInv, ← h, NatTrans.naturality_apply, c.leaves_leavesInv]
  rfl

/-- The input of the leaf `(α b, u)` is that of the leaf `(b, α̂⁻¹ u)`, as
`polin ∘ α̂ = polin'`. -/
theorem input_obj_eq (b : F'.Shape) (u : F.leaves.obj (c.shape.obj b)) :
    F.input.obj (F.leaf (c.shape.obj b) u) = F'.input.obj (F'.leaf b (c.leavesInv b u)) :=
  (congrArg (fun u => F.input.obj (F.leaf (c.shape.obj b) u)) (c.leaves_leavesInv b u)).symm.trans
    (Functor.congr_obj c.input_eq (F'.leaf b (c.leavesInv b u)))

private theorem map_liftTo_congr {C : Type u'''} [Category.{v'''} C] (G : F.leaves.Elements ⥤ C)
    {b b' : F.Shape} (β : b ⟶ b') {s s' : F.leaves.obj b} {t t' : F.leaves.obj b'} (hs : s = s')
    (ht : t = t') (h : F.leaves.map β s = t) (h' : F.leaves.map β s' = t') :
    G.map (F.liftTo β h) = eqToHom (by rw [hs]) ≫ G.map (F.liftTo β h') ≫ eqToHom (by rw [ht]) := by
  subst hs ht
  simp

/-- **`α̂` carries lifts to lifts**, so that the inputs of the lifts agree: the key step of the
proof of Lemma 5.9. -/
theorem input_map_liftTo {b b' : F'.Shape} (β : b ⟶ b') {u : F.leaves.obj (c.shape.obj b)}
    {t : F.leaves.obj (c.shape.obj b')} (h : F.leaves.map (c.shape.map β) u = t) :
    eqToHom (c.input_obj_eq b u) ≫ F'.input.map (F'.liftTo β (c.leaves_map_leavesInv β h)) =
      F.input.map (F.liftTo (c.shape.map β) h) ≫ eqToHom (c.input_obj_eq b' t) := by
  have e₁ : (leafMap c.shape c.leaves ⋙ F.input).obj (F'.leaf b (c.leavesInv b u)) =
      F.input.obj (F.leaf (c.shape.obj b) u) :=
    congrArg (fun u => F.input.obj (F.leaf (c.shape.obj b) u)) (c.leaves_leavesInv b u)
  have e₂ : (leafMap c.shape c.leaves ⋙ F.input).obj (F'.leaf b' (c.leavesInv b' t)) =
      F.input.obj (F.leaf (c.shape.obj b') t) :=
    congrArg (fun t => F.input.obj (F.leaf (c.shape.obj b') t)) (c.leaves_leavesInv b' t)
  have key : (leafMap c.shape c.leaves ⋙ F.input).map
      (F'.liftTo β (c.leaves_map_leavesInv β h)) =
      eqToHom e₁ ≫ F.input.map (F.liftTo (c.shape.map β) h) ≫ eqToHom e₂.symm :=
    map_liftTo_congr F.input (c.shape.map β) (c.leaves_leavesInv b u) (c.leaves_leavesInv b' t)
      ((NatTrans.naturality_apply c.leaves β (c.leavesInv b u)).symm.trans
        (congrArg (c.leaves.app b') (c.leaves_map_leavesInv β h))) h
  rw [Functor.congr_hom c.input_eq.symm, key]
  simp

/-- **The functor to the pullback is bijective on objects**, as `α̂` maps each fibre `Lf'_b`
bijectively onto `Lf_{α b}`. -/
theorem bijective_toPullback_obj : Function.Bijective (toPullback c.shape c.leaves).obj := by
  refine ⟨fun u u' h => ?_, fun P => ?_⟩
  · obtain @⟨b, s⟩ := u
    obtain @⟨b', s'⟩ := u'
    obtain rfl : b = b' := congrArg Pullback.shape h
    have hl : F.leaves.elementsMk (c.shape.obj b) (c.leaves.app b s) =
        F.leaves.elementsMk (c.shape.obj b) (c.leaves.app b s') :=
      congrArg Pullback.leaf h
    obtain rfl : s = s' := (c.bijective b).1 (eq_of_heq (Functor.Elements.mk.inj hl).2)
    rfl
  · obtain ⟨b', @⟨b, x⟩, e⟩ := P
    change c.shape.obj b' = b at e
    subst e
    obtain ⟨s, rfl⟩ := (c.bijective b').2 x
    exact ⟨F'.leaves.elementsMk b' s, rfl⟩

/-- `α β' = polsh(μ)` for a morphism `(β', μ)` of the pullback between images of leaves. -/
theorem toPullback_map_over {u u' : F'.leaves.Elements}
    (f : (toPullback c.shape c.leaves).obj u ⟶ (toPullback c.shape c.leaves).obj u') :
    c.shape.map (f.shape : u.obj ⟶ u'.obj) = f.leaf.hom :=
  eq_of_heq f.over

/-- **The functor to the pullback is fully faithful**: a morphism `(β', μ)` of the pullback from
the image of a leaf `(b, s)` has `μ = (α β')_{θ_b s}`, the image of the lift `β'_s`. -/
def fullyFaithfulToPullback : (toPullback c.shape c.leaves).FullyFaithful where
  preimage {u u'} f := Functor.Elements.homMk (f.shape : u.obj ⟶ u'.obj) ((c.bijective u'.obj).1
    ((NatTrans.naturality_apply c.leaves (f.shape : u.obj ⟶ u'.obj) u.val).trans
      ((congrArg (fun g => F.leaves.map g (c.leaves.app u.obj u.val))
        (c.toPullback_map_over f)).trans f.leaf.map_val)))
  map_preimage f := Pullback.Hom.ext rfl (Functor.Elements.hom_ext (c.toPullback_map_over f))
  preimage_map _ := Functor.Elements.hom_ext rfl

section Induced

variable {Y : Type u''} [Groupoid.{v''} Y] (p : Y ⥤ I)

/-- **The induced functor** `α_X : Ext_{F'}(X) → Ext_F(X)` (Paper I, Definition 5.8):
`(b', x) ↦ (α b', (x_{α̂⁻¹ u}, ω_{α̂⁻¹ u})_u)` and `(β', ξ) ↦ (α β', (ξ_{α̂⁻¹ u})_u)`. -/
noncomputable def induced : F'.Extension p ⥤ F.Extension p where
  obj e := ⟨c.shape.obj e.shape, fun u => e.obj (c.leavesInv e.shape u),
    fun u => eqToHom (c.input_obj_eq e.shape u) ≫ e.frame (c.leavesInv e.shape u)⟩
  map {e e'} f := ⟨c.shape.map f.shape,
    fun u t h => f.obj (c.leavesInv _ u) (c.leavesInv _ t) (c.leaves_map_leavesInv f.shape h),
    fun u t h => by
      dsimp only
      rw [Category.assoc, f.frame_comp, ← Category.assoc, ← Category.assoc,
        c.input_map_liftTo f.shape h, Category.assoc]⟩
  map_id e := Extension.Hom.ext (c.shape.map_id _) fun u => rfl
  map_comp f g := Extension.Hom.ext (c.shape.map_comp _ _) fun u => by
    simp only [Extension.comp_obj]
    exact Extension.Hom.comp_obj_congr f g (c.leaves_map_leavesInv f.shape rfl) _ _ _ _

/-- The natural isomorphism `a^out` of the induced functor over `J`. -/
noncomputable def inducedIso :
    Extension.proj F' p ≅ c.induced p ⋙ Extension.proj F p :=
  NatIso.ofComponents (fun e => c.output.app e.shape) fun f => c.output.hom.naturality f.shape

variable {Y' : Type u'''} [Groupoid.{v'''} Y'] {p' : Y' ⥤ I}

/-- **The induced functors commute with the extensions of every map `(G, a)` over `I`**
(Lemma 5.9, as functors). -/
theorem mapFunctor_comp_induced (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') :
    Extension.mapFunctor F' G a ⋙ c.induced p' =
      c.induced p ⋙ Extension.mapFunctor F G a := by
  refine Functor.hext (fun e => ?_) fun e e' ζ => ?_
  · obtain ⟨b, x, ω⟩ := e
    exact Extension.mk_eq_mk_of_frame fun u => (Category.assoc _ _ _).symm
  · obtain ⟨b, x, ω⟩ := e
    obtain ⟨b', x', ω'⟩ := e'
    refine Extension.Hom.heq_of_frame (funext fun u => (Category.assoc _ _ _).symm)
      (funext fun u => (Category.assoc _ _ _).symm) _ _ ?_ fun u => ?_
    · rfl
    · rfl

/-- **The natural isomorphisms of the two sides of Lemma 5.9 agree**: at `(b', x)`, both are
`a^out_{b'}`, as the extensions of maps lie over `J` with the identity natural isomorphism. -/
theorem inducedIso_app_mapFunctor (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') (e : F'.Extension p) :
    (c.inducedIso p').app ((Extension.mapFunctor F' G a).obj e) = (c.inducedIso p).app e :=
  rfl

end Induced

section Weights

variable {W : Type w'} [CommMonoid W] {Y : Type u''} [Groupoid.{v''} Y] (X : GroupoidOver I W Y)

/-- **The induced map `α_X : Ext_{F'}(X) → Ext_F(X)` over `J`**, with the natural isomorphism
`a^out` (Lemma 5.9). -/
noncomputable def inducedMap : MapOver (Extension.over F' X) (Extension.over F X) where
  functor := c.induced X.proj
  iso := c.inducedIso X.proj

/-- The induced map keeps weights and degrees, as `α̂` is bijective on each fibre. -/
theorem inducedMap_keeps : (c.inducedMap X).Keeps where
  weight e := Fintype.prod_equiv (c.fibreEquiv e.shape).symm
    (fun u => X.weight (e.obj (c.leavesInv e.shape u))) (fun s => X.weight (e.obj s))
    fun _ => rfl
  degree e := Fintype.sum_equiv (c.fibreEquiv e.shape).symm
    (fun u => X.degree (e.obj (c.leavesInv e.shape u))) (fun s => X.degree (e.obj s))
    fun _ => rfl

variable {Y' : Type u'''} [Groupoid.{v'''} Y'] {X' : GroupoidOver I W Y'}

/-- **Lemma 5.9**: `α_Y ∘ Ext_{F'}(G, a) = Ext_F(G, a) ∘ α_X` as maps over `J`, for every map
`(G, a) : X → Y` over `I`. -/
theorem map_comp_inducedMap (φ : MapOver X X') :
    (Extension.map F' φ).comp (c.inducedMap X') = (c.inducedMap X).comp (Extension.map F φ) :=
  MapOver.ext (show ((Extension.map F' φ).comp (c.inducedMap X')).functor =
      ((c.inducedMap X).comp (Extension.map F φ)).functor from
    c.mapFunctor_comp_induced X.proj φ.functor φ.iso.hom) fun e => by
    change (𝟙 _ ≫ c.output.hom.app e.shape ≫ 𝟙 _) ≫ _ = c.output.hom.app e.shape ≫ 𝟙 _ ≫ 𝟙 _
    erw [Extension.proj_map, Extension.eqToHom_shape, eqToHom_map, eqToHom_refl,
      Category.comp_id, Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]

end Weights

end CartesianMorphism

end GroupoidPolynomial

end Contraction
