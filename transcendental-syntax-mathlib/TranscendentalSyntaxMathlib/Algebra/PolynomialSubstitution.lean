import TranscendentalSyntaxMathlib.Algebra.PolynomialExtensions

/-!
# The substitution of polynomials

Paper I (Structure) at main 67ceca11, Definition 5.6 (STR-090) and Lemma 5.7 (STR-091), for a
polynomial `F` from `I` to `J` and a polynomial `F'` from `J` to `J'`
(`Algebra/GroupoidPolynomials.lean`), and every groupoid `X` over `I`, given by its functor
`p : X ⥤ I`.

* `subst F' F`: the substitution `F' ∘ F`. Its shapes are the objects `(b', b, ψ)` of
  `M = Ext_{F'}(Sh)`, with `Sh` over `J` by `polout`: a shape `b'` of `F'` with a shape `b_v` of `F`
  and an isomorphism `ψ_v : polin'(v) → polout(b_v)` at each leaf `v` of `b'`. Its leaves over
  `(b', b, ψ)` are the pairs `(v, u)` of a leaf `v` of `b'` and a leaf `u` of `b_v`, and a morphism
  `ζ = (β', β)` of `M` moves `(v, u)` to `(β'_* v, (β_v)_* u)` (`substLeaves`). Its input is
  `polin(u)` at `(v, u)` and `polin((β_v)_u)` at the lift of `ζ` there (`substLeaf`), and its output
  is `polout'(b')`, `polout'(β')`.
* `substExt F' F p`: the functor `Ext_{F' ∘ F}(X) → Ext_{F'}(Ext_F(X))` of Lemma 5.7,
  `((b', b, ψ), (x_{(v,u)}, ω_{(v,u)})_{(v,u)}) ↦ (b', ((b_v, (x_{(v,u)}, ω_{(v,u)})_u), ψ_v)_v)`
  and `((β', β), ξ) ↦ (β', ((β_v, (ξ_{(v,u)})_u))_v)`; `substExtInv F' F p`, its inverse. Both
  composites are the identity functors (`substExt_comp_substExtInv`, `substExtInv_comp_substExt`),
  so it is an isomorphism of groupoids; it lies over `J'` with the identity natural isomorphism
  (`substExt_comp_proj`); and it commutes with the extensions of every map `(G, a)` over `I`
  (`mapFunctor_comp_substExt`). Every natural isomorphism over `J'` involved is the identity, so
  these equalities of functors are Lemma 5.7 for groupoids over `I` without weights.
* With weights in a commutative monoid, for a groupoid `X` over `I` with weights and degrees
  (`GroupoidOver`): `substMapOver F' F X`, the isomorphism as a map over `J'` with the identity
  natural isomorphism, and `substMapOverInv F' F X`, its inverse as a map over `J'`
  (`substMapOver_comp_inv`, `substMapOverInv_comp`); both keep weights and degrees
  (`substMapOver_keeps`, `substMapOverInv_keeps`), since a product over the pairs `(v, u)` is a
  product over `v` of products over `u`; and the isomorphism commutes with the extensions of every
  map over `I`, as maps over `J'` (`map_comp_substMapOver`).

Every statement is an equality, of functors or of maps over `J'`: the two sides of Lemma 5.7 consist
of the same data, so Lean checks the composites by `rfl`.

The package declarations used are `GroupoidPolynomial` with `leaf`, `liftTo` and `eq_of_map_id`
(`Algebra/GroupoidPolynomials.lean`); `Extension` and `Extension.Hom`, with `Extension.Hom.ext`,
`Extension.Hom.comp_obj_congr`, `Extension.Hom.heq_of_frame`, `Extension.id_obj`,
`Extension.comp_obj`, `Extension.mk_eq_mk_of_frame`, `Extension.proj`, `Extension.mapFunctor`,
`Extension.over` and `Extension.map` (`Algebra/PolynomialExtensions.lean`); and `GroupoidOver`,
`MapOver`, `MapOver.id`, `MapOver.comp`, `MapOver.ext` and `MapOver.Keeps`
(`Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u₃ v₃ u' v' w' u'' v'' u''' v''' w''

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  {J' : Type u₃} [Groupoid.{v₃} J']

namespace Extension

variable {F : GroupoidPolynomial.{u, v, w} I J} {Y : Type u''} [Groupoid.{v''} Y] {p : Y ⥤ I}

/-- Two morphisms of an extension are equal when their morphisms of shapes are and their
morphisms at the leaves agree, at every pair `(s, t)` with `t = β_* s`. -/
theorem Hom.ext' {e e' : F.Extension p} {f g : e ⟶ e'} (h : f.shape = g.shape)
    (h' : ∀ s t (hg : F.leaves.map g.shape s = t), f.obj s t (h ▸ hg) = g.obj s t hg) :
    f = g :=
  Hom.ext h fun s => h' s _ _

end Extension

section Substitution

variable (F' : GroupoidPolynomial.{u', v', w'} J J') (F : GroupoidPolynomial.{u, v, w} I J)

/-- **The leaves of the substitution** `F' ∘ F` (Paper I, Definition 5.6): over a shape
`(b', b, ψ)`, the pairs `(v, u)` of a leaf `v` of `b'` and a leaf `u` of `b_v`; a morphism
`ζ = (β', β)` moves `(v, u)` to `(β'_* v, (β_v)_* u)`. -/
def substLeaves : F'.Extension F.output ⥤ Type (max w' w) where
  obj e := Σ s : F'.leaves.obj e.shape, F.leaves.obj (e.obj s)
  map {e e'} ζ := ↾fun x => ⟨F'.leaves.map ζ.shape x.1, F.leaves.map (ζ.obj x.1 _ rfl) x.2⟩
  map_id e := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨s, r⟩ := x
    have h : F'.leaves.map (𝟙 e : e ⟶ e).shape s = s := by simp
    change (⟨F'.leaves.map (𝟙 e : e ⟶ e).shape s,
      F.leaves.map ((𝟙 e : e ⟶ e).obj s _ rfl) r⟩ : Σ s, F.leaves.obj (e.obj s)) = ⟨s, r⟩
    have key : ∀ t (ht : F'.leaves.map (𝟙 e : e ⟶ e).shape s = t),
        (⟨t, F.leaves.map ((𝟙 e : e ⟶ e).obj s t ht) r⟩ : Σ s, F.leaves.obj (e.obj s)) =
          ⟨F'.leaves.map (𝟙 e : e ⟶ e).shape s, F.leaves.map ((𝟙 e : e ⟶ e).obj s _ rfl) r⟩ := by
      rintro t rfl
      rfl
    rw [← key s h, Extension.id_obj]
    simp
  map_comp {e e' e''} ζ ζ' := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨s, r⟩ := x
    change (⟨F'.leaves.map (ζ ≫ ζ').shape s, F.leaves.map ((ζ ≫ ζ').obj s _ rfl) r⟩ :
        Σ s, F.leaves.obj (e''.obj s)) =
      ⟨F'.leaves.map ζ'.shape (F'.leaves.map ζ.shape s),
        F.leaves.map (ζ'.obj (F'.leaves.map ζ.shape s) _ rfl) (F.leaves.map (ζ.obj s _ rfl) r)⟩
    rw [Extension.comp_obj, Functor.map_comp_apply]
    generalize_proofs h₁
    revert h₁
    generalize F'.leaves.map (ζ ≫ ζ').shape s = t
    rintro rfl
    rfl

theorem substLeaves_map_fst {e e' : F'.Extension F.output} (ζ : e ⟶ e')
    (x : (substLeaves F' F).obj e) :
    ((substLeaves F' F).map ζ x).1 = F'.leaves.map ζ.shape x.1 := rfl

theorem substLeaves_map_snd {e e' : F'.Extension F.output} (ζ : e ⟶ e')
    {x : (substLeaves F' F).obj e} {y : (substLeaves F' F).obj e'}
    (h : (substLeaves F' F).map ζ x = y) :
    F.leaves.map (ζ.obj x.1 y.1 (congrArg Sigma.fst h)) x.2 = y.2 := by
  subst h
  rfl

theorem substLeaves_map_mk {e e' : F'.Extension F.output} (ζ : e ⟶ e') {s t}
    {r : F.leaves.obj (e.obj s)} {r' : F.leaves.obj (e'.obj t)}
    (h : F'.leaves.map ζ.shape s = t) (h' : F.leaves.map (ζ.obj s t h) r = r') :
    (substLeaves F' F).map ζ ⟨s, r⟩ = ⟨t, r'⟩ := by
  subst h
  subst h'
  rfl

/-- The leaf `u` of `b_v` of a leaf `((b', b, ψ), v, u)` of the substitution, and the lift of
`β_v` at `u` of the lift of `ζ = (β', β)` at `(v, u)`. -/
def substLeaf : (substLeaves F' F).Elements ⥤ F.leaves.Elements where
  obj x := F.leaf (x.obj.obj x.val.1) x.val.2
  map {x y} f := F.liftTo (f.hom.obj x.val.1 y.val.1 (congrArg Sigma.fst f.map_val))
    (substLeaves_map_snd F' F f.hom f.map_val)
  map_id x := Functor.Elements.hom_ext (by simp [Extension.id_obj])
  map_comp {x y z} f g := Functor.Elements.hom_ext
    (Extension.Hom.comp_obj_congr f.hom g.hom (congrArg Sigma.fst f.map_val) _ _ _ _)

/-- **The substitution `F' ∘ F`** (Paper I, Definition 5.6): the shapes `(b', b, ψ)` of
`Ext_{F'}(Sh)`, the leaves `(v, u)`, the input `polin(u)`, `polin((β_v)_u)` and the output
`polout'(b')`, `polout'(β')`. -/
def subst : GroupoidPolynomial.{max u' w' u v₂, max v' w' v, max w' w} I J' where
  Shape := F'.Extension F.output
  leaves := substLeaves F' F
  fintype e := inferInstanceAs (Fintype (Σ s : F'.leaves.obj e.shape, F.leaves.obj (e.obj s)))
  input := substLeaf F' F ⋙ F.input
  output := Extension.proj F' F.output

section Composition

variable {Y : Type u''} [Groupoid.{v''} Y] (p : Y ⥤ I)

/-- **The functor `Ext_{F' ∘ F}(X) → Ext_{F'}(Ext_F(X))` of Lemma 5.7**:
`((b', b, ψ), (x_{(v,u)}, ω_{(v,u)})_{(v,u)}) ↦ (b', ((b_v, (x_{(v,u)}, ω_{(v,u)})_u), ψ_v)_v)` and
`((β', β), ξ) ↦ (β', ((β_v, (ξ_{(v,u)})_u))_v)`. -/
def substExt : (subst F' F).Extension p ⥤ F'.Extension (Extension.proj F p) where
  obj e := ⟨e.shape.shape, fun s => ⟨e.shape.obj s, fun r => e.obj ⟨s, r⟩, fun r => e.frame ⟨s, r⟩⟩,
    fun s => e.shape.frame s⟩
  map {e e'} ζ := ⟨ζ.shape.shape, fun s t h => ⟨ζ.shape.obj s t h,
      fun r r' h' => ζ.obj ⟨s, r⟩ ⟨t, r'⟩ (substLeaves_map_mk F' F ζ.shape h h'),
      fun r r' h' => ζ.frame_comp ⟨s, r⟩ ⟨t, r'⟩ _⟩,
    fun s t h => ζ.shape.frame_comp s t h⟩
  map_id e := Extension.Hom.ext' rfl fun s t h => by
    obtain rfl : s = t := F'.eq_of_map_id h
    refine Extension.Hom.ext' rfl fun r r' h' => ?_
    obtain rfl : r = r' := F.eq_of_map_id h'
    rfl
  map_comp ζ ζ' := rfl

/-- The shape `(b', b, ψ)` of the substitution read from an object of `Ext_{F'}(Ext_F(X))`. -/
def substShapeOf (T : F'.Extension (Extension.proj F p)) : (subst F' F).Shape :=
  ⟨T.shape, fun s => (T.obj s).shape, fun s => T.frame s⟩

/-- The morphism of shapes of the substitution read from a morphism of `Ext_{F'}(Ext_F(X))`. -/
def substShapeHom {T T' : F'.Extension (Extension.proj F p)} (k : T ⟶ T') :
    substShapeOf F' F p T ⟶ substShapeOf F' F p T' :=
  ⟨k.shape, fun s t h => (k.obj s t h).shape, fun s t h => k.frame_comp s t h⟩

theorem substShapeHom_id (T : F'.Extension (Extension.proj F p)) :
    substShapeHom F' F p (𝟙 T) = 𝟙 _ :=
  Extension.Hom.ext' rfl fun s t h => by
    obtain rfl : s = t := F'.eq_of_map_id h
    rfl

/-- **The inverse functor `Ext_{F'}(Ext_F(X)) → Ext_{F' ∘ F}(X)`** of Lemma 5.7. -/
def substExtInv : F'.Extension (Extension.proj F p) ⥤ (subst F' F).Extension p where
  obj T := ⟨substShapeOf F' F p T, fun x => (T.obj x.1).obj x.2, fun x => (T.obj x.1).frame x.2⟩
  map {T T'} k := ⟨substShapeHom F' F p k,
    fun x y h => (k.obj x.1 y.1 (congrArg Sigma.fst h)).obj x.2 y.2
      (substLeaves_map_snd F' F (substShapeHom F' F p k) h),
    fun x y h => (k.obj x.1 y.1 _).frame_comp x.2 y.2 _⟩
  map_id T := Extension.Hom.ext' (substShapeHom_id F' F p T) fun x y h => by
    obtain rfl : x = y := (subst F' F).eq_of_map_id h
    rfl
  map_comp k k' := rfl

/-- **Lemma 5.7: the functor is an isomorphism of groupoids**, one composite. -/
theorem substExt_comp_substExtInv : substExt F' F p ⋙ substExtInv F' F p = 𝟭 _ := rfl

/-- **Lemma 5.7: the functor is an isomorphism of groupoids**, the other composite. -/
theorem substExtInv_comp_substExt : substExtInv F' F p ⋙ substExt F' F p = 𝟭 _ := rfl

/-- **Lemma 5.7: the isomorphism lies over `J'`**, with the identity natural isomorphism. -/
theorem substExt_comp_proj :
    substExt F' F p ⋙ Extension.proj F' (Extension.proj F p) = Extension.proj (subst F' F) p :=
  rfl

variable {Y' : Type u'''} [Groupoid.{v'''} Y'] {p' : Y' ⥤ I}

/-- **Lemma 5.7: the isomorphism commutes with the extensions of every map `(G, a)` over `I`**:
`Ext_{F' ∘ F}(G, a)` followed by it is it followed by `Ext_{F'}(Ext_F(G, a))`. -/
theorem mapFunctor_comp_substExt (G : Y ⥤ Y') (a : p ⟶ G ⋙ p') :
    Extension.mapFunctor (subst F' F) G a ⋙ substExt F' F p' =
      substExt F' F p ⋙ Extension.mapFunctor (p' := Extension.proj F p') F'
        (Extension.mapFunctor F G a) (𝟙 (Extension.proj F p)) := by
  refine Functor.hext (fun e => ?_) fun e e' ζ => ?_
  · obtain ⟨b, x, ω⟩ := e
    exact Extension.mk_eq_mk_of_frame (F := F') (p := Extension.proj F p') fun s =>
      (Category.comp_id _).symm
  · obtain ⟨b, x, ω⟩ := e
    obtain ⟨b', x', ω'⟩ := e'
    refine Extension.Hom.heq_of_frame (F := F') (p := Extension.proj F p')
      (funext fun s => (Category.comp_id _).symm) (funext fun s => (Category.comp_id _).symm) _ _
      ?_ fun s => ?_
    · rfl
    · rfl

end Composition

section Weights

variable {W : Type w''} [CommMonoid W] {Y : Type u''} [Groupoid.{v''} Y] (X : GroupoidOver I W Y)

/-- **Lemma 5.7 with weights**: the isomorphism `Ext_{F' ∘ F}(X) → Ext_{F'}(Ext_F(X))` as a map
over `J'`, with the identity natural isomorphism. -/
def substMapOver :
    MapOver (Extension.over (subst F' F) X) (Extension.over F' (Extension.over F X)) where
  functor := substExt F' F X.proj
  iso := Iso.refl _

/-- Its inverse, a map over `J'` with the identity natural isomorphism. -/
def substMapOverInv :
    MapOver (Extension.over F' (Extension.over F X)) (Extension.over (subst F' F) X) where
  functor := substExtInv F' F X.proj
  iso := Iso.refl _

/-- The isomorphism keeps weights and degrees: a product over the pairs `(v, u)` is a product over
`v` of products over `u`. -/
theorem substMapOver_keeps : (substMapOver F' F X).Keeps where
  weight e := (Fintype.prod_sigma fun x => X.weight (e.obj x)).symm
  degree e := (Fintype.sum_sigma fun x => X.degree (e.obj x)).symm

/-- Its inverse keeps weights and degrees. -/
theorem substMapOverInv_keeps : (substMapOverInv F' F X).Keeps where
  weight T := Fintype.prod_sigma' fun (s : F'.leaves.obj T.shape)
    (r : F.leaves.obj (T.obj s).shape) => X.weight ((T.obj s).obj r)
  degree T := Fintype.sum_sigma' fun (s : F'.leaves.obj T.shape)
    (r : F.leaves.obj (T.obj s).shape) => X.degree ((T.obj s).obj r)

/-- The two maps over `J'` are inverse: one composite. -/
theorem substMapOver_comp_inv :
    (substMapOver F' F X).comp (substMapOverInv F' F X) = MapOver.id _ :=
  MapOver.ext rfl fun e => by
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ _ = 𝟙 _
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      Category.id_comp]

/-- The two maps over `J'` are inverse: the other composite. -/
theorem substMapOverInv_comp :
    (substMapOverInv F' F X).comp (substMapOver F' F X) = MapOver.id _ :=
  MapOver.ext rfl fun e => by
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ _ = 𝟙 _
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      Category.id_comp]

variable {Y' : Type u'''} [Groupoid.{v'''} Y'] {X' : GroupoidOver I W Y'}

/-- **Lemma 5.7 with weights: the isomorphism commutes with the extensions of every map over
`I`**, as maps over `J'`. -/
theorem map_comp_substMapOver (φ : MapOver X X') :
    (Extension.map (subst F' F) φ).comp (substMapOver F' F X') =
      (substMapOver F' F X).comp (Extension.map F' (Extension.map F φ)) :=
  MapOver.ext (show ((Extension.map (subst F' F) φ).comp (substMapOver F' F X')).functor =
      ((substMapOver F' F X).comp (Extension.map F' (Extension.map F φ))).functor from
    mapFunctor_comp_substExt F' F X.proj φ.functor φ.iso.hom) fun e => by
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    erw [eqToHom_map, eqToHom_refl, Category.comp_id, Category.id_comp, Category.id_comp]

end Weights

end Substitution

end GroupoidPolynomial

end Contraction
