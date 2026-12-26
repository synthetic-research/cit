import TranscendentalSyntaxMathlib.Algebra.FamilySeries

/-!
# Families indexed by finite types

Paper I (Structure) at main 0e8f3800, Definition 4.10(2) (STR-053), the groupoid of families
`Fam(Y)`, with families `(x_v)_{v ∈ V}` indexed by any finite type `V`, as the papers take them.
`Algebra/FamilySeries.lean` indexes them by `Fin m`; both give the same series.

* `IndexedFamily Y`: an index type `V`, in any universe, with a `Fintype` and a `DecidableEq`
  instance, and members `x_v`; a morphism `(φ, g)` is a bijection `φ` of the index types with
  morphisms `g_v : x_v → x'_{φ v}`; `IndexedFamily.groupoid`. The index types of one groupoid of
  families lie in one universe, which may be that of the positions of the members.
* `IndexedFamily.ofFinite`: the families indexed by `Fin m`, lifted to that universe, among them, a
  fully faithful (`ofFiniteFullyFaithful`), essentially surjective functor.
* `IndexedFamily.mapFunctor G`: the families of the images under a functor `G`, faithful, full or
  essentially surjective when `G` is.
* `IndexedFamily.valuesMap` and `valuesFunctor`: for a functor `G` to sets, the families
  `(s_v)_v` of values `s_v ∈ G(x_v)` of a family `(x_v)_v`, and the family
  `(G(g_{φ⁻¹(v')})(s_{φ⁻¹(v')}))_{v'}` that a morphism `(φ, g)` carries them to
  (`valuesMap_perm`, `valuesMap_eq_iff`), a functor to sets (`valuesMap_id`,
  `valuesMap_comp`).
* `ValuedGroupoid.indexedFamilies`: weights and values multiplied, degrees added;
  `FiniteInEachDegree.indexedFamilies` and `seriesExp_series_indexedFamilies` (Lemma 4.8(1)): if `X`
  has degrees at least `1` and is finite in each degree, so is the groupoid of its indexed
  families, and with finite hom-sets in characteristic `0`, `e^{μ(X)}` is its series.

The package declarations used are `ValuedGroupoid` with `series`, `FiniteInEachDegree`, `Keeps`,
`finiteInEachDegree_iff` and `series_eq_of_fullyFaithful`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), `FiniteFamily` with its groupoid,
`ValuedGroupoid.families`, `ValuedGroupoid.FiniteInEachDegree.families` and
`ValuedGroupoid.seriesExp_series` (`TranscendentalSyntaxMathlib/Algebra/FamilySeries.lean`), and
`seriesExp` (`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w

/-- A finite family of objects of `Y`, indexed by a finite type in the universe `w`. -/
structure IndexedFamily (Y : Type u) where
  /-- The index type. -/
  Index : Type w
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  /-- The members. -/
  member : Index → Y

attribute [instance] IndexedFamily.fintype IndexedFamily.decEq

namespace IndexedFamily

variable {Y : Type u} [Groupoid.{v} Y]

/-- A morphism of families: a bijection of the index types and a morphism of `Y` at each member. -/
structure Hom (F F' : IndexedFamily.{u, w} Y) where
  /-- The bijection of the indices. -/
  perm : F.Index ≃ F'.Index
  /-- The morphism at each member. -/
  map (i : F.Index) : F.member i ⟶ F'.member (perm i)

namespace Hom

variable {F F' F'' : IndexedFamily.{u, w} Y}

theorem ext' {f g : Hom F F'} (hp : f.perm = g.perm)
    (hm : ∀ i, f.map i = g.map i ≫ eqToHom (by rw [hp])) : f = g := by
  obtain ⟨p, m⟩ := f
  obtain ⟨q, n⟩ := g
  cases hp
  simp only [eqToHom_refl, Category.comp_id] at hm
  congr
  funext i
  exact hm i

/-- A morphism of a family followed by the inverse of its morphism at an equal index. -/
theorem map_comp_inv (f : Hom F F') {i i' : F.Index} (h : i = i') :
    f.map i ≫ eqToHom (by rw [h]) ≫ CategoryTheory.inv (f.map i') = eqToHom (by rw [h]) := by
  subst h
  simp

/-- The identity of a family. -/
def id (F : IndexedFamily Y) : Hom F F := ⟨Equiv.refl _, fun _ => 𝟙 _⟩

/-- The composite of two morphisms of families. -/
def comp (f : Hom F F') (g : Hom F' F'') : Hom F F'' :=
  ⟨f.perm.trans g.perm, fun i => f.map i ≫ g.map (f.perm i)⟩

/-- The inverse of a morphism of families. -/
noncomputable def inv (f : Hom F F') : Hom F' F :=
  ⟨f.perm.symm, fun j => eqToHom (congrArg F'.member (f.perm.apply_symm_apply j).symm) ≫
    CategoryTheory.inv (f.map (f.perm.symm j))⟩

end Hom

/-- **The groupoid of families** `Fam(Y)` (Paper I, Definition 4.10(2)), with the families indexed
by finite types. -/
noncomputable instance groupoid : Groupoid (IndexedFamily.{u, w} Y) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext' rfl fun i => by simp [Hom.comp, Hom.id]
  comp_id f := Hom.ext' rfl fun i => by simp [Hom.comp, Hom.id]
  assoc f g h := Hom.ext' rfl fun i => by simp [Hom.comp]
  inv := Hom.inv
  inv_comp f := Hom.ext' (Equiv.symm_trans_self _) fun j => by
    simp [Hom.comp, Hom.inv, Hom.id]
  comp_inv f := Hom.ext' (Equiv.self_trans_symm _) fun i => by
    simp only [Hom.comp, Hom.inv, Hom.id]
    exact (Hom.map_comp_inv f (f.perm.symm_apply_apply i).symm).trans (Category.id_comp _).symm

theorem id_perm (F : IndexedFamily Y) : Hom.perm (𝟙 F) = Equiv.refl _ := rfl

theorem id_map (F : IndexedFamily Y) (i : F.Index) : Hom.map (𝟙 F) i = 𝟙 _ := rfl

theorem comp_perm {F F' F'' : IndexedFamily Y} (f : F ⟶ F') (g : F' ⟶ F'') :
    Hom.perm (f ≫ g) = f.perm.trans g.perm := rfl

theorem comp_map {F F' F'' : IndexedFamily Y} (f : F ⟶ F') (g : F' ⟶ F'') (i : F.Index) :
    Hom.map (f ≫ g) i = f.map i ≫ g.map (f.perm i) := rfl

/-- A morphism of families is a bijection of the indices with a morphism at each member. -/
def homEquiv (F F' : IndexedFamily Y) :
    (F ⟶ F') ≃ Σ σ : F.Index ≃ F'.Index, ∀ i, F.member i ⟶ F'.member (σ i) where
  toFun f := ⟨f.perm, f.map⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [∀ y y' : Y, Finite (y ⟶ y')] (F F' : IndexedFamily Y) : Finite (F ⟶ F') :=
  Finite.of_equiv _ (homEquiv F F').symm

/-- The families indexed by `Fin m`, lifted to the universe `w`, among the families indexed by
finite types. -/
def ofFinite : FiniteFamily Y ⥤ IndexedFamily.{u, w} Y where
  obj F := ⟨ULift.{w} (Fin F.size), fun i => F.member i.down⟩
  map f := ⟨Equiv.ulift.trans (f.perm.trans Equiv.ulift.symm), fun i => f.map i.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families indexed by `Fin m` are a full subgroupoid. -/
def ofFiniteFullyFaithful : (ofFinite.{u, v, w} (Y := Y)).FullyFaithful where
  preimage g := ⟨Equiv.ulift.symm.trans (g.perm.trans Equiv.ulift), fun i => g.map ⟨i⟩⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Every family is isomorphic to one indexed by `Fin m`. -/
instance : (ofFinite.{u, v, w} (Y := Y)).EssSurj where
  mem_essImage F :=
    ⟨⟨Fintype.card F.Index, fun i => F.member ((Fintype.equivFin F.Index).symm i)⟩,
      ⟨(Groupoid.isoEquivHom _ _).symm
        (⟨Equiv.ulift.trans (Fintype.equivFin F.Index).symm, fun _ => 𝟙 _⟩ : Hom _ F)⟩⟩

/-! ## Families of images -/

section MapFunctor

universe u' v'

variable {Y' : Type u'} [Groupoid.{v'} Y'] (G : Y ⥤ Y')

/-- **The families of images** under a functor `G`: `(x_v)_v ↦ (G x_v)_v` and
`(φ, g) ↦ (φ, (G g_v)_v)`. -/
abbrev mapFunctor : IndexedFamily.{u, w} Y ⥤ IndexedFamily.{u', w} Y' where
  obj F := ⟨F.Index, fun i => G.obj (F.member i)⟩
  map f := ⟨f.perm, fun i => G.map (f.map i)⟩
  map_id F := Hom.ext' rfl fun i => by
    show G.map (𝟙 (F.member i)) = 𝟙 _ ≫ 𝟙 _
    rw [G.map_id, Category.comp_id]
  map_comp f g := Hom.ext' rfl fun i => by
    show G.map (f.map i ≫ g.map (f.perm i)) = (G.map (f.map i) ≫ G.map (g.map (f.perm i))) ≫ 𝟙 _
    rw [G.map_comp, Category.comp_id]

instance [G.Faithful] : (mapFunctor G).Faithful where
  map_injective {F F'} {f g} h := by
    obtain ⟨p, m⟩ := f
    obtain ⟨q, n⟩ := g
    obtain ⟨rfl, hm⟩ := Hom.mk.inj h
    exact congrArg (Hom.mk p) (funext fun i => G.map_injective (congrFun (eq_of_heq hm) i))

instance [G.Full] : (mapFunctor G).Full where
  map_surjective {F F'} f := ⟨⟨f.perm, fun i => G.preimage (f.map i)⟩, Hom.ext' rfl fun i => by
    show G.map (G.preimage (f.map i)) = f.map i ≫ 𝟙 _
    rw [G.map_preimage, Category.comp_id]⟩

instance [G.EssSurj] : (mapFunctor G).EssSurj where
  mem_essImage F' :=
    let F : IndexedFamily Y := ⟨F'.Index, fun i => G.objPreimage (F'.member i)⟩
    ⟨F, ⟨(Groupoid.isoEquivHom ((mapFunctor G).obj F) F').symm
      ⟨Equiv.refl _, fun i => (G.objObjPreimageIso (F'.member i)).hom⟩⟩⟩

end MapFunctor

/-! ## Families of values -/

section Values

universe w'

variable (G : Y ⥤ Type w') {F F' F'' : IndexedFamily.{u, w} Y}

/-- The family of values `(G(g_{φ⁻¹(v')})(s_{φ⁻¹(v')}))_{v'}` that a morphism `(φ, g)` of families
carries a family of values `(s_v)_v` to. -/
noncomputable def valuesMap (f : F ⟶ F') (s : ∀ v, G.obj (F.member v)) :
    ∀ v', G.obj (F'.member v') :=
  fun v' => G.map (f.map (f.perm.symm v') ≫
    eqToHom (congrArg F'.member (f.perm.apply_symm_apply v'))) (s (f.perm.symm v'))

/-- A morphism `(φ, g)` carries the value at `v` to `G(g_v)` of it, at `φ(v)`. -/
theorem valuesMap_perm (f : F ⟶ F') (s : ∀ v, G.obj (F.member v)) (v : F.Index) :
    valuesMap G f s (f.perm v) = G.map (f.map v) (s v) := by
  have key : ∀ w (hw : w = v), G.map (f.map w ≫ eqToHom (congrArg F'.member (congrArg f.perm hw)))
      (s w) = G.map (f.map v) (s v) := by
    rintro w rfl
    simp
  exact key _ (f.perm.symm_apply_apply v)

theorem valuesMap_eq_iff {f : F ⟶ F'} {s : ∀ v, G.obj (F.member v)}
    {s' : ∀ v', G.obj (F'.member v')} :
    valuesMap G f s = s' ↔ ∀ v, G.map (f.map v) (s v) = s' (f.perm v) := by
  constructor
  · rintro rfl v
    exact (valuesMap_perm G f s v).symm
  · intro h
    funext v'
    obtain ⟨v, rfl⟩ := f.perm.surjective v'
    rw [valuesMap_perm, h]

theorem valuesMap_id (s : ∀ v, G.obj (F.member v)) : valuesMap G (𝟙 F) s = s :=
  (valuesMap_eq_iff G).2 fun v => Functor.map_id_apply G (F.member v) (s v)

theorem valuesMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (s : ∀ v, G.obj (F.member v)) :
    valuesMap G (f ≫ g) s = valuesMap G g (valuesMap G f s) :=
  (valuesMap_eq_iff G).2 fun v => by
    show G.map (f.map v ≫ g.map (f.perm v)) (s v) =
      valuesMap G g (valuesMap G f s) (g.perm (f.perm v))
    rw [valuesMap_perm, valuesMap_perm, Functor.map_comp_apply]

/-- **The families of values** of a functor `G` to sets: a family `(x_v)_v` goes to the families
`(s_v)_v` with `s_v ∈ G(x_v)`, and a morphism `(φ, g)` to `valuesMap`, with `valuesMap_id` and
`valuesMap_comp` as its laws. -/
noncomputable def valuesFunctor : IndexedFamily.{u, w} Y ⥤ Type (max w w') where
  obj F := ∀ v, G.obj (F.member v)
  map f := ↾(valuesMap G f)
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => valuesMap_id G s
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => valuesMap_comp G f g s

end Values

end IndexedFamily

namespace ValuedGroupoid

variable {k M : Type*} {Y : Type u} [Groupoid.{v} Y]

section Families

variable [CommMonoid k] [CommMonoid M] (X : ValuedGroupoid k M Y)

/-- **The valued groupoid of indexed families**: a family has the product of the weights, the sum
of the degrees and the product of the values of its members. -/
def indexedFamilies : ValuedGroupoid k M (IndexedFamily Y) where
  weight F := ∏ i, X.weight (F.member i)
  degree F := ∑ i, X.degree (F.member i)
  value F := ∏ i, X.value (F.member i)
  weight_eq_of_hom f :=
    (Fintype.prod_equiv f.perm _ _ fun i => (X.weight_eq_of_hom (f.map i)).symm).symm
  degree_eq_of_hom f :=
    (Fintype.sum_equiv f.perm _ _ fun i => (X.degree_eq_of_hom (f.map i)).symm).symm
  value_eq_of_hom f :=
    (Fintype.prod_equiv f.perm _ _ fun i => (X.value_eq_of_hom (f.map i)).symm).symm

theorem indexedFamilies_weight (F : IndexedFamily Y) :
    X.indexedFamilies.weight F = ∏ i, X.weight (F.member i) := rfl

theorem indexedFamilies_degree (F : IndexedFamily Y) :
    X.indexedFamilies.degree F = ∑ i, X.degree (F.member i) := rfl

theorem indexedFamilies_value (F : IndexedFamily Y) :
    X.indexedFamilies.value F = ∏ i, X.value (F.member i) := rfl

/-- The families indexed by `Fin m` keep weights, degrees and values. -/
theorem keeps_ofFinite : Keeps X.families X.indexedFamilies IndexedFamily.ofFinite.{u, v, w} :=
  ⟨fun F => Fintype.prod_equiv Equiv.ulift (fun i => X.weight (F.member i.down))
      (fun i => X.weight (F.member i)) fun _ => rfl,
    fun F => Fintype.sum_equiv Equiv.ulift (fun i => X.degree (F.member i.down))
      (fun i => X.degree (F.member i)) fun _ => rfl,
    fun F => Fintype.prod_equiv Equiv.ulift (fun i => X.value (F.member i.down))
      (fun i => X.value (F.member i)) fun _ => rfl⟩

end Families

/-- With degrees at least `1`, if `X` is finite in each degree, so is the groupoid of its indexed
families. -/
theorem FiniteInEachDegree.indexedFamilies [Field k] [CommMonoid M] (X : ValuedGroupoid k M Y)
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    X.indexedFamilies.FiniteInEachDegree :=
  (finiteInEachDegree_iff (X.keeps_ofFinite).degree IndexedFamily.ofFiniteFullyFaithful).2
    (FiniteInEachDegree.families X hn hX)

/-- **Lemma 4.8(1)** for indexed families: for `X` with finite hom-sets and degrees at least `1`,
finite in each degree, with weights in a field of characteristic `0`, `e^{μ(X)}` is the series of
the groupoid of its families indexed by finite types. -/
theorem seriesExp_series_indexedFamilies [Field k] [CharZero k] [CommMonoid M]
    (X : ValuedGroupoid k M Y) [∀ y y' : Y, Finite (y ⟶ y')] (hn : ∀ y, 1 ≤ X.degree y)
    (hX : X.FiniteInEachDegree) : seriesExp X.series = X.indexedFamilies.series := by
  rw [X.seriesExp_series hn hX]
  exact (series_eq_of_fullyFaithful X.keeps_ofFinite IndexedFamily.ofFiniteFullyFaithful).symm

end ValuedGroupoid

end Contraction
