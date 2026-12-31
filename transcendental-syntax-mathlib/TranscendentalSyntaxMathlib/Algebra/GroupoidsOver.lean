import Mathlib.Basic.Finite.Defs
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-!
# Groupoids over a groupoid

The groupoids over a groupoid `B`, the maps over `B` between them, and the maps that keep weights
and degrees: for `B` the groupoid `R_k` of the configurations of a contraction system, the
paragraph "The groupoid of configurations" after Definition 4.4 of Paper I (Structure) at main
6645cdbf (STR-047), and Section 4.3 of Paper II (Algebra) at main 6645cdbf. Paper I gives the
weights in `[0, ∞]`, Paper II in the field; here they lie in any type `W`.

* `GroupoidOver B W Y`: a groupoid `Y` with a functor `p : Y ⥤ B`, a weight `w(y) ∈ W` and a degree
  `n(y) ∈ ℕ` at each object, equal on isomorphic objects. The papers also ask for finite hom-sets;
  here the results that need them take `[∀ y y', Finite (y ⟶ y')]`.
* `GroupoidOver.Bundled B W`: the papers' groupoid over `B`, with its objects and the finiteness
  of its hom-sets bundled.
* `GroupoidOver.baseChange`, `GroupoidOver.Bundled.baseChange`: the base change along a functor
  `F : B ⥤ B'` and a map of weights `φ : W → W'`, the same groupoid over `B'` through `F`, with
  the weights `φ(w(y))` and the same degrees.
* `MapOver X X'`: a map `(G, a)` over `B`, a functor `G` with a natural isomorphism `a : p ⇒ p' G`;
  `MapOver.Keeps`: it keeps weights and degrees.
* `MapOver.id`, `MapOver.comp`: maps over `B` compose by `(G', a')(G, a) := (G'G, (a'_{Gy} a_y)_y)`,
  associatively and with the identities as units (`MapOver.comp_assoc`, `MapOver.id_comp`,
  `MapOver.comp_id`); `MapOver.IsoOverBy`, `MapOver.IsoOver`: two maps are isomorphic over `B`
  when a natural isomorphism `β : G ≅ G'` has `p'(β_y) a_y = a'_y` for every `y`.
* `MapOver.quasiInverse`, `MapOver.exists_quasiInverse`: an equivalence over `B`, a map over `B`
  whose functor is an equivalence, has a map over `B` back whose composites with it are isomorphic
  over `B` to the identities; `MapOver.isEquivalence_of_comp` is the converse. The map back
  keeps weights and degrees when `(G, a)` does (`MapOver.quasiInverse_keeps`).
* `equivalenceOfPreimages`: a full and faithful functor `F`, with a chosen object `g d` and an
  isomorphism `F (g d) ≅ d` for each `d`, is an equivalence with functor back `functorOfPreimages`
  (`d ↦ g d`), counit `counitOfPreimages`, the chosen isomorphisms, and unit `unitOfPreimages`.

No package or core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' u'''' v'''' w w'

/-- **A groupoid over** a groupoid `B`: a groupoid `Y` with a functor `p` to `B`, a weight `w(y)`
in `W` and a degree `n(y)` in `ℕ` for each object, equal on isomorphic objects. -/
structure GroupoidOver (B : Type u) [Groupoid.{v} B] (W : Type w) (Y : Type u')
    [Groupoid.{v'} Y] where
  /-- The functor `p` to `B`. -/
  proj : Y ⥤ B
  /-- The weight `w(y)`. -/
  weight : Y → W
  /-- The degree `n(y)`. -/
  degree : Y → ℕ
  weight_eq_of_hom {y y' : Y} : (y ⟶ y') → weight y' = weight y
  degree_eq_of_hom {y y' : Y} : (y ⟶ y') → degree y' = degree y

namespace GroupoidOver

/-- **A groupoid over `B`** as the papers define it: its objects, with finite hom-sets, and the
groupoid over `B` they carry. -/
structure Bundled (B : Type u) [Groupoid.{v} B] (W : Type w) where
  /-- The objects. -/
  Obj : Type u'
  [groupoid : Groupoid.{v'} Obj]
  [finiteHom : ∀ y y' : Obj, Finite (y ⟶ y')]
  /-- The functor to `B`, the weights and the degrees. -/
  over : GroupoidOver B W Obj

attribute [instance] Bundled.groupoid Bundled.finiteHom

end GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w}

namespace GroupoidOver

variable {B' : Type u''} [Groupoid.{v''} B'] {W' : Type w'} {Y : Type u'} [Groupoid.{v'} Y]

/-- **The base change** of a groupoid over `B` along a functor `F : B ⥤ B'` and a map of weights
`φ : W → W'`: the same groupoid `Y`, over `B'` through `F`, with the weights `φ(w(y))` and the
same degrees. -/
def baseChange (F : B ⥤ B') (φ : W → W') (X : GroupoidOver B W Y) : GroupoidOver B' W' Y where
  proj := X.proj ⋙ F
  weight y := φ (X.weight y)
  degree := X.degree
  weight_eq_of_hom f := congrArg φ (X.weight_eq_of_hom f)
  degree_eq_of_hom := X.degree_eq_of_hom

/-- The functor to `B'` of a base change is the functor to `B` followed by `F`. -/
@[simp] theorem baseChange_proj (F : B ⥤ B') (φ : W → W') (X : GroupoidOver B W Y) :
    (X.baseChange F φ).proj = X.proj ⋙ F :=
  rfl

/-- The weights of a base change are the weights read through `φ`. -/
@[simp] theorem baseChange_weight (F : B ⥤ B') (φ : W → W') (X : GroupoidOver B W Y) (y : Y) :
    (X.baseChange F φ).weight y = φ (X.weight y) :=
  rfl

/-- A base change keeps the degrees. -/
@[simp] theorem baseChange_degree (F : B ⥤ B') (φ : W → W') (X : GroupoidOver B W Y) :
    (X.baseChange F φ).degree = X.degree :=
  rfl

/-- **The base change** of a groupoid over `B` with its objects and the finiteness of its hom-sets
bundled, along a functor `F : B ⥤ B'` and a map of weights `φ : W → W'`: the same objects and
morphisms, over `B'` through `F`. -/
def Bundled.baseChange (F : B ⥤ B') (φ : W → W') (X : Bundled.{u, v, u', v', w} B W) :
    Bundled.{u'', v'', u', v', w'} B' W' where
  Obj := X.Obj
  over := X.over.baseChange F φ

end GroupoidOver

/-- **A map over `B`** `(G, a) : Y → Y'`: a functor `G` with a natural isomorphism
`a : p ⇒ p' G`. -/
structure MapOver {Y : Type u'} [Groupoid.{v'} Y] {Y' : Type u''} [Groupoid.{v''} Y']
    (X : GroupoidOver B W Y) (X' : GroupoidOver B W Y') where
  /-- The functor `G`. -/
  functor : Y ⥤ Y'
  /-- The natural isomorphism `a : p ⇒ p' G`. -/
  iso : X.proj ≅ functor ⋙ X'.proj

namespace MapOver

variable {Y : Type u'} [Groupoid.{v'} Y] {Y' : Type u''} [Groupoid.{v''} Y']
  {Y'' : Type u'''} [Groupoid.{v'''} Y''] {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}
  {X'' : GroupoidOver B W Y''}

/-- A map over `B` *keeps weights and degrees* when `w'(G y) = w(y)` and `n'(G y) = n(y)`. -/
structure Keeps (F : MapOver X X') : Prop where
  weight (y : Y) : X'.weight (F.functor.obj y) = X.weight y
  degree (y : Y) : X'.degree (F.functor.obj y) = X.degree y

/-- Two maps over `B` are equal when their functors are equal and their natural isomorphisms
agree at every object. -/
theorem ext {F F' : MapOver X X'} (h : F.functor = F'.functor)
    (h' : ∀ y, F.iso.hom.app y ≫ X'.proj.map (eqToHom (by rw [h])) = F'.iso.hom.app y) :
    F = F' := by
  obtain ⟨G, a⟩ := F
  obtain ⟨G', a'⟩ := F'
  obtain rfl : G = G' := h
  congr
  refine Iso.ext (NatTrans.ext (funext fun y => ?_))
  simpa using h' y

variable (X) in
/-- The identity map `(𝟭, id)` over `B`. -/
def id : MapOver X X where
  functor := 𝟭 Y
  iso := (Functor.leftUnitor X.proj).symm

/-- **Maps over `B` compose** by `(G', a')(G, a) := (G'G, (a'_{Gy} a_y)_y)`. -/
def comp (F : MapOver X X') (F' : MapOver X' X'') : MapOver X X'' where
  functor := F.functor ⋙ F'.functor
  iso := F.iso ≪≫ Functor.isoWhiskerLeft F.functor F'.iso ≪≫ (Functor.associator _ _ _).symm

/-- The functor of the identity map over `B` is the identity functor. -/
theorem id_functor : (MapOver.id X).functor = 𝟭 Y := rfl

/-- The functor of a composite map over `B` is the composite `G'G` of the functors. -/
theorem comp_functor (F : MapOver X X') (F' : MapOver X' X'') :
    (F.comp F').functor = F.functor ⋙ F'.functor := rfl

section Laws

variable {Y''' : Type u''''} [Groupoid.{v''''} Y'''] {X''' : GroupoidOver B W Y'''}

/-- **Maps over `B` compose associatively.** -/
theorem comp_assoc (F : MapOver X X') (F' : MapOver X' X'') (F'' : MapOver X'' X''') :
    (F.comp F').comp F'' = F.comp (F'.comp F'') :=
  ext rfl fun y => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id]
    simp [comp]

/-- The identity map over `B` is a unit on the left. -/
theorem id_comp (F : MapOver X X') : (MapOver.id X).comp F = F :=
  ext rfl fun y => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id]
    simp [comp, MapOver.id]

/-- The identity map over `B` is a unit on the right. -/
theorem comp_id (F : MapOver X X') : F.comp (MapOver.id X') = F :=
  ext rfl fun y => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id]
    simp [comp, MapOver.id]

end Laws

/-- The identity map over `B` keeps weights and degrees. -/
theorem Keeps.id : (MapOver.id X).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Maps over `B` that keep weights and degrees compose to one that keeps them. -/
theorem Keeps.comp {F : MapOver X X'} {F' : MapOver X' X''} (h : F.Keeps) (h' : F'.Keeps) :
    (F.comp F').Keeps :=
  ⟨fun y => (h'.weight _).trans (h.weight y), fun y => (h'.degree _).trans (h.degree y)⟩

/-- A natural isomorphism `β : G ≅ G'` makes two maps `(G, a)` and `(G', a')` over `B` isomorphic
over `B` when `p'(β_y) a_y = a'_y` for every `y`. -/
def IsoOverBy (F F' : MapOver X X') (β : F.functor ≅ F'.functor) : Prop :=
  ∀ y, F.iso.hom.app y ≫ X'.proj.map (β.hom.app y) = F'.iso.hom.app y

/-- Two maps `(G, a)` and `(G', a')` over `B` are **isomorphic over `B`** when a natural
isomorphism `β : G ≅ G'` has `p'(β_y) a_y = a'_y` for every `y`. -/
def IsoOver (F F' : MapOver X X') : Prop :=
  ∃ β : F.functor ≅ F'.functor, F.IsoOverBy F' β

section QuasiInverse

variable (F : MapOver X X') (H : Y' ⥤ Y) (ε : H ⋙ F.functor ≅ 𝟭 Y')

/-- The map `(H, b)` over `B` of a functor `H` with `ε : G H ≅ 𝟭`, where `(G, a)` is a map over
`B`: its natural isomorphism is `b_y := a_{H y}⁻¹ p'(ε_y)⁻¹`. -/
def quasiInverse : MapOver X' X where
  functor := H
  iso := (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ε.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ F.iso.symm

/-- `ε` makes `(G, a) (H, b)` isomorphic over `B` to the identity. -/
theorem quasiInverse_comp_isoOverBy :
    ((F.quasiInverse H ε).comp F).IsoOverBy (MapOver.id _) ε := fun y => by
  simp [quasiInverse, comp, MapOver.id, ← Functor.map_comp]

/-- `(G, a) (H, b)` is isomorphic over `B` to the identity, by `ε`. -/
theorem quasiInverse_comp_isoOver : ((F.quasiInverse H ε).comp F).IsoOver (MapOver.id _) :=
  ⟨ε, F.quasiInverse_comp_isoOverBy H ε⟩

/-- Every `η : H G ≅ 𝟭` with `G(η_x) = ε_{G x}` makes `(H, b) (G, a)` isomorphic over `B` to the
identity. -/
theorem comp_quasiInverse_isoOverBy (η : F.functor ⋙ H ≅ 𝟭 _)
    (hη : ∀ x, F.functor.map (η.hom.app x) = ε.hom.app (F.functor.obj x)) :
    (F.comp (F.quasiInverse H ε)).IsoOverBy (MapOver.id _) η := by
  intro x
  have h := F.iso.inv.naturality (η.hom.app x)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj, hη] at h
  simp only [quasiInverse, comp, MapOver.id, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.id_obj, Functor.comp_obj]
  rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- `(H, b) (G, a)` is isomorphic over `B` to the identity, by any `η : H G ≅ 𝟭` with
`G(η_x) = ε_{G x}`. -/
theorem comp_quasiInverse_isoOver (η : F.functor ⋙ H ≅ 𝟭 _)
    (hη : ∀ x, F.functor.map (η.hom.app x) = ε.hom.app (F.functor.obj x)) :
    (F.comp (F.quasiInverse H ε)).IsoOver (MapOver.id _) :=
  ⟨η, F.comp_quasiInverse_isoOverBy H ε η hη⟩

variable {F H ε} in
/-- **The map back keeps weights and degrees** when `(G, a)` does: `ε_y : G H y ≅ y`, and weights
and degrees are equal on isomorphic objects, so `w(H y) = w'(G H y) = w'(y)`, and likewise for
degrees. -/
theorem quasiInverse_keeps (h : F.Keeps) : (F.quasiInverse H ε).Keeps :=
  ⟨fun y => (h.weight _).symm.trans (X'.weight_eq_of_hom (ε.hom.app y)).symm,
    fun y => (h.degree _).symm.trans (X'.degree_eq_of_hom (ε.hom.app y)).symm⟩

end QuasiInverse

/-- **An equivalence over `B` has a quasi-inverse map over `B`**: a map `(H, b)` whose composites
with `(G, a)` are isomorphic over `B` to the identities. -/
theorem exists_quasiInverse (F : MapOver X X') [F.functor.IsEquivalence] :
    ∃ (F' : MapOver X' X) (β : (F.comp F').functor ≅ (MapOver.id X).functor)
      (γ : (F'.comp F).functor ≅ (MapOver.id X').functor),
      (F.comp F').IsoOverBy (MapOver.id X) β ∧ (F'.comp F).IsoOverBy (MapOver.id X') γ := by
  let e := F.functor.asEquivalence
  exact ⟨F.quasiInverse e.inverse e.counitIso, e.unitIso.symm, e.counitIso,
    F.comp_quasiInverse_isoOverBy _ _ e.unitIso.symm fun x => (e.counit_app_functor x).symm,
    F.quasiInverse_comp_isoOverBy _ _⟩

/-- A map over `B` is an equivalence over `B` when a map back has both composites isomorphic to
the identities. -/
theorem isEquivalence_of_comp {F : MapOver X X'} {F' : MapOver X' X}
    (β : (F.comp F').functor ≅ (MapOver.id X).functor)
    (γ : (F'.comp F).functor ≅ (MapOver.id X').functor) :
    F.functor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk F.functor F'.functor β.symm γ).isEquivalence_functor

end MapOver

section Preimages

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D}
  (hF : F.FullyFaithful) (g : D → C) (e : ∀ d, F.obj (g d) ≅ d)

/-- **The functor back from chosen preimages** of a full and faithful functor `F`: an object `d`
goes to a chosen object `g d` with `e_d : F (g d) ≅ d`, and a morphism `f : d → d'` to the
morphism that `F` carries to `e_d f e_{d'}⁻¹`. -/
def functorOfPreimages : D ⥤ C where
  obj := g
  map f := hF.preimage ((e _).hom ≫ f ≫ (e _).inv)
  map_id d := hF.map_injective (by simp)
  map_comp f f' := hF.map_injective (by simp)

/-- The chosen isomorphisms `e_d : F (g d) ≅ d`, natural in `d`. -/
def counitOfPreimages : functorOfPreimages hF g e ⋙ F ≅ 𝟭 D :=
  NatIso.ofComponents e fun f => by simp [functorOfPreimages]

/-- The isomorphisms `g (F c) ≅ c` that `F` carries to the `e_{F c}`, natural in `c`. -/
def unitOfPreimages : F ⋙ functorOfPreimages hF g e ≅ 𝟭 C :=
  NatIso.ofComponents (fun c => hF.preimageIso (e (F.obj c))) fun f =>
    hF.map_injective (by simp [functorOfPreimages])

/-- **The equivalence of a full and faithful functor with chosen preimages**: `F`, with the
functor back `functorOfPreimages` and the chosen isomorphisms `e_d` as its counit; its unit is
made of the isomorphisms that `F` carries to the `e_{F c}⁻¹`. -/
def equivalenceOfPreimages : C ≌ D where
  functor := F
  inverse := functorOfPreimages hF g e
  unitIso := (unitOfPreimages hF g e).symm
  counitIso := counitOfPreimages hF g e
  functor_unitIso_comp c := by
    change F.map (hF.preimage (e (F.obj c)).inv) ≫ (e (F.obj c)).hom = 𝟙 _
    rw [hF.map_preimage, Iso.inv_hom_id]

end Preimages

end Contraction
