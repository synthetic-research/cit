import Mathlib.CategoryTheory.Elements
import TranscendentalSyntaxMathlib.Algebra.IndexedFamilies

/-!
# Unions and components of families with marked pairs

The combinatorics of the step *Components* of the proof of Theorem 3.15 of Paper II (Algebra) at
main 6645cdbf (ALG-022), and of the union of executions in the proof of Theorem 4.14 of Paper I
(Structure) at main 6645cdbf (STR-057), with no contraction system: a set of pairs of positions
of a family makes a graph on its members, and a family with such a set is the union of the
families on the components of the graph, each connected. So, for a property of marked pairs that
holds of a union exactly when it holds of each part, the groupoid of the families with marked
pairs is equivalent to the groupoid of the finite families of connected ones.

The objects of `Y` have positions, given by a functor `S : Y ⥤ Type w`; for a groupoid over the
groupoid `R_k` of configurations, `S y` is the set of positions of the configuration of `y`.

* `IndexedFamily.Pos S F`: the positions `(v, r)` of a family, `r ∈ S(x_v)`; `posMap S f`,
  `posEquiv S f`: the bijection `(v, r) ↦ (φ v, S(g_v)(r))` of a morphism `f = (φ, g)`.
* `MarkedPairs S M F`: a finite set of pairs of positions of `F` with a mark in `M` on every pair;
  `MarkedPairs.map`: moved along a morphism of families. The marks are those of the links of
  Paper I's executions (Definition 4.10, STR-053); a set of pairs with no marks takes `M` with one
  element.
* `PairProperty S M`: a property of marked pairs kept by the morphisms of families;
  `PairProperty.Elements`: the groupoid of the families with marked pairs that have it, the
  category of elements of `pairSets P`; `PairProperty.pairSetsInclusion`: when `P` implies `Q`,
  the inclusion `pairSets P ⟶ pairSets Q`; `PairProperty.elementsMap`, Mathlib's
  `NatTrans.mapElements` of the inclusion, and `PairProperty.elementsMapFullyFaithful`: the
  groupoid of `P` among those of `Q`, full and faithful; `PairProperty.connected`: those whose
  pairs connect the members (`FamConnected`, through the relation `Meets` of two members joined by
  a pair).
* `IndexedFamily.union G`: the union of finitely many families, indexed by the pairs `(j, v)`; the
  families and the type of their numbers have their indices in one universe `t`;
  `unionMarkedPairs`: the union of marked pairs, one set for each family, with the mark `0` on the
  pairs that join two families; `unionMap`: the union of morphisms;
  `famConnected_unionPairs_union_iff`: when each family is connected by its pairs, these pairs and
  further pairs of the union connect it exactly when the further pairs connect the families.
* `PairProperty.IsLocal`: the marks vanish off the pairs, and the property holds of a union exactly
  when it holds of each part.
* `PairProperty.unionFunctor`: for a local property, the union functor from the finite families
  of connected elements to the elements; it is faithful, full (a morphism of unions carries the
  members of one part to the members of one part, `blockEquiv`) and essentially surjective (the
  components of an element, numbered by `component` in `CompIndex`, `components`), so an
  equivalence.

The package declarations used are `IndexedFamily` with `mk`, its fields and its groupoid, and
`IndexedFamily.Hom` with `mk`, its fields and `ext'`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`). The list gives the package
declarations that the code writes; the module's terms also contain others, which are not listed:
instances, fields and constructors that Lean fills in, and declarations in the statements of those
listed or in the definitions that Lean unfolds. No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory

universe u v w w' t

/-- A point of `Sym2 β` whose two points lie in the image of `f` is the image of a point of
`Sym2 α`. -/
theorem exists_sym2Map_eq {α β : Type*} {f : α → β} {P : Sym2 β} (h : ∀ b ∈ P, ∃ a, f a = b) :
    ∃ P' : Sym2 α, Sym2.map f P' = P := by
  revert h
  refine Sym2.ind (motive := fun P => (∀ b ∈ P, ∃ a, f a = b) → ∃ P' : Sym2 α, Sym2.map f P' = P)
    (fun b₁ b₂ h => ?_) P
  obtain ⟨a₁, rfl⟩ := h b₁ (Sym2.mem_mk_left b₁ b₂)
  obtain ⟨a₂, rfl⟩ := h b₂ (Sym2.mem_mk_right _ b₂)
  exact ⟨s(a₁, a₂), rfl⟩

/-- The second component of an element of a sigma type, moved along an equality of its first
component. -/
def sigmaSnd {ι : Type*} {β : ι → Type*} (s : Σ i, β i) {a : ι} (e : s.1 = a) : β a := e ▸ s.2

theorem sigma_mk_sigmaSnd {ι : Type*} {β : ι → Type*} (s : Σ i, β i) {a : ι} (e : s.1 = a) :
    (⟨a, sigmaSnd s e⟩ : Σ i, β i) = s := by
  subst e
  rfl

namespace IndexedFamily

variable {Y : Type u} [Groupoid.{v} Y]

/-- Equal morphisms of indexed families have equal components, up to the transport along the equal
values of their bijections. -/
theorem Hom.map_eq_of_eq {F F' : IndexedFamily Y} {f g : F ⟶ F'} (h : f = g) (i : F.Index) :
    f.map i = g.map i ≫
      eqToHom (congrArg F'.member (congrArg (fun f : F ⟶ F' => f.perm i) h).symm) := by
  subst h
  simp

/-! ## The positions of a family -/

variable (S : Y ⥤ Type w)

/-- The positions `(v, r)` of a family: a member `v` and a position `r ∈ S(x_v)` of it. -/
abbrev Pos (F : IndexedFamily.{u, t} Y) : Type (max t w) := Σ v : F.Index, S.obj (F.member v)

/-- The bijection of positions of a morphism `(φ, g)` of families: `(v, r) ↦ (φ(v), S(g_v)(r))`. -/
def posMap {F F' : IndexedFamily Y} (f : F ⟶ F') (x : F.Pos S) : F'.Pos S :=
  ⟨f.perm x.1, S.map (f.map x.1) x.2⟩

variable {S} {F F' F'' : IndexedFamily Y}

theorem posMap_fst (f : F ⟶ F') (x : F.Pos S) : (posMap S f x).1 = f.perm x.1 := rfl

theorem posMap_id (x : F.Pos S) : posMap S (𝟙 F) x = x := by
  obtain ⟨v, r⟩ := x
  show (⟨v, S.map (𝟙 (F.member v)) r⟩ : F.Pos S) = ⟨v, r⟩
  rw [Functor.map_id_apply]

theorem posMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (x : F.Pos S) :
    posMap S (f ≫ g) x = posMap S g (posMap S f x) := by
  obtain ⟨v, r⟩ := x
  show (⟨g.perm (f.perm v), S.map (f.map v ≫ g.map (f.perm v)) r⟩ : F''.Pos S) =
    ⟨g.perm (f.perm v), S.map (g.map (f.perm v)) (S.map (f.map v) r)⟩
  rw [Functor.map_comp_apply]

variable (S) in
/-- The bijection of positions of a morphism of families. -/
noncomputable def posEquiv (f : F ⟶ F') : F.Pos S ≃ F'.Pos S where
  toFun := posMap S f
  invFun := posMap S (Groupoid.inv f)
  left_inv x := by rw [← posMap_comp, Groupoid.comp_inv, posMap_id]
  right_inv x := by rw [← posMap_comp, Groupoid.inv_comp, posMap_id]

theorem posEquiv_apply (f : F ⟶ F') (x : F.Pos S) : posEquiv S f x = posMap S f x := rfl

theorem posEquiv_id : posEquiv S (𝟙 F) = Equiv.refl _ :=
  Equiv.ext posMap_id

theorem posEquiv_comp (f : F ⟶ F') (g : F' ⟶ F'') :
    posEquiv S (f ≫ g) = (posEquiv S f).trans (posEquiv S g) :=
  Equiv.ext (posMap_comp f g)

theorem posMap_injective (f : F ⟶ F') : Function.Injective (posMap S f) :=
  (posEquiv S f).injective

theorem sigma_mk_map_eqToHom {F' : IndexedFamily Y} {a b : F'.Index} (e : a = b) {y₀ : Y}
    (g : y₀ ⟶ F'.member a) (r : S.obj y₀) :
    (⟨b, S.map (g ≫ eqToHom (congrArg F'.member e)) r⟩ : F'.Pos S) = ⟨a, S.map g r⟩ := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]

/-! ## Unions of families -/

variable {ι ι' : Type t} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **The union** of finitely many families, indexed by the pairs `(j, v)` of a family `j` and one
of its members `v`. -/
def union (G : ι → IndexedFamily.{u, t} Y) : IndexedFamily.{u, t} Y :=
  ⟨Σ j, (G j).Index, fun x => (G x.1).member x.2⟩

variable {G : ι → IndexedFamily.{u, t} Y} {G' : ι' → IndexedFamily.{u, t} Y}

variable (S) in
/-- The positions of the `j`-th family among the positions of the union. -/
def blockPos (G : ι → IndexedFamily.{u, t} Y) (j : ι) (y : (G j).Pos S) : (union G).Pos S :=
  ⟨⟨j, y.1⟩, y.2⟩

theorem blockPos_injective (j : ι) : Function.Injective (blockPos S G j) := by
  rintro ⟨v, r⟩ ⟨w, s⟩ h
  have h0 : (⟨j, v⟩ : Σ j, (G j).Index) = ⟨j, w⟩ := congrArg Sigma.fst h
  have h1 : v = w := eq_of_heq (Sigma.mk.inj_iff.1 h0).2
  subst h1
  have h2 : r = s := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [h2]

theorem fst_fst_of_mem_map_blockPos {j : ι} {Q : Sym2 ((G j).Pos S)} {z : (union G).Pos S}
    (hz : z ∈ Sym2.map (blockPos S G j) Q) : z.1.1 = j := by
  obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hz
  rfl

theorem eq_of_map_blockPos_eq {j j' : ι} {Q : Sym2 ((G j).Pos S)} {Q' : Sym2 ((G j').Pos S)}
    (h : Sym2.map (blockPos S G j) Q = Sym2.map (blockPos S G j') Q') : j = j' := by
  have hz : blockPos S G j Q.out.1 ∈ Sym2.map (blockPos S G j) Q :=
    Sym2.mem_map.2 ⟨_, Sym2.out_fst_mem Q, rfl⟩
  rw [h] at hz
  exact fst_fst_of_mem_map_blockPos hz

/-- A pair of positions of a union is a pair of one of the families exactly when its two
positions lie on members of that family. -/
theorem exists_map_blockPos_iff {R : Sym2 ((union G).Pos S)} {j : ι} :
    (∃ Q : Sym2 ((G j).Pos S), Sym2.map (blockPos S G j) Q = R) ↔ ∀ z ∈ R, z.1.1 = j := by
  constructor
  · rintro ⟨Q, rfl⟩ z hz
    exact fst_fst_of_mem_map_blockPos hz
  · intro h
    refine exists_sym2Map_eq fun z hz => ?_
    obtain ⟨⟨j', v⟩, r⟩ := z
    obtain rfl : j' = j := h _ hz
    exact ⟨⟨v, r⟩, rfl⟩

variable [∀ y, DecidableEq (S.obj y)]

theorem image_posMap_id (N : Finset (Sym2 (F.Pos S))) :
    N.image (Sym2.map (posMap S (𝟙 F))) = N := by
  have h : posMap S (𝟙 F) = id := funext posMap_id
  rw [h, Sym2.map_id, Finset.image_id]

theorem image_posMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (N : Finset (Sym2 (F.Pos S))) :
    N.image (Sym2.map (posMap S (f ≫ g))) =
      (N.image (Sym2.map (posMap S f))).image (Sym2.map (posMap S g)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  congr 1
  funext x
  exact posMap_comp f g x

/-! ## Marked pairs -/

variable (S) in
/-- **Marked pairs** of a family: a finite set of pairs of its positions, with a mark in `M` on
every pair of positions. -/
@[ext]
structure MarkedPairs (M : Type w') (F : IndexedFamily.{u, t} Y) where
  /-- The pairs. -/
  pairs : Finset (Sym2 (F.Pos S))
  /-- The marks. -/
  marks : Sym2 (F.Pos S) → M

variable {M : Type w'}

/-- The marked pairs that a morphism of families carries marked pairs to: the images of the
pairs, with the marks moved along. -/
noncomputable def MarkedPairs.map (f : F ⟶ F') (A : MarkedPairs S M F) : MarkedPairs S M F' :=
  ⟨A.pairs.image (Sym2.map (posMap S f)), fun P => A.marks (Sym2.map (posEquiv S f).symm P)⟩

namespace MarkedPairs

theorem map_pairs (f : F ⟶ F') (A : MarkedPairs S M F) :
    (A.map f).pairs = A.pairs.image (Sym2.map (posMap S f)) := rfl

theorem map_marks_map (f : F ⟶ F') (A : MarkedPairs S M F) (P : Sym2 (F.Pos S)) :
    (A.map f).marks (Sym2.map (posMap S f) P) = A.marks P := by
  show A.marks (Sym2.map (posEquiv S f).symm (Sym2.map (posEquiv S f) P)) = A.marks P
  rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]

theorem map_id (A : MarkedPairs S M F) : A.map (𝟙 F) = A := by
  refine MarkedPairs.ext (image_posMap_id A.pairs) (funext fun P => ?_)
  show A.marks (Sym2.map (posEquiv S (𝟙 F)).symm P) = A.marks P
  rw [posEquiv_id, Equiv.refl_symm, Equiv.coe_refl, Sym2.map_id, id]

theorem map_comp (f : F ⟶ F') (g : F' ⟶ F'') (A : MarkedPairs S M F) :
    A.map (f ≫ g) = (A.map f).map g := by
  refine MarkedPairs.ext (image_posMap_comp f g A.pairs) (funext fun P => ?_)
  show A.marks (Sym2.map (posEquiv S (f ≫ g)).symm P) =
    A.marks (Sym2.map (posEquiv S f).symm (Sym2.map (posEquiv S g).symm P))
  rw [Sym2.map_map, posEquiv_comp, Equiv.symm_trans]
  rfl

end MarkedPairs

/-! ## Properties of marked pairs -/

variable (S M) in
/-- A property of marked pairs of families, kept by the morphisms of families. -/
structure PairProperty where
  /-- The property. -/
  holds : ∀ F : IndexedFamily.{u, t} Y, MarkedPairs S M F → Prop
  holds_map {F F' : IndexedFamily.{u, t} Y} (f : F ⟶ F') (A : MarkedPairs S M F) :
    holds F' (A.map f) ↔ holds F A

namespace PairProperty

/-- The functor from the families to their marked pairs with a property. -/
noncomputable def pairSets (P : PairProperty.{u, v, w, w', t} S M) :
    IndexedFamily.{u, t} Y ⥤ Type (max t w w') where
  obj F := {A : MarkedPairs S M F // P.holds F A}
  map f := ↾fun A => ⟨A.1.map f, (P.holds_map f A.1).2 A.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun A => Subtype.ext (MarkedPairs.map_id A.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun A => Subtype.ext (MarkedPairs.map_comp f g A.1)

/-- **The groupoid of the families with marked pairs** that have a property: the category of
elements of `pairSets P`. -/
abbrev Elements (P : PairProperty S M) : Type _ := (pairSets P).Elements

theorem pairSets_map_val (P : PairProperty S M) (f : F ⟶ F') (A : (pairSets P).obj F) :
    ((pairSets P).map f A).1 = A.1.map f :=
  rfl

/-- The marked pairs of the target of a morphism of elements are those of its source, moved
along. -/
theorem val_eq_map_of_hom {P : PairProperty S M} {e e' : P.Elements} (f : e ⟶ e') :
    e'.val.1 = e.val.1.map f.hom :=
  (congrArg Subtype.val f.map_val).symm

/-- When `P` implies `Q`, the marked pairs with `P` are among those with `Q`: the inclusion
`pairSets P ⟶ pairSets Q`. -/
noncomputable def pairSetsInclusion {P Q : PairProperty S M}
    (h : ∀ F A, P.holds F A → Q.holds F A) : pairSets P ⟶ pairSets Q where
  app F := ↾fun A => ⟨A.1, h F A.1 A.2⟩
  naturality _ _ _ := rfl

/-- **The groupoid of a property among those of a weaker one**: when `P` implies `Q`, an element
of `P.Elements` is one of `Q.Elements`, with the same family and marked pairs, and a morphism is
the same morphism of families; Mathlib's `NatTrans.mapElements` of the inclusion
`pairSets P ⟶ pairSets Q`. -/
noncomputable def elementsMap {P Q : PairProperty S M} (h : ∀ F A, P.holds F A → Q.holds F A) :
    P.Elements ⥤ Q.Elements :=
  NatTrans.mapElements (pairSetsInclusion h)

/-- The reading of the groupoid of a property among those of a weaker one is full and faithful. -/
noncomputable def elementsMapFullyFaithful {P Q : PairProperty S M}
    (h : ∀ F A, P.holds F A → Q.holds F A) : (elementsMap h).FullyFaithful where
  preimage g := ⟨g.hom, Subtype.ext ((pairSets_map_val _ _ _).trans (val_eq_map_of_hom g).symm)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end PairProperty

/-! ## Connected pairs -/

variable (S) in
/-- Two members of a family *meet* in a set of pairs when one of its pairs has a position on
each. -/
def Meets (F : IndexedFamily Y) (N : Finset (Sym2 (F.Pos S))) (v w : F.Index) : Prop :=
  ∃ P ∈ N, ∃ x ∈ P, ∃ y ∈ P, x.1 = v ∧ y.1 = w

variable (S) in
/-- A set of pairs of positions of a family is *connected* when the family is nonempty and every
two members are joined by a path of pairs. -/
def FamConnected (F : IndexedFamily Y) (N : Finset (Sym2 (F.Pos S))) : Prop :=
  Nonempty F.Index ∧ ∀ v w, Relation.EqvGen (Meets S F N) v w

theorem meets_image_iff (f : F ⟶ F') (N : Finset (Sym2 (F.Pos S))) (v w : F.Index) :
    Meets S F' (N.image (Sym2.map (posMap S f))) (f.perm v) (f.perm w) ↔ Meets S F N v w := by
  constructor
  · rintro ⟨_, hP', _, hx', _, hy', hxv, hyw⟩
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hy'
    exact ⟨P, hP, x, hx, y, hy, f.perm.injective hxv, f.perm.injective hyw⟩
  · rintro ⟨P, hP, x, hx, y, hy, rfl, rfl⟩
    exact ⟨_, mem_image_of_mem _ hP, _, Sym2.mem_map.2 ⟨x, hx, rfl⟩, _,
      Sym2.mem_map.2 ⟨y, hy, rfl⟩, rfl, rfl⟩

/-- Morphisms of families keep connectedness. -/
theorem famConnected_image (f : F ⟶ F') (N : Finset (Sym2 (F.Pos S))) :
    FamConnected S F' (N.image (Sym2.map (posMap S f))) ↔ FamConnected S F N := by
  have hfwd : ∀ v w, Relation.EqvGen (Meets S F N) v w →
      Relation.EqvGen (Meets S F' (N.image (Sym2.map (posMap S f)))) (f.perm v) (f.perm w) :=
    fun v w h => by
      induction h with
      | rel a b hab => exact Relation.EqvGen.rel _ _ ((meets_image_iff f N a b).2 hab)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hbwd : ∀ v' w', Relation.EqvGen (Meets S F' (N.image (Sym2.map (posMap S f)))) v' w' →
      Relation.EqvGen (Meets S F N) (f.perm.symm v') (f.perm.symm w') := fun v' w' h => by
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ((meets_image_iff f N _ _).1 ?_)
      rw [f.perm.apply_symm_apply, f.perm.apply_symm_apply]
      exact hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · rintro ⟨⟨v'⟩, h⟩
    refine ⟨⟨f.perm.symm v'⟩, fun v w => ?_⟩
    have := hbwd _ _ (h (f.perm v) (f.perm w))
    rwa [f.perm.symm_apply_apply, f.perm.symm_apply_apply] at this
  · rintro ⟨⟨v⟩, h⟩
    refine ⟨⟨f.perm v⟩, fun v' w' => ?_⟩
    have := hfwd _ _ (h (f.perm.symm v') (f.perm.symm w'))
    rwa [f.perm.apply_symm_apply, f.perm.apply_symm_apply] at this

omit [∀ y, DecidableEq (S.obj y)] in
/-- Paths of pairs of a set are paths of pairs of every larger set. -/
theorem eqvGen_meets_mono {N₁ N₂ : Finset (Sym2 (F.Pos S))} (h : N₁ ⊆ N₂) {a b : F.Index}
    (hab : Relation.EqvGen (Meets S F N₁) a b) : Relation.EqvGen (Meets S F N₂) a b :=
  hab.mono fun _ _ ⟨P, hP, x, hx, y, hy, hxa, hyb⟩ => ⟨P, h hP, x, hx, y, hy, hxa, hyb⟩

/-- The marked pairs with a property whose pairs are connected, a property kept by morphisms. -/
def PairProperty.connected (P : PairProperty S M) : PairProperty S M where
  holds F A := P.holds F A ∧ FamConnected S F A.pairs
  holds_map f A := and_congr (P.holds_map f A) (famConnected_image f A.pairs)

variable (S) in
/-- The union of sets of pairs of positions, one set for each family, as pairs of positions of
the union. -/
def unionPairs (G : ι → IndexedFamily.{u, t} Y) (N : ∀ j, Finset (Sym2 ((G j).Pos S))) :
    Finset (Sym2 ((union G).Pos S)) :=
  univ.biUnion fun j => (N j).image (Sym2.map (blockPos S G j))

variable {N : ∀ j, Finset (Sym2 ((G j).Pos S))}

theorem mem_unionPairs {P : Sym2 ((union G).Pos S)} :
    P ∈ unionPairs S G N ↔ ∃ j, ∃ Q ∈ N j, Sym2.map (blockPos S G j) Q = P := by
  simp only [unionPairs, mem_biUnion, mem_univ, true_and, mem_image]

theorem map_blockPos_mem_unionPairs_iff {j : ι} {Q : Sym2 ((G j).Pos S)} :
    Sym2.map (blockPos S G j) Q ∈ unionPairs S G N ↔ Q ∈ N j := by
  constructor
  · intro h
    obtain ⟨j', Q', hQ', hQQ'⟩ := mem_unionPairs.1 h
    obtain rfl := eq_of_map_blockPos_eq hQQ'
    rwa [← Sym2.map.injective (blockPos_injective j') hQQ']
  · intro h
    exact mem_unionPairs.2 ⟨j, Q, h, rfl⟩

theorem block_eq_of_mem_unionPairs {P : Sym2 ((union G).Pos S)} (hP : P ∈ unionPairs S G N)
    {z z' : (union G).Pos S} (hz : z ∈ P) (hz' : z' ∈ P) : z.1.1 = z'.1.1 := by
  obtain ⟨j, Q, -, rfl⟩ := mem_unionPairs.1 hP
  rw [fst_fst_of_mem_map_blockPos hz, fst_fst_of_mem_map_blockPos hz']

/-- When the pairs `N j` connect each family `G j`, two members of the union are joined by a path
of pairs of the `N j` exactly when they belong to the same family. -/
theorem eqvGen_meets_unionPairs_iff (hG : ∀ j, FamConnected S (G j) (N j))
    {a b : (union G).Index} :
    Relation.EqvGen (Meets S (union G) (unionPairs S G N)) a b ↔ a.1 = b.1 := by
  constructor
  · intro hab
    induction hab with
    | rel a b hab =>
      obtain ⟨P, hP, x, hx, y, hy, rfl, rfl⟩ := hab
      exact block_eq_of_mem_unionPairs hP hx hy
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · obtain ⟨i, v⟩ := a
    obtain ⟨i', v'⟩ := b
    rintro (rfl : i = i')
    have hmap : ∀ v v', Meets S (G i) (N i) v v' →
        Meets S (union G) (unionPairs S G N) ⟨i, v⟩ ⟨i, v'⟩ := by
      rintro _ _ ⟨Q, hQ, x, hx, y, hy, rfl, rfl⟩
      exact ⟨_, map_blockPos_mem_unionPairs_iff.2 hQ, blockPos S G i x,
        Sym2.mem_map.2 ⟨x, hx, rfl⟩, blockPos S G i y, Sym2.mem_map.2 ⟨y, hy, rfl⟩, rfl, rfl⟩
    have hvv := (hG i).2 v v'
    induction hvv with
    | rel a b hab => exact Relation.EqvGen.rel _ _ (hmap a b hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The union of connected families with further pairs** (the connectedness of a gluing, Paper I,
Lemma 4.16(2)): when the pairs `N j` connect each family `G j`, the pairs of the `N j` with a set
`N'` of pairs of positions of the union connect the union exactly when the index set is nonempty
and connected by the pairs of `N'`, each read as a link between the families of its two ends. -/
theorem famConnected_unionPairs_union_iff (hG : ∀ j, FamConnected S (G j) (N j))
    (N' : Finset (Sym2 ((union G).Pos S))) :
    FamConnected S (union G) (unionPairs S G N ∪ N') ↔ Nonempty ι ∧ ∀ i i', Relation.EqvGen
      (fun k k' => ∃ P ∈ N', ∃ x ∈ P, ∃ y ∈ P, x.1.1 = k ∧ y.1.1 = k') i i' := by
  have hblock : ∀ i (v v' : (G i).Index),
      Relation.EqvGen (Meets S (union G) (unionPairs S G N ∪ N')) ⟨i, v⟩ ⟨i, v'⟩ :=
    fun _ _ _ => eqvGen_meets_mono subset_union_left ((eqvGen_meets_unionPairs_iff hG).2 rfl)
  constructor
  · rintro ⟨⟨a⟩, h⟩
    refine ⟨⟨a.1⟩, fun i i' => ?_⟩
    obtain ⟨v⟩ := (hG i).1
    obtain ⟨v'⟩ := (hG i').1
    have key : ∀ a b, Relation.EqvGen (Meets S (union G) (unionPairs S G N ∪ N')) a b →
        Relation.EqvGen (fun k k' => ∃ P ∈ N', ∃ x ∈ P, ∃ y ∈ P, x.1.1 = k ∧ y.1.1 = k')
          a.1 b.1 := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨P, hP, x, hx, y, hy, rfl, rfl⟩ := hab
        rcases mem_union.1 hP with hP | hP
        · rw [block_eq_of_mem_unionPairs hP hx hy]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ ⟨P, hP, x, hx, y, hy, rfl, rfl⟩
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    exact key ⟨i, v⟩ ⟨i', v'⟩ (h _ _)
  · rintro ⟨⟨i⟩, h⟩
    obtain ⟨v⟩ := (hG i).1
    refine ⟨⟨⟨i, v⟩⟩, fun a b => ?_⟩
    have key : ∀ i i', Relation.EqvGen
        (fun k k' => ∃ P ∈ N', ∃ x ∈ P, ∃ y ∈ P, x.1.1 = k ∧ y.1.1 = k') i i' →
        ∀ (v : (G i).Index) (v' : (G i').Index),
          Relation.EqvGen (Meets S (union G) (unionPairs S G N ∪ N')) ⟨i, v⟩ ⟨i', v'⟩ := by
      intro i i' hii
      induction hii with
      | rel i i' hii =>
        obtain ⟨P, hP, x, hx, y, hy, rfl, rfl⟩ := hii
        intro v v'
        exact Relation.EqvGen.trans _ _ _ (hblock _ v x.1.2)
          (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ ⟨P, mem_union_right _ hP, x, hx, y, hy, rfl, rfl⟩)
            (hblock _ y.1.2 v'))
      | refl i => exact hblock i
      | symm i i' _ ih => exact fun v v' => Relation.EqvGen.symm _ _ (ih v' v)
      | trans i i' i'' _ _ ih₁ ih₂ =>
        intro v v''
        obtain ⟨v'⟩ := (hG i').1
        exact Relation.EqvGen.trans _ _ _ (ih₁ v v') (ih₂ v' v'')
    exact key a.1 b.1 (h _ _) a.2 b.2

section Marks

variable [Zero M]

variable (S) in
open Classical in
/-- The union of marks, one function for each family: the marks of the pairs of each family, and
`0` on the pairs that join two families. -/
noncomputable def unionMarks (G : ι → IndexedFamily.{u, t} Y) (c : ∀ j, Sym2 ((G j).Pos S) → M)
    (P : Sym2 ((union G).Pos S)) : M :=
  if h : ∃ j, ∃ Q : Sym2 ((G j).Pos S), Sym2.map (blockPos S G j) Q = P then
    c h.choose h.choose_spec.choose
  else 0

omit [∀ y, DecidableEq (S.obj y)] in
theorem unionMarks_map_blockPos (c : ∀ j, Sym2 ((G j).Pos S) → M) (j : ι)
    (Q : Sym2 ((G j).Pos S)) : unionMarks S G c (Sym2.map (blockPos S G j) Q) = c j Q := by
  have h : ∃ j', ∃ Q' : Sym2 ((G j').Pos S), Sym2.map (blockPos S G j') Q' =
      Sym2.map (blockPos S G j) Q := ⟨j, Q, rfl⟩
  have key : ∀ j' (Q' : Sym2 ((G j').Pos S)),
      Sym2.map (blockPos S G j') Q' = Sym2.map (blockPos S G j) Q → c j' Q' = c j Q := by
    intro j' Q' hQ'
    obtain rfl := eq_of_map_blockPos_eq hQ'
    rw [Sym2.map.injective (blockPos_injective j') hQ']
  rw [unionMarks, dite_eq_left h]
  exact key _ _ h.choose_spec.choose_spec

omit [∀ y, DecidableEq (S.obj y)] in
theorem unionMarks_of_forall_ne (c : ∀ j, Sym2 ((G j).Pos S) → M) {P : Sym2 ((union G).Pos S)}
    (h : ∀ j, ¬ ∀ z ∈ P, z.1.1 = j) : unionMarks S G c P = 0 := by
  rw [unionMarks, dite_eq_right]
  rintro ⟨j, Q, hQ⟩
  exact h j (exists_map_blockPos_iff.1 ⟨Q, hQ⟩)

variable (S) in
/-- The union of marked pairs, one for each family. -/
noncomputable def unionMarkedPairs (G : ι → IndexedFamily.{u, t} Y)
    (A : ∀ j, MarkedPairs S M (G j)) : MarkedPairs S M (union G) :=
  ⟨unionPairs S G fun j => (A j).pairs, unionMarks S G fun j => (A j).marks⟩

/-- **The union of morphisms** `h_j : G_j → G'_{e j}` along a bijection `e` of the indices. -/
def unionMap (e : ι ≃ ι') (h : ∀ j, G j ⟶ G' (e j)) : union G ⟶ union G' :=
  IndexedFamily.Hom.mk (F := union G) (F' := union G') (Equiv.sigmaCongr e fun j => (h j).perm)
    fun x => (h x.1).map x.2

omit [∀ y, DecidableEq (S.obj y)] in
theorem posMap_unionMap_blockPos (e : ι ≃ ι') (h : ∀ j, G j ⟶ G' (e j)) (j : ι)
    (y : (G j).Pos S) :
    posMap S (unionMap e h) (blockPos S G j y) = blockPos S G' (e j) (posMap S (h j) y) :=
  rfl

omit [∀ y, DecidableEq (S.obj y)] in
theorem map_posMap_unionMap_map_blockPos (e : ι ≃ ι') (h : ∀ j, G j ⟶ G' (e j)) (j : ι)
    (Q : Sym2 ((G j).Pos S)) :
    Sym2.map (posMap S (unionMap e h)) (Sym2.map (blockPos S G j) Q) =
      Sym2.map (blockPos S G' (e j)) (Sym2.map (posMap S (h j)) Q) := by
  rw [Sym2.map_map, Sym2.map_map]
  rfl

/-- The union of morphisms carries the union of marked pairs to the union of their images. -/
theorem unionMarkedPairs_map (e : ι ≃ ι') (h : ∀ j, G j ⟶ G' (e j))
    {A : ∀ j, MarkedPairs S M (G j)} {A' : ∀ j', MarkedPairs S M (G' j')}
    (hA : ∀ j, (A j).map (h j) = A' (e j)) :
    (unionMarkedPairs S G A).map (unionMap e h) = unionMarkedPairs S G' A' := by
  refine MarkedPairs.ext ?_ (funext fun P' => ?_)
  · ext P
    rw [MarkedPairs.map_pairs, mem_image]
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨j, Q, hQ, rfl⟩ := mem_unionPairs.1 hR
      refine mem_unionPairs.2 ⟨e j, Sym2.map (posMap S (h j)) Q, ?_,
        (map_posMap_unionMap_map_blockPos e h j Q).symm⟩
      rw [← hA j, MarkedPairs.map_pairs]
      exact mem_image_of_mem _ hQ
    · intro hP
      obtain ⟨j', Q', hQ', rfl⟩ := mem_unionPairs.1 hP
      obtain ⟨j, rfl⟩ := e.surjective j'
      rw [← hA j, MarkedPairs.map_pairs] at hQ'
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
      exact ⟨_, mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩, map_posMap_unionMap_map_blockPos e h j Q⟩
  · obtain ⟨R, rfl⟩ : ∃ R, Sym2.map (posMap S (unionMap e h)) R = P' :=
      ⟨Sym2.map (posEquiv S (unionMap e h)).symm P', by
        rw [Sym2.map_map]
        exact (congrArg (Sym2.map · P') (funext fun z => (posEquiv S _).apply_symm_apply z)).trans
          (congrFun Sym2.map_id' P')⟩
    rw [MarkedPairs.map_marks_map]
    by_cases hR : ∃ j, ∀ z ∈ R, z.1.1 = j
    · obtain ⟨j, hj⟩ := hR
      obtain ⟨Q, rfl⟩ := exists_map_blockPos_iff.2 hj
      show unionMarks S G (fun j => (A j).marks) (Sym2.map (blockPos S G j) Q) =
        unionMarks S G' (fun j' => (A' j').marks)
          (Sym2.map (posMap S (unionMap e h)) (Sym2.map (blockPos S G j) Q))
      rw [map_posMap_unionMap_map_blockPos, unionMarks_map_blockPos, unionMarks_map_blockPos,
        ← hA j, MarkedPairs.map_marks_map]
    · have h1 : ∀ j, ¬ ∀ z ∈ R, z.1.1 = j := fun j hj => hR ⟨j, hj⟩
      have h2 : ∀ j', ¬ ∀ z ∈ Sym2.map (posMap S (unionMap e h)) R, z.1.1 = j' :=
        fun j' hj' => hR ⟨e.symm j', fun z hz => e.injective (by
          rw [e.apply_symm_apply]
          exact hj' _ (Sym2.mem_map.2 ⟨z, hz, rfl⟩))⟩
      show unionMarks S G (fun j => (A j).marks) R =
        unionMarks S G' (fun j' => (A' j').marks) (Sym2.map (posMap S (unionMap e h)) R)
      rw [unionMarks_of_forall_ne _ h1, unionMarks_of_forall_ne _ h2]

end Marks

/-! ## The components of an element -/

namespace PairProperty

variable {P : PairProperty.{u, v, w, w', t} S M} (Γ : P.Elements)

/-- The number of components of an element. -/
noncomputable abbrev numComponents : ℕ := Nat.card (Quot (Meets S Γ.obj Γ.val.1.pairs))

/-- The numbers of the components of an element, in the universe of its indices. -/
abbrev CompIndex : Type t := ULift.{t} (Fin (numComponents Γ))

/-- The component of a member of an element, numbered. -/
noncomputable def component (v : Γ.obj.Index) : CompIndex Γ :=
  ⟨Finite.equivFin _ (Quot.mk _ v)⟩

theorem component_eq_iff {v w : Γ.obj.Index} :
    component Γ v = component Γ w ↔ Relation.EqvGen (Meets S Γ.obj Γ.val.1.pairs) v w :=
  ⟨fun h => Quot.eqvGen_exact ((Finite.equivFin _).injective (congrArg ULift.down h)),
    fun h => congrArg (fun q => ULift.up (Finite.equivFin (Quot (Meets S Γ.obj Γ.val.1.pairs)) q))
      (Quot.eqvGen_sound h)⟩

theorem component_eq_of_mem {Q : Sym2 (Γ.obj.Pos S)} (hQ : Q ∈ Γ.val.1.pairs)
    {x y : Γ.obj.Pos S} (hx : x ∈ Q) (hy : y ∈ Q) : component Γ x.1 = component Γ y.1 :=
  (component_eq_iff Γ).2 (Relation.EqvGen.rel _ _ ⟨Q, hQ, x, hx, y, hy, rfl, rfl⟩)

/-- The `j`-th component of an element: its members in the `j`-th class. -/
noncomputable def compFamily (j : CompIndex Γ) : IndexedFamily Y :=
  ⟨{v // component Γ v = j}, fun v => Γ.obj.member v.1⟩

/-- The positions of a component among those of the element. -/
def compPos (j : CompIndex Γ) (y : (compFamily Γ j).Pos S) : Γ.obj.Pos S :=
  ⟨y.1.1, y.2⟩

theorem compPos_injective (j : CompIndex Γ) : Function.Injective (compPos Γ j) := by
  rintro ⟨v, r⟩ ⟨w, s⟩ h
  have h0 : v.1 = w.1 := congrArg Sigma.fst h
  obtain rfl : v = w := Subtype.ext h0
  have h2 : r = s := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [h2]

/-- The pairs of an element in its `j`-th component. -/
noncomputable def compPairs (j : CompIndex Γ) : Finset (Sym2 ((compFamily Γ j).Pos S)) :=
  Γ.val.1.pairs.preimage (Sym2.map (compPos Γ j))
    (Sym2.map.injective (compPos_injective Γ j)).injOn

/-- The marked pairs of an element in its `j`-th component. -/
noncomputable def compMarkedPairs (j : CompIndex Γ) :
    MarkedPairs S M (compFamily Γ j) :=
  ⟨compPairs Γ j, fun Q => Γ.val.1.marks (Sym2.map (compPos Γ j) Q)⟩

theorem mem_compPairs {j : CompIndex Γ} {Q : Sym2 ((compFamily Γ j).Pos S)} :
    Q ∈ compPairs Γ j ↔ Sym2.map (compPos Γ j) Q ∈ Γ.val.1.pairs :=
  mem_preimage

theorem exists_compPairs {Q : Sym2 (Γ.obj.Pos S)} (hQ : Q ∈ Γ.val.1.pairs)
    {j : CompIndex Γ} {x : Γ.obj.Pos S} (hx : x ∈ Q) (hj : component Γ x.1 = j) :
    ∃ Q' ∈ compPairs Γ j, Sym2.map (compPos Γ j) Q' = Q := by
  obtain ⟨Q', hQ'⟩ := exists_sym2Map_eq (f := compPos Γ j) (P := Q) fun y hy =>
    ⟨⟨⟨y.1, (component_eq_of_mem Γ hQ hy hx).trans hj⟩, y.2⟩, rfl⟩
  refine ⟨Q', ?_, hQ'⟩
  rw [mem_compPairs Γ, hQ']
  exact hQ

theorem eqvGen_compPairs (j : CompIndex Γ) :
    ∀ a b, Relation.EqvGen (Meets S Γ.obj Γ.val.1.pairs) a b →
      ∀ (ha : component Γ a = j) (hb : component Γ b = j),
        Relation.EqvGen (Meets S (compFamily Γ j) (compPairs Γ j)) ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro a b hab
  induction hab with
  | rel a b hab =>
    intro ha hb
    obtain ⟨Q, hQ, x, hx, y, hy, rfl, rfl⟩ := hab
    obtain ⟨Q', hQ', rfl⟩ := exists_compPairs Γ hQ hx ha
    obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
    exact Relation.EqvGen.rel _ _ ⟨Q', hQ', x', hx', y', hy', rfl, rfl⟩
  | refl a => exact fun _ _ => Relation.EqvGen.refl _
  | symm a b _ ih => exact fun ha hb => Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
    intro ha hc
    have hb : component Γ b = j := ((component_eq_iff Γ).2 hab).symm.trans ha
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

theorem famConnected_compPairs (j : CompIndex Γ) :
    FamConnected S (compFamily Γ j) (compPairs Γ j) := by
  refine ⟨?_, fun v w => eqvGen_compPairs Γ j v.1 w.1
    ((component_eq_iff Γ).1 (v.2.trans w.2.symm)) v.2 w.2⟩
  obtain ⟨v, hv⟩ :=
    Quot.exists_rep ((Finite.equivFin (Quot (Meets S Γ.obj Γ.val.1.pairs))).symm j.down)
  exact ⟨⟨v, by rw [component, hv, Equiv.apply_symm_apply]⟩⟩

/-- The members of the union of the components are those of the element. -/
noncomputable def componentsHom : union (compFamily Γ) ⟶ Γ.obj :=
  (⟨Equiv.sigmaFiberEquiv (component Γ), fun _ => 𝟙 _⟩ : IndexedFamily.Hom _ _)

theorem posMap_componentsHom (j : CompIndex Γ) (y : (compFamily Γ j).Pos S) :
    posMap S (componentsHom Γ) (blockPos S _ j y) = compPos Γ j y := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change S.map (𝟙 (Γ.obj.member y.1.1)) y.2 = y.2
  exact Functor.map_id_apply S _ _

theorem map_posMap_componentsHom (j : CompIndex Γ)
    (Q : Sym2 ((compFamily Γ j).Pos S)) :
    Sym2.map (posMap S (componentsHom Γ)) (Sym2.map (blockPos S _ j) Q) =
      Sym2.map (compPos Γ j) Q := by
  refine Sym2.ind (fun a b => ?_) Q
  simp only [Sym2.map_mk, posMap_componentsHom Γ j]

end PairProperty

/-! ## Local properties -/

variable [Zero M]

/-- A property of marked pairs is *local* when its marks vanish off its pairs, and it holds of a
union exactly when it holds of each part. -/
structure PairProperty.IsLocal (P : PairProperty.{u, v, w, w', t} S M) : Prop where
  marks_eq_zero {F : IndexedFamily.{u, t} Y} {A : MarkedPairs S M F} :
    P.holds F A → ∀ Q ∉ A.pairs, A.marks Q = 0
  holds_union_iff {ι : Type t} [Fintype ι] [DecidableEq ι] (G : ι → IndexedFamily.{u, t} Y)
    (A : ∀ j, MarkedPairs S M (G j)) :
    P.holds (union G) (unionMarkedPairs S G A) ↔ ∀ j, P.holds (G j) (A j)

namespace PairProperty

variable (P : PairProperty.{u, v, w, w', t} S M) (hP : P.IsLocal)

/-! ## The union functor -/

section Union

/-- The union of a family of connected elements, an element. -/
noncomputable abbrev unionObj (Φ : IndexedFamily.{_, t} P.connected.Elements) : P.Elements :=
  Functor.elementsMk (pairSets P) (union fun j => (Φ.member j).obj)
    ⟨unionMarkedPairs S _ fun j => (Φ.member j).val.1,
      (hP.holds_union_iff _ _).2 fun j => (Φ.member j).val.2.1⟩

/-- The union of a morphism of families of connected elements. -/
abbrev unionHom {Φ Φ' : IndexedFamily.{_, t} P.connected.Elements} (g : Φ ⟶ Φ') :
    (union fun j => (Φ.member j).obj) ⟶ union fun j => (Φ'.member j).obj :=
  unionMap g.perm fun j => (g.map j).hom

/-- **The union functor** from the finite families of connected elements to the elements. -/
noncomputable def unionFunctor : IndexedFamily.{_, t} P.connected.Elements ⥤ P.Elements where
  obj := unionObj P hP
  map g := Functor.Elements.homMk (unionHom P g)
    (Subtype.ext (unionMarkedPairs_map _ _ fun j => (val_eq_map_of_hom (g.map j)).symm))
  map_id _ := Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)
  map_comp _ _ := Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)

theorem unionFunctor_map_hom {Φ Φ' : IndexedFamily.{_, t} P.connected.Elements} (g : Φ ⟶ Φ') :
    ((unionFunctor P hP).map g).hom = unionHom P g :=
  rfl

variable {P}

omit [Zero M] in
/-- Two morphisms into members of a family of connected elements with equal indices agree, up to
the transport, when they agree as maps into the union. -/
theorem eq_comp_eqToHom_of_union {Φ' : IndexedFamily.{_, t} P.connected.Elements}
    {Γ : P.connected.Elements} {j₁ j₂ : Φ'.Index} (e : j₁ = j₂) (a : Γ ⟶ Φ'.member j₁)
    (b : Γ ⟶ Φ'.member j₂)
    (hperm : ∀ v, (Sigma.mk j₁ (a.hom.perm v) : (union fun j => (Φ'.member j).obj).Index) =
      Sigma.mk j₂ (b.hom.perm v))
    (hmap : ∀ v, a.hom.map v = b.hom.map v ≫
      eqToHom (congrArg (union fun j => (Φ'.member j).obj).member (hperm v).symm)) :
    a = b ≫ eqToHom (congrArg Φ'.member e.symm) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  refine Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun v => ?_) fun v => ?_)
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (hperm v)).2
  · exact hmap v

instance faithful_unionFunctor : (unionFunctor P hP).Faithful where
  map_injective {Φ Φ'} {g₁ g₂} h := by
    have hh : unionHom P g₁ = unionHom P g₂ := congrArg Functor.Elements.Hom.hom h
    have hp : g₁.perm = g₂.perm := Equiv.ext fun j => by
      obtain ⟨v⟩ := (Φ.member j).val.2.2.1
      exact congrArg (fun f : (union fun j => (Φ.member j).obj) ⟶
        union fun j => (Φ'.member j).obj => (f.perm ⟨j, v⟩).1) hh
    refine IndexedFamily.Hom.ext' hp fun j => ?_
    exact eq_comp_eqToHom_of_union (DFunLike.congr_fun hp j) (g₁.map j) (g₂.map j)
      (fun v => congrArg (fun f : (union fun j => (Φ.member j).obj) ⟶
        union fun j => (Φ'.member j).obj => f.perm ⟨j, v⟩) hh)
      (fun v => IndexedFamily.Hom.map_eq_of_eq hh ⟨j, v⟩)

section Full

variable {Φ Φ' : IndexedFamily.{_, t} P.connected.Elements}
  (h : unionObj P hP Φ ⟶ unionObj P hP Φ')

/-- The part of `Φ'` met by the `j`-th part of `Φ` under a morphism of unions. -/
noncomputable def blockMap (j : Φ.Index) : Φ'.Index :=
  (h.hom.perm ⟨j, Classical.choice (Φ.member j).val.2.2.1⟩).1

theorem fst_perm_eq_of_meets (j : Φ.Index) {a b : (Φ.member j).obj.Index}
    (hab : Meets S (Φ.member j).obj (Φ.member j).val.1.pairs a b) :
    (h.hom.perm ⟨j, a⟩).1 = (h.hom.perm ⟨j, b⟩).1 := by
  obtain ⟨Q, hQ, x, hx, y, hy, rfl, rfl⟩ := hab
  have hR : Sym2.map (posMap S h.hom) (Sym2.map (blockPos S _ j) Q) ∈
      (unionObj P hP Φ').val.1.pairs := by
    rw [val_eq_map_of_hom h, MarkedPairs.map_pairs]
    exact mem_image_of_mem _ (map_blockPos_mem_unionPairs_iff.2 hQ)
  exact block_eq_of_mem_unionPairs hR
    (Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩)
    (Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨y, hy, rfl⟩, rfl⟩)

theorem fst_perm_eq_of_eqvGen (j : Φ.Index) {a b : (Φ.member j).obj.Index}
    (hab : Relation.EqvGen (Meets S (Φ.member j).obj (Φ.member j).val.1.pairs) a b) :
    (h.hom.perm ⟨j, a⟩).1 = (h.hom.perm ⟨j, b⟩).1 := by
  induction hab with
  | rel a b hab => exact fst_perm_eq_of_meets hP h j hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A morphism of unions sends the members of the `j`-th part of `Φ` to members of the
`blockMap h j`-th part of `Φ'`. -/
theorem blockMap_spec (j : Φ.Index) (v : (Φ.member j).obj.Index) :
    (h.hom.perm ⟨j, v⟩).1 = blockMap hP h j :=
  fst_perm_eq_of_eqvGen hP h j ((Φ.member j).val.2.2.2 _ _)

theorem blockMap_spec' (x : (union fun j => (Φ.member j).obj).Index) :
    (h.hom.perm x).1 = blockMap hP h x.1 :=
  blockMap_spec hP h x.1 x.2

theorem perm_inv_perm (x : (union fun j => (Φ.member j).obj).Index) :
    (Groupoid.inv h).hom.perm (h.hom.perm x) = x :=
  h.hom.perm.symm_apply_apply x

theorem perm_perm_inv (x : (union fun j => (Φ'.member j).obj).Index) :
    h.hom.perm ((Groupoid.inv h).hom.perm x) = x :=
  h.hom.perm.apply_symm_apply x

theorem blockMap_inv_blockMap (j : Φ.Index) :
    blockMap hP (Groupoid.inv h) (blockMap hP h j) = j := by
  obtain ⟨v⟩ := (Φ.member j).val.2.2.1
  exact (congrArg (blockMap hP (Groupoid.inv h)) (blockMap_spec hP h j v).symm).trans
    ((blockMap_spec' hP (Groupoid.inv h) (h.hom.perm ⟨j, v⟩)).symm.trans
      (congrArg Sigma.fst (perm_inv_perm hP h ⟨j, v⟩)))

theorem blockMap_blockMap_inv (j' : Φ'.Index) :
    blockMap hP h (blockMap hP (Groupoid.inv h) j') = j' := by
  obtain ⟨w⟩ := (Φ'.member j').val.2.2.1
  exact (congrArg (blockMap hP h) (blockMap_spec hP (Groupoid.inv h) j' w).symm).trans
    ((blockMap_spec' hP h ((Groupoid.inv h).hom.perm ⟨j', w⟩)).symm.trans
      (congrArg Sigma.fst (perm_perm_inv hP h ⟨j', w⟩)))

/-- The bijection of the parts of the two families induced by a morphism of unions. -/
noncomputable def blockEquiv : Φ.Index ≃ Φ'.Index where
  toFun := blockMap hP h
  invFun := blockMap hP (Groupoid.inv h)
  left_inv := blockMap_inv_blockMap hP h
  right_inv := blockMap_blockMap_inv hP h

/-- The member of the `blockMap h j`-th part of `Φ'` to which a morphism of unions sends a member
of the `j`-th part of `Φ`. -/
noncomputable def blockPerm (j : Φ.Index) (v : (Φ.member j).obj.Index) :
    (Φ'.member (blockMap hP h j)).obj.Index :=
  sigmaSnd (β := fun j => (Φ'.member j).obj.Index) (h.hom.perm ⟨j, v⟩) (blockMap_spec hP h j v)

theorem mk_blockPerm (j : Φ.Index) (v : (Φ.member j).obj.Index) :
    (Sigma.mk (blockMap hP h j) (blockPerm hP h j v) :
      (union fun j => (Φ'.member j).obj).Index) = h.hom.perm ⟨j, v⟩ :=
  sigma_mk_sigmaSnd _ _

theorem blockPerm_bijective (j : Φ.Index) : Function.Bijective (blockPerm hP h j) := by
  constructor
  · intro v v' hvv'
    have h1 : h.hom.perm ⟨j, v⟩ = h.hom.perm ⟨j, v'⟩ := (mk_blockPerm hP h j v).symm.trans
      ((congrArg (fun w => (Sigma.mk (blockMap hP h j) w :
        (union fun j => (Φ'.member j).obj).Index)) hvv').trans (mk_blockPerm hP h j v'))
    have h2 : (Sigma.mk j v : (union fun j => (Φ.member j).obj).Index) = ⟨j, v'⟩ :=
      h.hom.perm.injective h1
    exact eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  · intro w
    have hx : ((Groupoid.inv h).hom.perm ⟨blockMap hP h j, w⟩).1 = j :=
      (blockMap_spec' hP (Groupoid.inv h) ⟨blockMap hP h j, w⟩).trans
        (blockMap_inv_blockMap hP h j)
    refine ⟨sigmaSnd (β := fun j => (Φ.member j).obj.Index) _ hx, ?_⟩
    have h1 : h.hom.perm ⟨j, sigmaSnd (β := fun j => (Φ.member j).obj.Index) _ hx⟩ =
        ⟨blockMap hP h j, w⟩ :=
      (congrArg h.hom.perm (sigma_mk_sigmaSnd _ hx)).trans (perm_perm_inv hP h _)
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((mk_blockPerm hP h j _).trans h1)).2

/-- The morphism of families from the `j`-th part of `Φ` to the `blockMap h j`-th part of `Φ'`
induced by a morphism of unions. -/
noncomputable def blockHom (j : Φ.Index) :
    (Φ.member j).obj ⟶ (Φ'.member (blockMap hP h j)).obj :=
  (⟨Equiv.ofBijective _ (blockPerm_bijective hP h j), fun v => h.hom.map ⟨j, v⟩ ≫
    eqToHom (congrArg (union fun j => (Φ'.member j).obj).member (mk_blockPerm hP h j v).symm)⟩ :
    IndexedFamily.Hom _ _)

theorem posMap_blockPos (j : Φ.Index) (y : (Φ.member j).obj.Pos S) :
    posMap S h.hom (blockPos S _ j y) =
      blockPos S _ (blockMap hP h j) (posMap S (blockHom hP h j) y) :=
  (sigma_mk_map_eqToHom (mk_blockPerm hP h j y.1).symm (h.hom.map ⟨j, y.1⟩) y.2).symm

theorem map_posMap_map_blockPos (j : Φ.Index) (Q : Sym2 ((Φ.member j).obj.Pos S)) :
    Sym2.map (posMap S h.hom) (Sym2.map (blockPos S _ j) Q) =
      Sym2.map (blockPos S _ (blockMap hP h j)) (Sym2.map (posMap S (blockHom hP h j)) Q) := by
  refine Sym2.ind (fun a b => ?_) Q
  simp only [Sym2.map_mk, posMap_blockPos hP h j]

theorem map_blockHom (j : Φ.Index) :
    (Φ.member j).val.1.map (blockHom hP h j) = (Φ'.member (blockMap hP h j)).val.1 := by
  have hval := val_eq_map_of_hom h
  refine MarkedPairs.ext ?_ (funext fun Q' => ?_)
  · ext Q
    rw [MarkedPairs.map_pairs]
    constructor
    · intro hQ
      obtain ⟨Q₀, hQ₀, rfl⟩ := mem_image.1 hQ
      have h1 : Sym2.map (posMap S h.hom) (Sym2.map (blockPos S _ j) Q₀) ∈
          (unionObj P hP Φ').val.1.pairs := by
        rw [hval, MarkedPairs.map_pairs]
        exact mem_image_of_mem _ (map_blockPos_mem_unionPairs_iff.2 hQ₀)
      rw [map_posMap_map_blockPos] at h1
      exact map_blockPos_mem_unionPairs_iff.1 h1
    · intro hQ
      have h1 : Sym2.map (blockPos S _ (blockMap hP h j)) Q ∈ (unionObj P hP Φ').val.1.pairs :=
        map_blockPos_mem_unionPairs_iff.2 hQ
      rw [hval, MarkedPairs.map_pairs] at h1
      obtain ⟨R, hR, hRQ⟩ := mem_image.1 h1
      obtain ⟨j₁, Q₀, hQ₀, rfl⟩ := mem_unionPairs.1 hR
      rw [map_posMap_map_blockPos] at hRQ
      obtain rfl : j₁ = j := (blockEquiv hP h).injective (eq_of_map_blockPos_eq hRQ)
      rw [← Sym2.map.injective (blockPos_injective _) hRQ]
      exact mem_image_of_mem _ hQ₀
  · obtain ⟨Q, rfl⟩ : ∃ Q, Sym2.map (posMap S (blockHom hP h j)) Q = Q' :=
      ⟨Sym2.map (posEquiv S (blockHom hP h j)).symm Q', by
        rw [Sym2.map_map]
        exact (congrArg (Sym2.map · Q') (funext fun z => (posEquiv S _).apply_symm_apply z)).trans
          (congrFun Sym2.map_id' Q')⟩
    rw [MarkedPairs.map_marks_map]
    have h1 := congrArg (fun A : MarkedPairs S M _ =>
      A.marks (Sym2.map (posMap S h.hom) (Sym2.map (blockPos S _ j) Q))) hval
    simp only [MarkedPairs.map_marks_map] at h1
    rw [map_posMap_map_blockPos] at h1
    change unionMarks S _ (fun j => (Φ'.member j).val.1.marks) _ =
      unionMarks S _ (fun j => (Φ.member j).val.1.marks) _ at h1
    rw [unionMarks_map_blockPos, unionMarks_map_blockPos] at h1
    exact h1.symm

/-- The morphism of families of connected elements whose union is a given morphism of unions. -/
noncomputable def unionPreimage : Φ ⟶ Φ' :=
  (⟨blockEquiv hP h, fun j => Functor.Elements.homMk (blockHom hP h j)
    (Subtype.ext (map_blockHom hP h j))⟩ : IndexedFamily.Hom _ _)

theorem unionFunctor_map_unionPreimage : (unionFunctor P hP).map (unionPreimage hP h) = h :=
  Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun x => mk_blockPerm hP h x.1 x.2)
    fun _ => rfl)

end Full

instance full_unionFunctor : (unionFunctor P hP).Full where
  map_surjective h := ⟨unionPreimage hP h, unionFunctor_map_unionPreimage hP h⟩

variable (P) in
/-- The union functor is fully faithful. -/
noncomputable def unionFunctorFullyFaithful : (unionFunctor P hP).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

section Components

variable (Γ : P.Elements)

include hP in
/-- The union of the components of an element, moved along `componentsHom`, is the element. -/
theorem unionMarkedPairs_components_map :
    (unionMarkedPairs S _ (compMarkedPairs Γ)).map (componentsHom Γ) = Γ.val.1 := by
  refine MarkedPairs.ext ?_ (funext fun Q => ?_)
  · ext Q
    rw [MarkedPairs.map_pairs, mem_image]
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨j, Q', hQ', rfl⟩ := mem_unionPairs.1 hR
      rw [map_posMap_componentsHom]
      exact (mem_compPairs Γ).1 hQ'
    · intro hQ
      obtain ⟨Q', hQ', hQ'Q⟩ := exists_compPairs Γ hQ (Sym2.out_fst_mem Q) rfl
      exact ⟨_, mem_unionPairs.2 ⟨_, Q', hQ', rfl⟩, (map_posMap_componentsHom Γ _ Q').trans hQ'Q⟩
  · obtain ⟨R, rfl⟩ : ∃ R, Sym2.map (posMap S (componentsHom Γ)) R = Q :=
      ⟨Sym2.map (posEquiv S (componentsHom Γ)).symm Q, by
        rw [Sym2.map_map]
        exact (congrArg (Sym2.map · Q) (funext fun z => (posEquiv S _).apply_symm_apply z)).trans
          (congrFun Sym2.map_id' Q)⟩
    rw [MarkedPairs.map_marks_map]
    by_cases hR : ∃ j, ∀ z ∈ R, z.1.1 = j
    · obtain ⟨j, hj⟩ := hR
      obtain ⟨Q', rfl⟩ := exists_map_blockPos_iff.2 hj
      show unionMarks S _ (fun j => (compMarkedPairs Γ j).marks) (Sym2.map (blockPos S _ j) Q') =
        Γ.val.1.marks (Sym2.map (posMap S (componentsHom Γ)) (Sym2.map (blockPos S _ j) Q'))
      rw [unionMarks_map_blockPos, map_posMap_componentsHom]
      rfl
    · show unionMarks S _ (fun j => (compMarkedPairs Γ j).marks) R =
        Γ.val.1.marks (Sym2.map (posMap S (componentsHom Γ)) R)
      rw [unionMarks_of_forall_ne _ fun j hj => hR ⟨j, hj⟩]
      by_contra hne
      have hmem : Sym2.map (posMap S (componentsHom Γ)) R ∈ Γ.val.1.pairs := by
        by_contra hnot
        exact hne (hP.marks_eq_zero Γ.val.2 _ hnot).symm
      obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∈ R := ⟨R.out.1, Sym2.out_fst_mem R⟩
      have hc : ∀ z ∈ R, component Γ (posMap S (componentsHom Γ) z).1 = z.1.1 :=
        fun z _ => z.1.2.2
      exact hR ⟨_, fun z hz => (hc z hz).symm.trans (component_eq_of_mem Γ hmem
        (Sym2.mem_map.2 ⟨z, hz, rfl⟩) (Sym2.mem_map.2 ⟨z₀, hz₀, rfl⟩))⟩

include hP in
theorem holds_compMarkedPairs (j : CompIndex Γ) :
    P.holds (compFamily Γ j) (compMarkedPairs Γ j) := by
  have h1 : P.holds (union (compFamily Γ)) (unionMarkedPairs S _ (compMarkedPairs Γ)) := by
    rw [← P.holds_map (componentsHom Γ), unionMarkedPairs_components_map hP Γ]
    exact Γ.val.2
  exact (hP.holds_union_iff _ _).1 h1 j

/-- **The components of an element**: the family of the connected elements on its components. -/
noncomputable abbrev components : IndexedFamily.{_, t} P.connected.Elements :=
  ⟨CompIndex Γ, fun j => Functor.elementsMk (pairSets P.connected) (compFamily Γ j)
    ⟨compMarkedPairs Γ j, holds_compMarkedPairs hP Γ j, famConnected_compPairs Γ j⟩⟩

end Components

instance essSurj_unionFunctor : (unionFunctor P hP).EssSurj where
  mem_essImage Γ := ⟨components hP Γ, ⟨(Groupoid.isoEquivHom _ _).symm
    (Functor.Elements.homMk (componentsHom Γ)
      (Subtype.ext (unionMarkedPairs_components_map hP Γ)))⟩⟩

/-- **The union functor is an equivalence**: the groupoid of the elements of a local property is
equivalent to the groupoid of the finite families of its connected elements. -/
instance isEquivalence_unionFunctor : (unionFunctor P hP).IsEquivalence where

end Union

end PairProperty

end IndexedFamily

end Contraction
