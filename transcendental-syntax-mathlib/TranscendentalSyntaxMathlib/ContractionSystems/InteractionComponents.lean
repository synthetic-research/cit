import TranscendentalSyntaxMathlib.ContractionSystems.ContractionOfProducts
import TranscendentalSyntaxMathlib.ContractionSystems.Interactions

/-!
# The components of an interaction

Paper II (Algebra) at main 0e8f3800, the step *Components* of the proof of Theorem 3.15 (ALG-022):
the pairs of a matching make a graph on the members of a family, and an interaction is the union
of the connected interactions on its components; weights multiply, degrees add, and under (C1),
(C2) and (C3) values multiply. So the groupoid of the interactions of a selection is equivalent to
the groupoid of the finite families of its connected interactions, by a functor that keeps
weights, degrees and values.

* `unionFamily G`: the union of finitely many families, indexed by pairs `(j, v)`; `unionPairs`:
  the union of sets of pairs, one for each family; `famValue_unionPairs`: under (C1)–(C3) the value
  of a union of matchings is the product of their values, through `averagedValue_listProd`.
* `unionFunctor X σ`: from the families of connected interactions to the interactions, fully
  faithful (`unionFunctorFullyFaithful`: a morphism of unions carries the members of one
  interaction to the members of one interaction, `blockEquiv`), essentially surjective
  (`components Γ`: the connected interactions on the components of `Γ`, numbered by `component`),
  and keeping weights, degrees and values (`keeps_unionFunctor`).
* `algebraSeries_interactionsValued`: the series of the interactions of a selection is the
  exponential of the series of its connected interactions.

The package declarations used are `listProd`, `PairwiseApart` and their lemmas,
`GroupoidOver.FamPos`, `posMap`, `placedPos`, `IsPlacement`, `placedConf`, `IsFamMatching`,
`famMarks`, `FamComplete`, `Meets`, `FamConnected`, `famValue` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`), `pairSets`, `Interactions`,
`ConnectedInteractions`, `pairsValued`, `interactionsValued`, `connectedValued` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`), `averagedValue`,
`averagedValue_empty` and `averagedValue_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`), `isMatching_mul_union`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOfProducts.lean`), `isMatching_empty`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), `classOf_one`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`), `IndexedFamily` with its
groupoid (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), `FiniteFamily` with its
groupoid and `ValuedGroupoid.families` (`TranscendentalSyntaxMathlib/Algebra/FamilySeries.lean`),
`ValuedGroupoid.Keeps` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), and
`algebraSeries_eq_of_fullyFaithful` and `seriesExp_algebraSeries`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory

universe u v

/-- A point of `Sym2 β` whose two points lie in the image of `f` is the image of a point of
`Sym2 α`. -/
theorem Sym2.exists_map_eq {α β : Type*} {f : α → β} {P : Sym2 β} (h : ∀ b ∈ P, ∃ a, f a = b) :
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

/-- Equal morphisms of indexed families have equal components, up to the transport along the equal
values of their bijections. -/
theorem IndexedFamily.Hom.map_eq_of_eq {Y : Type u} [Groupoid.{v} Y] {F F' : IndexedFamily Y}
    {f g : F ⟶ F'} (h : f = g) (i : F.Index) :
    f.map i = g.map i ≫
      eqToHom (congrArg F'.member (congrArg (fun f : F ⟶ F' => f.perm i) h).symm) := by
  subst h
  simp

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

/-! ## Products of lists of configurations -/

/-- The product of a concatenation of lists of configurations with pairwise disjoint positions is
the product of the products of the lists. -/
theorem listProd_flatMap {ι : Type*} (f : ι → List Conf) :
    ∀ l : List ι, K.PairwiseApart (l.flatMap f) →
      K.listProd (l.flatMap f) = K.listProd (l.map fun j => K.listProd (f j))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [K.listProd_append h, List.map_cons, listProd_cons,
      listProd_flatMap f l (List.pairwise_append.1 h).2.1]

/-- **The value of a product of finitely many configurations**: under (C1) and (C3), for
configurations with pairwise disjoint positions and a matching of each, the union of the matchings
is a matching of the product, and its averaged value is the product of their averaged values. -/
theorem averagedValue_listProd [CharZero k] [Infinite Pos] (h1 : K.TypesKept) (h3 : K.Local)
    {ι : Type*} [DecidableEq ι] (D : ι → Conf) (M : ι → Finset (Sym2 Pos)) :
    ∀ l : List ι, K.PairwiseApart (l.map D) → (∀ j ∈ l, K.IsMatching (D j) (M j)) →
      K.IsMatching (K.listProd (l.map D)) (l.toFinset.biUnion M) ∧
        K.averagedValue (K.listProd (l.map D)) (l.toFinset.biUnion M) =
          (l.map fun j => K.averagedValue (D j) (M j)).prod
  | [], _, _ => by
    refine ⟨K.isMatching_empty _, ?_⟩
    rw [List.map_nil, listProd_nil, List.toFinset_nil, Finset.biUnion_empty, List.map_nil,
      List.prod_nil, averagedValue_empty, K.classOf_one]
    rfl
  | a :: l, hl, hM => by
    rw [List.map_cons, PairwiseApart, List.pairwise_cons] at hl
    have ih := averagedValue_listProd h1 h3 D M l hl.2 fun j hj => hM j (List.mem_cons_of_mem a hj)
    have hd : Disjoint (K.positions (D a)) (K.positions (K.listProd (l.map D))) :=
      K.disjoint_positions_listProd hl.2 hl.1
    have ha := hM a List.mem_cons_self
    rw [List.map_cons, listProd_cons, List.toFinset_cons, Finset.biUnion_insert, List.map_cons,
      List.prod_cons]
    exact ⟨K.isMatching_mul_union hd ha ih.1,
      by rw [K.averagedValue_mul h1 h3 _ rfl hd ha ih.1, ih.2]⟩

namespace GroupoidOver

variable {Y : Type u} [Groupoid.{v} Y] {X : K.GroupoidOver Y}

/-! ## Unions of families -/

/-- The union of finitely many families, indexed by the pairs `(j, v)` of a family `j` and one of
its members `v`. -/
def unionFamily {n : ℕ} (G : Fin n → IndexedFamily Y) : IndexedFamily Y :=
  ⟨Σ j, (G j).Index, fun x => (G x.1).member x.2⟩

variable {n : ℕ} {G : Fin n → IndexedFamily Y}

variable (X) in
/-- The positions of the `j`-th family among the positions of the union. -/
def blockPos (G : Fin n → IndexedFamily Y) (j : Fin n) (y : X.FamPos (G j)) :
    X.FamPos (unionFamily G) :=
  ⟨⟨j, y.1⟩, y.2⟩

theorem blockPos_injective (j : Fin n) : Function.Injective (X.blockPos G j) := by
  rintro ⟨v, r⟩ ⟨w, s⟩ h
  have h0 : (⟨j, v⟩ : Σ j, (G j).Index) = ⟨j, w⟩ := congrArg Sigma.fst h
  have h1 : v = w := eq_of_heq (Sigma.mk.inj_iff.1 h0).2
  subst h1
  have h2 : r = s := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [h2]

theorem fst_fst_of_mem_map_blockPos {j : Fin n} {Q : Sym2 (X.FamPos (G j))}
    {z : X.FamPos (unionFamily G)} (hz : z ∈ Sym2.map (X.blockPos G j) Q) : z.1.1 = j := by
  obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hz
  rfl

theorem eq_of_map_blockPos_eq {j j' : Fin n} {Q : Sym2 (X.FamPos (G j))}
    {Q' : Sym2 (X.FamPos (G j'))}
    (h : Sym2.map (X.blockPos G j) Q = Sym2.map (X.blockPos G j') Q') :
    j = j' := by
  have hz : X.blockPos G j Q.out.1 ∈ Sym2.map (X.blockPos G j) Q :=
    Sym2.mem_map.2 ⟨_, Sym2.out_fst_mem Q, rfl⟩
  rw [h] at hz
  exact fst_fst_of_mem_map_blockPos (G := G) (X := X) hz

variable (X) in
/-- The union of sets of pairs of positions, one set for each family, as pairs of positions of
the union. -/
def unionPairs (G : Fin n → IndexedFamily Y) (M : ∀ j, Finset (Sym2 (X.FamPos (G j)))) :
    Finset (Sym2 (X.FamPos (unionFamily G))) :=
  univ.biUnion fun j => (M j).image (Sym2.map (X.blockPos G j))

variable {M : ∀ j, Finset (Sym2 (X.FamPos (G j)))}

theorem mem_unionPairs {P : Sym2 (X.FamPos (unionFamily G))} :
    P ∈ X.unionPairs G M ↔ ∃ j, ∃ Q ∈ M j, Sym2.map (X.blockPos G j) Q = P := by
  simp only [unionPairs, mem_biUnion, mem_univ, true_and, mem_image]

theorem map_blockPos_mem_unionPairs_iff {j : Fin n} {Q : Sym2 (X.FamPos (G j))} :
    Sym2.map (X.blockPos G j) Q ∈ X.unionPairs G M ↔ Q ∈ M j := by
  constructor
  · intro h
    obtain ⟨j', Q', hQ', hQQ'⟩ := mem_unionPairs.1 h
    obtain rfl := eq_of_map_blockPos_eq hQQ'
    rwa [← Sym2.map.injective (blockPos_injective j') hQQ']
  · intro h
    exact mem_unionPairs.2 ⟨j, Q, h, rfl⟩

theorem block_eq_of_mem_unionPairs {P : Sym2 (X.FamPos (unionFamily G))}
    (hP : P ∈ X.unionPairs G M) {z z' : X.FamPos (unionFamily G)} (hz : z ∈ P) (hz' : z' ∈ P) :
    z.1.1 = z'.1.1 := by
  obtain ⟨j, Q, -, rfl⟩ := mem_unionPairs.1 hP
  rw [fst_fst_of_mem_map_blockPos hz, fst_fst_of_mem_map_blockPos hz']

theorem isFamMatching_unionPairs (hM : ∀ j, X.IsFamMatching (G j) (M j)) :
    X.IsFamMatching (unionFamily G) (X.unionPairs G M) := by
  refine ⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩
  · obtain ⟨j, Q, hQ, rfl⟩ := mem_unionPairs.1 hP
    exact (isPairOf_map_iff (blockPos_injective j)
      (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (fun _ => rfl) Q).2 ((hM j).1 Q hQ)
  · obtain ⟨j, Q, hQ, rfl⟩ := mem_unionPairs.1 hP
    obtain ⟨j', Q', hQ', rfl⟩ := mem_unionPairs.1 hP'
    by_cases hj : j = j'
    · subst hj
      exact (disjoint_toFinset_map_iff (blockPos_injective j) Q Q').2
        ((hM j).2 Q hQ Q' hQ' fun h => hne (h ▸ rfl))
    · refine Finset.disjoint_left.2 fun z hz hz' => hj ?_
      rw [Sym2.mem_toFinset] at hz hz'
      exact (fst_fst_of_mem_map_blockPos hz).symm.trans (fst_fst_of_mem_map_blockPos hz')

theorem famComplete_unionPairs (q : Set Ty) (hM : ∀ j, X.FamComplete q (G j) (M j)) :
    X.FamComplete q (unionFamily G) (X.unionPairs G M) := by
  rintro ⟨⟨j, v⟩, r⟩ hx
  obtain ⟨Q, hQ, hxQ⟩ := hM j ⟨v, r⟩ hx
  exact ⟨_, mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩, Sym2.mem_map.2 ⟨⟨v, r⟩, hxQ, rfl⟩⟩

theorem famMarks_unionPairs (m : Sym2 Ty → k) :
    X.famMarks m (unionFamily G) (X.unionPairs G M) = ∏ j, X.famMarks m (G j) (M j) := by
  rw [famMarks, unionPairs, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_image fun Q _ Q' _ h => Sym2.map.injective (blockPos_injective j) h]
    refine Finset.prod_congr rfl fun Q _ => ?_
    rw [Sym2.map_map]
    rfl
  · intro j _ j' _ hj
    refine Finset.disjoint_left.2 fun P hP hP' => hj ?_
    obtain ⟨Q, -, rfl⟩ := mem_image.1 hP
    obtain ⟨Q', -, hQQ'⟩ := mem_image.1 hP'
    exact eq_of_map_blockPos_eq hQQ'.symm

/-! ## The value of a union -/

theorem image_unionPairs_placedPos (π : (unionFamily G).Index → Equiv.Perm Pos) :
    (X.unionPairs G M).image (Sym2.map (X.placedPos (unionFamily G) π)) =
      ((univ : Finset (Fin n)).toList.toFinset).biUnion fun j =>
        (M j).image (Sym2.map (X.placedPos (G j) fun v => π ⟨j, v⟩)) := by
  rw [toList_toFinset, unionPairs, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun j _ => ?_
  rw [Finset.image_image]
  refine Finset.image_congr fun Q _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  rfl

theorem placedConf_unionFamily {π : (unionFamily G).Index → Equiv.Perm Pos}
    (hπ : X.IsPlacement (unionFamily G) π) :
    X.placedConf (unionFamily G) π =
      K.listProd ((univ : Finset (Fin n)).toList.map fun j =>
        X.placedConf (G j) fun v => π ⟨j, v⟩) := by
  let L : List (unionFamily G).Index :=
    (univ : Finset (Fin n)).toList.flatMap fun j => (univ : Finset (G j).Index).toList.map
      (Sigma.mk j)
  have hperm : (univ : Finset (unionFamily G).Index).toList.Perm L := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun x => ?_
    · refine List.nodup_flatMap.2 ⟨fun j _ => (nodup_toList _).map sigma_mk_injective, ?_⟩
      refine (nodup_toList _).imp fun {j j'} hjj' => ?_
      show List.Disjoint _ _
      intro x hx hx'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v', -, hv'⟩ := List.mem_map.1 hx'
      exact hjj' (congrArg Sigma.fst hv').symm
    · simp only [mem_toList, mem_univ, true_iff]
      exact List.mem_flatMap.2 ⟨x.1, mem_toList.2 (mem_univ _),
        List.mem_map.2 ⟨x.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have hapart := pairwiseApart_placedList hπ
  have hL : (L.map fun x => π x • X.config ((unionFamily G).member x)) =
      (univ : Finset (Fin n)).toList.flatMap fun j => X.placedList (G j) fun v => π ⟨j, v⟩ := by
    simp only [L, List.map_flatMap]
    congr 1
    funext j
    exact List.map_map.trans rfl
  rw [placedConf, placedList, K.listProd_perm (hperm.map _) hapart, hL, K.listProd_flatMap]
  · rfl
  · rw [← hL]
    exact ((hperm.map _).pairwise_iff fun {_ _} h => h.symm).1 hapart

section Value

variable [Infinite Pos]

/-- **The value of a union of matchings** (the step *Components* of the proof of Theorem 3.15,
ALG-022): under (C1), (C2) and (C3), `val(Γ) = ∏_j val(Γ_j)`. -/
theorem famValue_unionPairs [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local)
    (hM : ∀ j, X.IsFamMatching (G j) (M j)) :
    X.famValue (unionFamily G) (X.unionPairs G M) = ∏ j, X.famValue (G j) (M j) := by
  have hπ := X.isPlacement_placement (unionFamily G)
  set π := X.placement (unionFamily G)
  have hπj : ∀ j, X.IsPlacement (G j) fun v => π ⟨j, v⟩ := fun j y y' h =>
    blockPos_injective j (@hπ (X.blockPos G j y) (X.blockPos G j y') h)
  have hapart : K.PairwiseApart ((univ : Finset (Fin n)).toList.map fun j =>
      X.placedConf (G j) fun v => π ⟨j, v⟩) := by
    rw [PairwiseApart, List.pairwise_map]
    refine (nodup_toList _).imp fun {j j'} hjj' => Finset.disjoint_left.2 fun p hp hp' => hjj' ?_
    obtain ⟨y, rfl⟩ := (mem_positions_placedConf (hπj j)).1 hp
    obtain ⟨y', hy'⟩ := (mem_positions_placedConf (hπj j')).1 hp'
    exact (congrArg (fun z => z.1.1)
      (@hπ (X.blockPos G j' y') (X.blockPos G j y) hy')).symm
  have h := averagedValue_listProd h1 h3 (fun j => X.placedConf (G j) fun v => π ⟨j, v⟩)
    (fun j => (M j).image (Sym2.map (X.placedPos (G j) fun v => π ⟨j, v⟩)))
    (univ : Finset (Fin n)).toList hapart
    fun j _ => (isFamMatching_iff (hπj j)).1 (hM j)
  rw [famValue, placedConf_unionFamily hπ, image_unionPairs_placedPos, h.2, Finset.prod_map_toList]
  exact Finset.prod_congr rfl fun j _ => (famValue_eq h1 h2 (hπj j) (hM j)).symm

end Value

theorem sigma_mk_toEquiv_eqToHom {F' : IndexedFamily Y} {a b : F'.Index} (e : a = b) {y₀ : Y}
    (g : y₀ ⟶ F'.member a) (r : K.positions (X.config y₀)) :
    (⟨b, ConfigurationHom.toEquiv (X.proj.map (g ≫ eqToHom (congrArg F'.member e))) r⟩ :
      X.FamPos F') = ⟨a, ConfigurationHom.toEquiv (X.proj.map g) r⟩ := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]

/-! ## The union functor -/

section Union

variable {σ : Selection k Ty}

variable (X σ) in
/-- The union of a family of connected interactions, an interaction. -/
noncomputable abbrev unionObj (Φ : FiniteFamily (X.ConnectedInteractions σ)) : X.Interactions σ :=
  Functor.elementsMk (pairSets (X.interactionProperty σ)) (unionFamily fun j => (Φ.member j).obj)
    ⟨X.unionPairs _ fun j => (Φ.member j).val.1,
      And.intro (isFamMatching_unionPairs fun j => (Φ.member j).val.2.1.1)
        (And.intro (famComplete_unionPairs σ.required fun j => (Φ.member j).val.2.1.2.1) (by
          rw [famMarks_unionPairs]
          exact Finset.prod_ne_zero_iff.2 fun j _ => (Φ.member j).val.2.1.2.2))⟩

/-- The union of a morphism of families of connected interactions. -/
def unionHom {Φ Φ' : FiniteFamily (X.ConnectedInteractions σ)} (g : Φ ⟶ Φ') :
    (unionFamily fun j => (Φ.member j).obj) ⟶ unionFamily fun j => (Φ'.member j).obj :=
  IndexedFamily.Hom.mk (F := unionFamily fun j => (Φ.member j).obj)
    (F' := unionFamily fun j => (Φ'.member j).obj)
    (Equiv.sigmaCongr g.perm fun j => (g.map j).hom.perm) fun x => (g.map x.1).hom.map x.2

theorem image_unionPairs_unionHom {Φ Φ' : FiniteFamily (X.ConnectedInteractions σ)}
    (g : Φ ⟶ Φ') :
    (X.unionPairs _ fun j => (Φ.member j).val.1).image (Sym2.map (X.posMap (unionHom g))) =
      X.unionPairs _ fun j => (Φ'.member j).val.1 := by
  ext P
  rw [mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨j, Q, hQ, rfl⟩ := mem_unionPairs.1 hR
    refine mem_unionPairs.2 ⟨g.perm j, Sym2.map (X.posMap (g.map j).hom) Q, ?_, ?_⟩
    · rw [val_eq_image_of_hom (g.map j)]
      exact mem_image_of_mem _ hQ
    · rw [Sym2.map_map, Sym2.map_map]
      rfl
  · intro hP
    obtain ⟨j', Q', hQ', rfl⟩ := mem_unionPairs.1 hP
    obtain ⟨j, rfl⟩ := g.perm.surjective j'
    rw [val_eq_image_of_hom (g.map j)] at hQ'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
    refine ⟨_, mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩, ?_⟩
    rw [Sym2.map_map, Sym2.map_map]
    rfl

variable (X σ) in
/-- **The union functor** from the families of connected interactions of a selection to its
interactions. -/
noncomputable def unionFunctor : FiniteFamily (X.ConnectedInteractions σ) ⥤ X.Interactions σ where
  obj := X.unionObj σ
  map g := Functor.Elements.homMk (unionHom g) (Subtype.ext (image_unionPairs_unionHom g))
  map_id _ := Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)
  map_comp _ _ := Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)

theorem unionFunctor_map_hom {Φ Φ' : FiniteFamily (X.ConnectedInteractions σ)} (g : Φ ⟶ Φ') :
    ((X.unionFunctor σ).map g).hom = unionHom g :=
  rfl

/-- Two morphisms into members of a family of connected interactions with equal indices agree, up
to the transport, when they agree as maps into the union. -/
theorem eq_comp_eqToHom_of_union {Φ' : FiniteFamily (X.ConnectedInteractions σ)}
    {Γ : X.ConnectedInteractions σ} {j₁ j₂ : Fin Φ'.size} (e : j₁ = j₂) (a : Γ ⟶ Φ'.member j₁)
    (b : Γ ⟶ Φ'.member j₂)
    (hperm : ∀ v, (Sigma.mk j₁ (a.hom.perm v) : (unionFamily fun j => (Φ'.member j).obj).Index) =
      Sigma.mk j₂ (b.hom.perm v))
    (hmap : ∀ v, a.hom.map v = b.hom.map v ≫
      eqToHom (congrArg (unionFamily fun j => (Φ'.member j).obj).member (hperm v).symm)) :
    a = b ≫ eqToHom (congrArg Φ'.member e.symm) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  refine Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun v => ?_) fun v => ?_)
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (hperm v)).2
  · exact hmap v

instance faithful_unionFunctor : (X.unionFunctor σ).Faithful where
  map_injective {Φ Φ'} {g₁ g₂} h := by
    have hh : unionHom g₁ = unionHom g₂ := congrArg Functor.Elements.Hom.hom h
    have hp : g₁.perm = g₂.perm := Equiv.ext fun j => by
      obtain ⟨v⟩ := (Φ.member j).val.2.2.1
      exact congrArg (fun f : (unionFamily fun j => (Φ.member j).obj) ⟶
        unionFamily fun j => (Φ'.member j).obj => (f.perm ⟨j, v⟩).1) hh
    refine FiniteFamily.Hom.ext' hp fun j => ?_
    exact eq_comp_eqToHom_of_union (DFunLike.congr_fun hp j) (g₁.map j) (g₂.map j)
      (fun v => congrArg (fun f : (unionFamily fun j => (Φ.member j).obj) ⟶
        unionFamily fun j => (Φ'.member j).obj => f.perm ⟨j, v⟩) hh)
      (fun v => IndexedFamily.Hom.map_eq_of_eq hh ⟨j, v⟩)

section Full

variable {Φ Φ' : FiniteFamily (X.ConnectedInteractions σ)}
  (h : X.unionObj σ Φ ⟶ X.unionObj σ Φ')

/-- The interaction of `Φ'` met by the `j`-th interaction of `Φ` under a morphism of unions. -/
noncomputable def blockMap (j : Fin Φ.size) : Fin Φ'.size :=
  (h.hom.perm ⟨j, Classical.choice (Φ.member j).val.2.2.1⟩).1

theorem fst_perm_eq_of_meets (j : Fin Φ.size) {a b : (Φ.member j).obj.Index}
    (hab : X.Meets (Φ.member j).obj (Φ.member j).val.1 a b) :
    (h.hom.perm ⟨j, a⟩).1 = (h.hom.perm ⟨j, b⟩).1 := by
  obtain ⟨P, hP, x, hx, y, hy, rfl, rfl⟩ := hab
  have hR : Sym2.map (X.posMap h.hom) (Sym2.map (X.blockPos _ j) P) ∈
      (X.unionObj σ Φ').val.1 := by
    rw [val_eq_image_of_hom h]
    exact mem_image_of_mem _ (map_blockPos_mem_unionPairs_iff.2 hP)
  exact block_eq_of_mem_unionPairs hR
    (Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩)
    (Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨y, hy, rfl⟩, rfl⟩)

theorem fst_perm_eq_of_eqvGen (j : Fin Φ.size) {a b : (Φ.member j).obj.Index}
    (hab : Relation.EqvGen (X.Meets (Φ.member j).obj (Φ.member j).val.1) a b) :
    (h.hom.perm ⟨j, a⟩).1 = (h.hom.perm ⟨j, b⟩).1 := by
  induction hab with
  | rel a b hab => exact fst_perm_eq_of_meets h j hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A morphism of unions sends the members of the `j`-th interaction of `Φ` to members of the
`blockMap h j`-th interaction of `Φ'`. -/
theorem blockMap_spec (j : Fin Φ.size) (v : (Φ.member j).obj.Index) :
    (h.hom.perm ⟨j, v⟩).1 = blockMap h j :=
  fst_perm_eq_of_eqvGen h j ((Φ.member j).val.2.2.2 _ _)

theorem blockMap_spec' (x : (unionFamily fun j => (Φ.member j).obj).Index) :
    (h.hom.perm x).1 = blockMap h x.1 :=
  blockMap_spec h x.1 x.2

theorem perm_inv_perm (x : (unionFamily fun j => (Φ.member j).obj).Index) :
    (Groupoid.inv h).hom.perm (h.hom.perm x) = x :=
  h.hom.perm.symm_apply_apply x

theorem perm_perm_inv (x : (unionFamily fun j => (Φ'.member j).obj).Index) :
    h.hom.perm ((Groupoid.inv h).hom.perm x) = x :=
  h.hom.perm.apply_symm_apply x

theorem blockMap_inv_blockMap (j : Fin Φ.size) :
    blockMap (Groupoid.inv h) (blockMap h j) = j := by
  obtain ⟨v⟩ := (Φ.member j).val.2.2.1
  exact (congrArg (blockMap (Groupoid.inv h)) (blockMap_spec h j v).symm).trans
    ((blockMap_spec' (Groupoid.inv h) (h.hom.perm ⟨j, v⟩)).symm.trans
      (congrArg Sigma.fst (perm_inv_perm h ⟨j, v⟩)))

theorem blockMap_blockMap_inv (j' : Fin Φ'.size) :
    blockMap h (blockMap (Groupoid.inv h) j') = j' := by
  obtain ⟨w⟩ := (Φ'.member j').val.2.2.1
  exact (congrArg (blockMap h) (blockMap_spec (Groupoid.inv h) j' w).symm).trans
    ((blockMap_spec' h ((Groupoid.inv h).hom.perm ⟨j', w⟩)).symm.trans
      (congrArg Sigma.fst (perm_perm_inv h ⟨j', w⟩)))

/-- The bijection of the interactions of the two families induced by a morphism of unions. -/
noncomputable def blockEquiv : Fin Φ.size ≃ Fin Φ'.size where
  toFun := blockMap h
  invFun := blockMap (Groupoid.inv h)
  left_inv := blockMap_inv_blockMap h
  right_inv := blockMap_blockMap_inv h

/-- The member of the `blockMap h j`-th interaction of `Φ'` to which a morphism of unions sends a
member of the `j`-th interaction of `Φ`. -/
noncomputable def blockPerm (j : Fin Φ.size) (v : (Φ.member j).obj.Index) :
    (Φ'.member (blockMap h j)).obj.Index :=
  sigmaSnd (β := fun j => (Φ'.member j).obj.Index) (h.hom.perm ⟨j, v⟩) (blockMap_spec h j v)

theorem mk_blockPerm (j : Fin Φ.size) (v : (Φ.member j).obj.Index) :
    (Sigma.mk (blockMap h j) (blockPerm h j v) : (unionFamily fun j => (Φ'.member j).obj).Index) =
      h.hom.perm ⟨j, v⟩ :=
  sigma_mk_sigmaSnd _ _

theorem blockPerm_bijective (j : Fin Φ.size) : Function.Bijective (blockPerm h j) := by
  constructor
  · intro v v' hvv'
    have h1 : h.hom.perm ⟨j, v⟩ = h.hom.perm ⟨j, v'⟩ := (mk_blockPerm h j v).symm.trans
      ((congrArg (fun w => (Sigma.mk (blockMap h j) w :
        (unionFamily fun j => (Φ'.member j).obj).Index)) hvv').trans (mk_blockPerm h j v'))
    have h2 : (Sigma.mk j v : (unionFamily fun j => (Φ.member j).obj).Index) = ⟨j, v'⟩ :=
      h.hom.perm.injective h1
    exact eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  · intro w
    have hx : ((Groupoid.inv h).hom.perm ⟨blockMap h j, w⟩).1 = j :=
      (blockMap_spec' (Groupoid.inv h) ⟨blockMap h j, w⟩).trans (blockMap_inv_blockMap h j)
    refine ⟨sigmaSnd (β := fun j => (Φ.member j).obj.Index) _ hx, ?_⟩
    have h1 : h.hom.perm ⟨j, sigmaSnd (β := fun j => (Φ.member j).obj.Index) _ hx⟩ =
        ⟨blockMap h j, w⟩ :=
      (congrArg h.hom.perm (sigma_mk_sigmaSnd _ hx)).trans (perm_perm_inv h _)
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((mk_blockPerm h j _).trans h1)).2

/-- The morphism of families from the `j`-th interaction of `Φ` to the `blockMap h j`-th of `Φ'`
induced by a morphism of unions. -/
noncomputable def blockHom (j : Fin Φ.size) : (Φ.member j).obj ⟶ (Φ'.member (blockMap h j)).obj :=
  (⟨Equiv.ofBijective _ (blockPerm_bijective h j), fun v => h.hom.map ⟨j, v⟩ ≫
    eqToHom (congrArg (unionFamily fun j => (Φ'.member j).obj).member (mk_blockPerm h j v).symm)⟩ :
    IndexedFamily.Hom _ _)

theorem posMap_blockPos (j : Fin Φ.size) (y : X.FamPos (Φ.member j).obj) :
    X.posMap h.hom (X.blockPos _ j y) = X.blockPos _ (blockMap h j) (X.posMap (blockHom h j) y) :=
  (sigma_mk_toEquiv_eqToHom (mk_blockPerm h j y.1).symm (h.hom.map ⟨j, y.1⟩) y.2).symm

theorem map_posMap_map_blockPos (j : Fin Φ.size) (P : Sym2 (X.FamPos (Φ.member j).obj)) :
    Sym2.map (X.posMap h.hom) (Sym2.map (X.blockPos _ j) P) =
      Sym2.map (X.blockPos _ (blockMap h j)) (Sym2.map (X.posMap (blockHom h j)) P) := by
  refine Sym2.ind (fun a b => ?_) P
  simp only [Sym2.map_mk, posMap_blockPos h j]

theorem image_blockHom (j : Fin Φ.size) :
    (Φ.member j).val.1.image (Sym2.map (X.posMap (blockHom h j))) =
      (Φ'.member (blockMap h j)).val.1 := by
  have hval := val_eq_image_of_hom h
  ext Q
  constructor
  · intro hQ
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hQ
    have h1 : Sym2.map (X.posMap h.hom) (Sym2.map (X.blockPos _ j) P) ∈
        (X.unionObj σ Φ').val.1 := by
      rw [hval]
      exact mem_image_of_mem _ (map_blockPos_mem_unionPairs_iff.2 hP)
    rw [map_posMap_map_blockPos] at h1
    exact map_blockPos_mem_unionPairs_iff.1 h1
  · intro hQ
    have h1 : Sym2.map (X.blockPos _ (blockMap h j)) Q ∈ (X.unionObj σ Φ').val.1 :=
      map_blockPos_mem_unionPairs_iff.2 hQ
    rw [hval] at h1
    obtain ⟨R, hR, hRQ⟩ := mem_image.1 h1
    obtain ⟨j₁, P, hP, rfl⟩ := mem_unionPairs.1 hR
    rw [map_posMap_map_blockPos] at hRQ
    obtain rfl : j₁ = j := (blockEquiv h).injective (eq_of_map_blockPos_eq hRQ)
    rw [← Sym2.map.injective (blockPos_injective _) hRQ]
    exact mem_image_of_mem _ hP

/-- The morphism of families of connected interactions whose union is a given morphism of
unions. -/
noncomputable def unionPreimage : Φ ⟶ Φ' :=
  (⟨blockEquiv h, fun j => Functor.Elements.homMk (blockHom h j)
    (Subtype.ext (image_blockHom h j))⟩ : FiniteFamily.Hom _ _)

theorem unionFunctor_map_unionPreimage : (X.unionFunctor σ).map (unionPreimage h) = h :=
  Functor.Elements.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun x => mk_blockPerm h x.1 x.2)
    fun _ => rfl)

end Full

instance full_unionFunctor : (X.unionFunctor σ).Full where
  map_surjective h := ⟨unionPreimage h, unionFunctor_map_unionPreimage h⟩

variable (X σ) in
/-- The union functor is fully faithful. -/
noncomputable def unionFunctorFullyFaithful : (X.unionFunctor σ).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-! ## The components of an interaction -/

section Components

variable (Γ : X.Interactions σ)

/-- The number of components of an interaction. -/
noncomputable abbrev numComponents : ℕ := Nat.card (Quot (X.Meets Γ.obj Γ.val.1))

/-- The component of a member of an interaction, numbered. -/
noncomputable def component (v : Γ.obj.Index) : Fin (numComponents Γ) :=
  Finite.equivFin _ (Quot.mk _ v)

theorem component_eq_iff {v w : Γ.obj.Index} :
    component Γ v = component Γ w ↔ Relation.EqvGen (X.Meets Γ.obj Γ.val.1) v w :=
  ⟨fun h => Quot.eqvGen_exact ((Finite.equivFin _).injective h),
    fun h => congrArg (Finite.equivFin (Quot (X.Meets Γ.obj Γ.val.1))) (Quot.eqvGen_sound h)⟩

theorem component_eq_of_mem {P : Sym2 (X.FamPos Γ.obj)} (hP : P ∈ Γ.val.1)
    {x y : X.FamPos Γ.obj} (hx : x ∈ P) (hy : y ∈ P) : component Γ x.1 = component Γ y.1 :=
  (component_eq_iff Γ).2 (Relation.EqvGen.rel _ _ ⟨P, hP, x, hx, y, hy, rfl, rfl⟩)

/-- The `j`-th component of an interaction: its members in the `j`-th class. -/
noncomputable def compFamily (j : Fin (numComponents Γ)) : IndexedFamily Y :=
  ⟨{v // component Γ v = j}, fun v => Γ.obj.member v.1⟩

/-- The positions of a component among those of the interaction. -/
def compPos (j : Fin (numComponents Γ)) (y : X.FamPos (compFamily Γ j)) : X.FamPos Γ.obj :=
  ⟨y.1.1, y.2⟩

theorem compPos_injective (j : Fin (numComponents Γ)) : Function.Injective (compPos Γ j) := by
  rintro ⟨v, r⟩ ⟨w, s⟩ h
  have h0 : v.1 = w.1 := congrArg Sigma.fst h
  obtain rfl : v = w := Subtype.ext h0
  have h2 : r = s := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [h2]

/-- The pairs of an interaction in its `j`-th component. -/
noncomputable def compPairs (j : Fin (numComponents Γ)) :
    Finset (Sym2 (X.FamPos (compFamily Γ j))) :=
  Γ.val.1.preimage (Sym2.map (compPos Γ j)) (Sym2.map.injective (compPos_injective Γ j)).injOn

theorem mem_compPairs {j : Fin (numComponents Γ)} {Q : Sym2 (X.FamPos (compFamily Γ j))} :
    Q ∈ compPairs Γ j ↔ Sym2.map (compPos Γ j) Q ∈ Γ.val.1 :=
  mem_preimage

theorem exists_compPairs {P : Sym2 (X.FamPos Γ.obj)} (hP : P ∈ Γ.val.1) {j : Fin (numComponents Γ)}
    {x : X.FamPos Γ.obj} (hx : x ∈ P) (hj : component Γ x.1 = j) :
    ∃ Q ∈ compPairs Γ j, Sym2.map (compPos Γ j) Q = P := by
  obtain ⟨Q, hQ⟩ := Sym2.exists_map_eq (f := compPos Γ j) (P := P) fun y hy =>
    ⟨⟨⟨y.1, (component_eq_of_mem Γ hP hy hx).trans hj⟩, y.2⟩, rfl⟩
  refine ⟨Q, ?_, hQ⟩
  rw [compPairs, mem_preimage, hQ]
  exact hP

theorem isInteraction_compPairs (j : Fin (numComponents Γ)) :
    X.IsInteraction σ (compFamily Γ j) (compPairs Γ j) := by
  have hsub : (compPairs Γ j).image (Sym2.map (compPos Γ j)) ⊆ Γ.val.1 := fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP
    exact mem_preimage.1 hQ
  have hm : X.IsFamMatching Γ.obj Γ.val.1 := Γ.val.2.1
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact (isMatchingOf_image_iff (compPos_injective Γ j)
      (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (fun _ => rfl) _).1
      ⟨fun P hP => hm.1 P (hsub hP), fun P hP Q hQ hPQ => hm.2 P (hsub hP) Q (hsub hQ) hPQ⟩
  · intro y hy
    obtain ⟨P, hP, hyP⟩ := Γ.val.2.2.1 (compPos Γ j y) hy
    obtain ⟨Q, hQ, rfl⟩ := exists_compPairs Γ hP hyP y.1.2
    obtain ⟨y', hy', hyy'⟩ := Sym2.mem_map.1 hyP
    exact ⟨Q, hQ, compPos_injective Γ j hyy' ▸ hy'⟩
  · have h1 : X.famMarks σ.marks (compFamily Γ j) (compPairs Γ j) =
        ∏ P ∈ (compPairs Γ j).image (Sym2.map (compPos Γ j)),
          σ.marks (P.map (X.famTyp Γ.obj)) := by
      rw [Finset.prod_image fun Q _ Q' _ h => Sym2.map.injective (compPos_injective Γ j) h]
      refine Finset.prod_congr rfl fun Q _ => ?_
      rw [Sym2.map_map]
      rfl
    rw [h1]
    exact Finset.prod_ne_zero_iff.2 fun P hP =>
      Finset.prod_ne_zero_iff.1 Γ.val.2.2.2 P (hsub hP)

theorem eqvGen_compPairs (j : Fin (numComponents Γ)) :
    ∀ a b, Relation.EqvGen (X.Meets Γ.obj Γ.val.1) a b →
      ∀ (ha : component Γ a = j) (hb : component Γ b = j),
        Relation.EqvGen (X.Meets (compFamily Γ j) (compPairs Γ j)) ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro a b hab
  induction hab with
  | rel a b hab =>
    intro ha hb
    obtain ⟨P, hP, x, hx, y, hy, rfl, rfl⟩ := hab
    obtain ⟨Q, hQ, rfl⟩ := exists_compPairs Γ hP hx ha
    obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
    exact Relation.EqvGen.rel _ _ ⟨Q, hQ, x', hx', y', hy', rfl, rfl⟩
  | refl a => exact fun _ _ => Relation.EqvGen.refl _
  | symm a b _ ih => exact fun ha hb => Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
    intro ha hc
    have hb : component Γ b = j := ((component_eq_iff Γ).2 hab).symm.trans ha
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

theorem famConnected_compPairs (j : Fin (numComponents Γ)) :
    X.FamConnected (compFamily Γ j) (compPairs Γ j) := by
  refine ⟨?_, fun v w => eqvGen_compPairs Γ j v.1 w.1
    ((component_eq_iff Γ).1 (v.2.trans w.2.symm)) v.2 w.2⟩
  obtain ⟨v, hv⟩ := Quot.exists_rep ((Finite.equivFin (Quot (X.Meets Γ.obj Γ.val.1))).symm j)
  exact ⟨⟨v, by rw [component, hv, Equiv.apply_symm_apply]⟩⟩

/-- The family of the connected interactions on the components of an interaction. -/
noncomputable abbrev components : FiniteFamily (X.ConnectedInteractions σ) :=
  ⟨numComponents Γ, fun j => Functor.elementsMk (pairSets (X.connectedProperty σ))
    (compFamily Γ j) ⟨compPairs Γ j,
      And.intro (isInteraction_compPairs Γ j) (famConnected_compPairs Γ j)⟩⟩

/-- The members of the union of the components are those of the interaction. -/
noncomputable def componentsHom :
    (unionFamily fun j => ((components Γ).member j).obj) ⟶ Γ.obj :=
  (⟨Equiv.sigmaFiberEquiv (component Γ), fun _ => 𝟙 _⟩ : IndexedFamily.Hom _ _)

theorem posMap_componentsHom (j : Fin (numComponents Γ)) (y : X.FamPos (compFamily Γ j)) :
    X.posMap (componentsHom Γ) (X.blockPos _ j y) = compPos Γ j y := by
  obtain ⟨v, r⟩ := y
  have h : X.proj.map (𝟙 (Γ.obj.member v.1)) = 𝟙 _ := X.proj.map_id _
  show (⟨v.1, ConfigurationHom.toEquiv (X.proj.map (𝟙 (Γ.obj.member v.1))) r⟩ :
    X.FamPos Γ.obj) = ⟨v.1, r⟩
  rw [h]
  rfl

theorem map_posMap_componentsHom (j : Fin (numComponents Γ))
    (Q : Sym2 (X.FamPos (compFamily Γ j))) :
    Sym2.map (X.posMap (componentsHom Γ)) (Sym2.map (X.blockPos _ j) Q) =
      Sym2.map (compPos Γ j) Q := by
  refine Sym2.ind (fun a b => ?_) Q
  simp only [Sym2.map_mk, posMap_componentsHom Γ j]

theorem image_componentsHom :
    (X.unionPairs _ fun j => ((components Γ).member j).val.1).image
      (Sym2.map (X.posMap (componentsHom Γ))) = Γ.val.1 := by
  ext P
  rw [mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨j, Q, hQ, rfl⟩ := mem_unionPairs.1 hR
    rw [map_posMap_componentsHom]
    exact (mem_compPairs Γ).1 hQ
  · intro hP
    obtain ⟨Q, hQ, hQP⟩ := exists_compPairs Γ hP (Sym2.out_fst_mem P) rfl
    exact ⟨_, mem_unionPairs.2 ⟨_, Q, hQ, rfl⟩, (map_posMap_componentsHom Γ _ Q).trans hQP⟩

end Components

instance essSurj_unionFunctor : (X.unionFunctor σ).EssSurj where
  mem_essImage Γ := ⟨components Γ, ⟨(Groupoid.isoEquivHom _ _).symm
    (Functor.Elements.homMk (componentsHom Γ) (Subtype.ext (image_componentsHom Γ)))⟩⟩

end Union

/-! ## The series of the interactions -/

section Series

variable [Infinite Pos] [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection k Ty)

/-- The union functor keeps weights, degrees and, under (C1)–(C3), values. -/
theorem keeps_unionFunctor (h3 : K.Local) :
    ValuedGroupoid.Keeps (X.connectedValued h1 h2 σ).families (X.interactionsValued h1 h2 σ)
      (X.unionFunctor σ) where
  weight Φ := by
    change X.famMarks σ.marks (unionFamily fun j => (Φ.member j).obj)
        (X.unionPairs _ fun j => (Φ.member j).val.1) *
          ∏ x : Σ j, (Φ.member j).obj.Index, X.weight ((Φ.member x.1).obj.member x.2) =
      ∏ j, (X.famMarks σ.marks (Φ.member j).obj (Φ.member j).val.1 *
        ∏ v, X.weight ((Φ.member j).obj.member v))
    rw [famMarks_unionPairs, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  degree Φ := by
    change ∑ x : Σ j, (Φ.member j).obj.Index, X.degree ((Φ.member x.1).obj.member x.2) =
      ∑ j, ∑ v, X.degree ((Φ.member j).obj.member v)
    rw [Fintype.sum_sigma]
  value Φ := famValue_unionPairs h1 h2 h3 fun j => (Φ.member j).val.2.1.1

/-- **The step Components of the proof of Theorem 3.15** (ALG-022): under (C1)–(C3), for `X` with
finite hom-sets, degrees at least `1` and finitely many classes in each degree, the series of the
interactions of a selection is the exponential of the series of its connected interactions. -/
theorem algebraSeries_interactionsValued (h3 : K.Local) [∀ y y' : Y, Finite (y ⟶ y')]
    (hn : ∀ y, 1 ≤ X.degree y) (hX : X.FiniteInEachDegree) :
    (X.interactionsValued h1 h2 σ).algebraSeries =
      seriesExp (X.connectedValued h1 h2 σ).algebraSeries := by
  rw [(X.connectedValued h1 h2 σ).seriesExp_algebraSeries
    (one_le_connectedValued_degree h1 h2 σ hn)
    (finiteInEachDegree_pairsValued h1 h2 σ.marks _ hn hX)]
  exact ValuedGroupoid.algebraSeries_eq_of_fullyFaithful _ (keeps_unionFunctor h1 h2 σ h3)
    (unionFunctorFullyFaithful X σ)

end Series

end GroupoidOver

end LinearContractionSystem

end Contraction
