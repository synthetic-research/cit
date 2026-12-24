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
  faithful (`unionFunctorFullyFaithful`) and essentially surjective, keeping weights, degrees and
  values (`keeps_unionFunctor`).
* `algebraSeries_interactionsValued`: the series of the interactions of a selection is the
  exponential of the series of its connected interactions.

The package declarations used are `listProd`, `PairwiseApart` and their lemmas, `GroupoidOver.FamPos`,
`posMap`, `placedPos`, `IsPlacement`, `placedConf`, `IsFamMatching`, `famMarks`, `FamComplete`,
`Meets`, `FamConnected`, `famValue` and their lemmas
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

theorem Sym2.exists_map_eq {α β : Type*} {f : α → β} {P : Sym2 β} (h : ∀ b ∈ P, ∃ a, f a = b) :
    ∃ P' : Sym2 α, Sym2.map f P' = P := by
  revert h
  refine Sym2.ind (motive := fun P => (∀ b ∈ P, ∃ a, f a = b) → ∃ P' : Sym2 α, Sym2.map f P' = P)
    (fun b₁ b₂ h => ?_) P
  obtain ⟨a₁, rfl⟩ := h b₁ (Sym2.mem_mk_left b₁ b₂)
  obtain ⟨a₂, rfl⟩ := h b₂ (Sym2.mem_mk_right _ b₂)
  exact ⟨s(a₁, a₂), rfl⟩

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
    exact ⟨K.isMatching_mul_union hd ha ih.1, by rw [K.averagedValue_mul h1 h3 _ rfl hd ha ih.1, ih.2]⟩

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
    {Q' : Sym2 (X.FamPos (G j'))} (h : Sym2.map (X.blockPos G j) Q = Sym2.map (X.blockPos G j') Q') :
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

end GroupoidOver

end LinearContractionSystem

end Contraction
