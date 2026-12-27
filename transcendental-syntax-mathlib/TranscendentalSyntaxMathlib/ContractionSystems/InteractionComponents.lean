import TranscendentalSyntaxMathlib.Algebra.FamilyComponents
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

The unions, the components and the union functor are those of
`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`, which need no contraction system,
for the positions functor and marks in `Unit`: a union of sets of pairs, one for each of finitely
many families, is an interaction exactly when each is, so the interactions of a selection make a
local property, and that module's union functor is an equivalence for it.

* `isFamMatching_unionPairs`, `famComplete_unionPairs`, `famMarks_unionPairs`, with their
  converses `isFamMatching_of_unionPairs` and `famComplete_of_unionPairs`: a union of sets of
  pairs is a matching, or complete, exactly when each is, and its marks are the product of theirs;
  `isInteraction_unionPairs_iff`: it is an interaction exactly when each is.
* `isLocal_interactionProperty`: the interactions of a selection make a local property.
* `famValue_unionPairs`: under (C1)–(C3) the value of a union of matchings is the product of their
  values, through `averagedValue_listProd`.
* `keeps_unionFunctor`: the union functor from the families of connected interactions to the
  interactions keeps weights, degrees and values.
* `algebraSeries_interactionsValued`: the series of the interactions of a selection is the
  exponential of the series of its connected interactions.

The package declarations used are `listProd`, `PairwiseApart` and their lemmas,
`GroupoidOver.positionsFunctor`, `FamPos`, `famTyp`, `placedPos`, `IsPlacement`, `placedConf`,
`placedList`, `IsFamMatching`, `famMarks`, `famMarksOver`, `FamComplete`, `famValue` and their
lemmas, and `isPairOf_map_iff`, `disjoint_toFinset_map_iff` and `isMatchingOf_image_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/PlacedFamilies.lean`), `IsInteraction`,
`interactionProperty`, `pairsValued`, `interactionsValued`, `connectedValued` and their lemmas
(`TranscendentalSyntaxMathlib/ContractionSystems/Interactions.lean`), `averagedValue`,
`averagedValue_empty` and `averagedValue_mul`
(`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`), `isMatching_mul_union`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOfProducts.lean`), `isMatching_empty`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), `classOf_one`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`), `IndexedFamily` with its
groupoid, `IndexedFamily.ofFiniteFullyFaithful` and `ValuedGroupoid.keeps_ofFinite`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`), `IndexedFamily.union`, `blockPos`,
`unionPairs` and their lemmas, and `IndexedFamily.PairProperty.IsLocal`, `unionFunctor`,
`unionFunctorFullyFaithful` and `essSurj_unionFunctor`
(`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`), `ValuedGroupoid.Keeps`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`), and
`algebraSeries_eq_of_fullyFaithful` and `seriesExp_algebraSeries`
(`TranscendentalSyntaxMathlib/Algebra/FibredSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset CategoryTheory

universe u v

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

open IndexedFamily (union blockPos unionPairs)

variable {Y : Type u} [Groupoid.{v} Y] {X : K.GroupoidOver Y}

/-! ## Unions of matchings -/

section Unions

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → IndexedFamily.{u, 0} Y}
  {N : ∀ j, Finset (Sym2 (X.FamPos (G j)))}

/-- A union of matchings, one of each of finitely many families, is a matching. -/
theorem isFamMatching_unionPairs (hN : ∀ j, X.IsFamMatching (G j) (N j)) :
    X.IsFamMatching (union G) (unionPairs X.positionsFunctor G N) := by
  refine ⟨fun P hP => ?_, fun P hP P' hP' hne => ?_⟩
  · obtain ⟨j, Q, hQ, rfl⟩ := IndexedFamily.mem_unionPairs.1 hP
    exact (isPairOf_map_iff (IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j)
      (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (fun _ => rfl) Q).2 ((hN j).1 Q hQ)
  · obtain ⟨j, Q, hQ, rfl⟩ := IndexedFamily.mem_unionPairs.1 hP
    obtain ⟨j', Q', hQ', rfl⟩ := IndexedFamily.mem_unionPairs.1 hP'
    by_cases hj : j = j'
    · subst hj
      exact (disjoint_toFinset_map_iff
        (IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j) Q Q').2
        ((hN j).2 Q hQ Q' hQ' fun h => hne (h ▸ rfl))
    · refine Finset.disjoint_left.2 fun z hz hz' => hj ?_
      rw [Sym2.mem_toFinset] at hz hz'
      exact (IndexedFamily.fst_fst_of_mem_map_blockPos hz).symm.trans
        (IndexedFamily.fst_fst_of_mem_map_blockPos hz')

/-- Each part of a matching of a union of families is a matching. -/
theorem isFamMatching_of_unionPairs
    (h : X.IsFamMatching (union G) (unionPairs X.positionsFunctor G N)) (j : ι) :
    X.IsFamMatching (G j) (N j) := by
  have hsub : (N j).image (Sym2.map (blockPos X.positionsFunctor G j)) ⊆
      unionPairs X.positionsFunctor G N := fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP
    exact IndexedFamily.mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩
  exact (isMatchingOf_image_iff
    (IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j)
    (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) (fun _ => rfl) (N j)).1
    ⟨fun P hP => h.1 P (hsub hP), fun P hP Q hQ hPQ => h.2 P (hsub hP) Q (hsub hQ) hPQ⟩

/-- A union of sets of pairs complete for a set of types is complete for it. -/
theorem famComplete_unionPairs (q : Set Ty) (hN : ∀ j, X.FamComplete q (G j) (N j)) :
    X.FamComplete q (union G) (unionPairs X.positionsFunctor G N) := by
  rintro ⟨⟨j, v⟩, r⟩ hx
  obtain ⟨Q, hQ, hxQ⟩ := hN j ⟨v, r⟩ hx
  exact ⟨_, IndexedFamily.mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩, Sym2.mem_map.2 ⟨⟨v, r⟩, hxQ, rfl⟩⟩

/-- Each part of a union of sets of pairs complete for a set of types is complete for it. -/
theorem famComplete_of_unionPairs (q : Set Ty)
    (h : X.FamComplete q (union G) (unionPairs X.positionsFunctor G N)) (j : ι) :
    X.FamComplete q (G j) (N j) := by
  intro y hy
  obtain ⟨P, hP, hyP⟩ := h (blockPos X.positionsFunctor G j y) hy
  obtain ⟨j', Q, hQ, rfl⟩ := IndexedFamily.mem_unionPairs.1 hP
  have hj : j = j' := IndexedFamily.fst_fst_of_mem_map_blockPos hyP
  subst hj
  obtain ⟨y', hy', hyy'⟩ := Sym2.mem_map.1 hyP
  exact ⟨Q, hQ, IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) _ hyy' ▸ hy'⟩

/-- The marks of a union of sets of pairs are the product of their marks. -/
theorem famMarks_unionPairs (m : Sym2 Ty → k) :
    X.famMarks m (union G) (unionPairs X.positionsFunctor G N) =
      ∏ j, X.famMarks m (G j) (N j) := by
  rw [famMarks, famMarksOver, IndexedFamily.unionPairs, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_image fun Q _ Q' _ h => Sym2.map.injective
      (IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j) h]
    refine Finset.prod_congr rfl fun Q _ => ?_
    rw [Sym2.map_map]
    rfl
  · intro j _ j' _ hj
    refine Finset.disjoint_left.2 fun P hP hP' => hj ?_
    obtain ⟨Q, -, rfl⟩ := mem_image.1 hP
    obtain ⟨Q', -, hQQ'⟩ := mem_image.1 hP'
    exact IndexedFamily.eq_of_map_blockPos_eq hQQ'.symm

/-- A union of sets of pairs, one of each of finitely many families, is an interaction exactly
when each is. -/
theorem isInteraction_unionPairs_iff (σ : Selection k Ty) :
    X.IsInteraction σ (union G) (unionPairs X.positionsFunctor G N) ↔
      ∀ j, X.IsInteraction σ (G j) (N j) := by
  rw [IsInteraction, famMarks_unionPairs, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨hm, hc, hk⟩ j
    exact ⟨isFamMatching_of_unionPairs hm j, famComplete_of_unionPairs σ.required hc j,
      hk j (mem_univ j)⟩
  · intro h
    exact ⟨isFamMatching_unionPairs fun j => (h j).1,
      famComplete_unionPairs σ.required fun j => (h j).2.1, fun j _ => (h j).2.2⟩

end Unions

/-- **The interactions of a selection make a local property**: a union of sets of pairs, one of
each of finitely many families, is an interaction exactly when each is, and there are no marks. -/
theorem isLocal_interactionProperty (σ : Selection k Ty) : (X.interactionProperty σ).IsLocal where
  marks_eq_zero _ _ _ := rfl
  holds_union_iff G A := by
    change X.IsInteraction σ (union G) (unionPairs X.positionsFunctor G fun j => (A j).pairs) ↔
      ∀ j, X.IsInteraction σ (G j) (A j).pairs
    exact isInteraction_unionPairs_iff σ

/-! ## The value of a union -/

section Value

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → IndexedFamily.{u, 0} Y}
  {N : ∀ j, Finset (Sym2 (X.FamPos (G j)))}

theorem image_unionPairs_placedPos (π : (union G).Index → Equiv.Perm Pos) :
    (unionPairs X.positionsFunctor G N).image (Sym2.map (X.placedPos (union G) π)) =
      ((univ : Finset ι).toList.toFinset).biUnion fun j =>
        (N j).image (Sym2.map (X.placedPos (G j) fun v => π ⟨j, v⟩)) := by
  rw [toList_toFinset, IndexedFamily.unionPairs, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun j _ => ?_
  rw [Finset.image_image]
  refine Finset.image_congr fun Q _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  rfl

theorem placedConf_union {π : (union G).Index → Equiv.Perm Pos}
    (hπ : X.IsPlacement (union G) π) :
    X.placedConf (union G) π =
      K.listProd ((univ : Finset ι).toList.map fun j =>
        X.placedConf (G j) fun v => π ⟨j, v⟩) := by
  let L : List (union G).Index :=
    (univ : Finset ι).toList.flatMap fun j => (univ : Finset (G j).Index).toList.map
      (Sigma.mk j)
  have hperm : (univ : Finset (union G).Index).toList.Perm L := by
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
  have hL : (L.map fun x => π x • X.config ((union G).member x)) =
      (univ : Finset ι).toList.flatMap fun j => X.placedList (G j) fun v => π ⟨j, v⟩ := by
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
    (hN : ∀ j, X.IsFamMatching (G j) (N j)) :
    X.famValue (union G) (unionPairs X.positionsFunctor G N) = ∏ j, X.famValue (G j) (N j) := by
  have hπ := X.isPlacement_placement (union G)
  set π := X.placement (union G)
  have hπj : ∀ j, X.IsPlacement (G j) fun v => π ⟨j, v⟩ := fun j y y' h =>
    IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j
      (@hπ (blockPos X.positionsFunctor G j y) (blockPos X.positionsFunctor G j y') h)
  have hapart : K.PairwiseApart ((univ : Finset ι).toList.map fun j =>
      X.placedConf (G j) fun v => π ⟨j, v⟩) := by
    rw [PairwiseApart, List.pairwise_map]
    refine (nodup_toList _).imp fun {j j'} hjj' => Finset.disjoint_left.2 fun p hp hp' => hjj' ?_
    obtain ⟨y, rfl⟩ := (mem_positions_placedConf (hπj j)).1 hp
    obtain ⟨y', hy'⟩ := (mem_positions_placedConf (hπj j')).1 hp'
    exact (congrArg (fun z => z.1.1)
      (@hπ (blockPos X.positionsFunctor G j' y') (blockPos X.positionsFunctor G j y) hy')).symm
  have h := averagedValue_listProd h1 h3 (fun j => X.placedConf (G j) fun v => π ⟨j, v⟩)
    (fun j => (N j).image (Sym2.map (X.placedPos (G j) fun v => π ⟨j, v⟩)))
    (univ : Finset ι).toList hapart
    fun j _ => (isFamMatching_iff (hπj j)).1 (hN j)
  rw [famValue, placedConf_union hπ, image_unionPairs_placedPos, h.2, Finset.prod_map_toList]
  exact Finset.prod_congr rfl fun j _ => (famValue_eq h1 h2 (hπj j) (hN j)).symm

end Value

/-! ## The series of the interactions -/

section Series

variable [Infinite Pos] [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection k Ty)

/-- The union functor from the families of connected interactions of a selection to its
interactions keeps weights, degrees and, under (C1)–(C3), values. -/
theorem keeps_unionFunctor (h3 : K.Local) :
    ValuedGroupoid.Keeps (X.connectedValued h1 h2 σ).indexedFamilies (X.interactionsValued h1 h2 σ)
      ((X.interactionProperty σ).unionFunctor (isLocal_interactionProperty σ)) where
  weight Φ := by
    change X.famMarks σ.marks (union fun j => (Φ.member j).obj)
        (unionPairs X.positionsFunctor _ fun j => (Φ.member j).val.1.pairs) *
          ∏ x : Σ j, (Φ.member j).obj.Index, X.weight ((Φ.member x.1).obj.member x.2) =
      ∏ j, (X.famMarks σ.marks (Φ.member j).obj (Φ.member j).val.1.pairs *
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
    (finiteInEachDegree_pairsValued h1 h2 σ.marks (X.interactionProperty σ).connected
      (fun h => h.1.1) hn hX)]
  exact (ValuedGroupoid.algebraSeries_eq_of_fullyFaithful _ (keeps_unionFunctor (X := X) h1 h2 σ h3)
    ((X.interactionProperty σ).unionFunctorFullyFaithful (isLocal_interactionProperty σ))).trans
    (ValuedGroupoid.algebraSeries_eq_of_fullyFaithful _ (X.connectedValued h1 h2 σ).keeps_ofFinite
      IndexedFamily.ofFiniteFullyFaithful)

end Series

end GroupoidOver

end LinearContractionSystem

end Contraction
