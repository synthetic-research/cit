import TranscendentalSyntaxMathlib.Algebra.IndexedFamilies
import TranscendentalSyntaxMathlib.ContractionSystems.AveragedValues
import TranscendentalSyntaxMathlib.ContractionSystems.ConfigurationGroupoid

/-!
# Placed families and their matchings

Paper II (Algebra) at main 0e8f3800, Section 3.4, the paragraph before Theorem 3.15 (ALG-022):
for a groupoid `X` over `R_k`, a family `F = (x_v)_{v ∈ V}` of objects lies over the product
`C_F = ∏_v C_{x_v}` on the positions `(v, r)`; a morphism `(φ, g)` of `Fam(X)` acts on positions
by `(v, r) ↦ (φ(v), p(g_v)(r))`; an interaction `(F, N)` has a matching `N` of `C_F`, a weight, a
degree and the value `val(F, N) = val(C_F, N)`.

Here the positions of a configuration lie in the one type `Pos`. The positions `(v, r)` of a family
are the type `FamPos` (a member `v` and a position `r` of its configuration), with the types of the
members, and matchings, marks, completeness and connectedness are read on them. The product `C_F`
needs copies of the `C_{x_v}` on disjoint positions of `Pos`: a *placement* is a permutation of
`Pos` for each member that moves the positions of the members apart, and `placedConf` is the
product of the moved copies. Every family has a placement when `Pos` is infinite, two placements
differ by a permutation of `Pos` (`exists_perm_placedConf`), and a morphism `F → F'` pulls a
placement of `F'` back to one of `F` with the same configuration (`placedConf_pullPlacement`). Under
(C1) and (C2), `famValue F N`, the averaged value of `N` in a placed configuration, does not depend
on the placement (`famValue_eq`) and is kept by morphisms (`famValue_image`).

* `listProd`, `PairwiseApart`: products of finitely many configurations with pairwise disjoint
  positions, their positions, types and classes, independent of the order (`listProd_perm`).
* `GroupoidOver.FamPos`, `famTyp`, `posMap`, `posEquiv`: the positions of a family, their types, and
  the bijections of positions of the morphisms of `Fam(X)`, which keep types.
* `GroupoidOver.IsPlacement`, `placedConf`, `exists_placement`, `classOf_placedConf`: placements
  and `C_F`, with `[C_F] = ∏_v [C_{x_v}]`.
* `GroupoidOver.IsFamMatching`, `famMarks`, `FamComplete`, `FamConnected`: matchings of a family,
  the product `m(N)` of the marks of their pairs, completeness for a set of types, and
  connectedness (every two members joined by a path of pairs); each of the first three is read
  equally on a placed configuration (`isFamMatching_iff`, `famMarks_eq`, `famComplete_iff`) and is
  kept by morphisms.
* `GroupoidOver.famValue`: `val(F, N)`.

The package declarations used are `pairSupport`, `mem_pairSupport`, `IsPairOf`, `IsMatchingOf`,
`LinearContractionSystem` with its fields, `IsMatching`, `TypesKept` and `Natural`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), `edge`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`), `mem_positions_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`), `exists_perm_eqOn`,
`smul_eq_smul_of_eqOn`, `Classes`, `classOf`, `classOf_smul`, `classOf_mul_classOf`,
`classOf_one` and `ClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`),
`Configurations`, `ConfigurationHom` and `GroupoidOver` with `config`
(`TranscendentalSyntaxMathlib/ContractionSystems/ConfigurationGroupoid.lean`), `markProd`,
`CompleteFor`, `averagedValue` and `averagedValue_smul`
(`TranscendentalSyntaxMathlib/ContractionSystems/AveragedValues.lean`), and `IndexedFamily` with
its groupoid (`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`). No core declaration is
used.
-/

namespace Contraction

open Finset CategoryTheory

universe u v

/-! ## Matchings along injective maps -/

section Pairs

variable {Ty α β : Type*} [DecidableEq α] [DecidableEq β] {Compl : Ty → Ty → Prop}
  {S : Finset α} {T : Finset β} {t : α → Ty} {t' : β → Ty} {f : α → β}

omit [DecidableEq α] [DecidableEq β] in
theorem isPairOf_map_iff (hf : Function.Injective f) (hS : ∀ a, f a ∈ T ↔ a ∈ S)
    (ht : ∀ a, t' (f a) = t a) (P : Sym2 α) :
    IsPairOf Compl T t' (Sym2.map f P) ↔ IsPairOf Compl S t P := by
  simp only [IsPairOf, Sym2.isDiag_map hf, Sym2.mem_map]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h a ha
      exact (hS a).1 (h (f a) ⟨a, ha, rfl⟩)
    · rintro h _ ⟨a, ha, rfl⟩
      exact (hS a).2 (h a ha)
  · constructor
    · intro h a ha b hb hab
      have h' := h (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩ (hf.ne hab)
      rwa [ht, ht] at h'
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [ht, ht]
      exact h a ha b hb fun h' => hab (h' ▸ rfl)

theorem disjoint_toFinset_map_iff (hf : Function.Injective f) (P Q : Sym2 α) :
    Disjoint (Sym2.map f P).toFinset (Sym2.map f Q).toFinset ↔ Disjoint P.toFinset Q.toFinset := by
  simp only [Finset.disjoint_left, Sym2.mem_toFinset, Sym2.mem_map]
  constructor
  · intro h a ha haQ
    exact h ⟨a, ha, rfl⟩ ⟨a, haQ, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [hf hab] at hb
    exact h ha hb

/-- A set of pairs is a matching exactly when its image along an injective map that keeps
positions and types is. -/
theorem isMatchingOf_image_iff (hf : Function.Injective f) (hS : ∀ a, f a ∈ T ↔ a ∈ S)
    (ht : ∀ a, t' (f a) = t a) (N : Finset (Sym2 α)) :
    IsMatchingOf Compl T t' (N.image (Sym2.map f)) ↔ IsMatchingOf Compl S t N := by
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨fun P hP => (isPairOf_map_iff hf hS ht P).1 (hp _ (mem_image_of_mem _ hP)),
      fun P hP Q hQ hPQ => ?_⟩
    exact (disjoint_toFinset_map_iff hf P Q).1 (hd _ (mem_image_of_mem _ hP) _
      (mem_image_of_mem _ hQ) fun h => hPQ (hinj h))
  · rintro ⟨hp, hd⟩
    refine ⟨fun P' hP' => ?_, fun P' hP' Q' hQ' hne => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
      exact (isPairOf_map_iff hf hS ht P).2 (hp P hP)
    · obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hQ'
      exact (disjoint_toFinset_map_iff hf P Q).2 (hd P hP Q hQ fun h => hne (h ▸ rfl))

end Pairs

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-! ## Products of finitely many configurations -/

/-- The product of a list of configurations. -/
def listProd (l : List Conf) : Conf := l.foldr K.mul K.one

theorem listProd_nil : K.listProd [] = K.one := rfl

theorem listProd_cons (C : Conf) (l : List Conf) :
    K.listProd (C :: l) = K.mul C (K.listProd l) := rfl

/-- Configurations with pairwise disjoint positions. -/
def PairwiseApart (l : List Conf) : Prop :=
  l.Pairwise fun C D => Disjoint (K.positions C) (K.positions D)

theorem mem_positions_listProd {l : List Conf} (h : K.PairwiseApart l) {p : Pos} :
    p ∈ K.positions (K.listProd l) ↔ ∃ C ∈ l, p ∈ K.positions C := by
  induction l generalizing p with
  | nil => simp [listProd_nil, K.positions_one]
  | cons C l ih =>
    rw [PairwiseApart, List.pairwise_cons] at h
    have hd : Disjoint (K.positions C) (K.positions (K.listProd l)) :=
      Finset.disjoint_left.2 fun q hq hq' => by
        obtain ⟨D, hD, hqD⟩ := (ih h.2).1 hq'
        exact Finset.disjoint_left.1 (h.1 D hD) hq hqD
    rw [listProd_cons, K.positions_mul hd, Finset.mem_union, ih h.2]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem disjoint_positions_listProd {C : Conf} {l : List Conf} (hl : K.PairwiseApart l)
    (hC : ∀ D ∈ l, Disjoint (K.positions C) (K.positions D)) :
    Disjoint (K.positions C) (K.positions (K.listProd l)) :=
  Finset.disjoint_left.2 fun q hq hq' => by
    obtain ⟨D, hD, hqD⟩ := (K.mem_positions_listProd hl).1 hq'
    exact Finset.disjoint_left.1 (hC D hD) hq hqD

theorem typ_listProd {l : List Conf} (h : K.PairwiseApart l) {C : Conf} (hC : C ∈ l) {p : Pos}
    (hp : p ∈ K.positions C) : K.typ (K.listProd l) p = K.typ C p := by
  induction l with
  | nil => exact absurd hC List.not_mem_nil
  | cons D l ih =>
    rw [PairwiseApart, List.pairwise_cons] at h
    have hd := K.disjoint_positions_listProd h.2 h.1
    rw [listProd_cons]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact K.typ_mul_left hd hp
    · rw [K.typ_mul_right hd ((K.mem_positions_listProd h.2).2 ⟨C, hC, hp⟩), ih h.2 hC]

theorem smul_listProd (π : Equiv.Perm Pos) (l : List Conf) :
    π • K.listProd l = K.listProd (l.map (π • ·)) := by
  induction l with
  | nil =>
    exact K.smul_eq_self fun p hp => by
      rw [listProd_nil, K.positions_one] at hp
      exact absurd hp (notMem_empty p)
  | cons C l ih => rw [List.map_cons, listProd_cons, listProd_cons, K.smul_mul, ih]

theorem listProd_append {l l' : List Conf} (h : K.PairwiseApart (l ++ l')) :
    K.listProd (l ++ l') = K.mul (K.listProd l) (K.listProd l') := by
  induction l with
  | nil => exact (K.one_mul_eq _).symm
  | cons C l ih =>
    rw [List.cons_append, PairwiseApart, List.pairwise_cons] at h
    rw [List.pairwise_append] at h
    have hl : K.PairwiseApart l := h.2.1
    have hl' : K.PairwiseApart l' := h.2.2.1
    rw [List.cons_append, listProd_cons, listProd_cons, ih (List.pairwise_append.2 h.2),
      K.mul_assoc_of_disjoint
        (K.disjoint_positions_listProd hl fun D hD => h.1 D (List.mem_append_left _ hD))
        (K.disjoint_positions_listProd hl' fun D hD => h.1 D (List.mem_append_right _ hD))
        (Finset.disjoint_left.2 fun q hq hq' => by
          obtain ⟨D, hD, hqD⟩ := (K.mem_positions_listProd hl).1 hq
          obtain ⟨D', hD', hqD'⟩ := (K.mem_positions_listProd hl').1 hq'
          exact Finset.disjoint_left.1 (h.2.2.2 D hD D' hD') hqD hqD')]

/-- The product of configurations with pairwise disjoint positions does not depend on their
order. -/
theorem listProd_perm {l l' : List Conf} (hp : l.Perm l') (h : K.PairwiseApart l) :
    K.listProd l = K.listProd l' := by
  induction hp with
  | nil => rfl
  | cons C _ ih =>
    rw [PairwiseApart, List.pairwise_cons] at h
    rw [listProd_cons, listProd_cons, ih h.2]
  | swap C D l =>
    rw [PairwiseApart, List.pairwise_cons, List.pairwise_cons] at h
    obtain ⟨hD, hC, hl⟩ := h
    have hDC := hD C List.mem_cons_self
    have hCl := K.disjoint_positions_listProd hl hC
    have hDl := K.disjoint_positions_listProd hl fun E hE => hD E (List.mem_cons_of_mem _ hE)
    rw [listProd_cons, listProd_cons, listProd_cons, listProd_cons,
      ← K.mul_assoc_of_disjoint hDC hDl hCl, K.mul_comm_of_disjoint hDC,
      K.mul_assoc_of_disjoint hDC.symm hCl hDl]
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ h, ih₂ ((h₁.pairwise_iff fun {_ _} hab => hab.symm).1 h)]

theorem classOf_listProd [Infinite Pos] {l : List Conf} (h : K.PairwiseApart l) :
    K.classOf (K.listProd l) = (l.map K.classOf).prod := by
  induction l with
  | nil => exact K.classOf_one
  | cons C l ih =>
    rw [PairwiseApart, List.pairwise_cons] at h
    rw [listProd_cons, List.map_cons, List.prod_cons, ← ih h.2,
      K.classOf_mul_classOf (K.disjoint_positions_listProd h.2 h.1)]

/-! ## Permutations carrying morphisms of `R_k` -/

theorem typ_toEquiv {C C' : K.Configurations} (f : C ⟶ C') (r : K.positions C.conf) :
    K.typ C'.conf (ConfigurationHom.toEquiv f r) = K.typ C.conf r := by
  obtain ⟨π, hπ, hC⟩ := ConfigurationHom.exists_perm f
  rw [← hπ r, ← hC, K.typ_smul]

/-- A permutation of `Pos` that carries a morphism of `R_k`. -/
noncomputable def permOf {C C' : K.Configurations} (f : C ⟶ C') : Equiv.Perm Pos :=
  Classical.choose (ConfigurationHom.exists_perm f)

theorem permOf_apply {C C' : K.Configurations} (f : C ⟶ C') (r : K.positions C.conf) :
    K.permOf f r = ConfigurationHom.toEquiv f r :=
  (Classical.choose_spec (ConfigurationHom.exists_perm f)).1 r

theorem permOf_smul {C C' : K.Configurations} (f : C ⟶ C') : K.permOf f • C.conf = C'.conf :=
  (Classical.choose_spec (ConfigurationHom.exists_perm f)).2

/-! ## The positions of a family -/

namespace GroupoidOver

variable {K} {Y : Type u} [Groupoid.{v} Y] (X : K.GroupoidOver Y)

/-- The positions `(v, r)` of a family: a member `v` and a position `r` of its configuration. -/
abbrev FamPos (F : IndexedFamily Y) : Type _ :=
  Σ v : F.Index, ↥(K.positions (X.config (F.member v)))

/-- The type of a family at a position: the type of its member there. -/
def famTyp (F : IndexedFamily Y) (x : X.FamPos F) : Ty := K.typ (X.config (F.member x.1)) x.2

/-- The bijection of positions of a morphism `(φ, g)` of families: `(v, r) ↦ (φ(v), p(g_v)(r))`. -/
def posMap {F F' : IndexedFamily Y} (f : F ⟶ F') (x : X.FamPos F) : X.FamPos F' :=
  ⟨f.perm x.1, ConfigurationHom.toEquiv (X.proj.map (f.map x.1)) x.2⟩

variable {F F' F'' : IndexedFamily Y}

theorem posMap_fst (f : F ⟶ F') (x : X.FamPos F) : (X.posMap f x).1 = f.perm x.1 := rfl

/-- Morphisms of families keep the types of positions. -/
theorem famTyp_posMap (f : F ⟶ F') (x : X.FamPos F) : X.famTyp F' (X.posMap f x) = X.famTyp F x :=
  K.typ_toEquiv (X.proj.map (f.map x.1)) x.2

theorem posMap_id (x : X.FamPos F) : X.posMap (𝟙 F) x = x := by
  obtain ⟨v, r⟩ := x
  have h : X.proj.map (IndexedFamily.Hom.map (𝟙 F) v) = 𝟙 _ := X.proj.map_id _
  show (⟨v, ConfigurationHom.toEquiv (X.proj.map (IndexedFamily.Hom.map (𝟙 F) v)) r⟩ :
    X.FamPos F) = ⟨v, r⟩
  rw [h]
  rfl

theorem posMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (x : X.FamPos F) :
    X.posMap (f ≫ g) x = X.posMap g (X.posMap f x) := by
  obtain ⟨v, r⟩ := x
  simp only [posMap, IndexedFamily.comp_map, IndexedFamily.comp_perm, Equiv.trans_apply,
    Functor.map_comp]
  rfl

/-- The bijection of positions of a morphism of families. -/
noncomputable def posEquiv (f : F ⟶ F') : X.FamPos F ≃ X.FamPos F' where
  toFun := X.posMap f
  invFun := X.posMap (Groupoid.inv f)
  left_inv x := by rw [← posMap_comp, Groupoid.comp_inv, posMap_id]
  right_inv x := by rw [← posMap_comp, Groupoid.inv_comp, posMap_id]

theorem posMap_injective (f : F ⟶ F') : Function.Injective (X.posMap f) :=
  (X.posEquiv f).injective

theorem image_posMap_id (N : Finset (Sym2 (X.FamPos F))) :
    N.image (Sym2.map (X.posMap (𝟙 F))) = N := by
  have h : X.posMap (𝟙 F) = id := funext X.posMap_id
  rw [h, Sym2.map_id, Finset.image_id]

theorem image_posMap_comp (f : F ⟶ F') (g : F' ⟶ F'') (N : Finset (Sym2 (X.FamPos F))) :
    N.image (Sym2.map (X.posMap (f ≫ g))) =
      (N.image (Sym2.map (X.posMap f))).image (Sym2.map (X.posMap g)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  congr 1
  funext x
  exact X.posMap_comp f g x

/-! ## Placements -/

/-- The position in `Pos` of a position `(v, r)` of a family under permutations `π`, one for each
member: `π_v(r)`. -/
def placedPos (F : IndexedFamily Y) (π : F.Index → Equiv.Perm Pos) (x : X.FamPos F) : Pos :=
  π x.1 x.2

/-- A *placement* of a family: a permutation of `Pos` for each member, moving the positions of the
members to pairwise disjoint sets. -/
def IsPlacement (F : IndexedFamily Y) (π : F.Index → Equiv.Perm Pos) : Prop :=
  Function.Injective (X.placedPos F π)

/-- The copies of the members of a family moved by permutations, in the order of
`Finset.univ.toList`. -/
noncomputable def placedList (F : IndexedFamily Y) (π : F.Index → Equiv.Perm Pos) : List Conf :=
  (Finset.univ : Finset F.Index).toList.map fun v => π v • X.config (F.member v)

/-- **The configuration of a placed family** `C_F = ∏_v C_{x_v}`, the product of the moved copies
of the members. -/
noncomputable def placedConf (F : IndexedFamily Y) (π : F.Index → Equiv.Perm Pos) : Conf :=
  K.listProd (X.placedList F π)

variable {X}

theorem pairwiseApart_placedList {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π) :
    K.PairwiseApart (X.placedList F π) := by
  rw [PairwiseApart, placedList, List.pairwise_map]
  refine (Finset.nodup_toList _).imp fun {v w} hvw => Finset.disjoint_left.2 fun p hp hp' =>
    hvw ?_
  rw [K.positions_smul, Finset.mem_map] at hp hp'
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨s, hs, hsr⟩ := hp'
  have h := hπ (show X.placedPos F π ⟨w, ⟨s, hs⟩⟩ = X.placedPos F π ⟨v, ⟨r, hr⟩⟩ from hsr)
  exact (congrArg Sigma.fst h).symm

theorem mem_positions_placedConf {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    {p : Pos} : p ∈ K.positions (X.placedConf F π) ↔ ∃ x, X.placedPos F π x = p := by
  rw [placedConf, K.mem_positions_listProd (pairwiseApart_placedList hπ)]
  simp only [placedList, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hp⟩
    rw [K.positions_smul, Finset.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact ⟨⟨v, ⟨r, hr⟩⟩, rfl⟩
  · rintro ⟨⟨v, r⟩, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, K.mem_positions_smul.2 r.2⟩

theorem typ_placedConf {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    (x : X.FamPos F) : K.typ (X.placedConf F π) (X.placedPos F π x) = X.famTyp F x := by
  obtain ⟨v, r⟩ := x
  show K.typ (K.listProd (X.placedList F π)) (π v r) = K.typ (X.config (F.member v)) r
  rw [K.typ_listProd (pairwiseApart_placedList hπ)
    (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), rfl⟩)
    (K.mem_positions_smul.2 r.2)]
  exact K.typ_smul _ _ _

/-- The class of a placed family is the product of the classes of its members:
`[C_F] = ∏_v [C_{x_v}]`. -/
theorem classOf_placedConf [Infinite Pos] {π : F.Index → Equiv.Perm Pos}
    (hπ : X.IsPlacement F π) :
    K.classOf (X.placedConf F π) = ∏ v, K.classOf (X.config (F.member v)) := by
  rw [placedConf, K.classOf_listProd (pairwiseApart_placedList hπ), placedList, List.map_map]
  simp only [Function.comp_def, K.classOf_smul]
  exact Finset.prod_map_toList _ _

variable (X) in
/-- With infinitely many positions, every family has a placement. -/
theorem exists_placement [Infinite Pos] (F : IndexedFamily Y) : ∃ π, X.IsPlacement F π := by
  classical
  let e : X.FamPos F ↪ Pos := (Fintype.equivFin _).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding Pos))
  have h : ∀ v, ∃ σ : Equiv.Perm Pos,
      ∀ r : K.positions (X.config (F.member v)), σ r = e ⟨v, r⟩ := fun v => by
    obtain ⟨σ, hσ⟩ := exists_perm_eqOn (K.positions (X.config (F.member v)))
      (f := fun p => if hp : p ∈ K.positions (X.config (F.member v)) then e ⟨v, ⟨p, hp⟩⟩ else p)
      (by
        intro p hp q hq hpq
        simp only [mem_coe] at hp hq
        dsimp only at hpq
        rw [dite_eq_left hp, dite_eq_left hq] at hpq
        have h := e.injective hpq
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h
        exact h)
    exact ⟨σ, fun r => by rw [hσ r r.2, dite_eq_left r.2]⟩
  choose π hπ using h
  refine ⟨π, ?_⟩
  rintro ⟨v, r⟩ ⟨w, s⟩ hxy
  exact e.injective ((hπ v r).symm.trans (hxy.trans (hπ w s)))

/-- Two placements of a family differ by a permutation of `Pos`, which carries one placed
configuration to the other and one placement of the positions to the other. -/
theorem exists_perm_placedConf {π π' : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    (hπ' : X.IsPlacement F π') :
    ∃ ρ : Equiv.Perm Pos, ρ • X.placedConf F π = X.placedConf F π' ∧
      ∀ x, ρ (X.placedPos F π x) = X.placedPos F π' x := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_perm_eqOn (K.positions (X.placedConf F π))
    (f := Function.extend (X.placedPos F π) (X.placedPos F π') id) (by
      intro p hp q hq hpq
      obtain ⟨x, rfl⟩ := (mem_positions_placedConf hπ).1 hp
      obtain ⟨y, rfl⟩ := (mem_positions_placedConf hπ).1 hq
      rw [hπ.extend_apply, hπ.extend_apply] at hpq
      rw [hπ' hpq])
  have hρ' : ∀ x, ρ (X.placedPos F π x) = X.placedPos F π' x := fun x => by
    rw [hρ _ ((mem_positions_placedConf hπ).2 ⟨x, rfl⟩), hπ.extend_apply]
  refine ⟨ρ, ?_, hρ'⟩
  rw [placedConf, placedConf, K.smul_listProd, placedList, placedList, List.map_map]
  refine congrArg K.listProd (List.map_congr_left fun v _ => ?_)
  simp only [Function.comp_apply, smul_smul]
  exact K.smul_eq_smul_of_eqOn fun p hp => hρ' ⟨v, ⟨p, hp⟩⟩

variable (X) in
/-- The placement of a family pulled back along a morphism `f : F → F'` from a placement of
`F'`. -/
noncomputable def pullPlacement (f : F ⟶ F') (π' : F'.Index → Equiv.Perm Pos) :
    F.Index → Equiv.Perm Pos :=
  fun v => π' (f.perm v) * K.permOf (X.proj.map (f.map v))

theorem placedPos_pullPlacement (f : F ⟶ F') (π' : F'.Index → Equiv.Perm Pos) (x : X.FamPos F) :
    X.placedPos F (X.pullPlacement f π') x = X.placedPos F' π' (X.posMap f x) := by
  obtain ⟨v, r⟩ := x
  exact congrArg (π' (f.perm v)) (K.permOf_apply (X.proj.map (f.map v)) r)

theorem isPlacement_pullPlacement (f : F ⟶ F') {π' : F'.Index → Equiv.Perm Pos}
    (hπ' : X.IsPlacement F' π') : X.IsPlacement F (X.pullPlacement f π') := by
  intro x y hxy
  rw [placedPos_pullPlacement, placedPos_pullPlacement] at hxy
  exact X.posMap_injective f (hπ' hxy)

/-- A morphism `F → F'` pulls a placement of `F'` back to a placement of `F` with the same
configuration. -/
theorem placedConf_pullPlacement (f : F ⟶ F') {π' : F'.Index → Equiv.Perm Pos}
    (hπ' : X.IsPlacement F' π') : X.placedConf F (X.pullPlacement f π') = X.placedConf F' π' := by
  have h : ∀ v, X.pullPlacement f π' v • X.config (F.member v) =
      π' (f.perm v) • X.config (F'.member (f.perm v)) := fun v => by
    rw [pullPlacement, mul_smul]
    exact congrArg (π' (f.perm v) • ·) (K.permOf_smul _)
  have hperm : ((Finset.univ : Finset F.Index).toList.map f.perm).Perm
      (Finset.univ : Finset F'.Index).toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map f.perm.injective)
      (Finset.nodup_toList _)).2 fun a => ?_
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact ⟨f.perm.symm a, f.perm.apply_symm_apply a⟩
  have hmap : ((Finset.univ : Finset F.Index).toList.map fun v =>
      π' (f.perm v) • X.config (F'.member (f.perm v))) =
      ((Finset.univ : Finset F.Index).toList.map f.perm).map
        (fun v' => π' v' • X.config (F'.member v')) := by
    rw [List.map_map]
    rfl
  rw [placedConf, placedConf, placedList, placedList, List.map_congr_left fun v _ => h v, hmap]
  exact (K.listProd_perm (hperm.map _).symm (pairwiseApart_placedList hπ')).symm

/-! ## Matchings, marks, completeness and connectedness of a family -/

variable (X) in
/-- A *matching* of a family: a set of pairwise disjoint pairs of its positions, each of two
distinct positions with complementary types. -/
def IsFamMatching (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : Prop :=
  IsMatchingOf K.Compl Finset.univ (X.famTyp F) N

variable (X) in
/-- The product `m(N)` of the marks of the pairs of a set of pairs of positions of a family. -/
def famMarks (m : Sym2 Ty → k) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : k :=
  ∏ P ∈ N, m (P.map (X.famTyp F))

variable (X) in
/-- A set of pairs of positions of a family is *complete* for a set of types `q` when every
position whose type lies in `q` is in one of its pairs. -/
def FamComplete (q : Set Ty) (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : Prop :=
  ∀ x, X.famTyp F x ∈ q → ∃ P ∈ N, x ∈ P

variable (X) in
/-- Two members of a family *meet* in a set of pairs when one of its pairs has a position on
each. -/
def Meets (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) (v w : F.Index) : Prop :=
  ∃ P ∈ N, ∃ x ∈ P, ∃ y ∈ P, x.1 = v ∧ y.1 = w

variable (X) in
/-- A set of pairs of positions of a family is *connected* when the family is nonempty and every
two members are joined by a path of pairs. -/
def FamConnected (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) : Prop :=
  Nonempty F.Index ∧ ∀ v w, Relation.EqvGen (X.Meets F N) v w

theorem isFamMatching_iff {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    {N : Finset (Sym2 (X.FamPos F))} :
    X.IsFamMatching F N ↔ K.IsMatching (X.placedConf F π) (N.image (Sym2.map (X.placedPos F π))) :=
  (isMatchingOf_image_iff hπ (fun x => ⟨fun _ => mem_univ x,
    fun _ => (mem_positions_placedConf hπ).2 ⟨x, rfl⟩⟩) (typ_placedConf hπ) N).symm

theorem isFamMatching_image (f : F ⟶ F') {N : Finset (Sym2 (X.FamPos F))} :
    X.IsFamMatching F' (N.image (Sym2.map (X.posMap f))) ↔ X.IsFamMatching F N :=
  isMatchingOf_image_iff (X.posMap_injective f) (fun x => ⟨fun _ => mem_univ x,
    fun _ => mem_univ _⟩) (X.famTyp_posMap f) N

theorem famMarks_eq (m : Sym2 Ty → k) {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    (N : Finset (Sym2 (X.FamPos F))) :
    X.famMarks m F N =
      K.markProd m (X.placedConf F π) (N.image (Sym2.map (X.placedPos F π))) := by
  rw [markProd, Finset.prod_image fun P _ Q _ h => Sym2.map.injective hπ h]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [edge, Sym2.map_map]
  congr 2
  funext x
  exact (typ_placedConf hπ x).symm

theorem famMarks_image (m : Sym2 Ty → k) (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) :
    X.famMarks m F' (N.image (Sym2.map (X.posMap f))) = X.famMarks m F N := by
  rw [famMarks, Finset.prod_image fun P _ Q _ h => Sym2.map.injective (X.posMap_injective f) h]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [Sym2.map_map]
  congr 2
  funext x
  exact X.famTyp_posMap f x

theorem famComplete_iff (q : Set Ty) {π : F.Index → Equiv.Perm Pos} (hπ : X.IsPlacement F π)
    (N : Finset (Sym2 (X.FamPos F))) :
    X.FamComplete q F N ↔
      K.CompleteFor q (X.placedConf F π) (N.image (Sym2.map (X.placedPos F π))) := by
  constructor
  · intro h p hp hq
    obtain ⟨x, rfl⟩ := (mem_positions_placedConf hπ).1 hp
    rw [typ_placedConf hπ] at hq
    obtain ⟨P, hP, hx⟩ := h x hq
    exact mem_pairSupport.2 ⟨_, mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
  · intro h x hx
    obtain ⟨_, hP', hxP'⟩ := mem_pairSupport.1 (h _ ((mem_positions_placedConf hπ).2 ⟨x, rfl⟩)
      (by rw [typ_placedConf hπ]; exact hx))
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hxP'
    exact ⟨P, hP, hπ hyx ▸ hy⟩

theorem famComplete_image (q : Set Ty) (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) :
    X.FamComplete q F' (N.image (Sym2.map (X.posMap f))) ↔ X.FamComplete q F N := by
  constructor
  · intro h x hx
    rw [← X.famTyp_posMap f] at hx
    obtain ⟨_, hP', hxP'⟩ := h _ hx
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hxP'
    exact ⟨P, hP, X.posMap_injective f hyx ▸ hy⟩
  · intro h x' hx'
    obtain ⟨x, rfl⟩ := (X.posEquiv f).surjective x'
    have hx : X.famTyp F x ∈ q := by
      rw [← X.famTyp_posMap f]
      exact hx'
    obtain ⟨P, hP, hxP⟩ := h x hx
    exact ⟨_, mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨x, hxP, rfl⟩⟩

theorem meets_image_iff (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) (v w : F.Index) :
    X.Meets F' (N.image (Sym2.map (X.posMap f))) (f.perm v) (f.perm w) ↔ X.Meets F N v w := by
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
theorem famConnected_image (f : F ⟶ F') (N : Finset (Sym2 (X.FamPos F))) :
    X.FamConnected F' (N.image (Sym2.map (X.posMap f))) ↔ X.FamConnected F N := by
  have hfwd : ∀ v w, Relation.EqvGen (X.Meets F N) v w →
      Relation.EqvGen (X.Meets F' (N.image (Sym2.map (X.posMap f)))) (f.perm v) (f.perm w) :=
    fun v w h => by
      induction h with
      | rel a b hab => exact Relation.EqvGen.rel _ _ ((meets_image_iff f N a b).2 hab)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hbwd : ∀ v' w', Relation.EqvGen (X.Meets F' (N.image (Sym2.map (X.posMap f)))) v' w' →
      Relation.EqvGen (X.Meets F N) (f.perm.symm v') (f.perm.symm w') := fun v' w' h => by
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

/-! ## The value of a matching of a family -/

variable [Infinite Pos]

variable (X) in
/-- A placement chosen for each family. -/
noncomputable def placement (F : IndexedFamily Y) : F.Index → Equiv.Perm Pos :=
  Classical.choose (X.exists_placement F)

variable (X) in
theorem isPlacement_placement (F : IndexedFamily Y) : X.IsPlacement F (X.placement F) :=
  Classical.choose_spec (X.exists_placement F)

variable (X) in
/-- **The value** `val(F, N) = val(C_F, N)` of a set of pairs of positions of a family: its averaged
value in the configuration of a placed family. -/
noncomputable def famValue (F : IndexedFamily Y) (N : Finset (Sym2 (X.FamPos F))) :
    K.ClassAlgebra :=
  K.averagedValue (X.placedConf F (X.placement F))
    (N.image (Sym2.map (X.placedPos F (X.placement F))))

/-- Under (C1) and (C2), the value of a matching does not depend on the placement. -/
theorem famValue_eq (h1 : K.TypesKept) (h2 : K.Natural) {π : F.Index → Equiv.Perm Pos}
    (hπ : X.IsPlacement F π) {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    X.famValue F N = K.averagedValue (X.placedConf F π) (N.image (Sym2.map (X.placedPos F π))) := by
  obtain ⟨ρ, hρC, hρ⟩ := exists_perm_placedConf (X.isPlacement_placement F) hπ
  rw [famValue, ← hρC, ← K.averagedValue_smul h1 h2 ρ
    ((isFamMatching_iff (X.isPlacement_placement F)).1 hN), Finset.image_image]
  congr 1
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  congr 1
  funext x
  exact hρ x

/-- Under (C1) and (C2), morphisms of families keep the values of matchings. -/
theorem famValue_image (h1 : K.TypesKept) (h2 : K.Natural) (f : F ⟶ F')
    {N : Finset (Sym2 (X.FamPos F))} (hN : X.IsFamMatching F N) :
    X.famValue F' (N.image (Sym2.map (X.posMap f))) = X.famValue F N := by
  have hπ := isPlacement_pullPlacement f (X.isPlacement_placement F')
  rw [famValue_eq h1 h2 hπ hN, placedConf_pullPlacement f (X.isPlacement_placement F'), famValue,
    Finset.image_image]
  congr 1
  refine Finset.image_congr fun P _ => ?_
  rw [Function.comp_apply, Sym2.map_map]
  congr 1
  funext x
  exact (placedPos_pullPlacement f _ x).symm

end GroupoidOver

end LinearContractionSystem

end Contraction
