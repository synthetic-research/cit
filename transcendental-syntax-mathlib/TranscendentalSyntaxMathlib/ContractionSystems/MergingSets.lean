import TranscendentalSyntaxMathlib.ContractionSystems.BondedSets
import TranscendentalSyntaxMathlib.ContractionSystems.SignedSets
import TranscendentalSyntaxMathlib.ContractionSystems.Witnesses

/-!
# Without kept types the contraction operators need not commute

Paper II (Algebra) at main c21fa109, Theorem 4.18 (ALG-038), part (1), with Proposition 3.13(1)
(ALG-020) and the paragraph after Theorem 4.18: part (1) uses that the operators `D_{{f}}`
commute, which they do "under (C1) and (C4)". Part (1) holds for all parameter vectors exactly
when the `D_{{f}}` commute pairwise (`paramFlow_paramFlow_iff`,
`TranscendentalSyntaxMathlib/ContractionSystems/FlowCommutation.lean`), and
`TranscendentalSyntaxMathlib/ContractionSystems/SignedSets.lean` shows that (C4) is not needed for
that. This module shows that (C1) cannot be dropped: (C2), (C4), (U) and (R) do not make the
`D_{{f}}` commute.

* `TypedSet.mapTypes C r`: the typed set `C` with the map `r` applied to its types.
* `SignedType.merge a b`: the signed type with the symbol `b` turned into `a`, its sign kept. It is
  idempotent and keeps complementarity.
* `mergeRest a b C N`: the typed set left outside `⋃N`, in which the symbol `b` is turned into `a`
  when a pair of `N` is on `a`. `mergeRest_mergeRest`: contracting `N` and then the rest `N'` of a
  matching leaves what contracting `N ∪ N'` leaves, and `isMatchingOf_mergeRest`: `N'` is still a
  matching.
* `mergingSystem k Sym Pos a b`: on typed sets over the signed types of `Sym` with the union as
  product, the contraction of `C` along a matching `N` is `[mergeRest a b C N]`, and `0` off
  matchings. `mergingSystem_axioms`: for `a ≠ b` and four distinct positions it satisfies (C2),
  (C4) (it vanishes off matchings, so `Staged` is (C4) in the reading of Paper II), (U) and (R),
  and neither (C1) nor (C3): contracting `[a⁺, a⁻, b⁺]` along its `a`-pair leaves `[a⁺]`.
* `mergingSystem_contraction_contraction`: on `[a⁺, a⁻, b⁺, b⁻]`, `D_{{a}} D_{{b}}` gives `[ ]`,
  and `D_{{b}} D_{{a}}` gives `0`, since contracting the `a`-pair first turns the `b`-pair into an
  `a`-pair. `mergingSystem_not_commute`: `D_{{a}}` and `D_{{b}}` do not commute on `Λ(𝕂)`.
* `mergingSystem_not_paramFlow_paramFlow`: part (1) of Theorem 4.18,
  `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)`, fails for some parameter vectors `τ` and `τ'`.

With one symbol the operators `D_{{f}}` always commute (`paramFlow_paramFlow_of_subsingleton`), so a
system that fails (C1) needs two symbols to break part (1). The bonded system is such a system: it
has one symbol and fails (C1) (`bondedSystem_axioms`), and part (1) holds in it
(`bondedSystem_paramFlow_paramFlow`).

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsPair`, `IsMatching`, `IsMatchingOf`, `isMatching_empty`, `isMatching_singleton`,
`IsMatching.subset`, `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary` and `Realised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `EdgeOn`, `contraction`, `selected` and `weighted_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `ClassAlgebra`,
`toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classContraction` and
`classContraction_toClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`); `paramFlow`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`paramFlow_paramFlow_iff` and `paramFlow_paramFlow_of_subsingleton`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowCommutation.lean`);
`isMatching_smul_iff`, `VanishesOffMatchings`, `bondedSystem` and `bondedSystem_natural`
(`TranscendentalSyntaxMathlib/ContractionSystems/BondedSets.lean`); `typesKept_of_local`
(`TranscendentalSyntaxMathlib/ContractionSystems/Witnesses.lean`); `SignedType`,
`SignedType.Compl`, `SignedType.compl_symm`, `SignedType.compl_plus_minus`, `SignedType.sym`,
`signedPair`, `isMatchingOf_singleton_mk` and `isMatchingOf_signedPair_union` (`TranscendentalSyntaxMathlib/ContractionSystems/SignedSets.lean`);
and `TypedSet` with `TypedSet.union`, `TypedSet.erase`, `TypedSet.single`, `TypedSet.empty`,
`TypedSet.smul_eq_self`, `TypedSet.smul_union`, `TypedSet.union_comm_of_disjoint`,
`TypedSet.union_assoc`, `TypedSet.empty_union`, `TypedSet.erase_empty`, `TypedSet.erase_erase`,
`TypedSet.smul_erase`, `TypedSet.eq_empty_of_positions_eq_empty`, `pairSupport_empty`,
`pairSupport_union`, `pairSupport_singleton` and `pairSupport_image_map`
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core declaration is used.
-/

namespace Contraction

open Finset

/-! ## Types changed at the positions of a typed set -/

namespace TypedSet

variable {Ty Pos : Type*} [Inhabited Ty] [DecidableEq Pos]

/-- The typed set `C` with the map `r` applied to its types at its positions. -/
def mapTypes (C : TypedSet Ty Pos) (r : Ty → Ty) : TypedSet Ty Pos where
  positions := C.positions
  typ p := if p ∈ C.positions then r (C.typ p) else C.typ p
  typ_of_notMem p hp := by
    rw [ite_eq_right hp]
    exact C.typ_of_notMem p hp

@[simp] theorem positions_mapTypes (C : TypedSet Ty Pos) (r : Ty → Ty) :
    (C.mapTypes r).positions = C.positions := rfl

theorem typ_mapTypes_of_mem {C : TypedSet Ty Pos} {r : Ty → Ty} {p : Pos}
    (hp : p ∈ C.positions) : (C.mapTypes r).typ p = r (C.typ p) :=
  ite_eq_left hp

theorem smul_mapTypes (π : Equiv.Perm Pos) (C : TypedSet Ty Pos) (r : Ty → Ty) :
    π • C.mapTypes r = (π • C).mapTypes r := by
  ext p
  · rfl
  · simp [mapTypes, mem_map_equiv]

theorem mapTypes_erase (C : TypedSet Ty Pos) (r : Ty → Ty) (T : Finset Pos) :
    (C.mapTypes r).erase T = (C.erase T).mapTypes r := by
  ext p
  · simp [mapTypes, erase]
  · simp only [mapTypes, erase, mem_sdiff]
    by_cases hT : p ∈ T <;> by_cases hC : p ∈ C.positions <;> simp [hT, hC]

theorem mapTypes_mapTypes (C : TypedSet Ty Pos) {r : Ty → Ty} (hr : ∀ t, r (r t) = r t) :
    (C.mapTypes r).mapTypes r = C.mapTypes r := by
  ext p
  · rfl
  · simp only [mapTypes]
    by_cases hC : p ∈ C.positions <;> simp [hC, hr]

end TypedSet

/-! ## Merging one symbol into another -/

namespace SignedType

variable {Sym : Type*} [DecidableEq Sym]

/-- The signed type `t` with the symbol `b` turned into `a`, its sign kept. -/
def merge (a b : Sym) (t : SignedType Sym) : SignedType Sym := if t.2 = b then (t.1, a) else t

theorem merge_merge (a b : Sym) (t : SignedType Sym) : merge a b (merge a b t) = merge a b t := by
  unfold merge
  by_cases h : t.2 = b
  · rw [ite_eq_left h]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  · simp [h]

theorem snd_merge (a b : Sym) (t : SignedType Sym) :
    (merge a b t).2 = if t.2 = b then a else t.2 := by
  unfold merge
  split_ifs <;> rfl

theorem compl_merge {a b : Sym} {s t : SignedType Sym} (h : Compl s t) :
    Compl (merge a b s) (merge a b t) := by
  unfold merge
  by_cases hs : s.2 = b
  · have ht : t.2 = b := h.1 ▸ hs
    rw [ite_eq_left hs, ite_eq_left ht]
    exact ⟨rfl, h.2⟩
  · have ht : ¬ t.2 = b := fun ht => hs (h.1.trans ht)
    rw [ite_eq_right hs, ite_eq_right ht]
    exact h

end SignedType

/-! ## What contraction leaves -/

section Rest

variable {Sym Pos : Type*} [Inhabited Sym] [DecidableEq Sym] [DecidableEq Pos]

open Classical in
/-- What contracting the pairs `N` leaves of `C`: the typed set outside `⋃N`, in which the symbol
`b` is turned into `a` when a pair of `N` is on `a`. -/
noncomputable def mergeRest (a b : Sym) (C : TypedSet (SignedType Sym) Pos)
    (N : Finset (Sym2 Pos)) : TypedSet (SignedType Sym) Pos :=
  if ∃ p ∈ pairSupport N, (C.typ p).2 = a then
    (C.erase (pairSupport N)).mapTypes (SignedType.merge a b)
  else C.erase (pairSupport N)

variable {a b : Sym}

@[simp] theorem positions_mergeRest (C : TypedSet (SignedType Sym) Pos) (N : Finset (Sym2 Pos)) :
    (mergeRest a b C N).positions = C.positions \ pairSupport N := by
  unfold mergeRest
  split_ifs <;> rfl

theorem mergeRest_of_exists {C : TypedSet (SignedType Sym) Pos} {N : Finset (Sym2 Pos)}
    (h : ∃ p ∈ pairSupport N, (C.typ p).2 = a) :
    mergeRest a b C N = (C.erase (pairSupport N)).mapTypes (SignedType.merge a b) := by
  unfold mergeRest
  rw [ite_eq_left h]

theorem mergeRest_of_not_exists {C : TypedSet (SignedType Sym) Pos} {N : Finset (Sym2 Pos)}
    (h : ¬ ∃ p ∈ pairSupport N, (C.typ p).2 = a) :
    mergeRest a b C N = C.erase (pairSupport N) := by
  unfold mergeRest
  rw [ite_eq_right h]

/-- The type left at a position outside `⋃N`. -/
theorem typ_mergeRest {C : TypedSet (SignedType Sym) Pos} {N : Finset (Sym2 Pos)} {p : Pos}
    (hp : p ∈ C.positions) (hpN : p ∉ pairSupport N) :
    (mergeRest a b C N).typ p = if ∃ q ∈ pairSupport N, (C.typ q).2 = a then
      SignedType.merge a b (C.typ p) else C.typ p := by
  have hp' : p ∈ (C.erase (pairSupport N)).positions := mem_sdiff.2 ⟨hp, hpN⟩
  have he : (C.erase (pairSupport N)).typ p = C.typ p := ite_eq_right hpN
  by_cases h : ∃ q ∈ pairSupport N, (C.typ q).2 = a
  · rw [mergeRest_of_exists h, ite_eq_left h, TypedSet.typ_mapTypes_of_mem hp', he]
  · rw [mergeRest_of_not_exists h, ite_eq_right h, he]

theorem mergeRest_empty (C : TypedSet (SignedType Sym) Pos) : mergeRest a b C ∅ = C := by
  rw [mergeRest_of_not_exists (by simp [pairSupport_empty]), pairSupport_empty,
    TypedSet.erase_empty]

theorem smul_mergeRest (π : Equiv.Perm Pos) (C : TypedSet (SignedType Sym) Pos)
    (N : Finset (Sym2 Pos)) :
    π • mergeRest a b C N = mergeRest a b (π • C) (N.image (Sym2.map π)) := by
  have hcond : (∃ p ∈ pairSupport (N.image (Sym2.map π)), ((π • C).typ p).2 = a) ↔
      ∃ p ∈ pairSupport N, (C.typ p).2 = a := by
    rw [pairSupport_image_map]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      exact ⟨q, hq, by simpa using h⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨π q, mem_map_of_mem _ hq, by simpa using h⟩
  by_cases h : ∃ p ∈ pairSupport N, (C.typ p).2 = a
  · rw [mergeRest_of_exists h, mergeRest_of_exists (hcond.2 h), TypedSet.smul_mapTypes,
      TypedSet.smul_erase, pairSupport_image_map]
  · rw [mergeRest_of_not_exists h, mergeRest_of_not_exists (mt hcond.1 h), TypedSet.smul_erase,
      pairSupport_image_map]

/-- The positions of two disjoint parts of a matching are disjoint. -/
theorem disjoint_pairSupport_of_isMatchingOf {Ty : Type*} {Compl : Ty → Ty → Prop} {S : Finset Pos}
    {t : Pos → Ty} {N N' : Finset (Sym2 Pos)} (hdisj : Disjoint N N')
    (h : IsMatchingOf Compl S t (N ∪ N')) : Disjoint (pairSupport N) (pairSupport N') := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  obtain ⟨Q, hQ, hpQ⟩ := mem_pairSupport.1 hp'
  have hPQ : P ≠ Q := fun e => disjoint_left.1 hdisj hP (e ▸ hQ)
  exact disjoint_left.1 (h.2 P (mem_union_left _ hP) Q (mem_union_right _ hQ) hPQ)
    (Sym2.mem_toFinset.2 hpP) (Sym2.mem_toFinset.2 hpQ)

/-- The rest of a matching is a matching of what contracting its first part leaves: merging keeps
complementarity. -/
theorem isMatchingOf_mergeRest {C : TypedSet (SignedType Sym) Pos} {N N' : Finset (Sym2 Pos)}
    (hdisj : Disjoint N N') (h : IsMatchingOf SignedType.Compl C.positions C.typ (N ∪ N')) :
    IsMatchingOf SignedType.Compl (mergeRest a b C N).positions (mergeRest a b C N).typ N' := by
  have hd := disjoint_pairSupport_of_isMatchingOf hdisj h
  have hpos : ∀ P ∈ N', ∀ p ∈ P, p ∈ C.positions ∧ p ∉ pairSupport N := fun P hP p hp =>
    ⟨(h.1 P (mem_union_right _ hP)).2.1 p hp,
      fun hpN => disjoint_left.1 hd hpN (mem_pairSupport.2 ⟨P, hP, hp⟩)⟩
  refine ⟨fun P hP => ⟨(h.1 P (mem_union_right _ hP)).1, fun p hp => ?_,
    fun p hp q hq hpq => ?_⟩, fun P hP Q hQ hPQ =>
      h.2 P (mem_union_right _ hP) Q (mem_union_right _ hQ) hPQ⟩
  · rw [positions_mergeRest]
    exact mem_sdiff.2 (hpos P hP p hp)
  · have hc := (h.1 P (mem_union_right _ hP)).2.2 p hp q hq hpq
    rw [typ_mergeRest (hpos P hP p hp).1 (hpos P hP p hp).2,
      typ_mergeRest (hpos P hP q hq).1 (hpos P hP q hq).2]
    split_ifs
    · exact SignedType.compl_merge hc
    · exact hc

/-- Contracting `N` and then `N'` leaves what contracting `N ∪ N'` leaves: merging is idempotent
and does not change the symbol `a`. -/
theorem mergeRest_mergeRest {C : TypedSet (SignedType Sym) Pos} {N N' : Finset (Sym2 Pos)}
    (hdisj : Disjoint N N') (h : IsMatchingOf SignedType.Compl C.positions C.typ (N ∪ N')) :
    mergeRest a b (mergeRest a b C N) N' = mergeRest a b C (N ∪ N') := by
  have hd := disjoint_pairSupport_of_isMatchingOf hdisj h
  have hS' : ∀ p ∈ pairSupport N', p ∈ C.positions ∧ p ∉ pairSupport N := fun p hp => by
    obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
    exact ⟨(h.1 P (mem_union_right _ hP)).2.1 p hpP, fun hpN => disjoint_left.1 hd hpN hp⟩
  have hmm : ∀ t, SignedType.merge a b (SignedType.merge a b t) = SignedType.merge a b t :=
    SignedType.merge_merge a b
  by_cases hN : ∃ p ∈ pairSupport N, (C.typ p).2 = a
  · have hNN' : ∃ p ∈ pairSupport (N ∪ N'), (C.typ p).2 = a := by
      obtain ⟨p, hp, hpa⟩ := hN
      exact ⟨p, by rw [pairSupport_union]; exact mem_union_left _ hp, hpa⟩
    rw [mergeRest_of_exists hN, mergeRest_of_exists hNN', pairSupport_union]
    by_cases h' : ∃ p ∈ pairSupport N',
        (((C.erase (pairSupport N)).mapTypes (SignedType.merge a b)).typ p).2 = a
    · rw [mergeRest_of_exists h', TypedSet.mapTypes_erase, TypedSet.mapTypes_mapTypes _ hmm,
        TypedSet.erase_erase]
    · rw [mergeRest_of_not_exists h', TypedSet.mapTypes_erase, TypedSet.erase_erase]
  · have hiff : (∃ p ∈ pairSupport N', ((C.erase (pairSupport N)).typ p).2 = a) ↔
        ∃ p ∈ pairSupport (N ∪ N'), (C.typ p).2 = a := by
      rw [pairSupport_union]
      constructor
      · rintro ⟨p, hp, hpa⟩
        refine ⟨p, mem_union_right _ hp, ?_⟩
        change (if p ∈ pairSupport N then default else C.typ p).2 = a at hpa
        rwa [ite_eq_right (hS' p hp).2] at hpa
      · rintro ⟨p, hp, hpa⟩
        rcases mem_union.1 hp with hp | hp
        · exact absurd ⟨p, hp, hpa⟩ hN
        · refine ⟨p, hp, ?_⟩
          change (if p ∈ pairSupport N then default else C.typ p).2 = a
          rwa [ite_eq_right (hS' p hp).2]
    rw [mergeRest_of_not_exists hN]
    by_cases h' : ∃ p ∈ pairSupport N', ((C.erase (pairSupport N)).typ p).2 = a
    · rw [mergeRest_of_exists h', mergeRest_of_exists (hiff.1 h'), TypedSet.erase_erase,
        pairSupport_union]
    · rw [mergeRest_of_not_exists h', mergeRest_of_not_exists (mt hiff.2 h'), TypedSet.erase_erase,
        pairSupport_union]

end Rest

/-! ## The system -/

section Merging

variable (k : Type*) [Field k] (Sym : Type*) [Inhabited Sym] [DecidableEq Sym] (Pos : Type*)
  [DecidableEq Pos]

open Classical in
/-- The *merging system* of two symbols `a` and `b`: on typed sets over the signed types of `Sym`,
with the union as product, the contraction of `C` along a matching `N` is the typed set left
outside `⋃N`, in which the symbol `b` is turned into `a` when a pair of `N` is on `a`; off
matchings it is `0`. -/
noncomputable def mergingSystem (a b : Sym) :
    LinearContractionSystem k Sym (SignedType Sym) Pos (TypedSet (SignedType Sym) Pos) where
  Compl := SignedType.Compl
  compl_symm := SignedType.compl_symm
  sym := SignedType.sym
  isSome_sym _ := rfl
  sym_eq h := congrArg some h.1
  positions := TypedSet.positions
  typ := TypedSet.typ
  positions_smul _ _ := rfl
  typ_smul π C p := by simp
  smul_eq_self := TypedSet.smul_eq_self
  mul := TypedSet.union
  one := TypedSet.empty
  positions_one := rfl
  positions_mul _ := rfl
  typ_mul_left _ hp := ite_eq_left hp
  typ_mul_right h hp := ite_eq_right (disjoint_right.1 h hp)
  smul_mul := TypedSet.smul_union
  mul_comm_of_disjoint := TypedSet.union_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := TypedSet.union_assoc _ _ _
  one_mul_eq := TypedSet.empty_union
  contract C N := if IsMatchingOf SignedType.Compl C.positions C.typ N then
    Finsupp.single (mergeRest a b C N) 1 else 0
  positions_contract {C N} hN D hD := by
    rw [ite_eq_left hN, Finsupp.mem_support_single] at hD
    rw [hD.1, positions_mergeRest]

variable {k Sym Pos} {a b : Sym}

@[simp] theorem mergingSystem_positions (C : TypedSet (SignedType Sym) Pos) :
    (mergingSystem k Sym Pos a b).positions C = C.positions := rfl

@[simp] theorem mergingSystem_typ (C : TypedSet (SignedType Sym) Pos) (p : Pos) :
    (mergingSystem k Sym Pos a b).typ C p = C.typ p := rfl

theorem mergingSystem_contract_of_isMatching {C : TypedSet (SignedType Sym) Pos}
    {N : Finset (Sym2 Pos)} (hN : IsMatchingOf SignedType.Compl C.positions C.typ N) :
    (mergingSystem k Sym Pos a b).contract C N = Finsupp.single (mergeRest a b C N) 1 := by
  classical
  exact ite_eq_left hN

/-- The merging system vanishes off matchings, so `Staged` is (C4) in Paper II's reading. -/
theorem mergingSystem_vanishesOffMatchings :
    (mergingSystem k Sym Pos a b).VanishesOffMatchings := by
  intro C N hN
  classical
  exact ite_eq_right hN

theorem mergingSystem_unitary : (mergingSystem k Sym Pos a b).Unitary :=
  fun _ _ hN => Or.inr ⟨_, mergingSystem_contract_of_isMatching hN⟩

theorem mergingSystem_natural : (mergingSystem k Sym Pos a b).Natural := by
  intro π C N hN
  have hN' := ((mergingSystem k Sym Pos a b).isMatching_smul_iff π C N).2 hN
  rw [mergingSystem_contract_of_isMatching hN', mergingSystem_contract_of_isMatching hN,
    Finsupp.mapDomain_single, smul_mergeRest]

theorem mergingSystem_staged : (mergingSystem k Sym Pos a b).Staged := by
  refine ⟨fun C => ?_, fun C N N' hdisj hNN' => ?_⟩
  · rw [mergingSystem_contract_of_isMatching
      ((mergingSystem k Sym Pos a b).isMatching_empty C), mergeRest_empty]
  · have hN : IsMatchingOf SignedType.Compl C.positions C.typ N :=
      LinearContractionSystem.IsMatching.subset (K := mergingSystem k Sym Pos a b) hNN'
        subset_union_left
    rw [mergingSystem_contract_of_isMatching hNN', mergingSystem_contract_of_isMatching hN,
      Finsupp.sum_single_index (by rw [zero_smul]), one_smul,
      mergingSystem_contract_of_isMatching (isMatchingOf_mergeRest hdisj hNN'),
      mergeRest_mergeRest hdisj hNN']

theorem mergingSystem_realised {p q : Pos} (hpq : p ≠ q) :
    (mergingSystem k Sym Pos a b).Realised := by
  refine ⟨fun t => ⟨TypedSet.single p t, p, rfl, ite_eq_left rfl⟩, fun s t hst => ?_⟩
  refine ⟨(TypedSet.single p s).union (TypedSet.single q t), p, q, hpq, (insert_eq p {q}).symm,
    ?_, ?_, ?_⟩
  · simp [TypedSet.union, TypedSet.single]
  · simp [TypedSet.union, TypedSet.single, hpq.symm]
  · rw [mergingSystem_contract_of_isMatching (isMatchingOf_singleton_mk SignedType.compl_symm hpq
      (by simp [TypedSet.union, TypedSet.single]) (by simp [TypedSet.union, TypedSet.single])
      (by simpa [TypedSet.union, TypedSet.single, hpq.symm] using
        (show SignedType.Compl s t from hst)))]
    exact Finsupp.single_ne_zero.2 one_ne_zero

end Merging

/-! ## Operators on one symbol -/

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- `D_{{f}}` is `0` on a configuration with no pair on `f`. -/
theorem contraction_single_eq_zero {f : Sym} {C : Conf}
    (h : ∀ P ∈ K.pairs C, ¬ K.EdgeOn {f} (K.edge C P)) :
    K.contraction {f} (Finsupp.single C 1) = 0 := by
  rw [contraction, selected, weighted_single]
  exact sum_eq_zero fun P hP => by rw [Set.indicator_of_notMem (h P hP), zero_smul]

/-- `D_{{f}}` is the contraction along `P₀` on a configuration whose only pair on `f` is `P₀`. -/
theorem contraction_single_eq_contract {f : Sym} {C : Conf} {P₀ : Sym2 Pos}
    (hP₀ : K.IsPair C P₀) (hf : K.EdgeOn {f} (K.edge C P₀))
    (h : ∀ P ∈ K.pairs C, K.EdgeOn {f} (K.edge C P) → P = P₀) :
    K.contraction {f} (Finsupp.single C 1) = K.contract C {P₀} := by
  rw [contraction, selected, weighted_single, sum_eq_single P₀ (fun P hP hne => by
      rw [Set.indicator_of_notMem (fun hP' => hne (h P hP hP')), zero_smul])
      (fun h' => absurd ((K.mem_pairs).2 hP₀) h'),
    Set.indicator_of_mem (show K.edge C P₀ ∈ {e | K.EdgeOn {f} e} from hf), Pi.one_apply,
    one_smul]

/-- Both ends of a pair on `f` have types of symbol `f`. -/
theorem sym_typ_of_edgeOn {f : Sym} {C : Conf} {P : Sym2 Pos} (hP : K.IsPair C P)
    (hf : K.EdgeOn {f} (K.edge C P)) {p : Pos} (hp : p ∈ P) : K.sym (K.typ C p) = some f := by
  obtain ⟨g, hg, hg'⟩ := hf
  rw [Set.mem_singleton_iff.1 hg] at hg'
  rw [← K.edgeSymbol_edge hP hp, hg']

end LinearContractionSystem

/-- A pair whose two ends lie in `{p, q}` is `{p, q}`. -/
theorem eq_mk_of_forall_mem {Pos : Type*} {P : Sym2 Pos} {p q : Pos} (hP : ¬ P.IsDiag)
    (h : ∀ x ∈ P, x = p ∨ x = q) : P = s(p, q) := by
  induction P using Sym2.ind with
  | mk x y =>
    have hxy : x ≠ y := fun e => hP (Sym2.mk_isDiag_iff.2 e)
    rcases h x (Sym2.mem_mk_left x y) with rfl | rfl <;>
      rcases h y (Sym2.mem_mk_right _ y) with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy

/-! ## Without (C1), the operators need not commute -/

section Failures

variable {k : Type*} [Field k] {Sym Pos : Type*} [Inhabited Sym] [DecidableEq Sym]
  [DecidableEq Pos] {a b : Sym}

/-- The merging system does not keep types, (C1), when `a ≠ b`, with three distinct positions:
contracting `[a⁺, a⁻, b⁺]` along its first two positions turns the third into `a⁺`. -/
theorem mergingSystem_not_typesKept (hab : a ≠ b) {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : ¬ (mergingSystem k Sym Pos a b).TypesKept := by
  intro h1
  let C : TypedSet (SignedType Sym) Pos := (signedPair p q a).union (TypedSet.single r (true, b))
  have hp : p ∈ C.positions := by simp [C, signedPair, TypedSet.union, TypedSet.single]
  have hq : q ∈ C.positions := by simp [C, signedPair, TypedSet.union, TypedSet.single]
  have hr : r ∈ C.positions := by simp [C, signedPair, TypedSet.union, TypedSet.single]
  have htp : C.typ p = (true, a) := by simp [C, signedPair, TypedSet.union, TypedSet.single]
  have htq : C.typ q = (false, a) := by
    simp [C, signedPair, TypedSet.union, TypedSet.single, hpq.symm]
  have htr : C.typ r = (true, b) := by
    simp [C, signedPair, TypedSet.union, TypedSet.single, hpr.symm, hqr.symm]
  have hN : IsMatchingOf SignedType.Compl C.positions C.typ {s(p, q)} :=
    isMatchingOf_singleton_mk SignedType.compl_symm hpq hp hq
      (by rw [htp, htq]; exact SignedType.compl_plus_minus a)
  have hsupp : pairSupport {s(p, q)} = {p, q} := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
  have hrN : r ∉ pairSupport {s(p, q)} := by
    rw [hsupp]
    simp [hpr.symm, hqr.symm]
  have hD : mergeRest a b C {s(p, q)} ∈
      ((mergingSystem k Sym Pos a b).contract C {s(p, q)}).support := by
    rw [mergingSystem_contract_of_isMatching hN]
    exact (Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩
  have hrD : r ∈ (mergeRest a b C {s(p, q)}).positions := by
    rw [positions_mergeRest]
    exact mem_sdiff.2 ⟨hr, hrN⟩
  have h := h1 (C := C) (N := {s(p, q)}) hN _ hD r hrD
  rw [mergingSystem_typ, mergingSystem_typ, typ_mergeRest hr hrN,
    ite_eq_left ⟨p, by rw [hsupp]; exact mem_insert_self _ _, by rw [htp]⟩, htr] at h
  simp [SignedType.merge] at h
  exact hab h

/-- On typed sets (C3) implies (C1) (`typesKept_of_local`), so the merging system is not local
either. -/
theorem mergingSystem_not_local (hab : a ≠ b) {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : ¬ (mergingSystem k Sym Pos a b).Local := fun h3 =>
  mergingSystem_not_typesKept hab hpq hpr hqr
    (typesKept_of_local _ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h3)

/-- `D_a D_b` and `D_b D_a` on `[a⁺, a⁻, b⁺, b⁻]`, with four distinct positions and `a ≠ b`: the
first contracts the `b`-pair, which leaves `[a⁺, a⁻]`, and then the `a`-pair, which gives `[ ]`;
the second contracts the `a`-pair, which turns `[b⁺, b⁻]` into `[a⁺, a⁻]`, and then finds no
`b`-pair. -/
theorem mergingSystem_contraction_contraction (hab : a ≠ b) {p q p' q' : Pos} (h01 : p ≠ q)
    (h02 : p ≠ p') (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    (mergingSystem k Sym Pos a b).contraction {a} ((mergingSystem k Sym Pos a b).contraction {b}
        (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1)) =
      Finsupp.single TypedSet.empty 1 ∧
    (mergingSystem k Sym Pos a b).contraction {b} ((mergingSystem k Sym Pos a b).contraction {a}
        (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1)) = 0 := by
  set K := mergingSystem k Sym Pos a b
  set C := (signedPair p q a).union (signedPair p' q' b) with hCdef
  have hpos : ∀ x ∈ C.positions, x = p ∨ x = q ∨ x = p' ∨ x = q' := fun x hx => by
    simp [C, signedPair, TypedSet.union, TypedSet.single] at hx
    tauto
  have htp : C.typ p = (true, a) := by simp [C, signedPair, TypedSet.union, TypedSet.single]
  have htq : C.typ q = (false, a) := by
    simp [C, signedPair, TypedSet.union, TypedSet.single, h01.symm]
  have htp' : C.typ p' = (true, b) := by
    simp [C, signedPair, TypedSet.union, TypedSet.single, h02.symm, h12.symm]
  have htq' : C.typ q' = (false, b) := by
    simp [C, signedPair, TypedSet.union, TypedSet.single, h03.symm, h13.symm, h23.symm]
  have hm := isMatchingOf_signedPair_union h01 h02 h03 h12 h13 h23 a b
  have hPa : K.IsPair C s(p, q) := hm.1 _ (mem_union_left _ (mem_singleton_self _))
  have hPb : K.IsPair C s(p', q') := hm.1 _ (mem_union_right _ (mem_singleton_self _))
  have hsym : ∀ (D : TypedSet (SignedType Sym) Pos) (x : Pos), K.sym (K.typ D x) = some (D.typ x).2 :=
    fun _ _ => rfl
  -- the pairs of `C` on each symbol
  have honly : ∀ (f : Sym) (P : Sym2 Pos), K.IsPair C P → K.EdgeOn {f} (K.edge C P) →
      ∀ x ∈ P, x ∈ C.positions ∧ (C.typ x).2 = f := fun f P hP hf x hx =>
    ⟨hP.2.1 x hx, Option.some_injective _ ((hsym C x).symm.trans (K.sym_typ_of_edgeOn hP hf hx))⟩
  have hDb : K.contraction {b} (Finsupp.single C 1) = K.contract C {s(p', q')} := by
    refine K.contraction_single_eq_contract hPb ⟨b, rfl, ?_⟩ fun P hP hf => ?_
    · rw [K.edgeSymbol_edge hPb (Sym2.mem_mk_left _ _), hsym, htp']
    · refine eq_mk_of_forall_mem ((K.mem_pairs).1 hP).1 fun x hx => ?_
      obtain ⟨hxC, hxb⟩ := honly b P ((K.mem_pairs).1 hP) hf x hx
      rcases hpos x hxC with rfl | rfl | rfl | rfl
      · rw [htp] at hxb; exact absurd hxb hab
      · rw [htq] at hxb; exact absurd hxb hab
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hDa : K.contraction {a} (Finsupp.single C 1) = K.contract C {s(p, q)} := by
    refine K.contraction_single_eq_contract hPa ⟨a, rfl, ?_⟩ fun P hP hf => ?_
    · rw [K.edgeSymbol_edge hPa (Sym2.mem_mk_left _ _), hsym, htp]
    · refine eq_mk_of_forall_mem ((K.mem_pairs).1 hP).1 fun x hx => ?_
      obtain ⟨hxC, hxa⟩ := honly a P ((K.mem_pairs).1 hP) hf x hx
      rcases hpos x hxC with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [htp'] at hxa; exact absurd hxa.symm hab
      · rw [htq'] at hxa; exact absurd hxa.symm hab
  have hsuppa : pairSupport {s(p, q)} = {p, q} := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
  have hsuppb : pairSupport {s(p', q')} = {p', q'} := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
  have htypK : ∀ (D : TypedSet (SignedType Sym) Pos) (x : Pos), K.typ D x = D.typ x :=
    fun _ _ => rfl
  constructor
  · -- `D_a D_b [C] = [ ]`
    have hNb : IsMatchingOf SignedType.Compl C.positions C.typ {s(p', q')} :=
      K.isMatching_singleton hPb
    have hnot : ¬ ∃ x ∈ pairSupport {s(p', q')}, (C.typ x).2 = a := by
      rintro ⟨x, hx, hxa⟩
      rw [hsuppb] at hx
      rcases mem_insert.1 hx with h | h
      · rw [h, htp'] at hxa; exact hab hxa.symm
      · rw [mem_singleton.1 h, htq'] at hxa; exact hab hxa.symm
    rw [hDb, mergingSystem_contract_of_isMatching hNb, mergeRest_of_not_exists hnot, hsuppb]
    have hpos₁ : ∀ x ∈ (C.erase {p', q'}).positions, x = p ∨ x = q := fun x hx => by
      obtain ⟨hxC, hxN⟩ := mem_sdiff.1 hx
      rcases hpos x hxC with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (by rw [h]; exact mem_insert_self _ _) hxN
      · exact absurd (by rw [h]; simp) hxN
    have hpq₁ : ∀ x, x = p ∨ x = q →
        x ∈ (C.erase {p', q'}).positions ∧ (C.erase {p', q'}).typ x = C.typ x := fun x hx => by
      have hxC : x ∈ C.positions := by
        rcases hx with h | h <;> rw [h] <;> simp [C, signedPair, TypedSet.union, TypedSet.single]
      have hxN : x ∉ ({p', q'} : Finset Pos) := by
        rcases hx with h | h <;> rw [h] <;> simp [h02, h03, h12, h13]
      exact ⟨mem_sdiff.2 ⟨hxC, hxN⟩, ite_eq_right hxN⟩
    have hPa₁ : K.IsPair (C.erase {p', q'}) s(p, q) := by
      refine ⟨fun hd => h01 (Sym2.mk_isDiag_iff.1 hd), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · exact (hpq₁ x (Sym2.mem_iff.1 hx)).1
      · rw [htypK, htypK, (hpq₁ x (Sym2.mem_iff.1 hx)).2, (hpq₁ y (Sym2.mem_iff.1 hy)).2]
        exact hPa.2.2 x hx y hy hxy
    have hDa₁ : K.contraction {a} (Finsupp.single (C.erase {p', q'}) 1) =
        K.contract (C.erase {p', q'}) {s(p, q)} := by
      refine K.contraction_single_eq_contract hPa₁ ⟨a, rfl, ?_⟩ fun P hP _ => ?_
      · rw [K.edgeSymbol_edge hPa₁ (Sym2.mem_mk_left _ _), hsym, (hpq₁ p (Or.inl rfl)).2, htp]
      · exact eq_mk_of_forall_mem ((K.mem_pairs).1 hP).1 fun x hx =>
          hpos₁ x (((K.mem_pairs).1 hP).2.1 x hx)
    rw [hDa₁, mergingSystem_contract_of_isMatching (K.isMatching_singleton hPa₁)]
    congr 1
    refine TypedSet.eq_empty_of_positions_eq_empty ?_
    rw [positions_mergeRest, hsuppa, sdiff_eq_empty_iff_subset]
    intro x hx
    rcases hpos₁ x hx with h | h <;> rw [h] <;> simp
  · -- `D_b D_a [C] = 0`
    have hNa : IsMatchingOf SignedType.Compl C.positions C.typ {s(p, q)} :=
      K.isMatching_singleton hPa
    rw [hDa, mergingSystem_contract_of_isMatching hNa]
    have hex : ∃ x ∈ pairSupport {s(p, q)}, (C.typ x).2 = a :=
      ⟨p, by rw [hsuppa]; exact mem_insert_self _ _, by rw [htp]⟩
    refine K.contraction_single_eq_zero fun P hP hf => ?_
    have hP' := (K.mem_pairs).1 hP
    have hx : P.out.1 ∈ P := Sym2.out_fst_mem P
    have hxb : ((mergeRest a b C {s(p, q)}).typ P.out.1).2 = b :=
      Option.some_injective _ ((hsym _ _).symm.trans (K.sym_typ_of_edgeOn hP' hf hx))
    have hxD : P.out.1 ∈ (mergeRest a b C {s(p, q)}).positions := hP'.2.1 _ hx
    rw [positions_mergeRest] at hxD
    obtain ⟨hxC, hxN⟩ := mem_sdiff.1 hxD
    rw [typ_mergeRest hxC hxN, ite_eq_left hex] at hxb
    rw [hsuppa] at hxN
    rcases hpos _ hxC with h | h | h | h
    · exact hxN (by rw [h]; exact mem_insert_self _ _)
    · exact hxN (by rw [h]; simp)
    · rw [h, htp'] at hxb
      simp [SignedType.merge, hab] at hxb
    · rw [h, htq'] at hxb
      simp [SignedType.merge, hab] at hxb

/-- In the merging system of two distinct symbols `a` and `b`, with four distinct positions,
`D_{{a}}` and `D_{{b}}` do not commute on `Λ(𝕂)`: on `[a⁺, a⁻, b⁺, b⁻]` one order gives `[ ]` and
the other `0`. -/
theorem mergingSystem_not_commute (hab : a ≠ b) {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    ¬ Commute ((mergingSystem k Sym Pos a b).classContraction {a})
      ((mergingSystem k Sym Pos a b).classContraction {b}) := by
  intro hc
  set K := mergingSystem k Sym Pos a b
  obtain ⟨hab', hba'⟩ := mergingSystem_contraction_contraction (k := k) hab h01 h02 h03 h12 h13 h23
  have h2 : K.Natural := mergingSystem_natural
  have h := congrArg (fun T : Module.End k K.ClassAlgebra => T (K.toClassAlgebra
    (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1))) hc.eq
  simp only [mul_apply_eq_comp] at h
  rw [K.classContraction_toClassAlgebra h2, K.classContraction_toClassAlgebra h2,
    K.classContraction_toClassAlgebra h2, K.classContraction_toClassAlgebra h2, hab', hba',
    map_zero, K.toClassAlgebra_single] at h
  exact MonoidAlgebra.single_ne_zero.2 one_ne_zero h

/-- Four distinct positions of an infinite type. -/
theorem exists_four_distinct (Pos : Type*) [Infinite Pos] :
    ∃ p q p' q' : Pos, p ≠ q ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧ p' ≠ q' :=
  let e := Infinite.natEmbedding Pos
  ⟨e 0, e 1, e 2, e 3, e.injective.ne (by decide), e.injective.ne (by decide),
    e.injective.ne (by decide), e.injective.ne (by decide), e.injective.ne (by decide),
    e.injective.ne (by decide)⟩

/-- **Without (C1), part (1) of Theorem 4.18 (ALG-038) fails.** The merging system of two distinct
symbols satisfies (C2), (C4) (it vanishes off matchings), (U) and (R), and the flows along two
parameter vectors need not compose to the flow along their sum. -/
theorem mergingSystem_not_paramFlow_paramFlow [Infinite Pos] [CharZero k] (hab : a ≠ b) :
    ¬ ∀ (τ τ' : Sym → k) (S : PowerSeries (mergingSystem k Sym Pos a b).ClassAlgebra),
      PowerSeries.constantCoeff S = 0 → (mergingSystem k Sym Pos a b).paramFlow τ
        ((mergingSystem k Sym Pos a b).paramFlow τ' S) =
        (mergingSystem k Sym Pos a b).paramFlow (τ + τ') S := fun h => by
  obtain ⟨p, q, p', q', h01, h02, h03, h12, h13, h23⟩ := exists_four_distinct Pos
  exact mergingSystem_not_commute hab h01 h02 h03 h12 h13 h23
    (((mergingSystem k Sym Pos a b).paramFlow_paramFlow_iff mergingSystem_natural).1 h a b)

/-- The merging system of two distinct symbols, with four distinct positions: it satisfies (C2),
(C4) (it vanishes off matchings, so `Staged` is (C4)), (U) and (R), and neither (C1) nor (C3),
and `D_{{a}}`, `D_{{b}}` do not commute. -/
theorem mergingSystem_axioms (hab : a ≠ b) {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    (mergingSystem k Sym Pos a b).Natural ∧ (mergingSystem k Sym Pos a b).Staged ∧
      (mergingSystem k Sym Pos a b).VanishesOffMatchings ∧
      (mergingSystem k Sym Pos a b).Unitary ∧ (mergingSystem k Sym Pos a b).Realised ∧
      ¬ (mergingSystem k Sym Pos a b).TypesKept ∧ ¬ (mergingSystem k Sym Pos a b).Local ∧
      ¬ Commute ((mergingSystem k Sym Pos a b).classContraction {a})
        ((mergingSystem k Sym Pos a b).classContraction {b}) :=
  ⟨mergingSystem_natural, mergingSystem_staged, mergingSystem_vanishesOffMatchings,
    mergingSystem_unitary, mergingSystem_realised h01, mergingSystem_not_typesKept hab h01 h02 h12,
    mergingSystem_not_local hab h01 h02 h12, mergingSystem_not_commute hab h01 h02 h03 h12 h13 h23⟩

end Failures

/-! ## With one symbol, (C1) is not needed -/

section OneSymbol

variable {k : Type*} [Field k] {Pos : Type*} [DecidableEq Pos]

/-- **With one symbol, Theorem 4.18(1) holds without (C1)** (Paper II (Algebra) at main c21fa109,
ALG-038): the bonded system, whose one symbol is that of `Unit`, satisfies (C2), (C3), (C4), (U)
and (R) but not (C1) (`bondedSystem_axioms`), and in it `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all
parameter vectors `τ` and `τ'` with values in the field, with infinitely many positions and in
characteristic `0`. -/
theorem bondedSystem_paramFlow_paramFlow [Infinite Pos] [CharZero k] (τ τ' : Unit → k)
    {S : PowerSeries (bondedSystem k Pos).ClassAlgebra} (hS : PowerSeries.constantCoeff S = 0) :
    (bondedSystem k Pos).paramFlow τ ((bondedSystem k Pos).paramFlow τ' S) =
      (bondedSystem k Pos).paramFlow (τ + τ') S :=
  (bondedSystem k Pos).paramFlow_paramFlow_of_subsingleton bondedSystem_natural τ τ' hS

end OneSymbol

end Contraction
