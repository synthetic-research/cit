import TranscendentalSyntaxMathlib.ContractionSystems.TypedSets

/-!
# Coherence does not give locality

The Proposition "Coherence does not give locality", being placed in Paper II Section 3, part (1):
the system `C_e` satisfies the axioms (C1), (C2) and (C4) and the conditions (U) and (R) of
Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013), but not the axiom (C3).

* `annihilatingSystem k Pos`: the system `C_e`, on the types `a⁺`, `a⁻` and `e`, with one
  configuration on each typed set and the union as product; it contracts a typed set along a
  matching `N` to `0` when `N` is nonempty and the positions left are nonempty and all of type `e`
  (`Annihilates`), and otherwise to the typed set left.
* `annihilatingSystem_axioms`: (C1), (C2), (C4), (U) and (R) hold, and (C3) fails, when `Pos` has
  three distinct elements; `annihilatingSystem_contract_mul_ne` is the computation of the
  statement, `([a⁺, a⁻] [e])/N = 0` while `([a⁺, a⁻]/N) [e] = [e]`.
* `annihilatingSystem_local_iff`: `C_e` is local exactly when `Pos` has no three distinct elements.
  With the positions in one fixed type, (C3) says nothing about a product of two configurations
  unless the type has room for both: Paper II takes the configurations on every finite set.

Part (3), the failure of the contraction correspondence for `C_e`, is in
`AnnihilatingCorrespondence.lean`.

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsPairOf`, `IsMatchingOf`, `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary` and `Realised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), and `TypedSet`,
`WitnessType`, `plusMinus`, `isMatchingOf_plusMinus`, `typ_ne_e_of_mem_pair`, `typedSetSystem` and
the lemmas on its axioms (`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset WitnessType

/-! ## The system `C_e` -/

section Annihilating

variable {Pos : Type*} [DecidableEq Pos]

/-- `C_e` contracts a typed set `C` along `N` to `0` when `N` is nonempty and the positions left
outside `⋃N` are nonempty and all of type `e`. -/
def Annihilates (C : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)) : Prop :=
  N.Nonempty ∧ (C.positions \ pairSupport N).Nonempty ∧
    ∀ p ∈ C.positions \ pairSupport N, C.typ p = e

theorem annihilates_smul_iff (π : Equiv.Perm Pos) (C : TypedSet WitnessType Pos)
    (N : Finset (Sym2 Pos)) : Annihilates (π • C) (N.image (Sym2.map π)) ↔ Annihilates C N := by
  unfold Annihilates
  rw [image_nonempty, pairSupport_image_map, TypedSet.positions_smul, ← map_sdiff, map_nonempty]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p hp
    have := h (π p) (mem_map_of_mem _ hp)
    rwa [TypedSet.typ_smul, Equiv.symm_apply_apply] at this
  · intro h p hp
    rw [mem_map_equiv] at hp
    rw [TypedSet.typ_smul]
    exact h _ hp

/-- Staging for `C_e`: `C` is annihilated along `N ∪ N'` exactly when it is along `N`, or what
`N` leaves is along `N'`. -/
theorem annihilates_union_iff {C : TypedSet WitnessType Pos} {N N' : Finset (Sym2 Pos)}
    (hdisj : Disjoint N N') (h : IsMatchingOf Compl C.positions C.typ (N ∪ N')) :
    Annihilates C (N ∪ N') ↔ Annihilates C N ∨ Annihilates (C.erase (pairSupport N)) N' := by
  have hT' : ∀ p ∈ pairSupport N', p ∈ C.positions \ pairSupport N ∧ C.typ p ≠ e := by
    intro p hp
    obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
    have hPair := h.1 P (mem_union_right _ hP)
    refine ⟨mem_sdiff.2 ⟨hPair.2.1 p hpP, fun hpN => ?_⟩, typ_ne_e_of_mem_pair hPair hpP⟩
    obtain ⟨Q, hQ, hpQ⟩ := mem_pairSupport.1 hpN
    have hPQ : P ≠ Q := fun hPQ => disjoint_left.1 hdisj hQ (hPQ ▸ hP)
    exact disjoint_left.1 (h.2 P (mem_union_right _ hP) Q (mem_union_left _ hQ) hPQ)
      (Sym2.mem_toFinset.2 hpP) (Sym2.mem_toFinset.2 hpQ)
  have hrest : C.positions \ pairSupport (N ∪ N') =
      (C.erase (pairSupport N)).positions \ pairSupport N' := by
    rw [pairSupport_union, ← sdiff_sdiff_left]
    rfl
  have htyp : ∀ p ∈ (C.erase (pairSupport N)).positions \ pairSupport N',
      (C.erase (pairSupport N)).typ p = C.typ p :=
    fun p hp => ite_eq_right (mem_sdiff.1 (mem_sdiff.1 hp).1).2
  unfold Annihilates
  rw [hrest]
  constructor
  · rintro ⟨hne, hrne, he⟩
    by_cases hN' : N'.Nonempty
    · exact Or.inr ⟨hN', hrne, fun p hp => (htyp p hp).trans (he p hp)⟩
    · rw [not_nonempty_iff_eq_empty] at hN'
      subst hN'
      rw [union_empty] at hne
      rw [pairSupport_empty, sdiff_empty] at hrne he
      exact Or.inl ⟨hne, hrne, he⟩
  · rintro (⟨hne, hrne, he⟩ | ⟨hne, hrne, he⟩)
    · have hT'e : pairSupport N' = ∅ :=
        eq_empty_of_forall_notMem fun p hp => (hT' p hp).2 (he p (hT' p hp).1)
      have hrest' : (C.erase (pairSupport N)).positions \ pairSupport N' =
          C.positions \ pairSupport N := by
        rw [hT'e, sdiff_empty]
        rfl
      rw [hrest']
      exact ⟨hne.mono subset_union_left, hrne, he⟩
    · exact ⟨hne.mono subset_union_right, hrne, fun p hp => (htyp p hp).symm.trans (he p hp)⟩

end Annihilating

section AnnihilatingSystem

variable (k : Type*) [Field k] {Pos : Type*} [DecidableEq Pos]

open Classical in
/-- The weight of `C_e`: `0` where it annihilates, `1` elsewhere. -/
noncomputable def annihilatingWeight (C : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)) : k :=
  if Annihilates C N then 0 else 1

variable (Pos) in
/-- **The system `C_e`** of the Proposition "Coherence does not give locality", being placed in
Paper II Section 3: the types `a⁺`, `a⁻` and `e`, one configuration on each typed set, the union
as product, and the contraction of `C` along a matching `N` equal to `0` when `N` is nonempty and
the positions left outside `⋃N` are nonempty and all of type `e`, and otherwise to the typed set
left. -/
noncomputable def annihilatingSystem :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) :=
  typedSetSystem k Pos (annihilatingWeight k)

theorem annihilatingSystem_contract (C : TypedSet WitnessType Pos) (N : Finset (Sym2 Pos)) :
    (annihilatingSystem k Pos).contract C N =
      Finsupp.single (C.erase (pairSupport N)) (annihilatingWeight k C N) := rfl

@[simp] theorem annihilatingSystem_mul (C C' : TypedSet WitnessType Pos) :
    (annihilatingSystem k Pos).mul C C' = C.union C' := rfl

theorem annihilatingSystem_typesKept : (annihilatingSystem k Pos).TypesKept :=
  typedSetSystem_typesKept

theorem annihilatingSystem_unitary : (annihilatingSystem k Pos).Unitary :=
  typedSetSystem_unitary fun C N => by
    unfold annihilatingWeight
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem annihilatingSystem_natural : (annihilatingSystem k Pos).Natural :=
  typedSetSystem_natural fun π C N _ => by
    unfold annihilatingWeight
    by_cases h : Annihilates C N
    · rw [ite_eq_left ((annihilates_smul_iff π C N).2 h), ite_eq_left h]
    · rw [ite_eq_right (mt (annihilates_smul_iff π C N).1 h), ite_eq_right h]

theorem annihilatingSystem_staged : (annihilatingSystem k Pos).Staged := by
  refine typedSetSystem_staged (fun C => ?_) fun C N N' hdisj h => ?_
  · unfold annihilatingWeight
    exact ite_eq_right fun ⟨hne, _⟩ => not_nonempty_empty hne
  · unfold annihilatingWeight
    have hiff := annihilates_union_iff hdisj h
    by_cases h1 : Annihilates C N
    · rw [ite_eq_left (hiff.2 (Or.inl h1)), ite_eq_left h1, zero_mul]
    · by_cases h2 : Annihilates (C.erase (pairSupport N)) N'
      · rw [ite_eq_left (hiff.2 (Or.inr h2)), ite_eq_left h2, mul_zero]
      · rw [ite_eq_right fun h' => (hiff.1 h').elim h1 h2, ite_eq_right h1, ite_eq_right h2,
          mul_one]

/-- Nothing is annihilated along a matching that covers every position. -/
theorem not_annihilates_of_subset {C : TypedSet WitnessType Pos} {N : Finset (Sym2 Pos)}
    (h : C.positions ⊆ pairSupport N) : ¬ Annihilates C N :=
  fun ⟨_, hrne, _⟩ => not_nonempty_empty (sdiff_eq_empty_iff_subset.2 h ▸ hrne)

theorem annihilatingSystem_realised [Nontrivial Pos] : (annihilatingSystem k Pos).Realised :=
  have hpq := (exists_pair_ne Pos).choose_spec.choose_spec
  typedSetSystem_realised hpq fun a b _ => by
    unfold annihilatingWeight
    rw [ite_eq_right (not_annihilates_of_subset ?_)]
    · exact one_ne_zero
    · rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
      intro x hx
      simpa [TypedSet.union, TypedSet.single] using hx

/-- `[a⁺, a⁻]` contracts along its pair to the configuration on no position. -/
theorem annihilatingSystem_contract_plusMinus {p q : Pos} :
    (annihilatingSystem k Pos).contract (plusMinus p q) {s(p, q)} =
      Finsupp.single TypedSet.empty 1 := by
  have hsub : (plusMinus p q).positions ⊆ pairSupport {s(p, q)} := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    intro x hx
    simpa [plusMinus, TypedSet.union, TypedSet.single] using hx
  rw [annihilatingSystem_contract, annihilatingWeight,
    ite_eq_right (not_annihilates_of_subset hsub),
    TypedSet.erase_eq_empty hsub]

/-- `[a⁺, a⁻] [e]` contracts along the pair of `[a⁺, a⁻]` to `0`. -/
theorem annihilatingSystem_contract_plusMinus_mul {p q r : Pos} (hpr : p ≠ r) (hqr : q ≠ r) :
    (annihilatingSystem k Pos).contract ((plusMinus p q).union (TypedSet.single r e))
      {s(p, q)} = 0 := by
  rw [annihilatingSystem_contract, annihilatingWeight, ite_eq_left, Finsupp.single_zero]
  rw [Annihilates, pairSupport_singleton, Sym2.toFinset_mk_eq]
  refine ⟨singleton_nonempty _, ⟨r, ?_⟩, fun x hx => ?_⟩
  · simp [plusMinus, TypedSet.union, TypedSet.single, hpr.symm, hqr.symm]
  · simp only [plusMinus, TypedSet.union, TypedSet.single, mem_sdiff, mem_union, mem_singleton,
      mem_insert] at hx
    obtain rfl : x = r := hx.1.resolve_left hx.2
    simp [plusMinus, TypedSet.union, TypedSet.single, hpr.symm, hqr.symm]

/-- The computation of **Coherence does not give locality** (1), being placed in Paper II
Section 3: along the pair `N` of `[a⁺, a⁻]`, `([a⁺, a⁻] [e])/N = 0` while
`([a⁺, a⁻]/N) [e] = [e]`. -/
theorem annihilatingSystem_contract_mul_ne {p q r : Pos} (hpr : p ≠ r) (hqr : q ≠ r) :
    (annihilatingSystem k Pos).contract
        ((annihilatingSystem k Pos).mul (plusMinus p q) (TypedSet.single r e)) {s(p, q)} = 0 ∧
      Finsupp.mapDomain (fun D => (annihilatingSystem k Pos).mul D (TypedSet.single r e))
        ((annihilatingSystem k Pos).contract (plusMinus p q) {s(p, q)}) =
        Finsupp.single (TypedSet.single r e) 1 := by
  refine ⟨annihilatingSystem_contract_plusMinus_mul k hpr hqr, ?_⟩
  rw [annihilatingSystem_contract_plusMinus, Finsupp.mapDomain_single, annihilatingSystem_mul,
    TypedSet.empty_union]

/-- **Coherence does not give locality** (1), the failure of (C3), being placed in Paper II
Section 3: with three distinct positions, `C_e` is not local. -/
theorem annihilatingSystem_not_local {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (annihilatingSystem k Pos).Local := by
  intro h
  have hdisj : Disjoint (plusMinus p q).positions (TypedSet.single r e).positions := by
    simp [plusMinus, TypedSet.union, TypedSet.single, Ne.symm hpr, Ne.symm hqr]
  have := h (C := plusMinus p q) (C' := TypedSet.single r e) (N := {s(p, q)}) hdisj
    (isMatchingOf_plusMinus hpq)
  rw [(annihilatingSystem_contract_mul_ne k hpr hqr).1,
    (annihilatingSystem_contract_mul_ne k hpr hqr).2] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- `C_e` is local exactly when `Pos` has no three distinct elements: the axiom (C3) of a system
with its positions in a fixed type says nothing about products when that type is small. -/
theorem annihilatingSystem_local_iff :
    (annihilatingSystem k Pos).Local ↔ ∀ p q r : Pos, p = q ∨ p = r ∨ q = r := by
  refine ⟨fun h p q r => ?_, fun h => typedSetSystem_local fun C C' N hdisj hN => ?_⟩
  · by_contra hne
    simp only [not_or] at hne
    exact annihilatingSystem_not_local k hne.1 hne.2.1 hne.2.2 h
  · rcases N.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp [annihilatingWeight, Annihilates]
    · have hC' : C'.positions = ∅ := by
        refine eq_empty_of_forall_notMem fun r hr => ?_
        have hPair := hN.1 P hP
        induction P using Sym2.ind with
        | mk x y =>
          have hxy : x ≠ y := fun h => hPair.1 (Sym2.mk_isDiag_iff.2 h)
          have hx := hPair.2.1 x (Sym2.mem_mk_left x y)
          have hy := hPair.2.1 y (Sym2.mem_mk_right x y)
          rcases h x y r with h' | h' | h'
          · exact hxy h'
          · exact disjoint_left.1 hdisj (h' ▸ hx) hr
          · exact disjoint_left.1 hdisj (h' ▸ hy) hr
      rw [TypedSet.eq_empty_of_positions_eq_empty hC', TypedSet.union_empty]

/-- **Coherence does not give locality** (1), being placed in Paper II Section 3: `C_e` satisfies
the axioms (C1), (C2) and (C4) and the conditions (U) and (R) of Paper II (Algebra) at main
1bc4e5e9, Definition 3.1 (ALG-013), but not the axiom (C3), when `Pos` has three distinct
elements. -/
theorem annihilatingSystem_axioms {p q r : Pos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (annihilatingSystem k Pos).TypesKept ∧ (annihilatingSystem k Pos).Natural ∧
      (annihilatingSystem k Pos).Staged ∧ (annihilatingSystem k Pos).Unitary ∧
      (annihilatingSystem k Pos).Realised ∧ ¬ (annihilatingSystem k Pos).Local :=
  haveI : Nontrivial Pos := ⟨⟨p, q, hpq⟩⟩
  ⟨annihilatingSystem_typesKept k, annihilatingSystem_natural k, annihilatingSystem_staged k,
    annihilatingSystem_unitary k, annihilatingSystem_realised k,
    annihilatingSystem_not_local k hpq hpr hqr⟩

end AnnihilatingSystem

end Contraction
