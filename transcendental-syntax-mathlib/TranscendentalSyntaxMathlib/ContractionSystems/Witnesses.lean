import TranscendentalSyntaxMathlib.ContractionSystems.TypedSets

/-!
# Witnesses for the independence of (C2), (C4), (U) and (R)

Systems on typed sets (`typedSetSystem`) that satisfy all but one of the axioms (C1)–(C4) and the
conditions (U) and (R) of Paper II (Algebra) at main 1bc4e5e9, Definition 3.1 (ALG-013). With the
system `C_e` of `TranscendentalSyntaxMathlib/ContractionSystems/Independence.lean`, which fails
only (C3), each of (C2), (C3), (C4), (U) and (R) is independent of the others.

* `scaledSystem_axioms`: the weights `c ^ |N|`, for `c ≠ 0, 1`, satisfy everything but (U).
* `inertSystem_axioms`: if only the empty set of pairs contracts, everything but (R) holds.
* `onePairSystem_axioms`: if only the sets of at most one pair contract, everything but (C4)
  holds, given four distinct positions.
* `avoidingSystem_axioms`: if only the sets of pairs that avoid one position `p₀` contract,
  everything but (C2) holds, given three distinct positions.

The systems without (C4) and without (R) are the linear forms, on typed sets, of items (3) and (5)
of Paper I (Structure) at main 1bc4e5e9, Proposition 4.41, *Each property is needed* (STR-084).
Paper I does not separate (C2) by an example.

* `typesKept_of_local`: a witness for (C1) cannot be a system on typed sets. On typed sets with the
  union as product, (C3) implies (C1): a typed set is the product of its restriction to the pairs
  of a matching `N`, which contracts along `N` to a multiple of the empty typed set, and of what is
  left, which (C3) keeps. A system that fails only (C1) needs configurations that do not split so,
  as in item (1) of Paper I's proposition, where the type of a position of a list is its value.

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsMatchingOf`, `IsMatching`, `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary` and `Realised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`), and `TypedSet`,
`TypedSet.erase_sdiff_union_erase`, `TypedSet.eq_empty_of_positions_eq_empty`,
`TypedSet.empty_union`, `WitnessType`, `plusMinus`, `isMatchingOf_pair`, `isMatchingOf_plusMinus`,
`pairSupport_union`, `pairSupport_singleton`, `typedSetSystem` and the lemmas on its axioms
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core declaration is used.
-/

namespace Contraction

open Finset WitnessType

/-! ## Two pairs -/

section TwoPairs

variable {Pos : Type*} [DecidableEq Pos]

/-- Two matchings whose pairs are disjoint form one matching. -/
theorem isMatchingOf_union {S : Finset Pos} {t : Pos → WitnessType} {N N' : Finset (Sym2 Pos)}
    (h : IsMatchingOf Compl S t N) (h' : IsMatchingOf Compl S t N')
    (hd : ∀ P ∈ N, ∀ Q ∈ N', Disjoint P.toFinset Q.toFinset) :
    IsMatchingOf Compl S t (N ∪ N') := by
  refine ⟨fun P hP => (mem_union.1 hP).elim (h.1 P) (h'.1 P), fun P hP Q hQ hPQ => ?_⟩
  rcases mem_union.1 hP with hP | hP <;> rcases mem_union.1 hQ with hQ | hQ
  · exact h.2 P hP Q hQ hPQ
  · exact hd P hP Q hQ
  · exact (hd Q hQ P hP).symm
  · exact h'.2 P hP Q hQ hPQ

/-- `[a⁺, a⁻, a⁺, a⁻]` on four distinct positions has the matching of its two pairs `{p, q}` and
`{p', q'}`. -/
theorem isMatchingOf_plusMinus_union {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    IsMatchingOf Compl ((plusMinus p q).union (plusMinus p' q')).positions
      ((plusMinus p q).union (plusMinus p' q')).typ ({s(p, q)} ∪ {s(p', q')}) := by
  refine isMatchingOf_union ?_ ?_ ?_
  · exact isMatchingOf_pair h01 (by simp [plusMinus, TypedSet.union, TypedSet.single])
      (by simp [plusMinus, TypedSet.union, TypedSet.single])
      (by simpa [plusMinus, TypedSet.union, TypedSet.single, h01.symm] using compl_plus_minus)
  · exact isMatchingOf_pair h23 (by simp [plusMinus, TypedSet.union, TypedSet.single])
      (by simp [plusMinus, TypedSet.union, TypedSet.single])
      (by simpa [plusMinus, TypedSet.union, TypedSet.single, h02.symm, h12.symm, h03.symm,
        h13.symm, h23.symm] using compl_plus_minus)
  · intro P hP Q hQ
    rw [mem_singleton.1 hP, mem_singleton.1 hQ, Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]
    simp [Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13]

end TwoPairs

section Witnesses

variable (k : Type*) [Field k] (Pos : Type*) [DecidableEq Pos]

/-! ## Without (U): weights `c ^ |N|` -/

/-- The system that weighs the contraction along `N` by `c ^ |N|`. -/
noncomputable def scaledSystem (c : k) :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) :=
  typedSetSystem k Pos fun _ N => c ^ N.card

open Classical in
/-- The system that contracts only along the empty set of pairs: every other contraction is `0`. -/
noncomputable def inertSystem :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) :=
  typedSetSystem k Pos fun _ N => if N = ∅ then 1 else 0

open Classical in
/-- The system that contracts only along sets of at most one pair. -/
noncomputable def onePairSystem :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) :=
  typedSetSystem k Pos fun _ N => if N.card ≤ 1 then 1 else 0

open Classical in
/-- The system that contracts only along the sets of pairs that avoid the position `p₀`. -/
noncomputable def avoidingSystem (p₀ : Pos) :
    LinearContractionSystem k Unit WitnessType Pos (TypedSet WitnessType Pos) :=
  typedSetSystem k Pos fun _ N => if p₀ ∈ pairSupport N then 0 else 1

variable {k Pos}

theorem scaledSystem_natural (c : k) : (scaledSystem k Pos c).Natural :=
  typedSetSystem_natural fun π _ N _ => by
    rw [card_image_of_injective _ (Sym2.map.injective π.injective)]

theorem scaledSystem_local (c : k) : (scaledSystem k Pos c).Local :=
  typedSetSystem_local fun _ _ _ _ _ => rfl

theorem scaledSystem_staged (c : k) : (scaledSystem k Pos c).Staged :=
  typedSetSystem_staged (fun _ => by simp only [card_empty, pow_zero])
    fun _ _ _ hdisj _ => by simp only [card_union_of_disjoint hdisj, pow_add]

theorem scaledSystem_realised {c : k} (hc : c ≠ 0) {p q : Pos} (hpq : p ≠ q) :
    (scaledSystem k Pos c).Realised :=
  typedSetSystem_realised hpq fun _ _ _ => pow_ne_zero _ hc

theorem scaledSystem_not_unitary {c : k} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {p q : Pos} (hpq : p ≠ q) :
    ¬ (scaledSystem k Pos c).Unitary := by
  intro h
  rcases h (C := plusMinus p q) (N := {s(p, q)}) (isMatchingOf_plusMinus hpq) with h0 | ⟨D, hD⟩
  · simp only [scaledSystem, typedSetSystem_contract, card_singleton, pow_one,
      Finsupp.single_eq_zero] at h0
    exact hc0 h0
  · simp only [scaledSystem, typedSetSystem_contract, card_singleton, pow_one,
      Finsupp.single_eq_single_iff] at hD
    rcases hD with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hc1 h1
    · exact one_ne_zero h1

/-- **Without (U)**: for `c ≠ 0, 1`, the weights `c ^ |N|` give a system with (C1)–(C4) and (R),
but not (U). -/
theorem scaledSystem_axioms {c : k} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {p q : Pos} (hpq : p ≠ q) :
    (scaledSystem k Pos c).TypesKept ∧ (scaledSystem k Pos c).Natural ∧
      (scaledSystem k Pos c).Local ∧ (scaledSystem k Pos c).Staged ∧
      (scaledSystem k Pos c).Realised ∧ ¬ (scaledSystem k Pos c).Unitary :=
  ⟨typedSetSystem_typesKept, scaledSystem_natural c, scaledSystem_local c, scaledSystem_staged c,
    scaledSystem_realised hc0 hpq, scaledSystem_not_unitary hc0 hc1 hpq⟩

/-! ## Without (R): only the empty set of pairs contracts -/

theorem inertSystem_natural : (inertSystem k Pos).Natural :=
  typedSetSystem_natural fun π _ N _ => by simp only [image_eq_empty]

theorem inertSystem_local : (inertSystem k Pos).Local :=
  typedSetSystem_local fun _ _ _ _ _ => rfl

theorem inertSystem_staged : (inertSystem k Pos).Staged :=
  typedSetSystem_staged (fun _ => by simp) fun _ N N' _ _ => by
    by_cases hN : N = ∅ <;> by_cases hN' : N' = ∅ <;> simp [hN, hN']

theorem inertSystem_unitary : (inertSystem k Pos).Unitary :=
  typedSetSystem_unitary fun _ N => by
    by_cases hN : N = ∅ <;> simp [hN]

theorem inertSystem_not_realised : ¬ (inertSystem k Pos).Realised := by
  rintro ⟨-, h⟩
  obtain ⟨C, p, q, -, -, -, -, hne⟩ := h compl_plus_minus
  exact hne (by simp [inertSystem, typedSetSystem_contract])

/-- **Without (R)**: the system in which only the empty set of pairs contracts satisfies
(C1)–(C4) and (U), but not (R). -/
theorem inertSystem_axioms :
    (inertSystem k Pos).TypesKept ∧ (inertSystem k Pos).Natural ∧ (inertSystem k Pos).Local ∧
      (inertSystem k Pos).Staged ∧ (inertSystem k Pos).Unitary ∧
      ¬ (inertSystem k Pos).Realised :=
  ⟨typedSetSystem_typesKept, inertSystem_natural, inertSystem_local, inertSystem_staged,
    inertSystem_unitary, inertSystem_not_realised⟩

/-! ## Without (C4): only sets of at most one pair contract -/

theorem onePairSystem_natural : (onePairSystem k Pos).Natural :=
  typedSetSystem_natural fun π _ N _ => by
    rw [card_image_of_injective _ (Sym2.map.injective π.injective)]

theorem onePairSystem_local : (onePairSystem k Pos).Local :=
  typedSetSystem_local fun _ _ _ _ _ => rfl

theorem onePairSystem_unitary : (onePairSystem k Pos).Unitary :=
  typedSetSystem_unitary fun _ N => by
    by_cases hN : N.card ≤ 1 <;> simp [hN]

theorem onePairSystem_realised {p q : Pos} (hpq : p ≠ q) : (onePairSystem k Pos).Realised :=
  typedSetSystem_realised hpq fun _ _ _ => by simp

theorem onePairSystem_not_staged {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p') (h03 : p ≠ q')
    (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') : ¬ (onePairSystem k Pos).Staged := by
  rintro ⟨-, h⟩
  have hPQ : s(p, q) ≠ s(p', q') := by
    intro hh
    rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h02 h1
    · exact h03 h1
  have hdisj : Disjoint ({s(p, q)} : Finset (Sym2 Pos)) {s(p', q')} := disjoint_singleton.2 hPQ
  have := h (C := (plusMinus p q).union (plusMinus p' q')) hdisj
    (isMatchingOf_plusMinus_union h01 h02 h03 h12 h13 h23)
  simp [onePairSystem, typedSetSystem_contract, Finsupp.sum_single_index, card_pair hPQ] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- **Without (C4)**: with four distinct positions, the system in which only the sets of at most
one pair contract satisfies (C1)–(C3), (U) and (R), but not (C4). -/
theorem onePairSystem_axioms {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p') (h03 : p ≠ q')
    (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    (onePairSystem k Pos).TypesKept ∧ (onePairSystem k Pos).Natural ∧
      (onePairSystem k Pos).Local ∧ (onePairSystem k Pos).Unitary ∧
      (onePairSystem k Pos).Realised ∧ ¬ (onePairSystem k Pos).Staged :=
  ⟨typedSetSystem_typesKept, onePairSystem_natural, onePairSystem_local, onePairSystem_unitary,
    onePairSystem_realised h01, onePairSystem_not_staged h01 h02 h03 h12 h13 h23⟩

/-! ## Without (C2): only the sets of pairs that avoid one position contract -/

theorem avoidingSystem_local (p₀ : Pos) : (avoidingSystem k Pos p₀).Local :=
  typedSetSystem_local fun _ _ _ _ _ => rfl

theorem avoidingSystem_staged (p₀ : Pos) : (avoidingSystem k Pos p₀).Staged :=
  typedSetSystem_staged (fun _ => by simp) fun _ N N' _ _ => by
    by_cases hN : p₀ ∈ pairSupport N <;> by_cases hN' : p₀ ∈ pairSupport N' <;>
      simp [pairSupport_union, hN, hN']

theorem avoidingSystem_unitary (p₀ : Pos) : (avoidingSystem k Pos p₀).Unitary :=
  typedSetSystem_unitary fun _ N => by
    by_cases hN : p₀ ∈ pairSupport N <;> simp [hN]

theorem avoidingSystem_realised {p q p₀ : Pos} (hpq : p ≠ q) (hp : p ≠ p₀) (hq : q ≠ p₀) :
    (avoidingSystem k Pos p₀).Realised :=
  typedSetSystem_realised hpq fun _ _ _ => by
    simp [pairSupport_singleton, Sym2.toFinset_mk_eq, hp.symm, hq.symm]

theorem avoidingSystem_not_natural {p q p₀ : Pos} (hpq : p ≠ q) (hp : p ≠ p₀) (hq : q ≠ p₀) :
    ¬ (avoidingSystem k Pos p₀).Natural := by
  intro h
  have := h (Equiv.swap p p₀) (C := plusMinus p q) (N := {s(p, q)}) (isMatchingOf_plusMinus hpq)
  simp [avoidingSystem, typedSetSystem_contract, pairSupport_singleton, Sym2.toFinset_mk_eq,
    Equiv.swap_apply_of_ne_of_ne hpq.symm hq, hp.symm, hq.symm] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- **Without (C2)**: with three distinct positions, the system in which only the sets of pairs
that avoid the position `p₀` contract satisfies (C1), (C3), (C4), (U) and (R), but not (C2). -/
theorem avoidingSystem_axioms {p q p₀ : Pos} (hpq : p ≠ q) (hp : p ≠ p₀) (hq : q ≠ p₀) :
    (avoidingSystem k Pos p₀).TypesKept ∧ (avoidingSystem k Pos p₀).Local ∧
      (avoidingSystem k Pos p₀).Staged ∧ (avoidingSystem k Pos p₀).Unitary ∧
      (avoidingSystem k Pos p₀).Realised ∧ ¬ (avoidingSystem k Pos p₀).Natural :=
  ⟨typedSetSystem_typesKept, avoidingSystem_local p₀, avoidingSystem_staged p₀,
    avoidingSystem_unitary p₀, avoidingSystem_realised hpq hp hq,
    avoidingSystem_not_natural hpq hp hq⟩

end Witnesses

/-! ## On typed sets, (C3) implies (C1) -/

/-- On typed sets with the union as product, locality (C3) implies (C1): a typed set is the
product of its restriction to the pairs of a matching `N`, which contracts along `N` to a multiple
of the empty typed set, and of what is left, which (C3) keeps as it is. So no system on typed sets
fails (C1) alone. -/
theorem typesKept_of_local {k : Type*} [Field k] {Sym Ty Pos : Type*} [Inhabited Ty]
    [DecidableEq Pos] (K : LinearContractionSystem k Sym Ty Pos (TypedSet Ty Pos))
    (hpos : ∀ C, K.positions C = C.positions) (htyp : ∀ C p, K.typ C p = C.typ p)
    (hmul : ∀ C C', K.mul C C' = C.union C') (h3 : K.Local) : K.TypesKept := by
  classical
  intro C N hN D hD p hp
  have hT : ∀ q ∈ pairSupport N, q ∈ C.positions := fun q hq => by
    obtain ⟨P, hP, hqP⟩ := mem_pairSupport.1 hq
    rw [← hpos]
    exact (hN.1 P hP).2.1 q hqP
  have hdisj : Disjoint (K.positions (C.erase (C.positions \ pairSupport N)))
      (K.positions (C.erase (pairSupport N))) := by
    rw [hpos, hpos, disjoint_left]
    intro q hq hq'
    simp only [TypedSet.erase, mem_sdiff] at hq hq'
    exact hq.2 ⟨hq.1, hq'.2⟩
  have htyp₁ : ∀ q ∈ pairSupport N,
      K.typ (C.erase (C.positions \ pairSupport N)) q = K.typ C q := fun q hq => by
    rw [htyp, htyp]
    exact ite_eq_right fun h => (mem_sdiff.1 h).2 hq
  have hN₁ : K.IsMatching (C.erase (C.positions \ pairSupport N)) N := by
    refine ⟨fun P hP => ⟨(hN.1 P hP).1, fun q hq => ?_, fun q hq q' hq' hqq' => ?_⟩, hN.2⟩
    · have hqN : q ∈ pairSupport N := mem_pairSupport.2 ⟨P, hP, hq⟩
      rw [hpos]
      exact mem_sdiff.2 ⟨hT q hqN, fun h => (mem_sdiff.1 h).2 hqN⟩
    · rw [htyp₁ q (mem_pairSupport.2 ⟨P, hP, hq⟩), htyp₁ q' (mem_pairSupport.2 ⟨P, hP, hq'⟩)]
      exact (hN.1 P hP).2.2 q hq q' hq' hqq'
  have hloc := h3 hdisj hN₁
  rw [hmul, TypedSet.erase_sdiff_union_erase] at hloc
  rw [hloc] at hD
  obtain ⟨D', hD', rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hD)
  have hD'pos : D'.positions = ∅ := by
    rw [← hpos, K.positions_contract hN₁ D' hD', hpos]
    refine eq_empty_of_forall_notMem fun q hq => ?_
    simp only [TypedSet.erase, mem_sdiff] at hq
    exact hq.1.2 ⟨hq.1.1, hq.2⟩
  rw [TypedSet.eq_empty_of_positions_eq_empty hD'pos, hmul, TypedSet.empty_union] at hp ⊢
  rw [hpos] at hp
  rw [htyp, htyp]
  exact ite_eq_right (mem_sdiff.1 hp).2

end Contraction
