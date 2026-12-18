import TranscendentalSyntaxMathlib.ContractionSystems.FlowCommutation
import TranscendentalSyntaxMathlib.ContractionSystems.TypedSets

/-!
# Staging is not needed for the commutation of the contraction operators

Paper II (Algebra) at main 1bc4e5e9, Proposition 3.8(1) (ALG-020), Lemma 5.5(1) (ALG-046) and
Theorem 4.12(1) (ALG-038), with the paragraph after Theorem 4.12: part (1) uses that the operators
`D_{{f}}` commute, "which rests on (C1) and (C4)". A system with several symbols that satisfies
(C1), (C2), (C3), (U) and (R) but not (C4), in which the operators `D_c` commute for all weights
and part (1) holds for all parameter vectors, shows that (C4) is not needed there. The one-pair
system on typed sets (`onePairSystem`, `TranscendentalSyntaxMathlib/ContractionSystems/Witnesses.lean`)
has one symbol, so its operators commute for a trivial reason.

* `SignedType Sym`: the *signed types* `f⁺` and `f⁻` of the symbols `f` of `Sym`, with `f⁺` and
  `f⁻` complementary; `signedPair p q f` is the typed set `[f⁺, f⁻]` on the positions `p` and `q`.
* `signedSetSystem k Sym Pos w`: the linear contraction system with one configuration on each typed
  set over these types, the union as product, and the contraction of `C` along `N` equal to the
  typed set left outside `⋃N`, with the coefficient `w C N`. As for `typedSetSystem`, every such
  system keeps types, (C1) (`signedSetSystem_typesKept`), and conditions on `w` give (C2), (C3),
  (C4), (U) and (R). Contractions along disjoint pairs exchange when `w C {P} w (C/P) {Q}` does not
  depend on the order of `P` and `Q` (`signedSetSystem_pairContractionsCommute`).
* `signedOnePairSystem k Sym Pos`: only the sets of at most one pair contract, with weight `1`.
  `signedOnePairSystem_axioms`: with four distinct positions it satisfies (C1), (C2), (C3), (U),
  (R) and exchange, `(C/P)/Q = (C/Q)/P` for disjoint pairs, but not (C4): `[f⁺, f⁻, f⁺, f⁻]`
  contracts to `0` along its two pairs at once and to `[ ]` one pair after the other.
* `signedOnePairSystem_weighted_comm`: in it the operators `D_c` commute for all weights `c` and
  `c'` on the edges; `signedOnePairSystem_paramFlow_paramFlow`: Theorem 4.12(1),
  `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)`, holds for all parameter vectors `τ` and `τ'`, through
  `paramFlow_paramFlow_of_pairContractionsCommute`. With `Sym` of two elements this is a system
  with two symbols.

The operators `D_c` see only contractions along one pair (Definition 3.3, ALG-015), and on one pair
this system agrees with the staged system of weight `1`; (C4) constrains the contractions along
larger matchings, which the operators see only one pair after another.

The package declarations used are `LinearContractionSystem`, `pairSupport`, `mem_pairSupport`,
`IsPairOf`, `IsMatchingOf`, `TypesKept`, `Natural`, `Local`, `Staged`, `Unitary`, `Realised` and
`contractLinear_single` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
`weighted` (`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`);
`ClassAlgebra` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `paramFlow`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`PairContractionsCommute`, `weighted_comm_of_pairContractionsCommute` and
`paramFlow_paramFlow_of_pairContractionsCommute`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowCommutation.lean`); and `TypedSet` with
`TypedSet.union`, `TypedSet.erase`, `TypedSet.single`, `TypedSet.empty`, `TypedSet.smul_eq_self`,
`TypedSet.smul_union`, `TypedSet.union_comm_of_disjoint`, `TypedSet.union_assoc`,
`TypedSet.empty_union`, `TypedSet.erase_empty`, `TypedSet.erase_erase`, `TypedSet.smul_erase`
and `TypedSet.union_erase_of_disjoint`, `pairSupport_empty`, `pairSupport_union`,
`pairSupport_singleton` and `pairSupport_image_map`
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core declaration is used.
-/

namespace Contraction

open Finset

/-! ## Signed types -/

/-- The *signed types* over the symbols `Sym`: a sign, `true` for `+` and `false` for `-`, and a
symbol. -/
abbrev SignedType (Sym : Type*) := Bool × Sym

namespace SignedType

variable {Sym : Type*}

/-- Two signed types are complementary when they have the same symbol and opposite signs. -/
def Compl (a b : SignedType Sym) : Prop := a.2 = b.2 ∧ a.1 ≠ b.1

theorem compl_symm {a b : SignedType Sym} (h : Compl a b) : Compl b a := ⟨h.1.symm, h.2.symm⟩

/-- The symbol of a signed type. -/
def sym (a : SignedType Sym) : Option Sym := some a.2

theorem compl_plus_minus (f : Sym) : Compl (true, f) (false, f) := ⟨rfl, by simp⟩

end SignedType

/-! ## Matchings over any complementarity -/

section Matchings

variable {Ty Pos : Type*} [DecidableEq Pos] {Compl : Ty → Ty → Prop} {S : Finset Pos}
  {t : Pos → Ty}

/-- The positions of the pairs of a matching are positions of the configuration. -/
theorem IsMatchingOf.pairSupport_subset {N : Finset (Sym2 Pos)} (hN : IsMatchingOf Compl S t N) :
    pairSupport N ⊆ S := by
  intro p hp
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (hN.1 P hP).2.1 p hpP

/-- Two matchings whose pairs are disjoint form one matching. -/
theorem IsMatchingOf.union {N N' : Finset (Sym2 Pos)} (h : IsMatchingOf Compl S t N)
    (h' : IsMatchingOf Compl S t N') (hd : ∀ P ∈ N, ∀ Q ∈ N', Disjoint P.toFinset Q.toFinset) :
    IsMatchingOf Compl S t (N ∪ N') := by
  refine ⟨fun P hP => (mem_union.1 hP).elim (h.1 P) (h'.1 P), fun P hP Q hQ hPQ => ?_⟩
  rcases mem_union.1 hP with hP | hP <;> rcases mem_union.1 hQ with hQ | hQ
  · exact h.2 P hP Q hQ hPQ
  · exact hd P hP Q hQ
  · exact (hd Q hQ P hP).symm
  · exact h'.2 P hP Q hQ hPQ

/-- One pair of two positions with complementary types is a matching, for a symmetric
complementarity. -/
theorem isMatchingOf_singleton_mk (hsymm : ∀ {a b : Ty}, Compl a b → Compl b a) {p q : Pos}
    (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S) (h : Compl (t p) (t q)) :
    IsMatchingOf Compl S t {s(p, q)} := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_⟩
  · rw [mem_singleton.1 hP]
    refine ⟨fun hd => hpq (Sym2.mk_isDiag_iff.1 hd), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h
      · exact hsymm h
      · exact absurd rfl hxy
  · rw [mem_singleton.1 hP, mem_singleton.1 hQ] at hPQ
    exact absurd rfl hPQ

end Matchings

/-! ## Weighted systems on signed typed sets -/

section Weighted

variable (k : Type*) [Field k] (Sym : Type*) [Inhabited Sym] (Pos : Type*) [DecidableEq Pos]

/-- The *weighted system on signed typed sets* of the weight `w`: one configuration on each typed
set over the signed types of `Sym`, transported along permutations, with the union as product, and
the contraction of `C` along `N` equal to the typed set left outside `⋃N`, with the coefficient
`w C N`. -/
noncomputable def signedSetSystem
    (w : TypedSet (SignedType Sym) Pos → Finset (Sym2 Pos) → k) :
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
  contract C N := Finsupp.single (C.erase (pairSupport N)) (w C N)
  positions_contract {C N} _ D hD := by
    rw [Finsupp.mem_support_single] at hD
    rw [hD.1]
    rfl

variable {k Sym Pos} {w : TypedSet (SignedType Sym) Pos → Finset (Sym2 Pos) → k}

@[simp] theorem signedSetSystem_positions (C : TypedSet (SignedType Sym) Pos) :
    (signedSetSystem k Sym Pos w).positions C = C.positions := rfl

@[simp] theorem signedSetSystem_typ (C : TypedSet (SignedType Sym) Pos) (p : Pos) :
    (signedSetSystem k Sym Pos w).typ C p = C.typ p := rfl

theorem signedSetSystem_contract (C : TypedSet (SignedType Sym) Pos) (N : Finset (Sym2 Pos)) :
    (signedSetSystem k Sym Pos w).contract C N = Finsupp.single (C.erase (pairSupport N)) (w C N) :=
  rfl

/-- Every weighted system on signed typed sets keeps types: (C1). -/
theorem signedSetSystem_typesKept : (signedSetSystem k Sym Pos w).TypesKept := by
  intro C N _ D hD p hp
  rw [signedSetSystem_contract, Finsupp.mem_support_single] at hD
  obtain ⟨rfl, -⟩ := hD
  exact ite_eq_right (mem_sdiff.1 hp).2

/-- Weights `0` or `1` give (U). -/
theorem signedSetSystem_unitary (hw : ∀ C N, w C N = 0 ∨ w C N = 1) :
    (signedSetSystem k Sym Pos w).Unitary := by
  intro C N _
  rcases hw C N with h | h
  · exact Or.inl (by rw [signedSetSystem_contract, h, Finsupp.single_zero])
  · exact Or.inr ⟨_, by rw [signedSetSystem_contract, h]⟩

/-- Weights kept by transport give (C2). -/
theorem signedSetSystem_natural
    (hw : ∀ (π : Equiv.Perm Pos) (C : TypedSet (SignedType Sym) Pos) (N : Finset (Sym2 Pos)),
      IsMatchingOf SignedType.Compl C.positions C.typ N →
        w (π • C) (N.image (Sym2.map π)) = w C N) :
    (signedSetSystem k Sym Pos w).Natural := by
  intro π C N hN
  rw [signedSetSystem_contract, signedSetSystem_contract, Finsupp.mapDomain_single, hw π C N hN,
    pairSupport_image_map, TypedSet.smul_erase]

/-- Weights that do not see a second factor give (C3). -/
theorem signedSetSystem_local
    (hw : ∀ (C C' : TypedSet (SignedType Sym) Pos) (N : Finset (Sym2 Pos)),
      Disjoint C.positions C'.positions → IsMatchingOf SignedType.Compl C.positions C.typ N →
        w (C.union C') N = w C N) :
    (signedSetSystem k Sym Pos w).Local := by
  intro C C' N hdisj hN
  change Finsupp.single ((C.union C').erase (pairSupport N)) (w (C.union C') N) =
    Finsupp.mapDomain (fun D => D.union C') (Finsupp.single (C.erase (pairSupport N)) (w C N))
  rw [Finsupp.mapDomain_single, hw C C' N hdisj hN,
    TypedSet.union_erase_of_disjoint (disjoint_of_subset_left hN.pairSupport_subset hdisj)]

/-- Weights that multiply along stages give (C4). -/
theorem signedSetSystem_staged (h0 : ∀ C, w C ∅ = 1)
    (h : ∀ (C : TypedSet (SignedType Sym) Pos) (N N' : Finset (Sym2 Pos)), Disjoint N N' →
      IsMatchingOf SignedType.Compl C.positions C.typ (N ∪ N') →
        w C (N ∪ N') = w C N * w (C.erase (pairSupport N)) N') :
    (signedSetSystem k Sym Pos w).Staged := by
  refine ⟨fun C => ?_, fun C N N' hdisj hNN' => ?_⟩
  · rw [signedSetSystem_contract, h0, pairSupport_empty, TypedSet.erase_empty]
  · simp only [signedSetSystem_contract]
    rw [Finsupp.sum_single_index (by rw [zero_smul]), Finsupp.smul_single, smul_eq_mul,
      ← h C N N' hdisj hNN', TypedSet.erase_erase, pairSupport_union]

/-- Weights not zero along a pair give (R). -/
theorem signedSetSystem_realised {p q : Pos} (hpq : p ≠ q)
    (hw : ∀ a b, SignedType.Compl a b →
      w ((TypedSet.single p a).union (TypedSet.single q b)) {s(p, q)} ≠ 0) :
    (signedSetSystem k Sym Pos w).Realised := by
  refine ⟨fun a => ⟨TypedSet.single p a, p, rfl, ite_eq_left rfl⟩, fun a b hab => ?_⟩
  refine ⟨(TypedSet.single p a).union (TypedSet.single q b), p, q, hpq, (insert_eq p {q}).symm,
    ?_, ?_, ?_⟩
  · simp [TypedSet.union, TypedSet.single]
  · simp [TypedSet.union, TypedSet.single, hpq.symm]
  · rw [signedSetSystem_contract, Finsupp.single_ne_zero]
    exact hw a b hab

/-- Contraction along `N` and then along `N'`: the typed set left outside both, with the product of
the two weights. -/
theorem signedSetSystem_contractLinear_contract (C : TypedSet (SignedType Sym) Pos)
    (N N' : Finset (Sym2 Pos)) :
    (signedSetSystem k Sym Pos w).contractLinear N' ((signedSetSystem k Sym Pos w).contract C N) =
      Finsupp.single (C.erase (pairSupport N ∪ pairSupport N'))
        (w C N * w (C.erase (pairSupport N)) N') := by
  rw [signedSetSystem_contract, ← Finsupp.smul_single_one, map_smul,
    LinearContractionSystem.contractLinear_single, signedSetSystem_contract, Finsupp.smul_single,
    smul_eq_mul, TypedSet.erase_erase]

/-- Contractions along disjoint pairs exchange when the weight of one pair and then another does not
depend on the order. -/
theorem signedSetSystem_pairContractionsCommute
    (hw : ∀ (C : TypedSet (SignedType Sym) Pos) (P Q : Sym2 Pos),
      Disjoint P.toFinset Q.toFinset →
        w C {P} * w (C.erase P.toFinset) {Q} = w C {Q} * w (C.erase Q.toFinset) {P}) :
    (signedSetSystem k Sym Pos w).PairContractionsCommute := by
  intro C P Q _ _ hd
  rw [signedSetSystem_contractLinear_contract, signedSetSystem_contractLinear_contract,
    pairSupport_singleton, pairSupport_singleton, union_comm, hw C P Q hd]

end Weighted

/-! ## Without (C4): only sets of at most one pair contract -/

section OnePair

variable (k : Type*) [Field k] (Sym : Type*) [Inhabited Sym] (Pos : Type*) [DecidableEq Pos]

open Classical in
/-- The system on signed typed sets that contracts only along sets of at most one pair. -/
noncomputable def signedOnePairSystem :
    LinearContractionSystem k Sym (SignedType Sym) Pos (TypedSet (SignedType Sym) Pos) :=
  signedSetSystem k Sym Pos fun _ N => if N.card ≤ 1 then 1 else 0

/-- The typed set `[f⁺, f⁻]` on the positions `p` and `q`. -/
def signedPair {Sym Pos : Type*} [Inhabited Sym] [DecidableEq Pos] (p q : Pos) (f : Sym) :
    TypedSet (SignedType Sym) Pos :=
  (TypedSet.single p (true, f)).union (TypedSet.single q (false, f))

variable {k Sym Pos}

theorem signedOnePairSystem_typesKept : (signedOnePairSystem k Sym Pos).TypesKept :=
  signedSetSystem_typesKept

theorem signedOnePairSystem_natural : (signedOnePairSystem k Sym Pos).Natural :=
  signedSetSystem_natural fun π _ N _ => by
    rw [card_image_of_injective _ (Sym2.map.injective π.injective)]

theorem signedOnePairSystem_local : (signedOnePairSystem k Sym Pos).Local :=
  signedSetSystem_local fun _ _ _ _ _ => rfl

theorem signedOnePairSystem_unitary : (signedOnePairSystem k Sym Pos).Unitary :=
  signedSetSystem_unitary fun _ N => by
    by_cases hN : N.card ≤ 1 <;> simp [hN]

theorem signedOnePairSystem_realised {p q : Pos} (hpq : p ≠ q) :
    (signedOnePairSystem k Sym Pos).Realised :=
  signedSetSystem_realised hpq fun _ _ _ => by simp

/-- In the one-pair system on signed typed sets, contractions along disjoint pairs exchange: both
orders give the typed set left outside the two pairs, with weight `1`. -/
theorem signedOnePairSystem_pairContractionsCommute :
    (signedOnePairSystem k Sym Pos).PairContractionsCommute :=
  signedSetSystem_pairContractionsCommute fun _ _ _ _ => by simp

/-- `[f⁺, f⁻, g⁺, g⁻]` on four distinct positions has the matching of its two pairs. -/
theorem isMatchingOf_signedPair_union {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') (f g : Sym) :
    IsMatchingOf SignedType.Compl ((signedPair p q f).union (signedPair p' q' g)).positions
      ((signedPair p q f).union (signedPair p' q' g)).typ ({s(p, q)} ∪ {s(p', q')}) := by
  refine IsMatchingOf.union ?_ ?_ ?_
  · exact isMatchingOf_singleton_mk SignedType.compl_symm h01
      (by simp [signedPair, TypedSet.union, TypedSet.single])
      (by simp [signedPair, TypedSet.union, TypedSet.single])
      (by simpa [signedPair, TypedSet.union, TypedSet.single, h01.symm] using
        SignedType.compl_plus_minus f)
  · exact isMatchingOf_singleton_mk SignedType.compl_symm h23
      (by simp [signedPair, TypedSet.union, TypedSet.single])
      (by simp [signedPair, TypedSet.union, TypedSet.single])
      (by simpa [signedPair, TypedSet.union, TypedSet.single, h02.symm, h12.symm, h03.symm,
        h13.symm, h23.symm] using SignedType.compl_plus_minus g)
  · intro P hP Q hQ
    rw [mem_singleton.1 hP, mem_singleton.1 hQ, Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]
    simp [Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13]

/-- The one-pair system on signed typed sets does not satisfy (C4), with four distinct positions:
`[f⁺, f⁻, f⁺, f⁻]` contracts to `0` along its two pairs at once and to `[ ]` one pair after the
other. -/
theorem signedOnePairSystem_not_staged {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') (f : Sym) :
    ¬ (signedOnePairSystem k Sym Pos).Staged := by
  rintro ⟨-, h⟩
  have hPQ : s(p, q) ≠ s(p', q') := by
    intro hh
    rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h02 h1
    · exact h03 h1
  have hdisj : Disjoint ({s(p, q)} : Finset (Sym2 Pos)) {s(p', q')} := disjoint_singleton.2 hPQ
  have := h (C := (signedPair p q f).union (signedPair p' q' f)) hdisj
    (isMatchingOf_signedPair_union h01 h02 h03 h12 h13 h23 f f)
  simp [signedOnePairSystem, signedSetSystem_contract, Finsupp.sum_single_index,
    card_pair hPQ] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- **(C4) is not needed for the commutation of the operators `D_c`** (Paper II (Algebra) at main
1bc4e5e9, Proposition 3.8(1), ALG-020, and Lemma 5.5(1), ALG-046): in the one-pair system on signed
typed sets, which satisfies (C1), (C2), (C3), (U) and (R) but not (C4), the operators `D_c` commute
for all weights `c` and `c'` on the edges, on formal combinations of configurations and on
`Λ(𝕂)`. -/
theorem signedOnePairSystem_weighted_comm (c c' : Sym2 (SignedType Sym) → k) :
    Commute ((signedOnePairSystem k Sym Pos).weighted c)
      ((signedOnePairSystem k Sym Pos).weighted c') :=
  LinearContractionSystem.weighted_comm_of_pairContractionsCommute _
    signedOnePairSystem_typesKept signedOnePairSystem_pairContractionsCommute c c'

/-- **(C4) is not needed for Theorem 4.12(1)** (Paper II (Algebra) at main 1bc4e5e9, ALG-038): in
the one-pair system on signed typed sets, which satisfies (C1), (C2), (C3), (U) and (R) but not
(C4), `Φ_τ(Φ_{τ'}(S)) = Φ_{τ+τ'}(S)` for all parameter vectors `τ` and `τ'` with values in the
field. -/
theorem signedOnePairSystem_paramFlow_paramFlow [Infinite Pos] [CharZero k] (τ τ' : Sym → k)
    {S : PowerSeries (signedOnePairSystem k Sym Pos).ClassAlgebra}
    (hS : PowerSeries.constantCoeff S = 0) :
    (signedOnePairSystem k Sym Pos).paramFlow τ ((signedOnePairSystem k Sym Pos).paramFlow τ' S) =
      (signedOnePairSystem k Sym Pos).paramFlow (τ + τ') S :=
  LinearContractionSystem.paramFlow_paramFlow_of_pairContractionsCommute _
    signedOnePairSystem_typesKept signedOnePairSystem_natural
    signedOnePairSystem_pairContractionsCommute τ τ' hS

/-- **The one-pair system on signed typed sets**: with four distinct positions, it satisfies (C1),
(C2), (C3), (U), (R) and exchange of contractions along disjoint pairs, but not (C4). -/
theorem signedOnePairSystem_axioms {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    (signedOnePairSystem k Sym Pos).TypesKept ∧ (signedOnePairSystem k Sym Pos).Natural ∧
      (signedOnePairSystem k Sym Pos).Local ∧ (signedOnePairSystem k Sym Pos).Unitary ∧
      (signedOnePairSystem k Sym Pos).Realised ∧
      (signedOnePairSystem k Sym Pos).PairContractionsCommute ∧
      ¬ (signedOnePairSystem k Sym Pos).Staged :=
  ⟨signedOnePairSystem_typesKept, signedOnePairSystem_natural, signedOnePairSystem_local,
    signedOnePairSystem_unitary, signedOnePairSystem_realised h01,
    signedOnePairSystem_pairContractionsCommute,
    signedOnePairSystem_not_staged h01 h02 h03 h12 h13 h23 default⟩

end OnePair

end Contraction
