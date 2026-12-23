import TranscendentalSyntaxMathlib.ContractionSystems.MergingSets

/-!
# Without staging, kept types do not make the contraction operators commute

Paper II (Algebra) at main 1bc4e5e9, Theorem 4.12 (ALG-038), part (1), with Proposition 3.8(1)
(ALG-020) and the paragraph after Theorem 4.12: part (1) uses that the operators `D_{{f}}`
commute, "which rests on (C1) and (C4)". `TranscendentalSyntaxMathlib/ContractionSystems/MergingSets.lean`
shows that (C1) cannot be dropped. This module shows that (C4) cannot be dropped either without a
replacement such as the exchange of contractions along disjoint pairs (`PairContractionsCommute`,
`TranscendentalSyntaxMathlib/ContractionSystems/FlowCommutation.lean`).

* `blockingWeight a b`: the weight of the contraction of `C` along `N` is `0` when a position of
  `⋃N` has symbol `a` and a position of `C` has symbol `b`, and `1` otherwise.
* `blockingSystem k Sym Pos a b`: the system on signed typed sets (`signedSetSystem`) with this
  weight. It keeps types, (C1) (`signedSetSystem_typesKept`), and it is natural, (C2)
  (`blockingSystem_natural`), unitary, (U) (`blockingSystem_unitary`), and for `a ≠ b` realised,
  (R) (`blockingSystem_realised`).
* `blockingSystem_contraction_contraction`: on `[a⁺, a⁻, b⁺, b⁻]`, `D_{{a}} D_{{b}}` gives `[ ]`
  and `D_{{b}} D_{{a}}` gives `0`, since the `a`-pair is blocked while `b⁺` and `b⁻` are present.
  `blockingSystem_not_commute`: `D_{{a}}` and `D_{{b}}` do not commute on `Λ(𝕂)`, and
  `blockingSystem_not_paramFlow_paramFlow`: part (1) fails for some parameter vectors.
* `blockingSystem_not_pairContractionsCommute` and `blockingSystem_not_staged`: contractions along
  disjoint pairs do not exchange, and (C4) fails, since under (C1) and (C2) exchange would make the
  operators commute (`paramFlow_paramFlow_of_pairContractionsCommute`).

The package declarations used are `LinearContractionSystem`, `pairSupport`, `IsPair`, `TypesKept`,
`Natural`, `Staged`, `Unitary` and `Realised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `pairs`, `mem_pairs`,
`edge`, `edgeSymbol_edge`, `EdgeOn` and `contraction`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `ClassAlgebra`,
`toClassAlgebra` and `toClassAlgebra_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`); `classContraction` and
`classContraction_toClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionOrderTwo.lean`); `paramFlow`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionFlow.lean`);
`PairContractionsCommute`, `pairContractionsCommute_of_staged`, `paramFlow_paramFlow_iff` and
`paramFlow_paramFlow_of_pairContractionsCommute`
(`TranscendentalSyntaxMathlib/ContractionSystems/FlowCommutation.lean`); `SignedType`,
`signedPair`, `isMatchingOf_signedPair_union`, `signedSetSystem`, `signedSetSystem_contract`,
`signedSetSystem_typesKept`, `signedSetSystem_natural`, `signedSetSystem_unitary` and
`signedSetSystem_realised` (`TranscendentalSyntaxMathlib/ContractionSystems/SignedSets.lean`);
`contraction_single_eq_contract`, `sym_typ_of_edgeOn`, `eq_mk_of_forall_mem` and
`exists_four_distinct` (`TranscendentalSyntaxMathlib/ContractionSystems/MergingSets.lean`); and
`TypedSet` with `TypedSet.union`, `TypedSet.single`, `TypedSet.erase`, `TypedSet.empty`,
`TypedSet.erase_eq_empty`, `TypedSet.positions_smul`, `pairSupport_singleton` and
`pairSupport_image_map` (`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset

section Blocking

variable {k : Type*} [Field k] {Sym Pos : Type*} [Inhabited Sym] [DecidableEq Sym]
  [DecidableEq Pos] {a b : Sym}

open Classical in
/-- The weight that blocks the pairs on `a` while a position of symbol `b` is present: `0` when a
position of `⋃N` has symbol `a` and a position of `C` has symbol `b`, and `1` otherwise. -/
noncomputable def blockingWeight (a b : Sym) (C : TypedSet (SignedType Sym) Pos)
    (N : Finset (Sym2 Pos)) : k :=
  if (∃ x ∈ pairSupport N, (C.typ x).2 = a) ∧ ∃ y ∈ C.positions, (C.typ y).2 = b then 0 else 1

variable (k Sym Pos) in
/-- The *blocking system* of two symbols `a` and `b`: the system on signed typed sets that
contracts along `N` to the typed set left outside `⋃N`, with the weight `blockingWeight a b`. -/
noncomputable abbrev blockingSystem (a b : Sym) :
    LinearContractionSystem k Sym (SignedType Sym) Pos (TypedSet (SignedType Sym) Pos) :=
  signedSetSystem k Sym Pos (blockingWeight a b)

theorem blockingWeight_smul (π : Equiv.Perm Pos) (C : TypedSet (SignedType Sym) Pos)
    (N : Finset (Sym2 Pos)) :
    (blockingWeight a b (π • C) (N.image (Sym2.map π)) : k) = blockingWeight a b C N := by
  have hA : ((∃ x ∈ pairSupport (N.image (Sym2.map π)), ((π • C).typ x).2 = a) ∧
      ∃ y ∈ (π • C).positions, ((π • C).typ y).2 = b) ↔
      ((∃ x ∈ pairSupport N, (C.typ x).2 = a) ∧ ∃ y ∈ C.positions, (C.typ y).2 = b) := by
    rw [pairSupport_image_map, TypedSet.positions_smul]
    constructor
    · rintro ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      exact ⟨⟨x', hx', by simpa using hxa⟩, y', hy', by simpa using hyb⟩
    · rintro ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩
      exact ⟨⟨π x, mem_map_of_mem _ hx, by simpa using hxa⟩, π y, mem_map_of_mem _ hy,
        by simpa using hyb⟩
  unfold blockingWeight
  by_cases h : (∃ x ∈ pairSupport N, (C.typ x).2 = a) ∧ ∃ y ∈ C.positions, (C.typ y).2 = b
  · rw [ite_eq_left h, ite_eq_left (hA.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hA.1 h)]

theorem blockingSystem_natural : (blockingSystem k Sym Pos a b).Natural :=
  signedSetSystem_natural fun π C N _ => blockingWeight_smul π C N

theorem blockingSystem_unitary : (blockingSystem k Sym Pos a b).Unitary :=
  signedSetSystem_unitary fun C N => by
    unfold blockingWeight
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem blockingSystem_realised (hab : a ≠ b) {p q : Pos} (hpq : p ≠ q) :
    (blockingSystem k Sym Pos a b).Realised := by
  refine signedSetSystem_realised hpq fun s t hst => ?_
  unfold blockingWeight
  rw [ite_eq_right]
  · exact one_ne_zero
  rintro ⟨⟨x, hx, hxa⟩, y, hy, hyb⟩
  have hall : ∀ z ∈ ((TypedSet.single p s).union (TypedSet.single q t)).positions,
      (((TypedSet.single p s).union (TypedSet.single q t)).typ z).2 = s.2 := by
    intro z hz
    simp only [TypedSet.union, TypedSet.single, mem_union, mem_singleton] at hz
    rcases hz with h | h <;> subst h
    · simp [TypedSet.union, TypedSet.single]
    · simp [TypedSet.union, TypedSet.single, hpq.symm, hst.1]
  have hx' : x ∈ ((TypedSet.single p s).union (TypedSet.single q t)).positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq] at hx
    simpa [TypedSet.union, TypedSet.single] using hx
  exact hab (hxa.symm.trans ((hall x hx').trans ((hall y hy).symm.trans hyb)))

/-- `D_a D_b` and `D_b D_a` on `[a⁺, a⁻, b⁺, b⁻]`, with four distinct positions and `a ≠ b`: the
first contracts the `b`-pair with weight `1`, which leaves `[a⁺, a⁻]`, and then the `a`-pair with
weight `1`, which gives `[ ]`; the second contracts the `a`-pair while `b⁺` and `b⁻` are present,
with weight `0`. -/
theorem blockingSystem_contraction_contraction (hab : a ≠ b) {p q p' q' : Pos} (h01 : p ≠ q)
    (h02 : p ≠ p') (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    (blockingSystem k Sym Pos a b).contraction {a} ((blockingSystem k Sym Pos a b).contraction {b}
        (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1)) =
      Finsupp.single TypedSet.empty 1 ∧
    (blockingSystem k Sym Pos a b).contraction {b} ((blockingSystem k Sym Pos a b).contraction {a}
        (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1)) = 0 := by
  set K := blockingSystem k Sym Pos a b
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
    have hw1 : (blockingWeight a b C {s(p', q')} : k) = 1 := by
      unfold blockingWeight
      rw [ite_eq_right]
      rintro ⟨⟨x, hx, hxa⟩, -⟩
      rw [hsuppb] at hx
      rcases mem_insert.1 hx with h | h
      · rw [h, htp'] at hxa; exact hab hxa.symm
      · rw [mem_singleton.1 h, htq'] at hxa; exact hab hxa.symm
    rw [hDb, signedSetSystem_contract, hsuppb, hw1]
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
    have hw2 : (blockingWeight a b (C.erase {p', q'}) {s(p, q)} : k) = 1 := by
      unfold blockingWeight
      rw [ite_eq_right]
      rintro ⟨-, y, hy, hyb⟩
      rcases hpos₁ y hy with h | h
      · rw [h, (hpq₁ p (Or.inl rfl)).2, htp] at hyb; exact hab hyb
      · rw [h, (hpq₁ q (Or.inr rfl)).2, htq] at hyb; exact hab hyb
    rw [hDa₁, signedSetSystem_contract, hw2, hsuppa]
    congr 1
    refine TypedSet.erase_eq_empty fun x hx => ?_
    rcases hpos₁ x hx with h | h <;> rw [h] <;> simp
  · -- `D_b D_a [C] = 0`
    have hw0 : (blockingWeight a b C {s(p, q)} : k) = 0 := by
      unfold blockingWeight
      rw [ite_eq_left]
      exact ⟨⟨p, by rw [hsuppa]; exact mem_insert_self _ _, by rw [htp]⟩,
        p', by simp [C, signedPair, TypedSet.union, TypedSet.single], by rw [htp']⟩
    rw [hDa, signedSetSystem_contract, hw0, Finsupp.single_zero, map_zero]

/-- In the blocking system of two distinct symbols, with four distinct positions, `D_{{a}}` and
`D_{{b}}` do not commute on `Λ(𝕂)`. -/
theorem blockingSystem_not_commute (hab : a ≠ b) {p q p' q' : Pos} (h01 : p ≠ q) (h02 : p ≠ p')
    (h03 : p ≠ q') (h12 : q ≠ p') (h13 : q ≠ q') (h23 : p' ≠ q') :
    ¬ Commute ((blockingSystem k Sym Pos a b).classContraction {a})
      ((blockingSystem k Sym Pos a b).classContraction {b}) := by
  intro hc
  set K := blockingSystem k Sym Pos a b
  obtain ⟨hab', hba'⟩ :=
    blockingSystem_contraction_contraction (k := k) hab h01 h02 h03 h12 h13 h23
  have h2 : K.Natural := blockingSystem_natural
  have h := congrArg (fun T : Module.End k K.ClassAlgebra => T (K.toClassAlgebra
    (Finsupp.single ((signedPair p q a).union (signedPair p' q' b)) 1))) hc.eq
  simp only [mul_apply_eq_comp] at h
  rw [K.classContraction_toClassAlgebra h2, K.classContraction_toClassAlgebra h2,
    K.classContraction_toClassAlgebra h2, K.classContraction_toClassAlgebra h2, hab', hba',
    map_zero, K.toClassAlgebra_single] at h
  exact MonoidAlgebra.single_ne_zero.2 one_ne_zero h

/-- **Without (C4), (C1) does not make the operators commute.** The blocking system keeps types,
(C1), and is natural, (C2), but contractions along disjoint pairs do not exchange. -/
theorem blockingSystem_not_pairContractionsCommute [Infinite Pos] [CharZero k] (hab : a ≠ b) :
    ¬ (blockingSystem k Sym Pos a b).PairContractionsCommute := fun hx => by
  obtain ⟨p, q, p', q', h01, h02, h03, h12, h13, h23⟩ := exists_four_distinct Pos
  exact blockingSystem_not_commute hab h01 h02 h03 h12 h13 h23
    (((blockingSystem k Sym Pos a b).paramFlow_paramFlow_iff blockingSystem_natural).1
      (fun τ τ' _ hS => (blockingSystem k Sym Pos a b).paramFlow_paramFlow_of_pairContractionsCommute
        signedSetSystem_typesKept blockingSystem_natural hx τ τ' hS) a b)

theorem blockingSystem_not_staged [Infinite Pos] [CharZero k] (hab : a ≠ b) :
    ¬ (blockingSystem k Sym Pos a b).Staged := fun h4 =>
  blockingSystem_not_pairContractionsCommute hab
    ((blockingSystem k Sym Pos a b).pairContractionsCommute_of_staged h4)

/-- Part (1) of Theorem 4.12 (ALG-038) fails in the blocking system: (C1) and (C2) without (C4)
do not give it. -/
theorem blockingSystem_not_paramFlow_paramFlow [Infinite Pos] [CharZero k] (hab : a ≠ b) :
    ¬ ∀ (τ τ' : Sym → k) (S : PowerSeries (blockingSystem k Sym Pos a b).ClassAlgebra),
      PowerSeries.constantCoeff S = 0 → (blockingSystem k Sym Pos a b).paramFlow τ
        ((blockingSystem k Sym Pos a b).paramFlow τ' S) =
        (blockingSystem k Sym Pos a b).paramFlow (τ + τ') S := fun h => by
  obtain ⟨p, q, p', q', h01, h02, h03, h12, h13, h23⟩ := exists_four_distinct Pos
  exact blockingSystem_not_commute hab h01 h02 h03 h12 h13 h23
    (((blockingSystem k Sym Pos a b).paramFlow_paramFlow_iff blockingSystem_natural).1 h a b)

end Blocking

end Contraction
