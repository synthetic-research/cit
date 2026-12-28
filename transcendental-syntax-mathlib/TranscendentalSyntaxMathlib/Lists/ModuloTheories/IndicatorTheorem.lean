import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorAxioms

/-!
# Theorem 3.42(3)

Paper II (Algebra) at main c21fa109, Theorem 3.42(3) (*The indicator rule*, ALG-192), for linear
contraction systems with the types of ranked lists modulo `E` exactly
(`LinearContractionSystem.OnRankedLists.Exact`) and infinitely many positions, over a field of
characteristic `0`.

* `exists_contractsByUnifiers_iff_propertyF`: under (A1)-(A4), a system that contracts by unifiers
  and satisfies (C3), (C4), (H1) and (H2) exists exactly when `E` has property (F): by Theorem
  3.42(2) one way (`EquationalTheory.propertyF_of_contractsByUnifiers`), and the indicator system
  the other.
* `contract_eq_indicatorContract`: under (A1), (A2) and (A4), every such system contracts along
  every matching as the indicator system does (`contract_eq_of_contractsByUnifiers`); with
  `contractsByRule_of_isIndicatorRule`, it is unique and it is the indicator rule.
* `typesKept_of_contractsByUnifiers`, `natural_of_contractsByUnifiers` and
  `realised_of_contractsByUnifiers`: so it satisfies (C1), (C2) and (R), as the indicator system
  does; (C3) and (C4) are assumed.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip`. From this package: from
`ContractionSystems/BondedSets.lean`, in `LinearContractionSystem`, `isMatching_smul_iff`; from
`ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with `Compl`, `IsMatching`,
`IsPair`, `Local`, `Natural`, `Realised`, `Staged`, `TypesKept`, `contract`, `isMatching_singleton`
and `typ`; from `EquationalTheories/Theories.lean`, `EquationalTheory` with `Regular`; from
`EquationalTheories/Substitutions.lean`, in `EquationalTheory`, `FreshConstants`,
`GroundMatchingFinite` and `RenamingsOfEquivalent`; from `EquationalTheories/Counts.lean`, in
`EquationalTheory`, `CountFaithful`, `PropertyF` and `countFaithful`; from `Configurations.lean`,
`RankedConfiguration` with `positions`; from `Unifiers.lean`, in `LinearContractionSystem`,
`ContractsByUnifiers`, `DeletesRanked`, `EliminatesRanked`, `OnRankedLists.isPair_of_typ`,
`OnRankedLists.positions_eq` and `OnRankedLists.typ_eq`; from `GroundMatching.lean`, in
`EquationalTheory`, `groundMatchingFinite_of_contractsByUnifiers`; from `IndicatorRule.lean`, in
`EquationalTheory`, `propertyF_of_contractsByUnifiers`, and, in `LinearContractionSystem`,
`OnRankedLists.Exact`, `OnRankedLists.Exact.compl_iff`, `OnRankedLists.Exact.isPair`,
`OnRankedLists.Exact.toOnRankedLists` and `contract_eq_of_contractsByUnifiers`; from
`IndicatorSystem.lean`, `indicatorSystem`, and, in `RankedConfiguration`, `indicatorContract` and
`positions_of_mem_indicatorContract`; from `IndicatorAxioms.lean`, in `LinearContractionSystem`,
`indicatorSystem_contractsByUnifiers`, `indicatorSystem_deletesRanked`,
`indicatorSystem_eliminatesRanked`, `indicatorSystem_exact`, `indicatorSystem_local`,
`indicatorSystem_natural`, `indicatorSystem_realised` and `indicatorSystem_staged`, and, in
`RankedConfiguration`, `typ_of_mem_indicatorContract`.

From Mathlib, the main notions only: `Infinite` and `CharZero`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {E : EquationalTheory Symbol ar}
  {k : Type*} [Field k] {Pos : Type v}

namespace LinearContractionSystem

variable [DecidableEq Pos]

/-- Two systems with the types of ranked lists exactly have the same matchings. -/
theorem OnRankedLists.Exact.isMatching
    {K K' : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
      (RankedConfiguration E Pos)}
    (hK : OnRankedLists.Exact K) (hK' : OnRankedLists.Exact K') {C : RankedConfiguration E Pos}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) : K'.IsMatching C N :=
  ⟨fun P hP => hK.isPair hK' (hN.1 P hP), hN.2⟩

/-! ## Theorem 3.42(3) -/

/-- **A contraction exists exactly under property (F)** (Paper II at main c21fa109, Theorem
3.42(3), ALG-192): under (A1)-(A4), a linear contraction system with the types of ranked lists
modulo `E` exactly and infinitely many positions, that contracts by unifiers and satisfies (C3),
(C4), (H1) and (H2), exists exactly when `E` has property (F). One direction is Theorem 3.42(2);
for the other, the indicator system is one. -/
theorem exists_contractsByUnifiers_iff_propertyF [Infinite Pos] [CharZero k]
    (h1 : E.FreshConstants) (hE : E.Regular) (h3 : E.GroundMatchingFinite)
    (h4E : E.RenamingsOfEquivalent) :
    (∃ K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
        (RankedConfiguration E Pos),
      OnRankedLists.Exact K ∧ K.ContractsByUnifiers ∧ K.Local ∧ K.Staged ∧
        K.EliminatesRanked ∧ K.DeletesRanked) ↔ E.PropertyF k := by
  refine ⟨fun ⟨K, hK, hU, hl, hs, hH1, hH2⟩ =>
    EquationalTheory.propertyF_of_contractsByUnifiers hE hK.toOnRankedLists hU hl hs hH1 hH2,
    fun hF => ?_⟩
  have hc : E.CountFaithful k := EquationalTheory.countFaithful h1 h3 h4E k
  exact ⟨indicatorSystem E k Pos, indicatorSystem_exact,
    indicatorSystem_contractsByUnifiers hE h3 hF hc, indicatorSystem_local hE h3 hF hc,
    indicatorSystem_staged hE h3 hF hc, indicatorSystem_eliminatesRanked hE h3 hF hc,
    indicatorSystem_deletesRanked hE h3 hF hc⟩

variable {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
  (RankedConfiguration E Pos)}

/-- **The contraction is the indicator system's** (Paper II at main c21fa109, Theorem 3.42(3),
ALG-192): under (A1), (A2) and (A4), a linear contraction system with the types of ranked lists
modulo `E` exactly and infinitely many positions, that contracts by unifiers and satisfies (C3),
(C4), (H1) and (H2), contracts along every matching as the indicator system does. (A3) and
property (F) are not assumed: Theorem 3.42(1) and (2) give them. -/
theorem contract_eq_indicatorContract [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {C : RankedConfiguration E Pos} {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching C N) : K.contract C N = indicatorContract E k C N := by
  have hF : E.PropertyF k :=
    EquationalTheory.propertyF_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4 hH1 hH2
  have hA3 : E.GroundMatchingFinite :=
    EquationalTheory.groundMatchingFinite_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4
      hH1 hH2
  have hc : E.CountFaithful k := EquationalTheory.countFaithful h1 hA3 h4E k
  exact contract_eq_of_contractsByUnifiers h1 hE h4E hK hU h3 h4 hH1 hH2 indicatorSystem_exact
    (indicatorSystem_contractsByUnifiers hE hA3 hF hc) (indicatorSystem_local hE hA3 hF hc)
    (indicatorSystem_staged hE hA3 hF hc) (indicatorSystem_eliminatesRanked hE hA3 hF hc)
    (indicatorSystem_deletesRanked hE hA3 hF hc) hN

/-- **(C1) for such a contraction** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192): under
(A1), (A2) and (A4), a linear contraction system with the types of ranked lists modulo `E` exactly
and infinitely many positions, that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2),
keeps types. -/
theorem typesKept_of_contractsByUnifiers [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) : K.TypesKept := by
  intro C N hN D hD p hp
  rw [contract_eq_indicatorContract h1 hE h4E hK hU h3 h4 hH1 hH2 hN] at hD
  rw [hK.positions_eq] at hp
  have hpC : p ∈ C.positions := by
    have h := hp
    rw [positions_of_mem_indicatorContract hD] at h
    exact (Finset.mem_sdiff.1 h).1
  rw [hK.typ_eq D p hp, hK.typ_eq C p hpC]
  exact typ_of_mem_indicatorContract hD hp

/-- **(C2) for such a contraction** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192): under
(A1), (A2) and (A4), a linear contraction system with the types of ranked lists modulo `E` exactly
and infinitely many positions, that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2),
is natural. -/
theorem natural_of_contractsByUnifiers [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) : K.Natural := by
  intro π C N hN
  have hF : E.PropertyF k :=
    EquationalTheory.propertyF_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4 hH1 hH2
  have hA3 : E.GroundMatchingFinite :=
    EquationalTheory.groundMatchingFinite_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4
      hH1 hH2
  have hc : E.CountFaithful k := EquationalTheory.countFaithful h1 hA3 h4E k
  rw [contract_eq_indicatorContract h1 hE h4E hK hU h3 h4 hH1 hH2
      ((isMatching_smul_iff (K := K) π C N).2 hN),
    contract_eq_indicatorContract h1 hE h4E hK hU h3 h4 hH1 hH2 hN]
  exact indicatorSystem_natural hE hA3 hF hc π (hK.isMatching indicatorSystem_exact hN)

/-- **(R) for such a contraction** (Paper II at main c21fa109, Theorem 3.42(3), ALG-192): under
(A1), (A2) and (A4), a linear contraction system with the types of ranked lists modulo `E` exactly
and infinitely many positions, that contracts by unifiers and satisfies (C3), (C4), (H1) and (H2),
is realised. -/
theorem realised_of_contractsByUnifiers [Infinite Pos] [CharZero k] (h1 : E.FreshConstants)
    (hE : E.Regular) (h4E : E.RenamingsOfEquivalent) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) : K.Realised := by
  have hF : E.PropertyF k :=
    EquationalTheory.propertyF_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4 hH1 hH2
  have hA3 : E.GroundMatchingFinite :=
    EquationalTheory.groundMatchingFinite_of_contractsByUnifiers hE hK.toOnRankedLists hU h3 h4
      hH1 hH2
  have hc : E.CountFaithful k := EquationalTheory.countFaithful h1 hA3 h4E k
  obtain ⟨hR1, hR2⟩ := indicatorSystem_realised (k := k) (Pos := Pos) hE hA3 hF hc
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨C, p, hC, hp⟩ := hR1 a
    have hpC : p ∈ C.positions := by
      change C.positions = {p} at hC
      rw [hC]
      exact Finset.mem_singleton_self p
    exact ⟨C, p, by rw [hK.positions_eq]; exact hC, by rw [hK.typ_eq C p hpC]; exact hp⟩
  · obtain ⟨s, f, rfl, rfl⟩ := (hK.compl_iff a b).1 hab
    obtain ⟨C, p, q, hpq, hC, hp, hq, hne⟩ := hR2 (show (indicatorSystem E k Pos).Compl _ _ from
      ⟨s, f, rfl, rfl⟩)
    change C.positions = {p, q} at hC
    have hpC : p ∈ C.positions := by
      rw [hC]
      exact Finset.mem_insert_self p {q}
    have hqC : q ∈ C.positions := by
      rw [hC]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have htp : K.typ C p = some (s, f) := by
      rw [hK.typ_eq C p hpC]
      exact hp
    have htq : K.typ C q = some (s.flip, f) := by
      rw [hK.typ_eq C q hqC]
      exact hq
    have hP : K.IsPair C s(p, q) := hK.toOnRankedLists.isPair_of_typ
      (by rw [hK.positions_eq]; exact hpC) (by rw [hK.positions_eq]; exact hqC) hpq htp htq
    refine ⟨C, p, q, hpq, by rw [hK.positions_eq]; exact hC, htp, htq, ?_⟩
    rw [contract_eq_indicatorContract h1 hE h4E hK hU h3 h4 hH1 hH2
      (isMatching_singleton (K := K) hP)]
    exact hne

end LinearContractionSystem

end Contraction
