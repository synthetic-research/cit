import TranscendentalSyntaxMathlib.EquationalTheories.PermutationUnification
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorTheorem

/-!
# Ranked lists modulo a permutation theory

Paper II (Algebra) at main c21fa109, Theorem 3.44 (*Lists modulo a permutation theory*, ALG-193),
its third sentence apart from (U), for a permutation theory over a signature with infinitely
many constants and linear contraction systems with the types of ranked lists modulo the theory
exactly (`LinearContractionSystem.OnRankedLists.Exact`), over a field of characteristic `0` and
with infinitely many positions. From (A1)–(A4) (`EquationalTheory.permutationTheory_conditions`)
and property (F) (`EquationalTheory.permutationTheory_propertyF`), Theorem 3.42(3) gives:

* a contraction by unifiers with (C3), (C4), (H1) and (H2) exists
  (`LinearContractionSystem.permutationLists_exists`, by
  `LinearContractionSystem.exists_contractsByUnifiers_iff_propertyF`);
* it is the indicator system's: every such contraction contracts along every matching as the
  indicator system does (`LinearContractionSystem.permutationLists_contract_eq_indicator`, by
  `LinearContractionSystem.contract_eq_indicatorContract`), so there is exactly one;
* it is the indicator rule: it contracts by every indicator rule
  (`LinearContractionSystem.permutationLists_contractsByRule`, by
  `LinearContractionSystem.contractsByRule_of_isIndicatorRule`);
* it satisfies (C1), (C2) and (R) (`LinearContractionSystem.permutationLists_axioms`); (C3) and
  (C4) are among its hypotheses.

The display of the theorem for a commutative symbol, and (U), are not here.

Uses, from the core: from `Interactions/Sign.lean`, `Sign`. From this package: from
`ContractionSystems/ContractionSystem.lean`, `LinearContractionSystem` with `IsMatching`, `Local`,
`Natural`, `Realised`, `Staged`, `TypesKept` and `contract`; from `Configurations.lean`,
`RankedConfiguration`; from `Unifiers.lean`, in `LinearContractionSystem`,
`ContractsByUnifiers`, `DeletesRanked` and `EliminatesRanked`; from `Rules.lean`, in
`EquationalTheory`, `Rule` and `Rule.IsIndicatorRule`, and, in `LinearContractionSystem`,
`ContractsByRule`; from `IndicatorRule.lean`, in `LinearContractionSystem`,
`OnRankedLists.Exact` and `contractsByRule_of_isIndicatorRule`; from `IndicatorSystem.lean`, in
`RankedConfiguration`, `indicatorContract`; from `IndicatorTheorem.lean`, in
`LinearContractionSystem`, `exists_contractsByUnifiers_iff_propertyF`,
`contract_eq_indicatorContract`, `typesKept_of_contractsByUnifiers`,
`natural_of_contractsByUnifiers` and `realised_of_contractsByUnifiers`; from
`EquationalTheories/Permutations.lean`, in `EquationalTheory`, `permutationTheory` and
`permutationTheory_conditions`; from `EquationalTheories/PermutationUnification.lean`, in
`EquationalTheory`, `permutationTheory_propertyF`.

From Mathlib, the main notions only: `Equiv.Perm`, `Subgroup`, `Infinite` and `CharZero`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {k : Type*} [Field k] {Pos : Type v}
  (G : ∀ f : Symbol, Subgroup (Equiv.Perm (Fin (ar f))))

namespace LinearContractionSystem

variable [DecidableEq Pos]

/-- **Theorem 3.44**, the contraction exists (Paper II at main c21fa109, ALG-193): over a field
of characteristic `0` and with infinitely many positions, ranked lists modulo a permutation
theory over a signature with infinitely many constants have a contraction by unifiers with
(C3), (C4), (H1) and (H2), with the types of ranked lists exactly: by Theorem 3.42
(`exists_contractsByUnifiers_iff_propertyF`), from (A1)–(A4) and property (F). -/
theorem permutationLists_exists [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) :
    ∃ K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
        (RankedConfiguration (EquationalTheory.permutationTheory G) Pos),
      OnRankedLists.Exact K ∧ K.ContractsByUnifiers ∧ K.Local ∧ K.Staged ∧
        K.EliminatesRanked ∧ K.DeletesRanked := by
  obtain ⟨h1, hE, h3, h4⟩ := EquationalTheory.permutationTheory_conditions G hc
  exact (exists_contractsByUnifiers_iff_propertyF h1 hE h3 h4).2
    (EquationalTheory.permutationTheory_propertyF G k)

variable {G}
variable {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
  (RankedConfiguration (EquationalTheory.permutationTheory G) Pos)}

/-- **Theorem 3.44**, the contraction is the indicator system's (Paper II at main c21fa109,
ALG-193): under the same hypotheses, every contraction by unifiers with (C3), (C4), (H1) and
(H2), with the types of ranked lists exactly, contracts along every matching as the indicator
system does (`contract_eq_indicatorContract`); so there is exactly one. -/
theorem permutationLists_contract_eq_indicator [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {C : RankedConfiguration (EquationalTheory.permutationTheory G) Pos}
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching C N) :
    K.contract C N = indicatorContract (EquationalTheory.permutationTheory G) k C N := by
  obtain ⟨h1, hE, -, h4E⟩ := EquationalTheory.permutationTheory_conditions G hc
  exact contract_eq_indicatorContract h1 hE h4E hK hU h3 h4 hH1 hH2 hN

/-- **Theorem 3.44**, the contraction is the indicator rule (Paper II at main c21fa109,
ALG-193): under the same hypotheses, every contraction by unifiers with (C3), (C4), (H1) and
(H2), with the types of ranked lists exactly, contracts by every indicator rule
(`contractsByRule_of_isIndicatorRule`). -/
theorem permutationLists_contractsByRule [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {I : (EquationalTheory.permutationTheory G).Rule k}
    (hI : I.IsIndicatorRule) : K.ContractsByRule I := by
  obtain ⟨h1, hE, -, h4E⟩ := EquationalTheory.permutationTheory_conditions G hc
  exact contractsByRule_of_isIndicatorRule h1 hE h4E hK hU h3 h4 hH1 hH2 hI

/-- **Theorem 3.44**, the axioms of the contraction (Paper II at main c21fa109, ALG-193): under
the same hypotheses, such a contraction satisfies (C1), (C2) and (R)
(`typesKept_of_contractsByUnifiers`, `natural_of_contractsByUnifiers` and
`realised_of_contractsByUnifiers`); (C3) and (C4) are among its hypotheses. -/
theorem permutationLists_axioms [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) : K.TypesKept ∧ K.Natural ∧ K.Realised := by
  obtain ⟨h1, hE, -, h4E⟩ := EquationalTheory.permutationTheory_conditions G hc
  exact ⟨typesKept_of_contractsByUnifiers h1 hE h4E hK hU h3 h4 hH1 hH2,
    natural_of_contractsByUnifiers h1 hE h4E hK hU h3 h4 hH1 hH2,
    realised_of_contractsByUnifiers h1 hE h4E hK hU h3 h4 hH1 hH2⟩

end LinearContractionSystem

end Contraction
