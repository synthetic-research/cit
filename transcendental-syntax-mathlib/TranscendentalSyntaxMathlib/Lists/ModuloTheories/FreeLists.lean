import TranscendentalSyntaxMathlib.Lists.ModuloTheories.CompleteSets
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorSystem

/-!
# Ranked lists modulo the free theory

Paper II (Algebra) at main c21fa109 ends Corollary 3.54(2) (*Property (F) and the kinds of
unification*, ALG-196) with the free theory, whose indicator rule takes an equation to its
principal unifier, or to `0` when it has none; Theorem 3.44 (ALG-193) uses the same for (U) with
trivial groups. This module proves it for the indicator system, which contracts a ranked list
along pairs on its positions to `Σ_θ I_N(θ) [Lθ]`, for the list `L` of the other positions:

* when equality modulo `E` is syntactic, under (A2), (A3), property (F) and count-faithfulness,
  the contraction is `0` when the equations of the pairs have no solution, and otherwise `[Lθ]`
  for a principal unifier `θ` of them (`RankedConfiguration.indicatorContract_eq_zero_or_single`),
  which counts every ground unifier once (`EquationalTheory.exists_chi_eq_indicator`);
* so is the contraction of the indicator system of the free theory, over a field of
  characteristic `0` and a signature with infinitely many constants
  (`RankedConfiguration.free_indicatorContract_eq_zero_or_single`).

That this is the contraction of Proposition 3.17(2), which the library builds on the core's
`Term`, is not proved here.

Uses, from the core: from `Sources/RankedTerms.lean`, in `RankedTerm`, `Principal` and `Solves`.
From this package: from `ContractionSystems/ContractionSystem.lean`, `pairSupport`; from
`RankedLists.lean`, `RankedList` with `Ranked`, `Ranked.sdiff`, `positions`, `sdiff` and `vars`;
from `Configurations.lean`, in `RankedConfiguration`, `inst` and `mk`; from
`IndicatorCombinations.lean`, in `EquationalTheory`, `eq_indicatorComb` and `indicatorComb`; from
`IndicatorSystem.lean`, in `EquationalTheory`, `solPairs_eq_sol`, in `RankedConfiguration`,
`indicatorContract` and `indicatorContract_mk`, and, in `RankedList`, `equations`,
`indicatorContract`, `respectsArity_equations` and `vars_equations_subset`; from
`CompleteSets.lean`, in `EquationalTheory`, `exists_chi_eq_indicator` and `free_propertyF`; from
`EquationalTheories/Theories.lean`, `EquationalTheory` with `Eqv` and `Regular`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst`, and, in `EquationalTheory`,
`GroundMatchingFinite` and `Sol`; from `EquationalTheories/Counts.lean`, in `EquationalTheory`,
`CountFaithful`, `PropertyF`, `chiComb_single`, `chi_out` and `countFaithful`; from
`EquationalTheories/FreeTheory.lean`, in `EquationalTheory`, `free`, `free_conditions` and
`free_eqv_iff_eq`.

From Mathlib, the main notions only: `Finsupp.single`, `Sym2` and `CharZero`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {k : Type*} [Field k] {Pos : Type v}

namespace RankedConfiguration

variable [DecidableEq Pos]

/-- **Theorem 3.44**, (U) with trivial groups, and **Corollary 3.54(2)**, its last sentence, in
part, for the indicator system (Paper II at main c21fa109, ALG-193 and ALG-196): over a nonempty
signature, when equality modulo `E` is syntactic, as in the free theory, under (A2), (A3),
property (F) and count-faithfulness, the indicator system contracts a ranked list along pairs on
its positions to `0` when the equations of the pairs have no solution, and otherwise to `[Lθ]`,
for the list `L` of the other positions and a principal unifier `θ` of the equations. Such a
unifier counts every ground unifier once (`EquationalTheory.exists_chi_eq_indicator`). -/
theorem indicatorContract_eq_zero_or_single [Nonempty Symbol] {E : EquationalTheory Symbol ar}
    (hE : E.Regular) (h3 : E.GroundMatchingFinite) (hF : E.PropertyF k) (hc : E.CountFaithful k)
    (hfree : ∀ {s t}, E.Eqv s t → s = t) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    (¬ ∃ ρ, Solves (M.equations N) ρ) ∧ indicatorContract E k (mk M hM) N = 0 ∨
      ∃ θ : RankedSubst ar, Principal (M.equations N) θ ∧
        indicatorContract E k (mk M hM) N =
          Finsupp.single (inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ) 1 := by
  rw [indicatorContract_mk hE h3 hF hc hM hN Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  rw [EquationalTheory.solPairs_eq_sol]
  rcases EquationalTheory.exists_chi_eq_indicator hfree
      (RankedList.respectsArity_equations hM hN) (RankedList.vars_equations_subset hN) with
    ⟨hns, h⟩ | ⟨θ, hθp, -, hθ⟩
  · have h0 : E.indicatorComb k M.vars (E.Sol M.vars (M.equations N)) = 0 := by
      refine (EquationalTheory.eq_indicatorComb hc fun η => ?_).symm
      simp [h]
    rw [h0, Finsupp.mapDomain_zero]
    exact Or.inl ⟨hns, rfl⟩
  · have h1 : E.indicatorComb k M.vars (E.Sol M.vars (M.equations N)) =
        Finsupp.single (Quot.mk _ θ) 1 := by
      refine (EquationalTheory.eq_indicatorComb hc fun η => ?_).symm
      rw [EquationalTheory.chiComb_single, _root_.one_mul, EquationalTheory.chi_out hE, hθ η]
      by_cases hη : η ∈ E.Sol M.vars (M.equations N) <;> simp [hη]
    rw [h1, Finsupp.mapDomain_single]
    exact Or.inr ⟨θ, hθp, rfl⟩

/-- **Corollary 3.54(2)**, its last sentence, in part, for the indicator system of the free theory
(Paper II at main c21fa109, ALG-196): over a field of characteristic `0` and a signature with
infinitely many constants, the indicator system of the free theory contracts a ranked list along
pairs on its positions to `0` when the equations of the pairs have no solution, and otherwise to
`[Lθ]`, for the list `L` of the other positions and a principal unifier `θ` of the equations. The
free theory satisfies (A1)–(A4) (`EquationalTheory.free_conditions`) and has property (F)
(`EquationalTheory.free_propertyF`). -/
theorem free_indicatorContract_eq_zero_or_single [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    (¬ ∃ ρ, Solves (M.equations N) ρ) ∧
        indicatorContract (EquationalTheory.free Symbol ar) k (mk M hM) N = 0 ∨
      ∃ θ : RankedSubst ar, Principal (M.equations N) θ ∧
        indicatorContract (EquationalTheory.free Symbol ar) k (mk M hM) N =
          Finsupp.single (inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ) 1 := by
  have : Nonempty Symbol := ⟨hc.nonempty.some⟩
  obtain ⟨h1, hE, h3, h4⟩ := EquationalTheory.free_conditions hc
  exact indicatorContract_eq_zero_or_single hE h3 EquationalTheory.free_propertyF
    (EquationalTheory.countFaithful h1 h3 h4 k) EquationalTheory.free_eqv_iff_eq.1 hM hN

end RankedConfiguration

end Contraction
