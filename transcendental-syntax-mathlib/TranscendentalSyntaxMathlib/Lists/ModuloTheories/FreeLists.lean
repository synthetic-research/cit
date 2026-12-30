import TranscendentalSyntaxMathlib.EquationalTheories.FreeTheory
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.CompleteSets
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorSystem

/-!
# Ranked lists modulo the free theory

Paper II (Algebra) at main c21fa109 ends Corollary 3.54(2) (*Property (F) and the kinds of
unification*, ALG-196) with the free theory, whose indicator rule takes an equation to its
principal unifier, or to `0` when it has none; Theorem 3.44 (ALG-193) uses the same for (U) with
trivial groups. This module proves it for the indicator rule, and for the indicator system, which
contracts a ranked list along pairs on its positions to `Σ_θ I_N(θ) [Lθ]`, for the list `L` of the
other positions:

* in the free theory, every ground unifier factors in exactly one way through the set of one
  principal unifier (`EquationalTheory.free_factorsOnce`), so the free theory has property (F)
  (`EquationalTheory.free_propertyF`), and, over a field of characteristic `0` and a signature
  with infinitely many constants, its indicator rule takes each equation to a principal unifier,
  or `0` (`EquationalTheory.free_isIndicatorRule`);
* when equality modulo `E` is syntactic, under count-faithfulness, the contraction is `0` when
  the equations of the pairs have no solution, and otherwise `[Lθ]` for a principal unifier `θ`
  of them (`RankedConfiguration.indicatorContract_eq_zero_or_single`), which counts every ground
  unifier once (`EquationalTheory.exists_chi_eq_indicator`);
* so is the contraction of the indicator system of the free theory, over a field of
  characteristic `0` and a signature with infinitely many constants
  (`RankedConfiguration.free_indicatorContract_eq_zero_or_single`).

That this is the contraction of Proposition 3.17(2), which the library builds on the core's
`Term`, is proved in `FreeListEncoding.lean` (`RankedConfiguration.free_indicatorContract_encode`).

Uses, from the core: from `Sources/RankedTerms.lean`, `RankedTerm` with `Equation`, `Principal`
and `Solves`. From this package: from `ContractionSystems/ContractionSystem.lean`, `pairSupport`;
from `RankedLists.lean`, `RankedList` with `Ranked`, `Ranked.sdiff`, `positions`, `sdiff` and
`vars`; from `Configurations.lean`, in `RankedConfiguration`, `inst` and `mk`; from
`IndicatorCombinations.lean`, in `EquationalTheory`, `eq_indicatorComb` and `indicatorComb`; from
`IndicatorSystem.lean`, in `EquationalTheory`, `solPairs_eq_sol`, in `RankedConfiguration`,
`indicatorContract` and `indicatorContract_mk`, and, in `RankedList`, `equations`,
`indicatorContract`, `respectsArity_equations` and `vars_equations_subset`; from
`CompleteSets.lean`, in `EquationalTheory`, `FactorsOnce`, `exists_chi_eq_indicator`,
`factorsOnce_principal`, `groundMatchingFinite_of_eqv_eq`, `isIndicatorRule_eq_principal`,
`propertyF_of_principal` and `regular_of_eqv_eq`; from `Rules.lean`, `IsEquationOn`, and, in
`EquationalTheory`, `Rule` and `Rule.IsIndicatorRule`; from `EquationalTheories/Terms.lean`, in
`RankedTerm`, `vars`; from `EquationalTheories/Theories.lean`, `EquationalTheory` with `Eqv`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst`, and, in `EquationalTheory`, `Sol`; from
`EquationalTheories/Counts.lean`, in `EquationalTheory`, `CountFaithful`, `PropertyF`,
`chiComb_single`, `chi_out` and `countFaithful`; from `EquationalTheories/FreeTheory.lean`, in
`EquationalTheory`, `free`, `free_conditions`, `free_eqv_iff_eq`, `free_freshConstants` and
`free_renamingsOfEquivalent`.

From Mathlib, the main notions only: `Finsupp.single`, `Sym2` and `CharZero`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {k : Type*} [Field k] {Pos : Type v}

namespace EquationalTheory

/-- **Corollary 3.54(2), its last sentence, in part** (Paper II at main c21fa109, ALG-196): in the
free theory, every ground unifier of `S` on `V`, for `S` with its variables in `V`, factors in
exactly one way through the class of a principal unifier, a principal solution of the core. -/
theorem free_factorsOnce {V : Finset ℕ} {S : List (Equation Symbol)}
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) {θ : RankedSubst ar} (hθ : Principal S θ) :
    (free Symbol ar).FactorsOnce V S {Quot.mk _ θ} :=
  factorsOnce_principal free_eqv_iff_eq.1 hS hθ

/-- **Corollary 3.54(2), its last sentence, property (F)** (Paper II at main c21fa109, ALG-196):
over a nonempty signature, the free theory has property (F), by the set of one principal unifier
for each solvable equation. -/
theorem free_propertyF [Nonempty Symbol] : (free Symbol ar).PropertyF k :=
  propertyF_of_principal free_eqv_iff_eq.1

/-- **Corollary 3.54(2), its last sentence, the indicator rule** (Paper II at main c21fa109,
ALG-196): over a field of characteristic `0` and a signature with infinitely many constants,
every indicator rule of the free theory takes an equation `s ≐ t` on `V` to `[θ]` for each
principal unifier `θ` of it, and to `0` when it has no solution. -/
theorem free_isIndicatorRule [CharZero k] (hc : {c : Symbol | ar c = 0}.Infinite)
    {I : (free Symbol ar).Rule k} (hI : I.IsIndicatorRule) {V : Finset ℕ}
    {s t : RankedTerm Symbol} (h : IsEquationOn ar V s t) :
    (∀ θ : RankedSubst ar, Principal [(s, t)] θ → I V s t = Finsupp.single (Quot.mk _ θ) 1) ∧
      ((¬ ∃ ρ, Solves [(s, t)] ρ) → I V s t = 0) :=
  isIndicatorRule_eq_principal (free_freshConstants hc) free_renamingsOfEquivalent
    free_eqv_iff_eq.1 hI h

end EquationalTheory

namespace RankedConfiguration

variable [DecidableEq Pos]

/-- **Theorem 3.44**, (U) with trivial groups, and **Corollary 3.54(2)**, its last sentence, in
part, for the indicator system (Paper II at main c21fa109, ALG-193 and ALG-196): over a nonempty
signature, when equality modulo `E` is syntactic, as in the free theory, under
count-faithfulness, the indicator system contracts a ranked list along pairs on its positions to
`0` when the equations of the pairs have no solution, and otherwise to `[Lθ]`, for the list `L` of
the other positions and a principal unifier `θ` of the equations. Syntactic equality gives (A2),
(A3) and property (F) (`EquationalTheory.regular_of_eqv_eq`,
`EquationalTheory.groundMatchingFinite_of_eqv_eq`, `EquationalTheory.propertyF_of_principal`);
such a unifier counts every ground unifier once (`EquationalTheory.exists_chi_eq_indicator`). -/
theorem indicatorContract_eq_zero_or_single [Nonempty Symbol] {E : EquationalTheory Symbol ar}
    (hc : E.CountFaithful k) (hfree : ∀ {s t}, E.Eqv s t → s = t) {M : RankedList Symbol Pos}
    (hM : M.Ranked ar) {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    (¬ ∃ ρ, Solves (M.equations N) ρ) ∧ indicatorContract E k (mk M hM) N = 0 ∨
      ∃ θ : RankedSubst ar, Principal (M.equations N) θ ∧
        indicatorContract E k (mk M hM) N =
          Finsupp.single (inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ) 1 := by
  have hE := EquationalTheory.regular_of_eqv_eq hfree
  rw [indicatorContract_mk hE (EquationalTheory.groundMatchingFinite_of_eqv_eq hfree)
    (EquationalTheory.propertyF_of_principal hfree) hc hM hN Finset.Subset.rfl]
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
free theory satisfies (A1)–(A4) (`EquationalTheory.free_conditions`), so its indicator system is
count-faithful (`EquationalTheory.countFaithful`). -/
theorem free_indicatorContract_eq_zero_or_single [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    (¬ ∃ ρ, Solves (M.equations N) ρ) ∧
        indicatorContract (EquationalTheory.free Symbol ar) k (mk M hM) N = 0 ∨
      ∃ θ : RankedSubst ar, Principal (M.equations N) θ ∧
        indicatorContract (EquationalTheory.free Symbol ar) k (mk M hM) N =
          Finsupp.single (inst (M.sdiff (pairSupport N)) (hM.sdiff _) θ) 1 := by
  have : Nonempty Symbol := ⟨hc.nonempty.some⟩
  obtain ⟨h1, -, h3, h4⟩ := EquationalTheory.free_conditions hc
  exact indicatorContract_eq_zero_or_single (EquationalTheory.countFaithful h1 h3 h4 k)
    EquationalTheory.free_eqv_iff_eq.1 hM hN

end RankedConfiguration

end Contraction
