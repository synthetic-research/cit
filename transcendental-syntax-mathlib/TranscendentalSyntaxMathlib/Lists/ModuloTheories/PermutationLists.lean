import TranscendentalSyntaxMathlib.EquationalTheories.PermutationUnification
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorTheorem

/-!
# Ranked lists modulo a permutation theory

Paper II (Algebra) at main c21fa109, Theorem 3.44 (*Lists modulo a permutation theory*, ALG-193),
its third sentence apart from (U), and its fourth, the display, for a permutation theory over a
signature with infinitely many constants and linear contraction systems with the types of ranked
lists modulo the theory exactly (`LinearContractionSystem.OnRankedLists.Exact`), over a field of
characteristic `0` and with infinitely many positions. From (A1)–(A4)
(`EquationalTheory.permutationTheory_conditions`) and property (F)
(`EquationalTheory.permutationTheory_propertyF`), Theorem 3.42(3) gives:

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
  (C4) are among its hypotheses;
* **the display**: for a commutative `f`, one with two places whose group `G f` is all of `S_2`,
  and four distinct variables, such a contraction contracts a pair with the arguments `f(x, y)`
  and `f(u, v)`, with the list `L` of the other positions, to `[Lθ₁] + [Lθ₂] - [Lθ₁₂]` for the
  printed maps `θ₁ = {x ↦ u, y ↦ v}`, `θ₂ = {x ↦ v, y ↦ u}` and `θ₁₂ = {x ↦ u, y ↦ u, v ↦ u}`,
  substitutions of variables for variables that fix the other variables
  (`LinearContractionSystem.permutationLists_display`).
  They are composites of single substitutions (`RankedSubst.single_var_single_var_apply`,
  `RankedSubst.single_var_three_apply`), with which the display holds
  (`LinearContractionSystem.permutationLists_contract_commPair`), as for the indicator system
  (`RankedConfiguration.indicatorContract_commPair`): the ground unifiers of the pair make `x, y`
  equal to `u, v` in order or crosswise (`EquationalTheory.permutationTheory_solPairs_comm`), and
  inclusion–exclusion gives their combination (`EquationalTheory.indicatorComb_pair_or_swap`).

(U) is not here.

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `app`, `app.inj`, `subst`, `subst_app`, `subst_var`,
`var` and `var.inj`. From this package: from `ContractionSystems/ContractionSystem.lean`,
`pairSupport`, and `LinearContractionSystem` with `IsMatching`, `Local`, `Natural`, `Realised`,
`Staged`, `TypesKept`, `contract` and `isMatching_singleton`; from
`ContractionSystems/TypedSets.lean`, `pairSupport_singleton`; from `RankedLists.lean`, `RankedList`
with `Ranked`, `Ranked.sdiff`, `item`, `positions`, `sdiff`, `vars`, `vars_sdiff_subset` and
`vars_subset`, and, in `RankedItem`, `arg`; from `Configurations.lean`, `RankedConfiguration` with
`inst`, `instClass` and `mk`; from `GroundMatching.lean`, in `EquationalTheory`, `SolPairs`; from
`Unifiers.lean`, in `LinearContractionSystem`, `ContractsByUnifiers`, `DeletesRanked`,
`EliminatesRanked` and `OnRankedLists.isPair`; from `Rules.lean`, in `EquationalTheory`, `Rule` and
`Rule.IsIndicatorRule`, and, in `LinearContractionSystem`, `ContractsByRule`; from
`IndicatorCombinations.lean`, in `EquationalTheory`, `indicatorComb_pair_or_swap`; from
`IndicatorRule.lean`, in `LinearContractionSystem`, `OnRankedLists.Exact` with `toOnRankedLists`,
and `contractsByRule_of_isIndicatorRule`; from `IndicatorSystem.lean`, in `RankedConfiguration`,
`indicatorContract` and `indicatorContract_mk`, and, in `RankedList`, `indicatorContract` and
`instClass_congr`; from `IndicatorAxioms.lean`, in `RankedList`, `unifiesPairs_singleton_iff`; from
`IndicatorTheorem.lean`, in `LinearContractionSystem`, `exists_contractsByUnifiers_iff_propertyF`,
`contract_eq_indicatorContract`, `typesKept_of_contractsByUnifiers`,
`natural_of_contractsByUnifiers` and `realised_of_contractsByUnifiers`; from
`EquationalTheories/Terms.lean`, in `RankedTerm`, `mem_vars_app`, `respectsArity_app_iff` and
`respectsArity_var`; from `EquationalTheories/Theories.lean`, in `EquationalTheory`, `Eqv`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `andThen`, `andThen_apply`,
`coe_rename`, `ext`, `rename` and `respectsArity`, and, in `EquationalTheory`, `rep`; from
`EquationalTheories/Elimination.lean`, in `RankedSubst`, `single`, `single_apply_of_ne` and
`single_apply_self`; from `EquationalTheories/Counts.lean`, in `EquationalTheory`, `countFaithful`;
from `EquationalTheories/Permutations.lean`, in `EquationalTheory`, `permutationTheory` and
`permutationTheory_conditions`; from `EquationalTheories/PermutationUnification.lean`, in
`EquationalTheory`, `permutationTheory_propertyF` and `permutationTheory_eqv_comm_iff`.

From Mathlib, the main notions only: `Equiv.Perm`, `Subgroup`, `Infinite` and `CharZero`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {Symbol : Type u} {ar : Symbol → ℕ} {k : Type*} [Field k] {Pos : Type v}
  (G : ∀ f : Symbol, Subgroup (Equiv.Perm (Fin (ar f))))

namespace RankedSubst

/-- `θ₁` and `θ₂` of the display of Theorem 3.44 are the printed maps: `{x ↦ a}` followed by
`{y ↦ b}`, for `a ≠ y`, is `{x ↦ a, y ↦ b}`, which sends `x` to `a` and `y` to `b` and fixes the
other variables. -/
theorem single_var_single_var_apply {x y a b : ℕ} (hay : a ≠ y) (z : ℕ) :
    ((single x (.var a) (respectsArity_var a)).andThen (single y (.var b) (respectsArity_var b)) :
        RankedSubst ar) z =
      if z = x then .var a else if z = y then .var b else (.var z : RankedTerm Symbol) := by
  rw [andThen_apply]
  split_ifs with hzx hzy
  · subst hzx
    rw [single_apply_self, subst_var, single_apply_of_ne _ hay]
  · subst hzy
    rw [single_apply_of_ne _ hzx, subst_var, single_apply_self]
  · rw [single_apply_of_ne _ hzx, subst_var, single_apply_of_ne _ hzy]

/-- `θ₁₂` of the display of Theorem 3.44 is the printed map: `{x ↦ u}` followed by `{y ↦ u}` and
`{v ↦ u}`, for `u` other than `y` and `v`, is `{x ↦ u, y ↦ u, v ↦ u}`, which sends `x`, `y` and
`v` to `u` and fixes the other variables. -/
theorem single_var_three_apply {x y v u : ℕ} (huy : u ≠ y) (huv : u ≠ v) (z : ℕ) :
    ((single x (.var u) (respectsArity_var u)).andThen
        ((single y (.var u) (respectsArity_var u)).andThen
          (single v (.var u) (respectsArity_var u))) : RankedSubst ar) z =
      if z = x ∨ z = y ∨ z = v then .var u else (.var z : RankedTerm Symbol) := by
  rw [andThen_apply]
  by_cases hzx : z = x
  · subst hzx
    rw [single_apply_self, subst_var, andThen_apply, single_apply_of_ne _ huy, subst_var,
      single_apply_of_ne _ huv]
    simp
  · rw [single_apply_of_ne _ hzx, subst_var, andThen_apply]
    by_cases hzy : z = y
    · subst hzy
      rw [single_apply_self, subst_var, single_apply_of_ne _ huv]
      simp
    · rw [single_apply_of_ne _ hzy, subst_var]
      by_cases hzv : z = v
      · subst hzv
        rw [single_apply_self]
        simp
      · rw [single_apply_of_ne _ hzv]
        simp [hzx, hzy, hzv]

end RankedSubst

namespace EquationalTheory

/-- At a commutative symbol, the ground unifiers on `V` of the pair of `f(x, y)` and `f(u, v)` are
the ground substitutions that make `x, y` equal to `u, v` in order or crosswise
(`permutationTheory_eqv_comm_iff`). -/
theorem permutationTheory_solPairs_comm {f : Symbol} (hf : ar f = 2) (hG : G f = ⊤)
    {M : RankedList Symbol Pos} {p q : Pos} {τ τ' : Option (Sign × Symbol)} {x y u v : ℕ}
    (hip : M.item p = ⟨τ, .app f [.var x, .var y]⟩)
    (hiq : M.item q = ⟨τ', .app f [.var u, .var v]⟩) (V : Finset ℕ) :
    (permutationTheory G).SolPairs V M {s(p, q)} =
      {η | ((permutationTheory G).Eqv ((permutationTheory G).rep η x)
            ((permutationTheory G).rep η u) ∧
          (permutationTheory G).Eqv ((permutationTheory G).rep η y)
            ((permutationTheory G).rep η v)) ∨
        ((permutationTheory G).Eqv ((permutationTheory G).rep η x)
            ((permutationTheory G).rep η v) ∧
          (permutationTheory G).Eqv ((permutationTheory G).rep η y)
            ((permutationTheory G).rep η u))} := by
  ext η
  refine RankedList.unifiesPairs_singleton_iff.trans ?_
  rw [hip, hiq]
  show (permutationTheory G).Eqv (subst ((permutationTheory G).rep η) (.app f [.var x, .var y]))
      (subst ((permutationTheory G).rep η) (.app f [.var u, .var v])) ↔ _
  rw [subst_app, subst_app]
  simp only [List.map_cons, List.map_nil, subst_var]
  refine permutationTheory_eqv_comm_iff G hf hG (respectsArity_app_iff.2 ⟨by simp [hf], ?_⟩)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ((permutationTheory G).rep η).respectsArity _

end EquationalTheory

namespace RankedConfiguration

variable [DecidableEq Pos]

/-- **Theorem 3.44**, the display, for the indicator system (Paper II at main c21fa109, ALG-193):
over a field of characteristic `0`, for a permutation theory over a signature with infinitely
many constants, a commutative `f` and four distinct variables, the indicator contraction of a
pair with the arguments `f(x, y)` and `f(u, v)`, with the list `L` of the other positions, is
`[Lθ₁] + [Lθ₂] - [Lθ₁₂]` (`EquationalTheory.indicatorComb_pair_or_swap`). Here `θ₁`, `θ₂` and
`θ₁₂` are composites of single substitutions, which `RankedSubst.single_var_single_var_apply`
and `RankedSubst.single_var_three_apply` prove equal to the printed maps. -/
theorem indicatorContract_commPair [CharZero k] (hc : {c : Symbol | ar c = 0}.Infinite)
    {f : Symbol} (hf : ar f = 2) (hG : G f = ⊤) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {p q : Pos} {s : Sign} {a : Symbol} {x y u v : ℕ} (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hip : M.item p = ⟨some (s, a), .app f [.var x, .var y]⟩)
    (hiq : M.item q = ⟨some (s.flip, a), .app f [.var u, .var v]⟩) :
    indicatorContract (EquationalTheory.permutationTheory G) k (mk M hM) {s(p, q)} =
      Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
            (RankedSubst.single y (.var v) (respectsArity_var v)))) 1 +
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var v) (respectsArity_var v)).andThen
            (RankedSubst.single y (.var u) (respectsArity_var u)))) 1 -
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
            ((RankedSubst.single y (.var u) (respectsArity_var u)).andThen
              (RankedSubst.single v (.var u) (respectsArity_var u))))) 1 := by
  obtain ⟨h1, hE, h3, h4E⟩ := EquationalTheory.permutationTheory_conditions G hc
  have hF := EquationalTheory.permutationTheory_propertyF G k
  have hcf := EquationalTheory.countFaithful h1 h3 h4E k
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  rw [indicatorContract_mk hE h3 hF hcf hM hpos (V := M.vars) Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  have hxV : x ∈ M.vars := RankedList.vars_subset hp (by rw [hip]; simp [mem_vars_app])
  have hyV : y ∈ M.vars := RankedList.vars_subset hp (by rw [hip]; simp [mem_vars_app])
  have huV : u ∈ M.vars := RankedList.vars_subset hq (by rw [hiq]; simp [mem_vars_app])
  have hvV : v ∈ M.vars := RankedList.vars_subset hq (by rw [hiq]; simp [mem_vars_app])
  rw [EquationalTheory.permutationTheory_solPairs_comm G hf hG hip hiq,
    EquationalTheory.indicatorComb_pair_or_swap hE hcf hxV hyV huV hvV hxy hxu hxv hyu hyv huv,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hcls : ∀ θ : RankedSubst ar,
      (instClass (M.sdiff (pairSupport {s(p, q)})) (hM.sdiff _)
        ((M.vars_sdiff_subset _).trans Finset.Subset.rfl) (Quot.mk _ θ) :
          RankedConfiguration (EquationalTheory.permutationTheory G) Pos) =
        inst (M.sdiff {p, q}) (hM.sdiff _) θ := fun θ =>
    RankedList.instClass_congr
      (congrArg M.sdiff (by rw [pairSupport_singleton, Sym2.toFinset_mk_eq])) _ (hM.sdiff _) _
      (M.vars_sdiff_subset _) (Quot.mk _ θ)
  rw [hcls, hcls, hcls]

end RankedConfiguration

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

/-- **Theorem 3.44**, the display (Paper II at main c21fa109, ALG-193): under the same
hypotheses, for a commutative `f` and four distinct variables, every such contraction contracts
a pair with the arguments `f(x, y)` and `f(u, v)`, with the list `L` of the other positions, to
`[Lθ₁] + [Lθ₂] - [Lθ₁₂]`, as the indicator system does
(`RankedConfiguration.indicatorContract_commPair`). Here `θ₁`, `θ₂` and `θ₁₂` are composites of
single substitutions, which `RankedSubst.single_var_single_var_apply` and
`RankedSubst.single_var_three_apply` prove equal to the printed maps, as `permutationLists_display`
states. -/
theorem permutationLists_contract_commPair [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {f : Symbol} (hf : ar f = 2) (hG : G f = ⊤)
    {M : RankedList Symbol Pos} (hM : M.Ranked ar) {p q : Pos} {s : Sign} {a : Symbol}
    {x y u v : ℕ} (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (huv : u ≠ v) (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hip : M.item p = ⟨some (s, a), .app f [.var x, .var y]⟩)
    (hiq : M.item q = ⟨some (s.flip, a), .app f [.var u, .var v]⟩) :
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
            (RankedSubst.single y (.var v) (respectsArity_var v)))) 1 +
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var v) (respectsArity_var v)).andThen
            (RankedSubst.single y (.var u) (respectsArity_var u)))) 1 -
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
            ((RankedSubst.single y (.var u) (respectsArity_var u)).andThen
              (RankedSubst.single v (.var u) (respectsArity_var u))))) 1 := by
  have hpq : p ≠ q := fun h => hxu (by
    subst h
    exact RankedTerm.var.inj (List.head_eq_of_cons_eq
      (RankedTerm.app.inj (congrArg RankedItem.arg (hip.symm.trans hiq))).2))
  have hP := hK.toOnRankedLists.isPair (hM := hM) hp hq hpq (by rw [hip]) (by rw [hiq])
  rw [permutationLists_contract_eq_indicator hc hK hU h3 h4 hH1 hH2 (K.isMatching_singleton hP)]
  exact RankedConfiguration.indicatorContract_commPair G hc hf hG hM hxy hxu hxv hyu hyv huv hp hq
    hip hiq

/-- **Theorem 3.44**, the display with the printed maps (Paper II at main c21fa109, ALG-193):
under the same hypotheses, for a commutative `f` and four distinct variables, every such
contraction contracts a pair with the arguments `f(x, y)` and `f(u, v)`, with the list `L` of the
other positions, to `[Lθ₁] + [Lθ₂] - [Lθ₁₂]` for `θ₁ = {x ↦ u, y ↦ v}`, `θ₂ = {x ↦ v, y ↦ u}`
and `θ₁₂ = {x ↦ u, y ↦ u, v ↦ u}`, substitutions of variables for variables that fix the other
variables. They are the composites of `permutationLists_contract_commPair`
(`RankedSubst.single_var_single_var_apply`, `RankedSubst.single_var_three_apply`). -/
theorem permutationLists_display [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {f : Symbol} (hf : ar f = 2) (hG : G f = ⊤)
    {M : RankedList Symbol Pos} (hM : M.Ranked ar) {p q : Pos} {s : Sign} {a : Symbol}
    {x y u v : ℕ} (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (huv : u ≠ v) (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hip : M.item p = ⟨some (s, a), .app f [.var x, .var y]⟩)
    (hiq : M.item q = ⟨some (s.flip, a), .app f [.var u, .var v]⟩) :
    K.contract (RankedConfiguration.mk M hM) {s(p, q)} =
      Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          (RankedSubst.rename fun z => if z = x then u else if z = y then v else z)) 1 +
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          (RankedSubst.rename fun z => if z = x then v else if z = y then u else z)) 1 -
        Finsupp.single (inst (M.sdiff {p, q}) (hM.sdiff _)
          (RankedSubst.rename fun z => if z = x ∨ z = y ∨ z = v then u else z)) 1 := by
  have h₁ : ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
      (RankedSubst.single y (.var v) (respectsArity_var v)) : RankedSubst ar) =
      RankedSubst.rename fun z => if z = x then u else if z = y then v else z :=
    RankedSubst.ext fun z => by
      rw [RankedSubst.single_var_single_var_apply hyu.symm]
      simp only [RankedSubst.coe_rename]
      split_ifs <;> rfl
  have h₂ : ((RankedSubst.single x (.var v) (respectsArity_var v)).andThen
      (RankedSubst.single y (.var u) (respectsArity_var u)) : RankedSubst ar) =
      RankedSubst.rename fun z => if z = x then v else if z = y then u else z :=
    RankedSubst.ext fun z => by
      rw [RankedSubst.single_var_single_var_apply hyv.symm]
      simp only [RankedSubst.coe_rename]
      split_ifs <;> rfl
  have h₁₂ : ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
      ((RankedSubst.single y (.var u) (respectsArity_var u)).andThen
        (RankedSubst.single v (.var u) (respectsArity_var u))) : RankedSubst ar) =
      RankedSubst.rename fun z => if z = x ∨ z = y ∨ z = v then u else z :=
    RankedSubst.ext fun z => by
      rw [RankedSubst.single_var_three_apply hyu.symm huv]
      simp only [RankedSubst.coe_rename]
      split_ifs <;> rfl
  rw [← h₁, ← h₂, ← h₁₂]
  exact permutationLists_contract_commPair hc hK hU h3 h4 hH1 hH2 hf hG hM hxy hxu hxv hyu hyv huv
    hp hq hip hiq

end LinearContractionSystem

end Contraction
