import TranscendentalSyntaxMathlib.EquationalTheories.PermutationUnification
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.CompleteSets
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.IndicatorTheorem

/-!
# Ranked lists modulo a permutation theory

Paper II (Algebra) at main c21fa109, Theorem 3.44 (*Lists modulo a permutation theory*, ALG-193),
its third sentence, (U) included, and its fourth, the display, for a permutation theory over a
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
* **(U)**: it is unitary, every contraction along a matching `0` or one configuration, exactly
  when every group `G f` is trivial (`LinearContractionSystem.permutationLists_unitary_iff`).
  With trivial groups, equality is syntactic (`EquationalTheory.permutationTheory_eqv_iff_eq`),
  a principal unifier counts every ground unifier once
  (`EquationalTheory.chi_eq_indicator_of_principal`), and the indicator system contracts to
  `0` or one configuration (`RankedConfiguration.indicatorContract_eq_zero_or_single`). With
  `π ≠ 1` in `G f`, on the list
  `[a⁺(f(x₁, …, x_{ar f})), a⁻(f(y₁, …, y_{ar f})), x₁, …, x_{ar f}, y₁, …, y_{ar f}]`
  (`RankedList.exists_unitarityWitness`), it contracts the pair to neither
  (`RankedConfiguration.indicatorContract_ne_of_ne_one`): one configuration would be the class
  of one unifier, and the ground unifiers of the identity and of `π`, with distinct fresh
  constants, would both factor through it. Paper II reads this off the signed sum of
  principal unifiers instead;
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

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `flip`, `neg` and `pos`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `RespectsArity`, `app`, `app.inj`, `subst`,
`subst_app`, `subst_var`, `var` and `var.inj`. From this package: from
`ContractionSystems/ContractionSystem.lean`, `pairSupport`, and `LinearContractionSystem` with
`IsMatching`, `Local`, `Natural`, `Realised`, `Staged`, `TypesKept`, `Unitary`, `contract` and
`isMatching_singleton`; from `ContractionSystems/TypedSets.lean`, `pairSupport_singleton`, and, in
`IsMatchingOf`, `pairSupport_subset`; from `RankedLists.lean`, `RankedList` with `Ranked`,
`Ranked.sdiff`, `item`, `mem_vars`, `positions`, `sdiff`, `vars`, `vars_sdiff_subset` and
`vars_subset`, and `RankedItem` with `arg` and `head`; from `Configurations.lean`,
`RankedConfiguration` with `ind`, `inst`, `instClass`, `mk` and `positions_mk`; from
`GroundMatching.lean`, in `EquationalTheory`, `SolPairs`; from `Unifiers.lean`, in
`EquationalTheory`, `UnifiesPairs`, and, in `LinearContractionSystem`, `ContractsByUnifiers`,
`DeletesRanked`, `EliminatesRanked`, `OnRankedLists.isPair` and `OnRankedLists.positions_eq`; from
`Rules.lean`, in `EquationalTheory`, `Rule` and `Rule.IsIndicatorRule`, and, in
`LinearContractionSystem`, `ContractsByRule`; from `IndicatorCombinations.lean`, in
`EquationalTheory`, `chiComb_indicatorComb`, `eq_indicatorComb`, `indicatorComb`,
`indicatorComb_pair_or_swap` and `propertyFList`; from `IndicatorRule.lean`, `instClass_injective`,
and, in `LinearContractionSystem`, `OnRankedLists.Exact` with `toOnRankedLists`, and
`contractsByRule_of_isIndicatorRule`; from `IndicatorSystem.lean`, in `EquationalTheory`,
`exists_chiComb_solPairs` and `solPairs_eq_sol`, in `RankedConfiguration`, `indicatorContract` and
`indicatorContract_mk`, and, in `RankedList`, `equations`, `indicatorContract`, `instClass_congr`,
`respectsArity_equations`, `unifies_equations_iff` and `vars_equations_subset`; from
`IndicatorAxioms.lean`, in `RankedList`, `unifiesPairs_singleton_iff`; from `IndicatorTheorem.lean`,
in `LinearContractionSystem`, `exists_contractsByUnifiers_iff_propertyF`,
`contract_eq_indicatorContract`, `typesKept_of_contractsByUnifiers`,
`natural_of_contractsByUnifiers` and `realised_of_contractsByUnifiers`; from `CompleteSets.lean`, in
`EquationalTheory`, `exists_chi_eq_indicator`; from `EquationalTheories/Terms.lean`, in
`RankedTerm`, `mem_vars_app`, `respectsArity_app_iff`, `respectsArity_var`, `vars` and `vars_var`;
from `EquationalTheories/Theories.lean`, `EquationalTheory` with `Eqv`, `Eqv.symm`, `Eqv.trans`,
`Regular` and `eqv_subst`; from `EquationalTheories/Substitutions.lean`, `RankedSubst` with
`andThen`, `andThen_apply`, `coe_rename`, `ext`, `rename` and `respectsArity`, and, in
`EquationalTheory`, `Ground`, `GroundMatchingFinite`, `Sol`, `eqv_rep_rep_iff`, `groundMk` and
`rep`; from `EquationalTheories/Elimination.lean`, in `RankedSubst`, `single`, `single_apply_of_ne`
and `single_apply_self`; from `EquationalTheories/Counts.lean`, in `EquationalTheory`,
`CountFaithful`, `PropertyF`, `chi`, `chiComb`, `chiComb_single`, `chi_out`, `countFaithful`,
`exists_factorises_of_chi_ne_zero` and `exists_freshConstants`; from
`EquationalTheories/Permutations.lean`, in `EquationalTheory`, `permutationTheory`,
`permutationTheory_conditions`, `permutationTheory_eq_of_eqv_const` and
`permutationTheory_eqv_iff_eq`; from `EquationalTheories/PermutationUnification.lean`, in
`EquationalTheory`, `permutationTheory_propertyF`, `permutationTheory_eqv_comm_iff` and
`permutationTheory_eqv_subst_ofFn_iff`.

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

/-- **Theorem 3.44**, (U) with trivial groups, for the indicator system (Paper II at main c21fa109,
ALG-193): over a nonempty signature, when equality modulo `E` is syntactic, as for a permutation
theory with trivial groups, under (A2), (A3), property (F) and count-faithfulness, the indicator
system contracts a ranked list along pairs on its positions to `0` or to one configuration. A
solvable list of equations has a principal unifier, whose count is the indicator function of the
ground unifiers (`EquationalTheory.exists_chi_eq_indicator`). -/
theorem indicatorContract_eq_zero_or_single [Nonempty Symbol] {E : EquationalTheory Symbol ar}
    (hE : E.Regular) (h3 : E.GroundMatchingFinite) (hF : E.PropertyF k) (hc : E.CountFaithful k)
    (hfree : ∀ {s t}, E.Eqv s t → s = t) {M : RankedList Symbol Pos} (hM : M.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : pairSupport N ⊆ M.positions) :
    indicatorContract E k (mk M hM) N = 0 ∨
      ∃ D, indicatorContract E k (mk M hM) N = Finsupp.single D 1 := by
  rw [indicatorContract_mk hE h3 hF hc hM hN Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  rw [EquationalTheory.solPairs_eq_sol]
  rcases EquationalTheory.exists_chi_eq_indicator hfree
      (RankedList.respectsArity_equations hM hN) (RankedList.vars_equations_subset hN) with
    h | ⟨θ, -, hθ⟩
  · have h0 : E.indicatorComb k M.vars (E.Sol M.vars (M.equations N)) = 0 := by
      refine (EquationalTheory.eq_indicatorComb hc fun η => ?_).symm
      simp [h]
    rw [h0, Finsupp.mapDomain_zero]
    exact Or.inl rfl
  · have h1 : E.indicatorComb k M.vars (E.Sol M.vars (M.equations N)) =
        Finsupp.single (Quot.mk _ θ) 1 := by
      refine (EquationalTheory.eq_indicatorComb hc fun η => ?_).symm
      rw [EquationalTheory.chiComb_single, _root_.one_mul, EquationalTheory.chi_out hE, hθ η]
      by_cases hη : η ∈ E.Sol M.vars (M.equations N) <;> simp [hη]
    rw [h1, Finsupp.mapDomain_single]
    exact Or.inr ⟨_, rfl⟩

/-- **Theorem 3.44**, (U) fails with a nontrivial group, for the indicator system (Paper II at main
c21fa109, ALG-193): for a count-faithful permutation theory over a signature with infinitely many
constants and `π ≠ 1` in `G f`, the indicator system contracts a pair of positions with the terms
`f(x₁, …, x_{ar f})` and `f(y₁, …, y_{ar f})`, for the variables `i` and `ar f + i` with
`i : Fin (ar f)`, where every variable of the list stands alone at a position outside the pair, to
neither `0` nor one configuration. One configuration would be the class of a unifier `θ` whose count
is the indicator function of the ground unifiers (`EquationalTheory.propertyFList`); `θ` makes every
`x_i` equal to `y_{σ(i)}` for one `σ` in `G f`
(`EquationalTheory.permutationTheory_eqv_subst_ofFn_iff`), and the ground unifiers of the identity
and of `π`, with distinct fresh constants, both factor through it, so `σ = 1` and `σ = π`. -/
theorem indicatorContract_ne_of_ne_one (hc : {c : Symbol | ar c = 0}.Infinite)
    (hcf : (EquationalTheory.permutationTheory G).CountFaithful k)
    {f : Symbol} {π : Equiv.Perm (Fin (ar f))} (hπ : π ∈ G f) (hπ1 : π ≠ 1)
    {M : RankedList Symbol Pos} (hM : M.Ranked ar) {p q : Pos} {τ τ' : Option (Sign × Symbol)}
    (hp : p ∈ M.positions) (hq : q ∈ M.positions)
    (hip : M.item p = ⟨τ, .app f (List.ofFn fun i : Fin (ar f) => .var i)⟩)
    (hiq : M.item q = ⟨τ', .app f (List.ofFn fun i : Fin (ar f) => .var (ar f + i))⟩)
    {r : ℕ → Pos}
    (hr : ∀ x ∈ M.vars, r x ∈ (M.sdiff {p, q}).positions ∧ (M.item (r x)).arg = .var x) :
    indicatorContract (EquationalTheory.permutationTheory G) k (mk M hM) {s(p, q)} ≠ 0 ∧
      ∀ D, indicatorContract (EquationalTheory.permutationTheory G) k (mk M hM) {s(p, q)} ≠
        Finsupp.single D 1 := by
  classical
  obtain ⟨h1, hE, h3, -⟩ := EquationalTheory.permutationTheory_conditions G hc
  have hF := EquationalTheory.permutationTheory_propertyF G k
  have hpq2 : ({p, q} : Finset Pos) = pairSupport {s(p, q)} := by
    rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
  have hpos : pairSupport {s(p, q)} ⊆ M.positions := by
    rw [← hpq2]
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  have hinj := instClass_injective (E := EquationalTheory.permutationTheory G)
    (hM.sdiff (pairSupport {s(p, q)})) ((M.vars_sdiff_subset _).trans Finset.Subset.rfl)
    (r := r) fun x hx => by
      rw [← hpq2]
      exact hr x hx
  have hxV : ∀ i : Fin (ar f), (i : ℕ) ∈ M.vars := fun i => RankedList.vars_subset hp (by
    rw [hip]
    exact mem_vars_app.2 ⟨.var i, List.mem_ofFn.2 ⟨i, rfl⟩, by simp⟩)
  have hyV : ∀ i : Fin (ar f), ar f + (i : ℕ) ∈ M.vars := fun i => RankedList.vars_subset hq (by
    rw [hiq]
    exact mem_vars_app.2 ⟨.var (ar f + i), List.mem_ofFn.2 ⟨i, rfl⟩, by simp⟩)
  obtain ⟨kc, hkc, hkc0⟩ := EquationalTheory.exists_freshConstants h1 (F := ∅) Set.finite_empty
  have hgr : ∀ m, RespectsArity ar (.app (kc m) [] : RankedTerm Symbol) := fun m =>
    respectsArity_app_iff.2 ⟨by simp [(hkc0 m).1.1], by simp⟩
  have hgv : ∀ m, RankedTerm.vars (.app (kc m) [] : RankedTerm Symbol) = ∅ := fun m =>
    Finset.eq_empty_of_forall_notMem fun z hz => by simpa using mem_vars_app.1 hz
  let gc : ℕ → (EquationalTheory.permutationTheory G).Ground := fun m =>
    (EquationalTheory.permutationTheory G).groundMk (.app (kc m) []) (hgr m) (hgv m)
  have hgc : ∀ a b, gc a = gc b → a = b := fun a b h => hkc
    (EquationalTheory.permutationTheory_eq_of_eqv_const G (hkc0 a).1.1 (Quotient.exact h))
  have hfn : Function.Injective (fun j : Fin (ar f) => ar f + (j : ℕ)) := fun a b h =>
    Fin.ext (by simpa using h)
  let idx : Equiv.Perm (Fin (ar f)) → ℕ → ℕ := fun σ =>
    Function.extend (fun j : Fin (ar f) => ar f + (j : ℕ)) (fun j => ((σ⁻¹ j : Fin (ar f)) : ℕ)) id
  have hidx1 : ∀ σ (i : Fin (ar f)), idx σ i = i := fun σ i =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => by
      have hj' : ar f + (j : ℕ) = i := hj
      have := i.isLt
      omega
  have hidx2 : ∀ σ (j : Fin (ar f)), idx σ (ar f + j) = σ⁻¹ j := fun σ j =>
    hfn.extend_apply _ _ j
  let η : Equiv.Perm (Fin (ar f)) → M.vars → (EquationalTheory.permutationTheory G).Ground :=
    fun σ z => gc (idx σ z)
  have hsol : ∀ σ ∈ G f,
      η σ ∈ (EquationalTheory.permutationTheory G).SolPairs M.vars M {s(p, q)} := by
    intro σ hσ
    refine RankedList.unifiesPairs_singleton_iff.2 ?_
    rw [hip, hiq]
    refine (EquationalTheory.permutationTheory_eqv_subst_ofFn_iff G (fun i => (i : ℕ))
      (fun i => ar f + i) fun _ =>
        ((EquationalTheory.permutationTheory G).rep (η σ)).respectsArity _).2
      ⟨σ, hσ, fun i => (EquationalTheory.eqv_rep_rep_iff (η σ) (η σ) (hxV i) (hyV (σ i))).2 ?_⟩
    simp only [η, hidx1, hidx2, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hfac : ∀ θ : RankedSubst ar,
      (EquationalTheory.permutationTheory G).UnifiesPairs M {s(p, q)} θ →
      ∃ σ₀ ∈ G f, ∀ ρ, (EquationalTheory.permutationTheory G).chi M.vars θ ρ ≠ 0 →
        ∀ i : Fin (ar f), ρ ⟨i, hxV i⟩ = ρ ⟨ar f + σ₀ i, hyV (σ₀ i)⟩ := by
    intro θ hθ
    have h := RankedList.unifiesPairs_singleton_iff.1 hθ
    rw [hip, hiq] at h
    obtain ⟨σ₀, hσ₀, hσ₀'⟩ := (EquationalTheory.permutationTheory_eqv_subst_ofFn_iff G
      (fun i => (i : ℕ)) (fun i => ar f + i) fun _ => θ.respectsArity _).1 h
    refine ⟨σ₀, hσ₀, fun ρ hρ i => ?_⟩
    obtain ⟨γ, hγ⟩ := EquationalTheory.exists_factorises_of_chi_ne_zero hρ
    exact (EquationalTheory.eqv_rep_rep_iff ρ ρ (hxV i) (hyV (σ₀ i))).1
      ((hγ _ (hxV i)).symm.trans ((EquationalTheory.eqv_subst (hσ₀' i)
        ((EquationalTheory.permutationTheory G).rep γ).respectsArity).trans (hγ _ (hyV (σ₀ i)))))
  have hη1 := hsol 1 (one_mem _)
  have hηπ := hsol π hπ
  obtain ⟨R, hR⟩ : ∃ R, (EquationalTheory.permutationTheory G).indicatorComb k M.vars
      ((EquationalTheory.permutationTheory G).SolPairs M.vars M {s(p, q)}) = R := ⟨_, rfl⟩
  have hcount : ∀ ρ, (EquationalTheory.permutationTheory G).chiComb k M.vars R ρ =
      ((EquationalTheory.permutationTheory G).SolPairs M.vars M {s(p, q)}).indicator 1 ρ := by
    rw [← hR]
    exact EquationalTheory.chiComb_indicatorComb
      (EquationalTheory.exists_chiComb_solPairs hE h3 hF hM Finset.Subset.rfl hpos)
  have hRne : R ≠ 0 := fun h0 => by
    have := hcount (η 1)
    rw [h0, map_zero, Pi.zero_apply, Set.indicator_of_mem hη1, Pi.one_apply] at this
    exact zero_ne_one this
  have hRsingle : ∀ c, R ≠ Finsupp.single c 1 := fun c hc' => by
    obtain ⟨RF, hunif, hRF⟩ := EquationalTheory.propertyFList hE h3 hF _
      (RankedList.respectsArity_equations hM hpos) M.vars (RankedList.vars_equations_subset hpos)
    have hRF' : RF = R := by
      rw [← hR]
      exact EquationalTheory.eq_indicatorComb hcf fun ρ => by
        rw [hRF ρ, EquationalTheory.solPairs_eq_sol]
    have hcRF : c ∈ RF.support := by
      rw [hRF', hc']
      exact (Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩
    obtain ⟨θ, rfl, hθ⟩ := hunif _ hcRF
    obtain ⟨σ₀, -, hσ₀'⟩ := hfac θ (RankedList.unifies_equations_iff.1 hθ)
    have hχ : ∀ ρ ∈ (EquationalTheory.permutationTheory G).SolPairs M.vars M {s(p, q)},
        (EquationalTheory.permutationTheory G).chi M.vars θ ρ ≠ 0 := fun ρ hρ h0 => by
      have := hcount ρ
      rw [hc', EquationalTheory.chiComb_single, _root_.one_mul, EquationalTheory.chi_out hE, h0,
        Nat.cast_zero, Set.indicator_of_mem hρ, Pi.one_apply] at this
      exact zero_ne_one this
    apply hπ1
    refine Equiv.ext fun i => ?_
    have e1 := hσ₀' (η 1) (hχ _ hη1) i
    have eπ := hσ₀' (η π) (hχ _ hηπ) i
    simp only [η, hidx1, hidx2] at e1 eπ
    have h1' : σ₀ i = i := Fin.ext (by simpa using (hgc _ _ e1).symm)
    have hπ' : σ₀ i = π i := Equiv.Perm.inv_eq_iff_eq.1 (Fin.ext (hgc _ _ eπ).symm)
    rw [Equiv.Perm.one_apply, ← hπ', h1']
  rw [indicatorContract_mk hE h3 hF hcf hM hpos Finset.Subset.rfl]
  unfold RankedList.indicatorContract
  rw [hR]
  refine ⟨fun h => hRne (Finsupp.mapDomain_injective hinj (by rw [h, Finsupp.mapDomain_zero])),
    fun D h => ?_⟩
  have hD : D ∈ (Finsupp.single D (1 : k)).support :=
    (Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩
  rw [← h] at hD
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
  exact hRsingle c (Finsupp.mapDomain_injective hinj (by rw [h, Finsupp.mapDomain_single]))

end RankedConfiguration

namespace RankedList

/-- The list of the proof of (U) in Theorem 3.44 (Paper II at main c21fa109, ALG-193), with
infinitely many positions: `a⁺(f(x₁, …, x_{ar f}))`, `a⁻(f(y₁, …, y_{ar f}))` and the plain terms
`x₁, …, x_{ar f}, y₁, …, y_{ar f}`, for the variables `i` and `ar f + i` with `i : Fin (ar f)`. It
is ranked, and every variable stands alone at a position other than the two of the pair. -/
theorem exists_unitarityWitness [DecidableEq Pos] [Infinite Pos] (f a : Symbol) :
    ∃ (M : RankedList Symbol Pos) (_ : M.Ranked ar) (p q : Pos) (r : ℕ → Pos),
      p ∈ M.positions ∧ q ∈ M.positions ∧ p ≠ q ∧
      M.item p = ⟨some (.pos, a), .app f (List.ofFn fun i : Fin (ar f) => .var i)⟩ ∧
      M.item q = ⟨some (.neg, a), .app f (List.ofFn fun i : Fin (ar f) => .var (ar f + i))⟩ ∧
      ∀ x ∈ M.vars, r x ∈ (M.sdiff {p, q}).positions ∧ (M.item (r x)).arg = .var x := by
  let e := Infinite.natEmbedding Pos
  let itemN : ℕ → RankedItem Symbol := fun m =>
    match m with
    | 0 => ⟨some (.pos, a), .app f (List.ofFn fun i : Fin (ar f) => .var i)⟩
    | 1 => ⟨some (.neg, a), .app f (List.ofFn fun i : Fin (ar f) => .var (ar f + i))⟩
    | m + 2 => ⟨none, .var m⟩
  let M : RankedList Symbol Pos :=
    ⟨(Finset.range (ar f + ar f + 2)).map e, fun o => itemN (Function.invFun e o)⟩
  have hit : ∀ m, M.item (e m) = itemN m := fun m =>
    congrArg itemN (Function.leftInverse_invFun e.injective m)
  have h0 : M.item (e 0) = ⟨some (.pos, a), .app f (List.ofFn fun i : Fin (ar f) => .var i)⟩ :=
    hit 0
  have h1 : M.item (e 1) =
      ⟨some (.neg, a), .app f (List.ofFn fun i : Fin (ar f) => .var (ar f + i))⟩ := hit 1
  have h2 : ∀ m, M.item (e (m + 2)) = ⟨none, .var m⟩ := fun m => hit (m + 2)
  have hmem : ∀ m, e m ∈ M.positions ↔ m < ar f + ar f + 2 := fun m => by
    simp [M]
  have hM : M.Ranked ar := by
    intro o ho
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 ho
    match m with
    | 0 =>
      rw [h0]
      exact respectsArity_app_iff.2 ⟨by simp, by simp⟩
    | 1 =>
      rw [h1]
      exact respectsArity_app_iff.2 ⟨by simp, by simp⟩
    | m + 2 =>
      rw [h2]
      exact respectsArity_var m
  have hvars : ∀ x ∈ M.vars, x < ar f + ar f := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := RankedList.mem_vars.1 hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ho
    rw [Finset.mem_range] at hm
    rcases m with _ | _ | m
    · have hxo' : x ∈ RankedTerm.vars (M.item (e 0)).arg := hxo
      rw [h0] at hxo'
      obtain ⟨t, ht, hxt⟩ := mem_vars_app.1 hxo'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      rw [vars_var, Finset.mem_singleton] at hxt
      have := i.isLt
      omega
    · have hxo' : x ∈ RankedTerm.vars (M.item (e 1)).arg := hxo
      rw [h1] at hxo'
      obtain ⟨t, ht, hxt⟩ := mem_vars_app.1 hxo'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      rw [vars_var, Finset.mem_singleton] at hxt
      have := i.isLt
      omega
    · have hxo' : x ∈ RankedTerm.vars (M.item (e (m + 2))).arg := hxo
      rw [h2] at hxo'
      have hxo'' : x ∈ RankedTerm.vars (.var m : RankedTerm Symbol) := hxo'
      rw [vars_var, Finset.mem_singleton] at hxo''
      omega
  refine ⟨M, hM, e 0, e 1, fun x => e (x + 2), (hmem 0).2 (by omega), (hmem 1).2 (by omega),
    fun h => absurd (e.injective h) (by omega), h0, h1, fun x hx => ⟨?_, ?_⟩⟩
  · refine Finset.mem_sdiff.2 ⟨(hmem (x + 2)).2 (by have := hvars x hx; omega), ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := e.injective h
      omega
    · have := e.injective h
      omega
  · exact congrArg RankedItem.arg (h2 x)

end RankedList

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

/-- **Theorem 3.44**, (U) (Paper II at main c21fa109, ALG-193): over a field of characteristic `0`,
with infinitely many positions, for a permutation theory over a signature with infinitely many
constants, every contraction by unifiers with (C3), (C4), (H1) and (H2), with the types of ranked
lists exactly, is unitary, every contraction along a matching `0` or one configuration, exactly when
every group `G f` is trivial. It is the indicator system's
(`permutationLists_contract_eq_indicator`): with trivial groups, equality is syntactic
(`EquationalTheory.permutationTheory_eqv_iff_eq`), and the indicator system contracts to `0` or one
configuration (`RankedConfiguration.indicatorContract_eq_zero_or_single`); with `π ≠ 1` in `G f`, it
contracts the pair of the list of `RankedList.exists_unitarityWitness` to neither
(`RankedConfiguration.indicatorContract_ne_of_ne_one`). -/
theorem permutationLists_unitary_iff [Infinite Pos] [CharZero k]
    (hc : {c : Symbol | ar c = 0}.Infinite) (hK : OnRankedLists.Exact K)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) : K.Unitary ↔ ∀ f, G f = ⊥ := by
  obtain ⟨h1, hE, hA3, h4E⟩ := EquationalTheory.permutationTheory_conditions G hc
  have hF := EquationalTheory.permutationTheory_propertyF G k
  have hcf := EquationalTheory.countFaithful h1 hA3 h4E k
  constructor
  · intro hKU f
    by_contra hG
    obtain ⟨π, hπ, hπ1⟩ := (Subgroup.bot_or_exists_ne_one (G f)).resolve_left hG
    obtain ⟨M, hM, p, q, r, hp, hq, hpq, hip, hiq, hr⟩ :=
      RankedList.exists_unitarityWitness (ar := ar) (Pos := Pos) f f
    have hN := K.isMatching_singleton (hK.toOnRankedLists.isPair (hM := hM) hp hq hpq
      (congrArg RankedItem.head hip) (congrArg RankedItem.head hiq))
    have hne := RankedConfiguration.indicatorContract_ne_of_ne_one G hc hcf hπ hπ1 hM hp hq
      hip hiq hr
    rw [← permutationLists_contract_eq_indicator hc hK hU h3 h4 hH1 hH2 hN] at hne
    rcases hKU hN with h | ⟨D, h⟩
    · exact hne.1 h
    · exact hne.2 D h
  · intro hG C N hN
    have : Nonempty Symbol := ⟨hc.nonempty.some⟩
    rw [permutationLists_contract_eq_indicator hc hK hU h3 h4 hH1 hH2 hN]
    induction C using RankedConfiguration.ind with
    | h M hM =>
      have hN' : pairSupport N ⊆ M.positions := by
        have := IsMatchingOf.pairSupport_subset hN
        rwa [hK.positions_eq, RankedConfiguration.positions_mk] at this
      exact RankedConfiguration.indicatorContract_eq_zero_or_single hE hA3 hF hcf
        (EquationalTheory.permutationTheory_eqv_iff_eq G fun f _ hπ =>
          Subgroup.mem_bot.1 ((hG f).le hπ)).1 hM hN'

end LinearContractionSystem

end Contraction
