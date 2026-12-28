import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Rules
import TranscendentalSyntaxMathlib.EquationalTheories.Decomposable

/-!
# Indicator combinations

Paper II (Algebra) at main c21fa109, the counts behind the indicator rule: property (F) of
Definition 3.41 (ALG-191), the proof of Theorem 3.42(3) (*The indicator rule*, ALG-192), and the
display of Theorem 3.44 (*Lists modulo a permutation theory*, ALG-193), on a finite set `V` of
variables.

* `propertyFList`: under (A2) and (A3), property (F) for single equations gives it for finite lists
  of equations (`PropertyFList`): compose the combination of the first equation with, for each of
  its unifiers, that of the instances of the others (`chiComb_compose`, by Lemma A.11).
* `indicatorComb`: the combination on `V` whose count is the indicator function of a set of ground
  substitutions, when there is one, and `0` otherwise. Under count-faithfulness it is the only one
  (`eq_indicatorComb`). On the ground unifiers of a list it is a combination of unifiers
  (`indicatorComb_sol`); on all ground substitutions, the identity (`indicatorComb_univ`); for
  `x ≐ t` with `x` not in `t`, `[{x ↦ t}]` (`indicatorComb_single`); and for four distinct
  variables, on the `η` that make `x, y` equal to `u, v` in order or crosswise,
  `[θ₁] + [θ₂] - [θ₁₂]` (`indicatorComb_pair_or_swap`), by the counts of composites of single
  substitutions (`chi_single_var_andThen`, `chi_single_var_single_var` and
  `chi_single_var_three`).
* `indicatorComb_rename` and `indicatorComb_extend`: renaming the variables of `V` renames it, and
  extending `V` by variables `W` extends each class by the identity on `W`, Paper II's "independent
  of the rest" (`chi_renameVars`, `chi_extendId`).
* `Rule.IsIndicatorRule.isSubstitutionRule`: so, under (A2) and count-faithfulness, an indicator
  rule is a substitution rule, a step of the proof of Theorem 3.42(3).

Uses, from the core: from `Sources/RankedTerms.lean`, `RankedTerm` with `Equation`, `RespectsArity`,
`respectsArity_subst`, `subst`, `subst_var` and `var`. From this package: from
`EquationalTheories/Terms.lean`, in `RankedTerm`, `mem_vars_subst`, `respectsArity_var`,
`subst_congr`, `subst_subst`, `subst_var_self`, `vars` and `vars_var`; from
`EquationalTheories/Theories.lean`, `EquationalTheory`
with `Eqv`, `Eqv.symm`, `Eqv.trans`, `Regular`, `eqv_subst` and `eqv_subst_of_vars`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `andThen`, `andThen_apply`, `coe_id`,
`ext`, `id`, `mem_newVars`, `newVars`, `respectsArity` and `vars_subset_newVars`, and, in
`EquationalTheory`, `Ground`, `GroundMatchingFinite`, `Renaming`, `RenamingClass`, `Sol`, `Unifies`,
`eqv_rep_rep_iff`, `rep` and `rep_of_mem`; from `EquationalTheories/Elimination.lean`,
`substEquations`, and, in `EquationalTheory`, `chi_single_andThen_of`, `chi_single_andThen_of_not`,
`mem_sol_append`, `rep_restrict`, `sol_eq_of_unifies_iff` and `subst_rep_restrict`, and, in
`RankedSubst`, `single`; from
`EquationalTheories/Counts.lean`, in `EquationalTheory`, `CountFaithful`, `Factorises`, `PropertyF`,
`chi`, `chiComb`, `chiComb_apply`, `chiComb_mapDomain`, `chiComb_single`, `chi_andThen`, `chi_out`,
`finite_factorisations` and `rep_eq_rep`; from `EquationalTheories/Decomposable.lean`, in
`EquationalTheory`, `chi_id`; from `Rules.lean`, `IsEquationOn` with `left`, `right`, `vars_left`
and `vars_right`, `shift`, `shift_notMem`, and, in `EquationalTheory`, `Rule`,
`Rule.IsIndicatorRule`, `Rule.IsSubstitutionRule`, `extendClass`, `mem_newVars_extendId` and
`renameClass`, and, in `RankedSubst`,
`extendId`, `extendId_of_mem`, `extendId_of_notMem`, `renameVars` and `renameVars_apply`.

From Mathlib, the main notions only: `Set.indicator`, `Finsupp.mapDomain`, `Equiv.toEmbedding` and
`Quot.out`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars mem_newVars vars_subset_newVars)

universe u

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar}

namespace EquationalTheory

/-- Two indicator functions agree at two points that lie in their sets together. -/
theorem indicator_one_congr {α β : Type*} {s : Set α} {t : Set β} {a : α} {b : β}
    (h : a ∈ s ↔ b ∈ t) : s.indicator (1 : α → k) a = t.indicator 1 b := by
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem fun hb => ha (h.2 hb)]

/-! ## Property (F) for lists of equations -/

variable (E) in
/-- Property (F) for finite lists of equations, with coefficients in `K`: for every list `S` of
equations between ranked terms and every finite set `V` of variables that holds theirs, the
indicator function of `Sol^V(S)` is `χ_R` for a finite combination `R` of unifiers of `S` on `V`,
up to renaming. -/
def PropertyFList (K : Type*) [Semiring K] : Prop :=
  ∀ S : List (Equation Symbol), (∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2) →
    ∀ V : Finset ℕ, (∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) →
      ∃ R : E.RenamingClass V →₀ K,
        (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies S θ) ∧
        ∀ η, E.chiComb K V R η = (E.Sol V S).indicator 1 η

/-- A unifier stays one after a further substitution. -/
theorem unifies_andThen_of_unifies {S : List (Equation Symbol)} {θ : RankedSubst ar}
    (h : E.Unifies S θ) (σ : RankedSubst ar) : E.Unifies S (θ.andThen σ) := fun e he => by
  have h' := eqv_subst (h e he) σ.respectsArity
  rw [subst_subst, subst_subst] at h'
  exact h'

/-- `θσ` unifies `S` when `σ` unifies the instances of `S` by `θ`. -/
theorem unifies_andThen_of_unifies_substEquations {S : List (Equation Symbol)}
    {θ σ : RankedSubst ar} (h : E.Unifies (substEquations θ S) σ) :
    E.Unifies S (θ.andThen σ) := fun e he => by
  have h' := h _ (List.mem_map.2 ⟨e, he, rfl⟩)
  rw [subst_subst, subst_subst] at h'
  exact h'

/-- A factorisation `γ` of `η` through `θ` solves the instances by `θ` of a list `S` of equations
with their variables in `V` exactly when `η` solves `S`. -/
theorem mem_sol_substEquations_iff {V : Finset ℕ} {θ : RankedSubst ar} {η : V → E.Ground}
    {γ : newVars V θ → E.Ground} (hγ : E.Factorises V θ η γ) {S : List (Equation Symbol)}
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) :
    γ ∈ E.Sol (newVars V θ) (substEquations θ S) ↔ η ∈ E.Sol V S := by
  have key : ∀ a : RankedTerm Symbol, vars a ⊆ V →
      E.Eqv (subst (E.rep γ) (subst θ a)) (subst (E.rep η) a) := fun a ha => by
    rw [subst_subst]
    exact eqv_subst_of_vars a fun x hx => hγ x (ha hx)
  simp only [Sol, Set.mem_ofPred_eq, Unifies, substEquations, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun e he => ?_
  have h1 := key e.1 (hS e he).1
  have h2 := key e.2 (hS e he).2
  constructor
  · intro h
    exact (h1.symm.trans h).trans h2
  · intro h
    exact (h1.trans h).trans h2.symm

/-- **Composition of combinations**: under (A2) and (A3), if `χ_R` is the indicator function of
`A`, and for each class `c` of `R`, with representative `θ_c`, the combination `U_c` on the new
variables of `θ_c` counts each factorisation of `η` through `θ_c` by the indicator function of `B`
at `η`, then `Σ_c R(c) Σ_d U_c(d) [θ_c σ_d]` has the count of the indicator function of `A ∩ B`.
By Lemma A.11, `χ_{θσ}(η)` sums `χ_σ` over the factorisations of `η` through `θ`. -/
theorem chiComb_compose (hE : E.Regular) (h3 : E.GroundMatchingFinite) {V : Finset ℕ}
    {R : E.RenamingClass V →₀ k} {A B : Set (V → E.Ground)}
    (hR : ∀ η, E.chiComb k V R η = A.indicator 1 η)
    {θ : E.RenamingClass V → RankedSubst ar} (hθ : ∀ c ∈ R.support, Quot.mk _ (θ c) = c)
    (U : ∀ c, E.RenamingClass (newVars V (θ c)) →₀ k)
    {σ : ∀ c, E.RenamingClass (newVars V (θ c)) → RankedSubst ar}
    (hσ : ∀ c ∈ R.support, ∀ d ∈ (U c).support, Quot.mk _ (σ c d) = d)
    (hU : ∀ c ∈ R.support, ∀ η γ, E.Factorises V (θ c) η γ →
      E.chiComb k _ (U c) γ = B.indicator 1 η) (η : V → E.Ground) :
    E.chiComb k V (∑ c ∈ R.support, R c • (U c).mapDomain
        fun d => Quot.mk (E.Renaming V) ((θ c).andThen (σ c d))) η =
      (A ∩ B).indicator 1 η := by
  classical
  have hstep : ∀ c ∈ R.support,
      E.chiComb k V ((U c).mapDomain fun d => Quot.mk (E.Renaming V) ((θ c).andThen (σ c d))) η =
        (E.chi V (θ c) η : k) * B.indicator 1 η := fun c hc => by
    have : Fintype {γ : newVars V (θ c) → E.Ground // E.Factorises V (θ c) η γ} :=
      @Fintype.ofFinite _ (finite_factorisations h3 V (θ c) η)
    rw [chiComb_mapDomain]
    have hd : ∀ d ∈ (U c).support,
        (E.chi V (Quot.out (Quot.mk (E.Renaming V) ((θ c).andThen (σ c d)))) η : k) =
          ∑ γ : {γ : newVars V (θ c) → E.Ground // E.Factorises V (θ c) η γ},
            (E.chi _ (σ c d) γ.1 : k) := fun d _ => by
      rw [chi_out hE, chi_andThen h3, finsum_eq_sum_of_fintype, Nat.cast_sum]
    rw [Finset.sum_congr rfl fun d hd' => by rw [hd d hd']]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hγ : ∀ γ : {γ : newVars V (θ c) → E.Ground // E.Factorises V (θ c) η γ},
        ∑ d ∈ (U c).support, U c d * (E.chi _ (σ c d) γ.1 : k) = B.indicator 1 η := fun γ => by
      have h1 : ∀ d ∈ (U c).support, (E.chi _ (σ c d) γ.1 : k) =
          (E.chi _ (Quot.out d) γ.1 : k) := fun d hd' => by
        have h := chi_out hE (σ c d) γ.1
        rw [hσ c hc d hd'] at h
        rw [h]
      rw [Finset.sum_congr rfl fun d hd' => by rw [h1 d hd'], ← chiComb_apply]
      exact hU c hc η γ.1 γ.2
    rw [Finset.sum_congr rfl fun γ _ => hγ γ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, chi, Nat.card_eq_fintype_card]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun c hc => by rw [hstep c hc]]
  have hR' : ∀ c ∈ R.support, (E.chi V (θ c) η : k) = (E.chi V (Quot.out c) η : k) :=
    fun c hc => by
      have h := chi_out hE (θ c) η
      rw [hθ c hc] at h
      rw [h]
  rw [Finset.sum_congr rfl fun c hc => by rw [hR' c hc]]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← chiComb_apply, hR, Set.inter_indicator_one, Pi.mul_apply]

/-- **Property (F) for lists.** Under (A2) and (A3), property (F) for single equations gives it
for finite lists of equations: compose the combination of the first equation with, for each of
its unifiers `θ`, the combination of the instances by `θ` of the others (`chiComb_compose`). -/
theorem propertyFList (hE : E.Regular) (h3 : E.GroundMatchingFinite) (hF : E.PropertyF k) :
    E.PropertyFList k := by
  classical
  suffices h : ∀ (n : ℕ) (S : List (Equation Symbol)), S.length = n →
      (∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2) →
      ∀ V : Finset ℕ, (∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) →
        ∃ R : E.RenamingClass V →₀ k,
          (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies S θ) ∧
          ∀ η, E.chiComb k V R η = (E.Sol V S).indicator 1 η from
    fun S => h _ S rfl
  intro n
  induction n with
  | zero =>
    intro S hS _ V _
    rw [List.length_eq_zero_iff] at hS
    subst hS
    refine ⟨Finsupp.single (Quot.mk _ RankedSubst.id) 1, fun c hc => ?_, fun η => ?_⟩
    · exact ⟨_, (Finset.mem_singleton.1 (Finsupp.support_single_subset hc)).symm,
        fun e he => absurd he List.not_mem_nil⟩
    · rw [chiComb_single, chi_out hE, chi_id, Nat.cast_one, one_mul]
      have : η ∈ E.Sol V [] := fun e he => absurd he List.not_mem_nil
      rw [Set.indicator_of_mem this, Pi.one_apply]
  | succ n ih =>
    intro S' hlen hSa V hSV
    obtain _ | ⟨e, S⟩ := S'
    · exact absurd hlen (Nat.succ_ne_zero n).symm
    have hlen' : S.length = n := Nat.succ.inj hlen
    have he := List.mem_cons_self (a := e) (l := S)
    obtain ⟨R₁, hR₁u, hR₁χ⟩ :=
      hF e.1 e.2 (hSa e he).1 (hSa e he).2 V (hSV e he).1 (hSV e he).2
    have : Inhabited (RankedSubst ar) := ⟨RankedSubst.id⟩
    choose! θ hθc hθu using hR₁u
    have hS' : ∀ e' ∈ S, vars e'.1 ⊆ V ∧ vars e'.2 ⊆ V :=
      fun e' he' => hSV e' (List.mem_cons_of_mem _ he')
    have hrest : ∀ c, ∃ R₂ : E.RenamingClass (newVars V (θ c)) →₀ k,
        (∀ d ∈ R₂.support, ∃ σ : RankedSubst ar, Quot.mk _ σ = d ∧
          E.Unifies (substEquations (θ c) S) σ) ∧
        ∀ γ, E.chiComb k _ R₂ γ = (E.Sol _ (substEquations (θ c) S)).indicator 1 γ := fun c => by
      refine ih _ (by rw [substEquations, List.length_map, hlen']) (fun e' he' => ?_) _
        (fun e' he' => ?_)
      · obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
        have h := hSa e'' (List.mem_cons_of_mem _ he'')
        exact ⟨respectsArity_subst ar (θ c).respectsArity _ h.1,
          respectsArity_subst ar (θ c).respectsArity _ h.2⟩
      · obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
        have h := hS' e'' he''
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · obtain ⟨y, hy, hz⟩ := mem_vars_subst.1 hz
          exact mem_newVars.2 ⟨y, h.1 hy, hz⟩
        · obtain ⟨y, hy, hz⟩ := mem_vars_subst.1 hz
          exact mem_newVars.2 ⟨y, h.2 hy, hz⟩
    choose R₂ hR₂u hR₂χ using hrest
    choose! σ hσc hσu using hR₂u
    refine ⟨∑ c ∈ R₁.support, R₁ c • (R₂ c).mapDomain
        fun d => Quot.mk (E.Renaming V) ((θ c).andThen (σ c d)), fun c' hc' => ?_, fun η => ?_⟩
    · obtain ⟨c, hc, hc'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc')
      have hc'' := Finsupp.support_smul hc'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc'')
      refine ⟨_, rfl, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact unifies_andThen_of_unifies (hθu c hc) _ e' (List.mem_singleton_self _)
      · exact unifies_andThen_of_unifies_substEquations (hσu c d hd) e' he'
    · have hset : E.Sol V [(e.1, e.2)] ∩ E.Sol V S = E.Sol V (e :: S) := by
        ext η'
        rw [Set.mem_inter_iff, ← mem_sol_append]
        rfl
      rw [chiComb_compose (B := E.Sol V S) hE h3 hR₁χ hθc R₂ (fun c _ => hσc c)
        fun c _ η' γ hγ => by
        rw [hR₂χ]
        exact indicator_one_congr (mem_sol_substEquations_iff hγ hS'), hset]

/-! ## The combination with an indicator count -/

variable (E k) in
/-- The combination on `V` whose count is the indicator function of `A`, when there is one, and
`0` otherwise. Under count-faithfulness it is the only combination with that count
(`eq_indicatorComb`). -/
noncomputable def indicatorComb (V : Finset ℕ) (A : Set (V → E.Ground)) :
    E.RenamingClass V →₀ k :=
  open Classical in
  if h : ∃ R : E.RenamingClass V →₀ k, ∀ η, E.chiComb k V R η = A.indicator 1 η then
    Classical.choose h else 0

/-- When a combination with the count of the indicator function of `A` exists, `indicatorComb`
has that count. -/
theorem chiComb_indicatorComb {V : Finset ℕ} {A : Set (V → E.Ground)}
    (h : ∃ R : E.RenamingClass V →₀ k, ∀ η, E.chiComb k V R η = A.indicator 1 η)
    (η : V → E.Ground) : E.chiComb k V (E.indicatorComb k V A) η = A.indicator 1 η := by
  unfold indicatorComb
  split
  · next h' => exact Classical.choose_spec h' η
  · next h' => exact absurd h h'

/-- Under count-faithfulness, a combination with the count of the indicator function of `A` is
`indicatorComb`. -/
theorem eq_indicatorComb (hc : E.CountFaithful k) {V : Finset ℕ} {A : Set (V → E.Ground)}
    {R : E.RenamingClass V →₀ k} (hR : ∀ η, E.chiComb k V R η = A.indicator 1 η) :
    R = E.indicatorComb k V A := by
  refine sub_eq_zero.1 (hc V _ fun η => ?_)
  rw [map_sub, Pi.sub_apply, hR η, chiComb_indicatorComb ⟨R, hR⟩ η, sub_self]

/-- Under (A2), (A3), property (F) and count-faithfulness, `indicatorComb` on the ground unifiers
of a list of equations is a combination of unifiers of the list with the count of their indicator
function. -/
theorem indicatorComb_sol (hE : E.Regular) (h3 : E.GroundMatchingFinite) (hF : E.PropertyF k)
    (hc : E.CountFaithful k) {S : List (Equation Symbol)}
    (hSa : ∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2) {V : Finset ℕ}
    (hSV : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) :
    (∀ c ∈ (E.indicatorComb k V (E.Sol V S)).support,
      ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies S θ) ∧
    ∀ η, E.chiComb k V (E.indicatorComb k V (E.Sol V S)) η = (E.Sol V S).indicator 1 η := by
  obtain ⟨R, hRu, hRχ⟩ := propertyFList hE h3 hF S hSa V hSV
  rw [← eq_indicatorComb hc hRχ]
  exact ⟨hRu, hRχ⟩

/-- The identity counts every ground substitution once: on all of them, `indicatorComb` is the
identity. -/
theorem indicatorComb_univ (hE : E.Regular) (hc : E.CountFaithful k) (V : Finset ℕ) :
    E.indicatorComb k V Set.univ = Finsupp.single (Quot.mk _ RankedSubst.id) 1 := by
  refine (eq_indicatorComb hc fun η => ?_).symm
  rw [chiComb_single, chi_out hE, chi_id, Nat.cast_one, one_mul, Set.indicator_univ,
    Pi.one_apply]

/-- `{x ↦ t}`, followed by the identity, is `{x ↦ t}`. -/
theorem single_andThen_id {x : ℕ} {t : RankedTerm Symbol} (ht : RespectsArity ar t) :
    (RankedSubst.single x t ht).andThen RankedSubst.id = RankedSubst.single x t ht :=
  RankedSubst.ext fun y => by
    rw [RankedSubst.andThen_apply, RankedSubst.coe_id, subst_var_self]

/-- **Elimination** (the count behind (H1)): for `x ∈ V` and a ranked term `t` with its variables
in `V ∖ {x}`, `η` has one factorisation through `{x ↦ t}` when `xη =_E tη`, and none otherwise; so
`indicatorComb` on these `η` is `[{x ↦ t}]`. -/
theorem indicatorComb_single (hE : E.Regular) (hc : E.CountFaithful k) {V : Finset ℕ} {x : ℕ}
    (hx : x ∈ V) {t : RankedTerm Symbol} (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) :
    E.indicatorComb k V {η | E.Eqv (E.rep η x) (subst (E.rep η) t)} =
      Finsupp.single (Quot.mk _ (RankedSubst.single x t ht)) 1 := by
  refine (eq_indicatorComb hc fun η => ?_).symm
  rw [chiComb_single, chi_out hE, one_mul, ← single_andThen_id ht]
  by_cases h : E.Eqv (E.rep η x) (subst (E.rep η) t)
  · rw [chi_single_andThen_of hx ht htV _ η h.symm, chi_id, Nat.cast_one,
      Set.indicator_of_mem (show η ∈ {η | E.Eqv (E.rep η x) (subst (E.rep η) t)} from h),
      Pi.one_apply]
  · rw [chi_single_andThen_of_not hx ht htV _ η fun h' => h h'.symm, Nat.cast_zero,
      Set.indicator_of_notMem (show η ∉ {η | E.Eqv (E.rep η x) (subst (E.rep η) t)} from h)]

/-! ## Two pairs of variables, in order or crosswise -/

open Classical in
/-- The count of `{x ↦ a}` followed by `ρ`, for variables `x ≠ a` of `V`: the count of `ρ` on
`V ∖ {x}` when `xη =_E aη`, and `0` otherwise (`chi_single_andThen_of`). -/
theorem chi_single_var_andThen {V : Finset ℕ} {x a : ℕ} (hx : x ∈ V) (ha : a ∈ V) (hax : a ≠ x)
    (ρ : RankedSubst ar) (η : V → E.Ground) :
    E.chi V ((RankedSubst.single x (.var a) (respectsArity_var a)).andThen ρ) η =
      if E.Eqv (E.rep η x) (E.rep η a) then
        E.chi (V.erase x) ρ (Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η)
      else 0 := by
  have hav : vars (.var a : RankedTerm Symbol) ⊆ V.erase x := by
    rw [vars_var, Finset.singleton_subset_iff]
    exact Finset.mem_erase.2 ⟨hax, ha⟩
  split_ifs with h
  · exact chi_single_andThen_of hx _ hav ρ η (by rw [subst_var]; exact h.symm)
  · exact chi_single_andThen_of_not hx _ hav ρ η (by rw [subst_var]; exact fun h' => h h'.symm)

open Classical in
/-- The count of `{x ↦ a}` followed by `{y ↦ b}`, for variables of `V` with `y`, `a` and `b` other
than `x`, and `b ≠ y`: the indicator function of `xη =_E aη` and `yη =_E bη`. -/
theorem chi_single_var_single_var {V : Finset ℕ} {x y a b : ℕ} (hx : x ∈ V) (hy : y ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (hyx : y ≠ x) (hax : a ≠ x) (hbx : b ≠ x) (hby : b ≠ y)
    (η : V → E.Ground) :
    E.chi V ((RankedSubst.single x (.var a) (respectsArity_var a)).andThen
        (RankedSubst.single y (.var b) (respectsArity_var b))) η =
      if E.Eqv (E.rep η x) (E.rep η a) ∧ E.Eqv (E.rep η y) (E.rep η b) then 1 else 0 := by
  have hy' : y ∈ V.erase x := Finset.mem_erase.2 ⟨hyx, hy⟩
  have hb' : b ∈ V.erase x := Finset.mem_erase.2 ⟨hbx, hb⟩
  rw [← single_andThen_id (x := y) (respectsArity_var b), chi_single_var_andThen hx ha hax,
    chi_single_var_andThen hy' hb' hby, chi_id, rep_restrict _ η hy', rep_restrict _ η hb']
  by_cases h1 : E.Eqv (E.rep η x) (E.rep η a) <;> by_cases h2 : E.Eqv (E.rep η y) (E.rep η b) <;>
    simp [h1, h2]

open Classical in
/-- The count of `{x ↦ u}` followed by `{y ↦ u}` and `{v ↦ u}`, for four distinct variables of
`V`: the indicator function of `xη =_E uη`, `yη =_E uη` and `vη =_E uη`. -/
theorem chi_single_var_three {V : Finset ℕ} {x y v u : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hv : v ∈ V)
    (hu : u ∈ V) (hyx : y ≠ x) (hvx : v ≠ x) (hvy : v ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (huv : u ≠ v) (η : V → E.Ground) :
    E.chi V ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
        ((RankedSubst.single y (.var u) (respectsArity_var u)).andThen
          (RankedSubst.single v (.var u) (respectsArity_var u)))) η =
      if E.Eqv (E.rep η x) (E.rep η u) ∧ E.Eqv (E.rep η y) (E.rep η u) ∧
          E.Eqv (E.rep η v) (E.rep η u) then 1 else 0 := by
  have hy' : y ∈ V.erase x := Finset.mem_erase.2 ⟨hyx, hy⟩
  have hv' : v ∈ V.erase x := Finset.mem_erase.2 ⟨hvx, hv⟩
  have hu' : u ∈ V.erase x := Finset.mem_erase.2 ⟨hux, hu⟩
  rw [chi_single_var_andThen hx hu hux, chi_single_var_single_var hy' hv' hu' hu' hvy huy huy huv,
    rep_restrict _ η hy', rep_restrict _ η hv', rep_restrict _ η hu']
  by_cases h1 : E.Eqv (E.rep η x) (E.rep η u) <;> simp [h1]

/-- Inclusion–exclusion for two conditions: `[A ∨ B] = [A] + [B] - [A ∧ B]`. -/
private theorem ite_or_eq_sub {R : Type*} [Ring R] (A B : Prop) [Decidable A] [Decidable B]
    [Decidable (A ∧ B)] [Decidable (A ∨ B)] :
    (if A ∨ B then (1 : R) else 0) =
      (if A then 1 else 0) + (if B then 1 else 0) - (if A ∧ B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- **Two pairs, in order or crosswise** (the count behind the display of Theorem 3.44): for four
distinct variables `x`, `y`, `u` and `v` of `V`, `indicatorComb` on the `η` that make `x, y`
equal to `u, v` in order or crosswise is `[θ₁] + [θ₂] - [θ₁₂]`, with `θ₁` the composite of
`{x ↦ u}` and `{y ↦ v}`, `θ₂` that of `{x ↦ v}` and `{y ↦ u}`, and `θ₁₂` that of `{x ↦ u}`,
`{y ↦ u}` and `{v ↦ u}`: by inclusion–exclusion, as the two conditions together say that the
four variables are equal. -/
theorem indicatorComb_pair_or_swap (hE : E.Regular) (hc : E.CountFaithful k) {V : Finset ℕ}
    {x y u v : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hu : u ∈ V) (hv : v ∈ V) (hxy : x ≠ y)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) :
    E.indicatorComb k V {η | (E.Eqv (E.rep η x) (E.rep η u) ∧ E.Eqv (E.rep η y) (E.rep η v)) ∨
        (E.Eqv (E.rep η x) (E.rep η v) ∧ E.Eqv (E.rep η y) (E.rep η u))} =
      Finsupp.single (Quot.mk _ ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
          (RankedSubst.single y (.var v) (respectsArity_var v)))) 1 +
        Finsupp.single (Quot.mk _ ((RankedSubst.single x (.var v) (respectsArity_var v)).andThen
          (RankedSubst.single y (.var u) (respectsArity_var u)))) 1 -
        Finsupp.single (Quot.mk _ ((RankedSubst.single x (.var u) (respectsArity_var u)).andThen
          ((RankedSubst.single y (.var u) (respectsArity_var u)).andThen
            (RankedSubst.single v (.var u) (respectsArity_var u))))) 1 := by
  refine (eq_indicatorComb hc fun η => ?_).symm
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, chiComb_single, chiComb_single,
    chiComb_single, chi_out hE, chi_out hE, chi_out hE,
    chi_single_var_single_var hx hy hu hv hxy.symm hxu.symm hxv.symm hyv.symm,
    chi_single_var_single_var hx hy hv hu hxy.symm hxv.symm hxu.symm hyu.symm,
    chi_single_var_three hx hy hv hu hxy.symm hxv.symm hyv.symm hxu.symm hyu.symm huv]
  have hC : (E.Eqv (E.rep η x) (E.rep η u) ∧ E.Eqv (E.rep η y) (E.rep η u) ∧
      E.Eqv (E.rep η v) (E.rep η u)) ↔
      ((E.Eqv (E.rep η x) (E.rep η u) ∧ E.Eqv (E.rep η y) (E.rep η v)) ∧
        (E.Eqv (E.rep η x) (E.rep η v) ∧ E.Eqv (E.rep η y) (E.rep η u))) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2.trans h3.symm⟩, ⟨h1.trans h3.symm, h2⟩⟩
    · rintro ⟨⟨h1, _⟩, h3, h4⟩
      exact ⟨h1, h4, h3.symm.trans h1⟩
  classical
  rw [if_congr hC rfl rfl, Set.indicator_apply]
  simp only [one_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Pi.one_apply]
  exact (ite_or_eq_sub _ _).symm

/-! ## Renaming the variables, and extending by the identity -/

/-- Renaming the variables of `V` by a permutation `σ` keeps the new variables. -/
theorem newVars_renameVars (σ : Equiv.Perm ℕ) (V : Finset ℕ) (θ : RankedSubst ar) :
    newVars (V.map σ.toEmbedding) (θ.renameVars σ) = newVars V θ := by
  ext z
  simp only [mem_newVars, Finset.mem_map, Equiv.coe_toEmbedding, RankedSubst.renameVars_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    rw [Equiv.symm_apply_apply] at hz
    exact ⟨x, hx, hz⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨σ x, ⟨x, hx, rfl⟩, by rwa [Equiv.symm_apply_apply]⟩

/-- A ground substitution on the renamed variables, read on `V` through `σ`. -/
theorem rep_comp_perm (σ : Equiv.Perm ℕ) {V : Finset ℕ}
    (η : V.map σ.toEmbedding → E.Ground) {x : ℕ} (hx : x ∈ V) :
    E.rep (fun y : V => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩) x = E.rep η (σ x) := by
  have hσx : σ x ∈ V.map σ.toEmbedding := Finset.mem_map_of_mem σ.toEmbedding hx
  rw [rep_of_mem _ hx, rep_of_mem _ hσx]

/-- **Renaming keeps the counts**: `χ_{θσ⁻¹}` on the variables of `V` renamed by `σ` is `χ_θ` on
`V`, read through `σ`. -/
theorem chi_renameVars (σ : Equiv.Perm ℕ) (V : Finset ℕ) (θ : RankedSubst ar)
    (η : V.map σ.toEmbedding → E.Ground) :
    E.chi (V.map σ.toEmbedding) (θ.renameVars σ) η =
      E.chi V θ fun y => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩ := by
  have hW := newVars_renameVars σ V θ
  have hN : ∀ z, z ∈ newVars (V.map σ.toEmbedding) (θ.renameVars σ) ↔ z ∈ newVars V θ :=
    fun z => by rw [hW]
  let e := Equiv.subtypeEquivRight hN
  have hfac : ∀ (γ : newVars (V.map σ.toEmbedding) (θ.renameVars σ) → E.Ground)
      (γ' : newVars V θ → E.Ground), ⇑(E.rep γ) = ⇑(E.rep γ') →
      (E.Factorises (V.map σ.toEmbedding) (θ.renameVars σ) η γ ↔
        E.Factorises V θ (fun y => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩) γ') := by
    intro γ γ' hγ
    constructor
    · intro h x hx
      have h' := h (σ x) (Finset.mem_map_of_mem σ.toEmbedding hx)
      rw [RankedSubst.renameVars_apply, Equiv.symm_apply_apply, hγ] at h'
      rwa [rep_comp_perm σ η hx]
    · intro h x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
      rw [RankedSubst.renameVars_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply, hγ]
      have h' := h x hx
      rwa [rep_comp_perm σ η hx] at h'
  unfold chi
  exact Nat.card_congr
    { toFun := fun γ => ⟨fun w => γ.1 (e.symm w),
        (hfac γ.1 _ (rep_eq_rep γ.1 _ hN fun _ _ => rfl)).1 γ.2⟩
      invFun := fun γ' => ⟨fun z => γ'.1 (e z),
        (hfac _ γ'.1 (rep_eq_rep _ γ'.1 hN fun _ _ => rfl)).2 γ'.2⟩
      left_inv := fun γ => Subtype.ext (funext fun z => by simp)
      right_inv := fun γ' => Subtype.ext (funext fun w => by simp) }

/-- **Extending by the identity keeps the counts**: for `W` disjoint from `V`, `θ` extended by
the identity on `W` has, at `η` on `V ∪ W`, the count of `θ` at the restriction of `η` to `V`. A
factorisation agrees with `η` on `W`, and on the shifted new variables of `θ` it is one of the
restriction. -/
theorem chi_extendId {V W : Finset ℕ} (hVW : Disjoint V W) (θ : RankedSubst ar)
    (η : (V ∪ W : Finset ℕ) → E.Ground) :
    E.chi (V ∪ W) (θ.extendId W) η =
      E.chi V θ (Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η) := by
  classical
  set ηV := Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η with hηV
  have hshift : ∀ y ∈ newVars V θ, shift W y ∈ newVars (V ∪ W) (θ.extendId W) :=
    fun y hy => by
      obtain ⟨x, hx, hyx⟩ := mem_newVars.1 hy
      refine mem_newVars.2 ⟨x, Finset.mem_union_left _ hx, ?_⟩
      rw [RankedSubst.extendId_of_notMem θ (Finset.disjoint_left.1 hVW hx), mem_vars_subst]
      exact ⟨y, hyx, by rw [vars_var]; exact Finset.mem_singleton_self _⟩
  have hW : ∀ z ∈ W, z ∈ newVars (V ∪ W) (θ.extendId W) := fun z hz =>
    mem_newVars.2 ⟨z, Finset.mem_union_right _ hz, by
      rw [RankedSubst.extendId_of_mem θ hz, vars_var]
      exact Finset.mem_singleton_self _⟩
  let δOf : (newVars (V ∪ W) (θ.extendId W) → E.Ground) → newVars V θ → E.Ground :=
    fun γ y => γ ⟨shift W y.1, hshift y.1 y.2⟩
  have hsubst : ∀ γ : newVars (V ∪ W) (θ.extendId W) → E.Ground, ∀ x ∈ V,
      subst (E.rep γ) (θ.extendId W x) = subst (E.rep (δOf γ)) (θ x) := fun γ x hx => by
    rw [RankedSubst.extendId_of_notMem θ (Finset.disjoint_left.1 hVW hx), subst_subst]
    refine subst_congr fun y hy => ?_
    have hyN := vars_subset_newVars hx hy
    rw [subst_var, rep_of_mem _ hyN, rep_of_mem _ (hshift y hyN)]
  have hfac : ∀ γ : newVars (V ∪ W) (θ.extendId W) → E.Ground,
      E.Factorises (V ∪ W) (θ.extendId W) η γ ↔
        (∀ z (hz : z ∈ W), γ ⟨z, hW z hz⟩ = η ⟨z, Finset.mem_union_right _ hz⟩) ∧
          E.Factorises V θ ηV (δOf γ) := fun γ => by
    constructor
    · intro h
      refine ⟨fun z hz => ?_, fun x hx => ?_⟩
      · have h' := h z (Finset.mem_union_right _ hz)
        rw [RankedSubst.extendId_of_mem θ hz, subst_var] at h'
        exact (eqv_rep_rep_iff γ η (hW z hz) _).1 h'
      · have h' := h x (Finset.mem_union_left _ hx)
        rw [hsubst γ x hx] at h'
        rwa [hηV, rep_restrict _ η hx]
    · rintro ⟨hW', h'⟩ x hx
      rcases Finset.mem_union.1 hx with hxV | hxW
      · rw [hsubst γ x hxV]
        have h'' := h' x hxV
        rwa [hηV, rep_restrict _ η hxV] at h''
      · rw [RankedSubst.extendId_of_mem θ hxW, subst_var]
        exact (eqv_rep_rep_iff γ η (hW x hxW) hx).2 (hW' x hxW)
  have hback : ∀ z ∈ newVars (V ∪ W) (θ.extendId W), z ∉ W →
      z - (W.sup id + 1) ∈ newVars V θ ∧ shift W (z - (W.sup id + 1)) = z := fun z hz hzW => by
    obtain ⟨y, hy, rfl⟩ := (mem_newVars_extendId hz).resolve_left hzW
    simp only [shift, Nat.add_sub_cancel, and_true]
    exact hy
  let γOf : (newVars V θ → E.Ground) → newVars (V ∪ W) (θ.extendId W) → E.Ground :=
    fun δ z => if hz : z.1 ∈ W then η ⟨z.1, Finset.mem_union_right _ hz⟩ else
      δ ⟨z.1 - (W.sup id + 1), (hback z.1 z.2 hz).1⟩
  have hδγ : ∀ δ, δOf (γOf δ) = δ := fun δ => funext fun y => by
    have hyW : shift W y.1 ∉ W := shift_notMem W y.1
    simp only [δOf, γOf, hyW, ↓reduceDIte]
    congr 1
    exact Subtype.ext (by simp only [shift, Nat.add_sub_cancel])
  unfold chi
  refine Nat.card_congr (Equiv.ofBijective (fun γ => ⟨δOf γ.1, ((hfac γ.1).1 γ.2).2⟩)
    ⟨fun γ₁ γ₂ h12 => ?_, fun δ => ?_⟩)
  · have h12' : δOf γ₁.1 = δOf γ₂.1 := congrArg Subtype.val h12
    refine Subtype.ext (funext fun z => ?_)
    by_cases hzW : z.1 ∈ W
    · have h₁ := ((hfac γ₁.1).1 γ₁.2).1 z.1 hzW
      have h₂ := ((hfac γ₂.1).1 γ₂.2).1 z.1 hzW
      exact h₁.trans h₂.symm
    · obtain ⟨hy, hzy⟩ := hback z.1 z.2 hzW
      have h := congrFun h12' ⟨_, hy⟩
      simp only [δOf] at h
      have hz : (⟨shift W (z.1 - (W.sup id + 1)), hshift _ hy⟩ :
          newVars (V ∪ W) (θ.extendId W)) = z := Subtype.ext hzy
      rwa [hz] at h
  · refine ⟨⟨γOf δ.1, (hfac _).2 ⟨fun z hz => ?_, by rw [hδγ]; exact δ.2⟩⟩, ?_⟩
    · simp only [γOf, hz, ↓reduceDIte]
    · exact Subtype.ext (hδγ δ.1)

/-- Under count-faithfulness and (A2), renaming the variables of `V` by `σ` renames
`indicatorComb`: on the renamed variables, the combination for the ground substitutions that read
through `σ` lie in `A` is that of `A`, each class renamed. -/
theorem indicatorComb_rename (hE : E.Regular) (hc : E.CountFaithful k) (σ : Equiv.Perm ℕ)
    {V : Finset ℕ} {A : Set (V → E.Ground)}
    (h : ∃ R : E.RenamingClass V →₀ k, ∀ η, E.chiComb k V R η = A.indicator 1 η) :
    E.indicatorComb k (V.map σ.toEmbedding)
        {η | (fun y : V => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩) ∈ A} =
      (E.indicatorComb k V A).mapDomain (renameClass σ) := by
  refine (eq_indicatorComb hc fun η => ?_).symm
  rw [chiComb_mapDomain]
  have hchi : ∀ c : E.RenamingClass V, E.chi (V.map σ.toEmbedding) (Quot.out (renameClass σ c)) η =
      E.chi V (Quot.out c) fun y => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩ := fun c => by
    have hc' : renameClass σ c = Quot.mk _ ((Quot.out c).renameVars σ) := by
      conv_lhs => rw [← Quot.out_eq c]
      rfl
    rw [hc', chi_out hE, chi_renameVars]
  simp_rw [hchi]
  rw [← chiComb_apply, chiComb_indicatorComb h]
  exact indicator_one_congr Iff.rfl

/-- Under count-faithfulness and (A2), extending by the identity on `W`, disjoint from `V`,
extends `indicatorComb`: on `V ∪ W`, the combination for the ground substitutions whose
restriction to `V` lies in `A` is that of `A`, each class extended (Paper II's "independent of
the rest"). -/
theorem indicatorComb_extend (hE : E.Regular) (hc : E.CountFaithful k) {V W : Finset ℕ}
    (hVW : Disjoint V W) {A : Set (V → E.Ground)}
    (h : ∃ R : E.RenamingClass V →₀ k, ∀ η, E.chiComb k V R η = A.indicator 1 η) :
    E.indicatorComb k (V ∪ W)
        {η | Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η ∈ A} =
      (E.indicatorComb k V A).mapDomain (extendClass W) := by
  refine (eq_indicatorComb hc fun η => ?_).symm
  rw [chiComb_mapDomain]
  have hchi : ∀ c : E.RenamingClass V, E.chi (V ∪ W) (Quot.out (extendClass W c)) η =
      E.chi V (Quot.out c)
        (Finset.restrict₂ (π := fun _ => E.Ground) Finset.subset_union_left η) := fun c => by
    have hc' : extendClass W c = Quot.mk _ ((Quot.out c).extendId W) := by
      conv_lhs => rw [← Quot.out_eq c]
      rfl
    rw [hc', chi_out hE, chi_extendId hVW]
  simp_rw [hchi]
  rw [← chiComb_apply, chiComb_indicatorComb h]
  exact indicator_one_congr Iff.rfl

/-- Under (A2) and count-faithfulness, an indicator rule is a substitution rule (Paper II at main
c21fa109, the proof of Theorem 3.42(3), ALG-192): each combination is `indicatorComb` on the
ground unifiers of its equation, kept by equality modulo `E`, symmetry, renaming and extension. -/
theorem Rule.IsIndicatorRule.isSubstitutionRule (hE : E.Regular) (hc : E.CountFaithful k)
    {R : E.Rule k} (hR : R.IsIndicatorRule) : R.IsSubstitutionRule := by
  have hRe : ∀ {V s t}, IsEquationOn ar V s t →
      R V s t = E.indicatorComb k V (E.Sol V [(s, t)]) := fun h => eq_indicatorComb hc (hR h).2
  have hu : ∀ {s t} {θ : ℕ → RankedTerm Symbol},
      E.Unifies [(s, t)] θ ↔ E.Eqv (subst θ s) (subst θ t) := by simp [Unifies]
  refine ⟨fun V s t h => (hR h).1, fun V s t s' t' h h' hs ht => ?_, fun σ V s t h => ?_,
    fun V s t h => ?_, fun V W s t hVW h => ?_⟩
  · rw [hRe h, hRe h', sol_eq_of_unifies_iff (S := [(s', t')]) (S' := [(s, t)]) fun θ => ?_]
    have hs' := eqv_subst hs θ.respectsArity
    have ht' := eqv_subst ht θ.respectsArity
    rw [hu, hu]
    exact ⟨fun h => (hs'.trans h).trans ht'.symm, fun h => (hs'.symm.trans h).trans ht'⟩
  · have hv : ∀ {u : RankedTerm Symbol}, vars u ⊆ V →
        vars (subst (fun x => .var (σ x)) u) ⊆ V.map σ.toEmbedding := fun hu' z hz => by
      obtain ⟨y, hy, hz⟩ := mem_vars_subst.1 hz
      rw [vars_var, Finset.mem_singleton] at hz
      exact hz ▸ Finset.mem_map_of_mem σ.toEmbedding (hu' hy)
    have hσ : ∀ x, RespectsArity ar (RankedTerm.var (Symbol := Symbol) (σ x)) := fun _ => trivial
    rw [hRe ⟨respectsArity_subst ar hσ _ h.left, respectsArity_subst ar hσ _ h.right,
      hv h.vars_left, hv h.vars_right⟩, hRe h, ← indicatorComb_rename hE hc σ ⟨_, (hR h).2⟩]
    congr 1
    ext η
    have key : ∀ u, vars u ⊆ V → subst (E.rep η) (subst (fun x => .var (σ x)) u) =
        subst (E.rep fun y : V => η ⟨σ y, Finset.mem_map_of_mem σ.toEmbedding y.2⟩) u :=
      fun u hu' => by
        rw [subst_subst]
        exact subst_congr fun x hx => by rw [subst_var, rep_comp_perm σ η (hu' hx)]
    show E.Unifies _ _ ↔ E.Unifies _ _
    rw [hu, hu, key s h.vars_left, key t h.vars_right]
  · rw [hRe h, hRe ⟨h.right, h.left, h.vars_right, h.vars_left⟩,
      sol_eq_of_unifies_iff (S := [(t, s)]) (S' := [(s, t)]) fun θ => ?_]
    rw [hu, hu]
    exact ⟨Eqv.symm, Eqv.symm⟩
  · have h' : IsEquationOn ar (V ∪ W) s t := ⟨h.left, h.right,
      h.vars_left.trans Finset.subset_union_left, h.vars_right.trans Finset.subset_union_left⟩
    rw [hRe h', hRe h, ← indicatorComb_extend hE hc hVW ⟨_, (hR h).2⟩]
    congr 1
    ext η
    show E.Unifies _ _ ↔ E.Unifies _ _
    rw [hu, hu, subst_rep_restrict _ η h.vars_left, subst_rep_restrict _ η h.vars_right]

end EquationalTheory

end Contraction
