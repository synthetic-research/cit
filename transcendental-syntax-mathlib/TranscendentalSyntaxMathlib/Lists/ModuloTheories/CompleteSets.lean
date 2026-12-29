import TranscendentalSyntaxMathlib.EquationalTheories.FreeTheory
import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Rules

/-!
# Property (F) and the kinds of unification

Paper II (Algebra) at main c21fa109, Corollary 3.54 (*Property (F) and the kinds of unification*,
ALG-196), its parts (1) and (2), for an equation `s ≐ t` with its variables in a finite set `V`.

* `isCompleteSet_support`: (1), under (A1), the classes with a nonzero weight in `R^V_{s,t}`, for an
  indicator rule `R`, are a finite complete set of unifiers (`IsCompleteSet`): every unifier is an
  instance of one (`exists_isInstance_of_isIndicatorRule`), by fresh constants as in Lemma A.10
  (`exists_freshConstants`, `isInstance_of_eqv_subst_constants`).
* `propertyF_of_factorsOnce`: (2), under (A2), if every equation has a finite set of unifiers
  through which every ground unifier factors in exactly one way (`FactorsOnce`), `E` has property
  (F); `isIndicatorRule_eq_sum`: under (A1)-(A4), over a field of characteristic `0`, the
  indicator rule is the sum over that set. Paper II asks every unifier to factor in exactly one
  way; ground unifiers are enough.
* `chi_eq_indicator_of_principal`: when equality modulo `E` is syntactic, as in the free theory,
  the count of a principal unifier is the indicator function of the ground unifiers; so a list of
  equations has no solution, and no ground unifier, or a principal unifier, which counts each
  ground unifier once (`exists_chi_eq_indicator`). Theorem 3.44 (ALG-193) uses this for (U).
* `factorsOnce_principal`: (2) for one principal unifier: under (A2), when equality modulo `E` is
  syntactic, every ground unifier factors through it in exactly one way, so `E` has property (F)
  over a nonempty signature (`propertyF_of_principal`), and, under (A1)-(A4), over a field of
  characteristic `0`, its indicator rule takes each equation to a principal unifier, or `0`
  (`isIndicatorRule_eq_principal`).
* the last sentence of (2), in part: in the free theory (`FreeTheory.lean`), the set of one
  principal unifier is such a set (`free_factorsOnce`), so the free theory has property (F)
  (`free_propertyF`), and its indicator rule takes each equation to a principal unifier, or `0`
  (`free_isIndicatorRule`).

On ranked lists, the indicator system of the free theory contracts to `[Lθ]` for a principal
unifier `θ`, or to `0` (`FreeLists.lean`). The rest of the last sentence of (2), that this is the
contraction of Proposition 3.17(2), is not proved here.

Uses, from the core: from `Sources/RankedTerms.lean`, `RankedTerm` with `Equation`, `Principal`,
`RespectsArity`, `Solves`, `app`, `exists_principal_respectsArity`, `respectsArity_subst` and
`subst`. From this package: from `EquationalTheories/Terms.lean`, in `RankedTerm`,
`eq_on_vars_of_subst_eq`, `finite_symbols`, `mem_vars_subst`, `respectsArity_app_iff`,
`respectsArity_of_respectsArity_subst`, `subst_subst`, `symbols` and `vars`; from
`EquationalTheories/Theories.lean`, `EquationalTheory` with `Eqv`, `Eqv.refl`, `Eqv.symm`,
`Eqv.trans`, `Regular`, `eqv_subst` and `eqv_subst_of_vars`; from
`EquationalTheories/Substitutions.lean`, `RankedSubst` with `mem_newVars`, `newVars`,
`respectsArity`, `toFun` and `vars_subset_newVars`, and, in `EquationalTheory`, `FreshConstants`,
`Ground`, `GroundMatchingFinite`, `IsInstance`, `Renaming`, `RenamingClass`,
`RenamingsOfEquivalent`, `Sol`, `Unifies`, `eqv_rep_iff`, `eqv_rep_rep_iff`, `groundMk`, `rep` and
`vars_rep`; from `EquationalTheories/Counts.lean`, in `EquationalTheory`, `Factorises`, `PropertyF`,
`chi`, `chiComb`, `chiComb_apply`, `chiComb_single`, `chi_eq_zero`, `chi_out`, `countFaithful`,
`exists_factorises_of_chi_ne_zero`, `exists_freshConstants` and `isInstance_of_eqv_subst_constants`;
from `EquationalTheories/FreeTheory.lean`, in `EquationalTheory`, `free`, `free_eqv_iff_eq`,
`free_freshConstants`, `free_groundMatchingFinite`, `free_regular` and `free_renamingsOfEquivalent`;
from `Rules.lean`, `IsEquationOn` with `left`, `right`, `vars_left` and `vars_right`, and, in
`EquationalTheory`, `Rule` and `Rule.IsIndicatorRule`.

From Mathlib, the main notions only: `Nat.card_eq_one_iff_unique` and `Set.indicator`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars)

universe u

variable {Symbol : Type u} {ar : Symbol → ℕ} {E : EquationalTheory Symbol ar}
  {k : Type*} [Field k]

namespace EquationalTheory

variable (E) in
/-- `U` is a *complete set of unifiers* of `S` on `V`, up to renaming (Paper II at main c21fa109,
Corollary 3.54, ALG-196): its members are classes of unifiers of `S`, and every unifier of `S` is,
on `V`, an instance of the representative of one. -/
def IsCompleteSet (V : Finset ℕ) (S : List (Equation Symbol)) (U : Set (E.RenamingClass V)) :
    Prop :=
  (∀ c ∈ U, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies S θ) ∧
    ∀ θ' : RankedSubst ar, E.Unifies S θ' → ∃ c ∈ U, E.IsInstance V θ' (Quot.out c)

variable (E) in
/-- `U` is a set of unifiers of `S` on `V`, up to renaming, through which every ground unifier of
`S` on `V` factors in exactly one way (Paper II at main c21fa109, Corollary 3.54(2), ALG-196):
there is exactly one pair of a member of `U` and a factorisation through its representative. -/
def FactorsOnce (V : Finset ℕ) (S : List (Equation Symbol)) (U : Finset (E.RenamingClass V)) :
    Prop :=
  (∀ c ∈ U, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Unifies S θ) ∧
    ∀ η ∈ E.Sol V S, ∃! p : (Σ c : U, newVars V (Quot.out c.1).toFun → E.Ground),
      E.Factorises V (Quot.out p.1.1) η p.2

/-- A ground substitution that factors through a unifier of `S` on `V` solves `S`, for `S` with
its variables in `V`. -/
theorem mem_sol_of_factorises {V : Finset ℕ} {S : List (Equation Symbol)}
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) {θ : RankedSubst ar} (hθ : E.Unifies S θ)
    {η : V → E.Ground} {γ : newVars V θ → E.Ground} (hγ : E.Factorises V θ η γ) :
    η ∈ E.Sol V S := by
  have key : ∀ u : RankedTerm Symbol, vars u ⊆ V →
      E.Eqv (subst (E.rep η) u) (subst (E.rep γ) (subst θ u)) := fun u hu => by
    rw [subst_subst]
    exact eqv_subst_of_vars u fun x hx => (hγ x (hu hx)).symm
  intro e he
  exact (key _ (hS e he).1).trans
    ((eqv_subst (hθ e he) (E.rep γ).respectsArity).trans (key _ (hS e he).2).symm)

/-! ## Corollary 3.54(1) -/

/-- **The unifiers of an indicator rule are complete** (Paper II at main c21fa109, Corollary
3.54(1), ALG-196): under (A1), every unifier of an equation `s ≐ t` with its variables in `V` is,
on `V`, an instance of a class with a nonzero weight in `R^V_{s,t}`, for an indicator rule `R`.
Ground `θ'` with fresh constants: the ground substitution solves the equation, so a class of
`R^V_{s,t}` counts it; replacing the constants by their variables in a factorisation through it
shows that `θ'` is an instance of it, as in Lemma A.10 (`isInstance_of_eqv_subst_constants`). -/
theorem exists_isInstance_of_isIndicatorRule (h1 : E.FreshConstants) {I : E.Rule k}
    (hI : I.IsIndicatorRule) {V : Finset ℕ} {s t : RankedTerm Symbol}
    (h : IsEquationOn ar V s t) {θ' : RankedSubst ar} (hθ' : E.Unifies [(s, t)] θ') :
    ∃ c ∈ (I V s t).support, E.IsInstance V θ' (Quot.out c) := by
  classical
  -- fresh constants, outside the axioms, the values of `θ'` and those of the classes of the rule
  set Fb : Set Symbol :=
    (⋃ d ∈ ((I V s t).support : Set (E.RenamingClass V)), ⋃ x ∈ (V : Set ℕ),
      symbols (Quot.out d x)) ∪
      ⋃ x ∈ (V : Set ℕ), symbols (θ' x) with hFb
  have hFbfin : Fb.Finite :=
    (Set.Finite.biUnion (Finset.finite_toSet _) fun d _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun x _ => finite_symbols _).union
    (Set.Finite.biUnion (Finset.finite_toSet _) fun x _ => finite_symbols _)
  obtain ⟨kc, hk, hkC⟩ := exists_freshConstants h1 hFbfin
  -- `κ`: each variable `z` to the constant `kc z`, and `η := θ'κ`
  let κ : RankedSubst ar :=
    ⟨fun z => .app (kc z) [], fun z => respectsArity_app_iff.2 ⟨(hkC z).1.1.symm, by simp⟩⟩
  have hκg : ∀ z, vars (κ z) = ∅ := fun z => by
    ext w
    simp [κ]
  have hηt : ∀ x, RespectsArity ar (subst κ (θ' x)) :=
    fun x => respectsArity_subst ar κ.respectsArity _ (θ'.respectsArity x)
  have hηg : ∀ x, vars (subst κ (θ' x)) = ∅ := fun x => by
    ext w
    simp [mem_vars_subst, hκg]
  let η : V → E.Ground := fun x => E.groundMk (subst κ (θ' x)) (hηt x) (hηg x)
  have hηrep : ∀ x (hx : x ∈ V), E.Eqv (E.rep η x) (subst κ (θ' x)) :=
    fun x hx => (eqv_rep_iff η hx (hηt x) (hηg x)).2 rfl
  -- `η` solves the equation
  have hηsol : η ∈ E.Sol V [(s, t)] := by
    have key : ∀ u : RankedTerm Symbol, vars u ⊆ V →
        E.Eqv (subst (E.rep η) u) (subst κ (subst θ' u)) := fun u hu => by
      rw [subst_subst]
      exact eqv_subst_of_vars u fun x hx => hηrep x (hu hx)
    intro e he
    rw [List.mem_singleton.1 he]
    exact (key s h.vars_left).trans
      ((eqv_subst (hθ' _ (List.mem_singleton_self _)) κ.respectsArity).trans
        (key t h.vars_right).symm)
  -- a class of the rule counts `η`
  have hcount := (hI h).2 η
  rw [Set.indicator_of_mem hηsol, Pi.one_apply, chiComb_apply] at hcount
  obtain ⟨c, hc, hchi⟩ : ∃ c ∈ (I V s t).support, E.chi V (Quot.out c) η ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun c hc => by rw [hall c hc, Nat.cast_zero, mul_zero]] at hcount
    exact zero_ne_one hcount
  obtain ⟨γ, hγ⟩ := exists_factorises_of_chi_ne_zero hchi
  -- the constants `kc z` back to the variables `z`
  exact ⟨c, hc, isInstance_of_eqv_subst_constants hk (fun z => (hkC z).1.2)
    (fun x hx z hz => (hkC z).2 (Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_coe.2 hc)
      (Set.mem_biUnion (Finset.mem_coe.2 hx) hz))))
    (fun x hx z hz => (hkC z).2 (Set.mem_union_right _
      (Set.mem_biUnion (Finset.mem_coe.2 hx) hz)))
    (E.rep γ) fun x hx => (hγ x hx).trans (hηrep x hx)⟩

/-- **Corollary 3.54(1)** (Paper II at main c21fa109, ALG-196): under (A1), the classes with a
nonzero weight in `R^V_{s,t}`, for an indicator rule `R`, are a finite complete set of unifiers
of `s ≐ t` on `V`. -/
theorem isCompleteSet_support (h1 : E.FreshConstants) {I : E.Rule k} (hI : I.IsIndicatorRule)
    {V : Finset ℕ} {s t : RankedTerm Symbol} (h : IsEquationOn ar V s t) :
    E.IsCompleteSet V [(s, t)] ((I V s t).support : Set (E.RenamingClass V)) :=
  ⟨(hI h).1, fun _ hθ' => exists_isInstance_of_isIndicatorRule h1 hI h hθ'⟩

/-! ## Corollary 3.54(2) -/

/-- Through a set of unifiers through which every ground unifier factors in exactly one way, the
counts of the members add up to the indicator function (Paper II at main c21fa109, the proof of
Corollary 3.54(2), ALG-196). (A2) reads the counts of a class on any of its members. -/
theorem sum_chi_of_factorsOnce (hE : E.Regular) {V : Finset ℕ} {S : List (Equation Symbol)}
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) {U : Finset (E.RenamingClass V)}
    (hU : E.FactorsOnce V S U) (η : V → E.Ground) :
    ∑ c ∈ U, (E.chi V (Quot.out c) η : k) = (E.Sol V S).indicator 1 η := by
  classical
  by_cases hη : η ∈ E.Sol V S
  · obtain ⟨⟨⟨c₀, hc₀⟩, γ₀⟩, h₀, huniq⟩ := hU.2 η hη
    have hone : E.chi V (Quot.out c₀) η = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun γ γ' => Subtype.ext ?_⟩, ⟨⟨γ₀, h₀⟩⟩⟩
      have hγ := huniq ⟨⟨c₀, hc₀⟩, γ.1⟩ γ.2
      have hγ' := huniq ⟨⟨c₀, hc₀⟩, γ'.1⟩ γ'.2
      exact (eq_of_heq (Sigma.mk.inj_iff.1 hγ).2).trans (eq_of_heq (Sigma.mk.inj_iff.1 hγ').2).symm
    have hzero : ∀ c ∈ U, c ≠ c₀ → E.chi V (Quot.out c) η = 0 := fun c hc hne =>
      chi_eq_zero fun γ hγ => hne (congrArg Subtype.val
        (Sigma.mk.inj_iff.1 (huniq ⟨⟨c, hc⟩, γ⟩ hγ)).1)
    rw [Finset.sum_eq_single c₀ (fun c hc hne => by rw [hzero c hc hne, Nat.cast_zero])
      (fun h => absurd hc₀ h), hone, Nat.cast_one, Set.indicator_of_mem hη, Pi.one_apply]
  · rw [Set.indicator_of_notMem hη]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨θ, rfl, hθ⟩ := hU.1 c hc
    rw [chi_out hE, chi_eq_zero fun γ hγ => hη (mem_sol_of_factorises hS hθ hγ), Nat.cast_zero]

/-- The count of the sum of the classes of a finite set is the sum of their counts. -/
theorem chiComb_sum_single (V : Finset ℕ) (U : Finset (E.RenamingClass V)) (η : V → E.Ground) :
    E.chiComb k V (∑ c ∈ U, Finsupp.single c 1) η = ∑ c ∈ U, (E.chi V (Quot.out c) η : k) := by
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [chiComb_single, one_mul]

/-- **Corollary 3.54(2), property (F)** (Paper II at main c21fa109, ALG-196): under (A2), if every
equation `s ≐ t` with its variables in `V` has a finite set of unifiers on `V`, up to renaming,
through which every ground unifier factors in exactly one way, `E` has property (F): the sum over
that set has the count of the indicator function. -/
theorem propertyF_of_factorsOnce (hE : E.Regular)
    (hU : ∀ (s t : RankedTerm Symbol) (V : Finset ℕ), IsEquationOn ar V s t →
      ∃ U : Finset (E.RenamingClass V), E.FactorsOnce V [(s, t)] U) : E.PropertyF k := by
  classical
  intro s t hs ht V hsV htV
  have hS : ∀ e ∈ [(s, t)], vars e.1 ⊆ V ∧ vars e.2 ⊆ V := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨hsV, htV⟩
  obtain ⟨U, hUo⟩ := hU s t V ⟨hs, ht, hsV, htV⟩
  refine ⟨∑ c ∈ U, Finsupp.single c 1, fun c hc => ?_, fun η => ?_⟩
  · obtain ⟨d, hd, hcd⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hcd)]
    exact hUo.1 d hd
  · rw [chiComb_sum_single, sum_chi_of_factorsOnce hE hS hUo]

/-- **Corollary 3.54(2), the indicator rule** (Paper II at main c21fa109, ALG-196): under
(A1)-(A4), over a field of characteristic `0`, if `s ≐ t` has a finite set `U` of unifiers on
`V`, up to renaming, through which every ground unifier factors in exactly one way, then
`R^V_{s,t} = Σ_{θ ∈ U} [θ]` for every indicator rule `R`, by count-faithfulness (Lemma A.10). -/
theorem isIndicatorRule_eq_sum [CharZero k] (h1 : E.FreshConstants) (hE : E.Regular)
    (h3 : E.GroundMatchingFinite) (h4 : E.RenamingsOfEquivalent) {I : E.Rule k}
    (hI : I.IsIndicatorRule) {V : Finset ℕ} {s t : RankedTerm Symbol}
    (h : IsEquationOn ar V s t) {U : Finset (E.RenamingClass V)}
    (hU : E.FactorsOnce V [(s, t)] U) : I V s t = ∑ c ∈ U, Finsupp.single c 1 := by
  have hS : ∀ e ∈ [(s, t)], vars e.1 ⊆ V ∧ vars e.2 ⊆ V := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨h.vars_left, h.vars_right⟩
  refine sub_eq_zero.1 (countFaithful h1 h3 h4 k V _ fun η => ?_)
  rw [map_sub, Pi.sub_apply, (hI h).2 η, chiComb_sum_single, sum_chi_of_factorsOnce hE hS hU,
    sub_self]

/-! ## A principal unifier when equality is syntactic -/

/-- **A principal unifier counts once** (Paper II at main c21fa109, Theorem 3.44, ALG-193, with
trivial groups): when equality modulo `E` is syntactic, as in the free theory, the count `χ_θ` of
a principal unifier `θ` of `S`, for `S` with its variables in `V`, is the indicator function of
the ground unifiers of `S` on `V`. Every ground unifier factors through `θ`, and in one way, since
`xθγ = xθ'` fixes `γ` at every variable of `xθ` (`RankedTerm.eq_on_vars_of_subst_eq`). -/
theorem chi_eq_indicator_of_principal (hfree : ∀ {s t}, E.Eqv s t → s = t) {V : Finset ℕ}
    {S : List (Equation Symbol)} (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V)
    {θ : RankedSubst ar} (hθ : Principal S θ) (η : V → E.Ground) :
    E.chi V θ η = (E.Sol V S).indicator 1 η := by
  classical
  by_cases hη : η ∈ E.Sol V S
  · obtain ⟨τ, hτ⟩ := hθ.2 _ fun e he => hfree (hη e he)
    have hτz : ∀ z : newVars V θ, RespectsArity ar (τ z) ∧ vars (τ z) = ∅ := by
      rintro ⟨z, hz⟩
      obtain ⟨x, hx, hzx⟩ := RankedSubst.mem_newVars.1 hz
      have hr : RespectsArity ar (subst τ (θ x)) := by
        rw [← hτ x]
        exact (E.rep η).respectsArity x
      have hg : vars (subst τ (θ x)) = ∅ := by
        rw [← hτ x]
        exact vars_rep η hx
      refine ⟨respectsArity_of_respectsArity_subst hr hzx, Finset.subset_empty.1 fun y hy => ?_⟩
      rw [← hg]
      exact mem_vars_subst.2 ⟨z, hzx, hy⟩
    let γ₀ : newVars V θ → E.Ground := fun z => E.groundMk (τ z) (hτz z).1 (hτz z).2
    have hγ₀ : E.Factorises V θ η γ₀ := fun x hx => by
      rw [hτ x]
      exact eqv_subst_of_vars _ fun z hz =>
        (eqv_rep_iff γ₀ (RankedSubst.vars_subset_newVars hx hz)
          (hτz ⟨z, RankedSubst.vars_subset_newVars hx hz⟩).1
          (hτz ⟨z, RankedSubst.vars_subset_newVars hx hz⟩).2).2 rfl
    have hone : E.chi V θ η = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun γ γ' => Subtype.ext (funext fun z => ?_)⟩,
        ⟨⟨γ₀, hγ₀⟩⟩⟩
      obtain ⟨x, hx, hzx⟩ := RankedSubst.mem_newVars.1 z.2
      have h := eq_on_vars_of_subst_eq ((hfree (γ.2 x hx)).trans (hfree (γ'.2 x hx)).symm) hzx
      exact (eqv_rep_rep_iff γ.1 γ'.1 z.2 z.2).1 (h ▸ Eqv.refl _)
    rw [hone, Set.indicator_of_mem hη, Pi.one_apply]
  · rw [Set.indicator_of_notMem hη, chi_eq_zero fun γ hγ => hη (mem_sol_of_factorises hS
      (fun e he => by rw [hθ.1 e he]; exact Eqv.refl _) hγ)]

/-- **A solvable list has a unifier that counts once** (Paper II at main c21fa109, Theorem 3.44,
ALG-193, with trivial groups): when equality modulo `E` is syntactic, a list of equations whose
terms respect arities and whose variables lie in `V` has no solution, and then no ground unifier
on `V`, or a principal unifier, which unifies it modulo `E` and whose count is the indicator
function of its ground unifiers on `V` (`RankedTerm.exists_principal_respectsArity`,
`chi_eq_indicator_of_principal`). -/
theorem exists_chi_eq_indicator [Nonempty Symbol] (hfree : ∀ {s t}, E.Eqv s t → s = t)
    {V : Finset ℕ} {S : List (Equation Symbol)}
    (hSr : ∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2)
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) :
    (¬ ∃ ρ, Solves S ρ) ∧ E.Sol V S = ∅ ∨ ∃ θ : RankedSubst ar, Principal S θ ∧ E.Unifies S θ ∧
      ∀ η, E.chi V θ η = (E.Sol V S).indicator 1 η := by
  by_cases h : ∃ ρ, Solves S ρ
  · obtain ⟨θ, hθ, hθr⟩ := exists_principal_respectsArity ar hSr h
    refine Or.inr ⟨⟨θ, hθr⟩, hθ, fun e he => ?_, chi_eq_indicator_of_principal hfree hS hθ⟩
    show E.Eqv (subst θ e.1) (subst θ e.2)
    rw [hθ.1 e he]
    exact Eqv.refl _
  · exact Or.inl ⟨h, Set.eq_empty_of_forall_notMem fun η hη => h ⟨_, fun e he => hfree (hη e he)⟩⟩

/-! ## One principal unifier, and the free theory -/

/-- **Corollary 3.54(2), one principal unifier** (Paper II at main c21fa109, ALG-196): under (A2),
when equality modulo `E` is syntactic, as in the free theory, every ground unifier of `S` on `V`,
for `S` with its variables in `V`, factors in exactly one way through the class of a principal
unifier `θ` of `S`: the count of `θ` is `1` there (`chi_eq_indicator_of_principal`), and so is
the count of the representative of its class (`chi_out`). -/
theorem factorsOnce_principal (hE : E.Regular) (hfree : ∀ {s t}, E.Eqv s t → s = t)
    {V : Finset ℕ} {S : List (Equation Symbol)} (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V)
    {θ : RankedSubst ar} (hθ : Principal S θ) : E.FactorsOnce V S {Quot.mk _ θ} := by
  classical
  refine ⟨fun c hc => ⟨θ, (Finset.mem_singleton.1 hc).symm, fun e he => ?_⟩, fun η hη => ?_⟩
  · show E.Eqv (subst θ e.1) (subst θ e.2)
    rw [hθ.1 e he]
    exact Eqv.refl _
  · have h1 : E.chi V (Quot.out (Quot.mk (E.Renaming V) θ : E.RenamingClass V)) η = 1 := by
      rw [chi_out hE, chi_eq_indicator_of_principal hfree hS hθ, Set.indicator_of_mem hη,
        Pi.one_apply]
    obtain ⟨hsub, ⟨γ, hγ⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    refine ⟨⟨⟨_, Finset.mem_singleton_self _⟩, γ⟩, hγ, ?_⟩
    rintro ⟨⟨c, hc⟩, γ'⟩ hγ'
    obtain rfl := Finset.mem_singleton.1 hc
    obtain rfl : γ' = γ := congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨γ', hγ'⟩ ⟨γ, hγ⟩)
    rfl

/-- When equality modulo `E` is syntactic, a list of equations with no solution has no ground
unifier, so every ground unifier factors in exactly one way through the empty set. -/
theorem factorsOnce_empty (hfree : ∀ {s t}, E.Eqv s t → s = t) {V : Finset ℕ}
    {S : List (Equation Symbol)} (hn : ¬ ∃ ρ, Solves S ρ) : E.FactorsOnce V S ∅ :=
  ⟨fun c hc => absurd hc (Finset.notMem_empty c),
    fun _ hη => absurd ⟨_, fun e he => hfree (hη e he)⟩ hn⟩

/-- **Corollary 3.54(2), property (F) by principal unifiers** (Paper II at main c21fa109,
ALG-196): under (A2), over a nonempty signature, when equality modulo `E` is syntactic, `E` has
property (F), by the set of one principal unifier for each solvable equation
(`factorsOnce_principal`) and the empty set for the others (`factorsOnce_empty`). -/
theorem propertyF_of_principal [Nonempty Symbol] (hE : E.Regular)
    (hfree : ∀ {s t}, E.Eqv s t → s = t) : E.PropertyF k := by
  refine propertyF_of_factorsOnce hE fun s t V h => ?_
  have hS : ∀ e ∈ [(s, t)], vars e.1 ⊆ V ∧ vars e.2 ⊆ V := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨h.vars_left, h.vars_right⟩
  have hSr : ∀ e ∈ [(s, t)], RespectsArity ar e.1 ∧ RespectsArity ar e.2 := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨h.left, h.right⟩
  by_cases hsol : ∃ ρ, Solves [(s, t)] ρ
  · obtain ⟨θ, hθ, hθr⟩ := exists_principal_respectsArity ar hSr hsol
    exact ⟨{Quot.mk _ ⟨θ, hθr⟩}, factorsOnce_principal hE hfree hS hθ⟩
  · exact ⟨∅, factorsOnce_empty hfree hsol⟩

/-- **Corollary 3.54(2), the indicator rule by principal unifiers** (Paper II at main c21fa109,
ALG-196): under (A1)-(A4), over a field of characteristic `0`, when equality modulo `E` is
syntactic, every indicator rule takes an equation `s ≐ t` on `V` to `[θ]` for each principal
unifier `θ` of it, and to `0` when it has no solution (`isIndicatorRule_eq_sum`). -/
theorem isIndicatorRule_eq_principal [CharZero k] (h1 : E.FreshConstants) (hE : E.Regular)
    (h3 : E.GroundMatchingFinite) (h4 : E.RenamingsOfEquivalent)
    (hfree : ∀ {s t}, E.Eqv s t → s = t) {I : E.Rule k} (hI : I.IsIndicatorRule)
    {V : Finset ℕ} {s t : RankedTerm Symbol} (h : IsEquationOn ar V s t) :
    (∀ θ : RankedSubst ar, Principal [(s, t)] θ → I V s t = Finsupp.single (Quot.mk _ θ) 1) ∧
      ((¬ ∃ ρ, Solves [(s, t)] ρ) → I V s t = 0) := by
  have hS : ∀ e ∈ [(s, t)], vars e.1 ⊆ V ∧ vars e.2 ⊆ V := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨h.vars_left, h.vars_right⟩
  refine ⟨fun θ hθ => ?_, fun hn => ?_⟩
  · rw [isIndicatorRule_eq_sum h1 hE h3 h4 hI h (factorsOnce_principal hE hfree hS hθ),
      Finset.sum_singleton]
  · rw [isIndicatorRule_eq_sum h1 hE h3 h4 hI h (factorsOnce_empty hfree hn), Finset.sum_empty]

/-- **Corollary 3.54(2), its last sentence, in part** (Paper II at main c21fa109, ALG-196): in the
free theory, every ground unifier of `S` on `V`, for `S` with its variables in `V`, factors in
exactly one way through the class of a principal unifier, a principal solution of the core. -/
theorem free_factorsOnce {V : Finset ℕ} {S : List (Equation Symbol)}
    (hS : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) {θ : RankedSubst ar} (hθ : Principal S θ) :
    (free Symbol ar).FactorsOnce V S {Quot.mk _ θ} :=
  factorsOnce_principal free_regular free_eqv_iff_eq.1 hS hθ

/-- **Corollary 3.54(2), its last sentence, property (F)** (Paper II at main c21fa109, ALG-196):
over a nonempty signature, the free theory has property (F), by the set of one principal unifier
for each solvable equation. -/
theorem free_propertyF [Nonempty Symbol] : (free Symbol ar).PropertyF k :=
  propertyF_of_principal free_regular free_eqv_iff_eq.1

/-- **Corollary 3.54(2), its last sentence, the indicator rule** (Paper II at main c21fa109,
ALG-196): over a field of characteristic `0` and a signature with infinitely many constants,
every indicator rule of the free theory takes an equation `s ≐ t` on `V` to `[θ]` for each
principal unifier `θ` of it, and to `0` when it has no solution. -/
theorem free_isIndicatorRule [CharZero k] (hc : {c : Symbol | ar c = 0}.Infinite)
    {I : (free Symbol ar).Rule k} (hI : I.IsIndicatorRule) {V : Finset ℕ}
    {s t : RankedTerm Symbol} (h : IsEquationOn ar V s t) :
    (∀ θ : RankedSubst ar, Principal [(s, t)] θ → I V s t = Finsupp.single (Quot.mk _ θ) 1) ∧
      ((¬ ∃ ρ, Solves [(s, t)] ρ) → I V s t = 0) :=
  isIndicatorRule_eq_principal (free_freshConstants hc) free_regular free_groundMatchingFinite
    free_renamingsOfEquivalent free_eqv_iff_eq.1 hI h

end EquationalTheory

end Contraction
