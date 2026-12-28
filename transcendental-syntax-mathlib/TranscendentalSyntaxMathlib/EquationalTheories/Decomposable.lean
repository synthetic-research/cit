import TranscendentalSyntaxMathlib.EquationalTheories.Elimination
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Decomposable theories

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), the paragraph before
Theorem 3.43 (ALG-200), and the proof of Theorem 3.43 in Appendix A:

* the size of an equation `s ≐ t`, the number of occurrences of symbols and variables in `s`
  and `t`: as Paper II prints the terms, with the `nil` that closes the tuple of an application
  of two arguments or more (`eqnTupleSize`), and in function notation (`eqnSize`);
* `E` is *decomposable* for a size `μ` of equations (`EquationalTheory.Decomposable`) when every
  equation `s ≐ t` with `s ≠_E t` that is not of the form `x ≐ u` or `u ≐ x`, for a variable `x`
  that does not occur in `u`, has finitely many finite sets `F₁, …, Fₘ` of equations smaller in
  `μ`, with their variables among those of `s` and `t`, such that a substitution unifies `s ≐ t`
  exactly when it unifies all the equations of some `Fⱼ`;
* **Theorem 3.43** (*Decomposable theories*): if `E` is regular and decomposable for a size of
  equations, then for every finite set `S` of equations with its variables in a finite set `V`,
  the indicator function of `Sol^V(S)` is `χ_R` for a finite combination `R`, with integer
  coefficients, of solved unifiers of `S` on `V` (`EquationalTheory.exists_solvedCombination`);
  in particular, `E` has property (F) (`EquationalTheory.propertyF_of_decomposable`), over every
  ring. The proof uses only that sizes are natural numbers, so the theorem holds for Paper II's
  size, `eqnTupleSize`, and for every other, `eqnSize` among them.

The proof is the paper's: it removes a trivial equation, eliminates a variable `x` by the
substitution `{x ↦ t}` (`EquationalTheories/Elimination.lean`), whose counts are those of the
rest on `V ∖ {x}` (`SolvedCombination.elim`), or splits an equation by inclusion–exclusion over
the sets `Fⱼ` (`solvedCombination_inclusion_exclusion`). The induction is on the number of
variables of `V`, and then on the multiset of the sizes of the equations of `S`, in the
Dershowitz–Manna order (`Multiset.IsDershowitzMannaLT`): each step removes an equation, or
replaces one by finitely many smaller ones. The paper's measure, the largest size and then the
number of equations of that size, also decreases when the equation split is a largest one; this
order lets any equation be split first. Finite sets of equations are lists.

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `Equation`, `subst`,
`RespectsArity` and `respectsArity_subst`. From this package: from `Terms.lean`, `size`,
`tupleSize`, and `vars` with `vars_var`; from `Theories.lean`, `EquationalTheory`, `Regular`,
`Eqv` with `Eqv.refl` and `Eqv.symm`, and `eqv_subst`; from `Substitutions.lean`, `RankedSubst`
with `id` and `coe_id`, `respectsArity`, `andThen`, `newVars` and `mem_newVars`, and, in
`EquationalTheory`, `Ground`, `rep` with `eqv_rep_rep_iff`, `Unifies`, `Sol`, `Solved` and
`RenamingClass`; from `Counts.lean`, `chi` with `chi_out`, `chiComb` with `chiComb_apply`,
`chiComb_single`, `chiComb_mapDomain` and `chiComb_intCast`, and `PropertyF`; from
`Elimination.lean`, `substEquations`, `RankedSubst.single`, `vars_subst_single_subset`,
`unifies_cons`, `unifies_append`, `mem_sol_append`, `sol_eq_of_unifies_iff`,
`chi_single_andThen_of`, `chi_single_andThen_of_not`, `mem_sol_cons_var_iff`,
`notMem_sol_cons_var`, `solved_single_andThen`, `unifies_single_andThen` and
`singleAndThenClass` with `singleAndThenClass_eq`.

From Mathlib, the main notions only: `Multiset.IsDershowitzMannaLT` and its well-foundedness,
`Finsupp.mapDomain`, and `Set.indicator` with `Set.indicator_union_add_inter_apply`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars mem_newVars)

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- The size of an equation `s ≐ t` in function notation: the number of occurrences of symbols
and variables in `s` and `t`, each application counting its symbol once. -/
def eqnSize (e : Equation Symbol) : ℕ :=
  size e.1 + size e.2

/-- The size of an equation `s ≐ t` as Paper II prints its terms (the paragraph before
Theorem 3.43, ALG-200): the number of occurrences of symbols and variables in `s` and `t`, with
the `nil` that closes the tuple of each application of two arguments or more. -/
def eqnTupleSize (e : Equation Symbol) : ℕ :=
  tupleSize e.1 + tupleSize e.2

/-- Removing an equation, or replacing it by smaller ones, decreases the multiset of the sizes
in the Dershowitz–Manna order, for every size `μ` of equations. -/
theorem isDershowitzMannaLT_append (μ : Equation Symbol → ℕ) (S W : List (Equation Symbol))
    (e : Equation Symbol) (hW : ∀ e' ∈ W, μ e' < μ e) :
    Multiset.IsDershowitzMannaLT (((S ++ W).map μ : List ℕ) : Multiset ℕ)
      (((e :: S).map μ : List ℕ) : Multiset ℕ) := by
  refine ⟨(S.map μ : Multiset ℕ), (W.map μ : Multiset ℕ), {μ e}, by simp, ?_, ?_, ?_⟩
  · rw [List.map_append, ← Multiset.coe_add]
  · rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]
  · intro y hy
    rw [Multiset.mem_coe, List.mem_map] at hy
    obtain ⟨e', he', rfl⟩ := hy
    exact ⟨μ e, Multiset.mem_singleton_self _, hW e' he'⟩

namespace EquationalTheory

variable (E : EquationalTheory Symbol ar)

/-- Decomposable theories (Paper II (Algebra) at main c21fa109, the paragraph before Theorem
3.43, ALG-200), for a size `μ` of equations: every equation `s ≐ t` between ranked terms with
`s ≠_E t` that is not of the form `x ≐ u` or `u ≐ x`, for a variable `x` that does not occur in
the term `u`, has finitely many finite sets `F₁, …, Fₘ` of equations, `m ≥ 0`, each equation
smaller than `s ≐ t` in `μ` and with its variables among those of `s` and `t`, such that a
substitution unifies `s ≐ t` exactly when it unifies all the equations of some `Fⱼ`. The sets
are lists, of equations between ranked terms. Paper II's size is `eqnTupleSize`; Theorem 3.43
holds for every `μ`, `eqnSize` among them. -/
def Decomposable (μ : Equation Symbol → ℕ) : Prop :=
  ∀ s t : RankedTerm Symbol, RespectsArity ar s → RespectsArity ar t → ¬ E.Eqv s t →
    (∀ x, s = .var x → x ∈ vars t) → (∀ x, t = .var x → x ∈ vars s) →
    ∃ Fs : List (List (Equation Symbol)),
      (∀ F ∈ Fs, ∀ e ∈ F, RespectsArity ar e.1 ∧ RespectsArity ar e.2 ∧
        μ e < μ (s, t) ∧ vars e.1 ∪ vars e.2 ⊆ vars s ∪ vars t) ∧
      ∀ θ : RankedSubst ar, E.Eqv (subst θ s) (subst θ t) ↔ ∃ F ∈ Fs, E.Unifies F θ

/-- `f` is `χ_R` for a finite combination `R`, with integer coefficients, of solved unifiers of
`S` on `V`, up to renaming: the conclusion of Theorem 3.43 when `f` is the indicator function
of `Sol^V(S)`. A class counts as a solved unifier of `S` when one of its members is solved and
unifies `S`. -/
def SolvedCombination (V : Finset ℕ) (S : List (Equation Symbol)) (f : (V → E.Ground) → ℤ) :
    Prop :=
  ∃ R : E.RenamingClass V →₀ ℤ,
    (∀ c ∈ R.support, ∃ θ : RankedSubst ar, Quot.mk _ θ = c ∧ E.Solved V θ ∧ E.Unifies S θ) ∧
    ∀ η, E.chiComb ℤ V R η = f η

variable {E}

/-! ## Solved combinations -/

namespace SolvedCombination

variable {V : Finset ℕ} {S S' : List (Equation Symbol)} {f g : (V → E.Ground) → ℤ}

/-- The empty combination has the count `0`. -/
theorem zero : E.SolvedCombination V S 0 :=
  ⟨0, fun c hc => by simp at hc, fun η => by simp⟩

/-- Sums of solved combinations. -/
theorem add (hf : E.SolvedCombination V S f) (hg : E.SolvedCombination V S g) :
    E.SolvedCombination V S (f + g) := by
  classical
  obtain ⟨R, hR, hRf⟩ := hf
  obtain ⟨R', hR', hR'g⟩ := hg
  refine ⟨R + R', fun c hc => ?_, fun η => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
    · exact hR c hc
    · exact hR' c hc
  · rw [map_add, Pi.add_apply, hRf, hR'g, Pi.add_apply]

/-- Negatives of solved combinations. -/
theorem neg (hf : E.SolvedCombination V S f) : E.SolvedCombination V S (-f) := by
  obtain ⟨R, hR, hRf⟩ := hf
  refine ⟨-R, fun c hc => hR c (by rwa [Finsupp.support_neg] at hc), fun η => ?_⟩
  rw [map_neg, Pi.neg_apply, hRf, Pi.neg_apply]

/-- Differences of solved combinations. -/
theorem sub (hf : E.SolvedCombination V S f) (hg : E.SolvedCombination V S g) :
    E.SolvedCombination V S (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- A solved combination of unifiers of `S` is one of unifiers of `S'` when every unifier of `S`
unifies `S'`. -/
theorem mono (h : ∀ θ : RankedSubst ar, E.Unifies S θ → E.Unifies S' θ)
    (hf : E.SolvedCombination V S f) : E.SolvedCombination V S' f := by
  obtain ⟨R, hR, hRf⟩ := hf
  refine ⟨R, fun c hc => ?_, hRf⟩
  obtain ⟨θ, hθ, hs, hu⟩ := hR c hc
  exact ⟨θ, hθ, hs, h θ hu⟩

/-- A solved combination for `f` is one for every function equal to `f`. -/
theorem of_eq (hf : E.SolvedCombination V S f) (h : ∀ η, f η = g η) :
    E.SolvedCombination V S g :=
  funext h ▸ hf

end SolvedCombination

/-! ## The empty list -/

/-- The identity is solved on every set of variables. -/
theorem solved_id (V : Finset ℕ) : E.Solved V RankedSubst.id := by
  intro x hx y hy
  simp only [RankedSubst.coe_id, vars_var, Finset.mem_singleton] at hy
  subst hy
  exact ⟨hx, Eqv.refl _⟩

/-- The identity counts every ground substitution once. -/
theorem chi_id (V : Finset ℕ) (η : V → E.Ground) : E.chi V RankedSubst.id η = 1 := by
  have hN : ∀ z, z ∈ newVars V (RankedSubst.id : RankedSubst ar) ↔ z ∈ V := fun z => by
    simp [mem_newVars]
  rw [chi, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (funext fun z => ?_)⟩,
    ⟨⟨fun z => η ⟨z, (hN z).1 z.2⟩, fun x hx => ?_⟩⟩⟩
  · have ha : E.Eqv (E.rep a.1 z) (E.rep η z) := a.2 z ((hN z).1 z.2)
    have hb : E.Eqv (E.rep b.1 z) (E.rep η z) := b.2 z ((hN z).1 z.2)
    rw [eqv_rep_rep_iff a.1 η z.2 ((hN z).1 z.2)] at ha
    rw [eqv_rep_rep_iff b.1 η z.2 ((hN z).1 z.2)] at hb
    exact ha.trans hb.symm
  · show E.Eqv (E.rep _ x) (E.rep η x)
    rw [eqv_rep_rep_iff _ η ((hN x).2 hx) hx]

/-- Theorem 3.43 for the empty list: the identity, once. -/
theorem solvedCombination_nil (hE : E.Regular) (V : Finset ℕ) :
    E.SolvedCombination V [] ((E.Sol V []).indicator 1) := by
  have hsol : ∀ η, η ∈ E.Sol V [] := fun η e he => by simp at he
  refine ⟨Finsupp.single (Quot.mk _ RankedSubst.id) 1, fun c hc => ?_, fun η => ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
    exact ⟨RankedSubst.id, rfl, solved_id V, fun e he => by simp at he⟩
  · rw [chiComb_single, chi_out hE, chi_id, Set.indicator_of_mem (hsol η)]
    simp

/-! ## Eliminating a variable -/

/-- Theorem 3.43 for `x ≐ t` and `S`, with `x` not in `t`, from Theorem 3.43 for
`S{x ↦ t}` on `V ∖ {x}`: `R := Σ_ρ R'(ρ) [{x ↦ t}ρ]`. -/
theorem SolvedCombination.elim (hE : E.Regular) {V : Finset ℕ} {x : ℕ} (hx : x ∈ V)
    {t : RankedTerm Symbol} (ht : RespectsArity ar t) (hxt : x ∉ vars t)
    (htV : vars t ⊆ V.erase x) {S : List (Equation Symbol)}
    (hSV : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V)
    (ih : E.SolvedCombination (V.erase x) (substEquations (RankedSubst.single x t ht) S)
      ((E.Sol (V.erase x) (substEquations (RankedSubst.single x t ht) S)).indicator 1)) :
    E.SolvedCombination V ((.var x, t) :: S) ((E.Sol V ((.var x, t) :: S)).indicator 1) := by
  classical
  obtain ⟨R', hR', hR'χ⟩ := ih
  refine ⟨Finsupp.mapDomain (singleAndThenClass ht htV) R', fun c hc => ?_, fun η => ?_⟩
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨ρ, rfl, hρs, hρu⟩ := hR' c' hc'
    exact ⟨(RankedSubst.single x t ht).andThen ρ, rfl, solved_single_andThen ht htV hρs,
      unifies_single_andThen ht hxt hρu⟩
  · rw [chiComb_mapDomain]
    simp only [singleAndThenClass_eq, chi_out hE]
    by_cases hc : E.Eqv (subst (E.rep η) t) (E.rep η x)
    · simp only [chi_single_andThen_of hx ht htV _ η hc]
      rw [← chiComb_apply, hR'χ]
      by_cases hs : Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η ∈
          E.Sol (V.erase x) (substEquations (RankedSubst.single x t ht) S)
      · rw [Set.indicator_of_mem hs,
          Set.indicator_of_mem ((mem_sol_cons_var_iff ht htV hSV η hc).2 hs)]
        rfl
      · rw [Set.indicator_of_notMem hs,
          Set.indicator_of_notMem fun h => hs ((mem_sol_cons_var_iff ht htV hSV η hc).1 h)]
    · simp only [chi_single_andThen_of_not hx ht htV _ η hc, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]
      rw [Set.indicator_of_notMem (notMem_sol_cons_var η hc)]

/-! ## Splitting an equation -/

/-- Inclusion–exclusion over the lists `F ∈ Fs`: the indicator function of the ground unifiers
of `U` that unify some `F ∈ Fs` is a solved combination for `S` when, for every nonempty
sublist `T` of `Fs`, the indicator function of the ground unifiers of `U` and of all the lists of
`T` is one. -/
theorem solvedCombination_inclusion_exclusion {V : Finset ℕ} {S : List (Equation Symbol)}
    (Fs : List (List (Equation Symbol))) (U : List (Equation Symbol))
    (h : ∀ T : List (List (Equation Symbol)), T.Sublist Fs → T ≠ [] →
      E.SolvedCombination V S ((E.Sol V (U ++ T.flatten)).indicator 1)) :
    E.SolvedCombination V S ({η | η ∈ E.Sol V U ∧ ∃ F ∈ Fs, η ∈ E.Sol V F}.indicator 1) := by
  induction Fs generalizing U with
  | nil =>
    refine SolvedCombination.zero.of_eq fun η => ?_
    simp
  | cons F Fs ih =>
    have h1 := h [F] ((List.nil_sublist Fs).cons_cons F) (List.cons_ne_nil _ _)
    have h2 := ih U fun T hT hne => h T (hT.cons F) hne
    have h3 := ih (U ++ F) fun T hT hne => by
      have h' := h (F :: T) (hT.cons_cons F) (List.cons_ne_nil _ _)
      rwa [List.flatten_cons, ← List.append_assoc] at h'
    have hunion : E.Sol V (U ++ [F].flatten) ∪ {η | η ∈ E.Sol V U ∧ ∃ F' ∈ Fs, η ∈ E.Sol V F'} =
        {η | η ∈ E.Sol V U ∧ ∃ F' ∈ F :: Fs, η ∈ E.Sol V F'} := by
      ext η
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.flatten_cons, List.flatten_nil,
        List.append_nil, mem_sol_append, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hc⟩)
        · exact ⟨ha, Or.inl hb⟩
        · exact ⟨ha, Or.inr hc⟩
      · rintro ⟨ha, hb | hc⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩
    have hinter : E.Sol V (U ++ [F].flatten) ∩ {η | η ∈ E.Sol V U ∧ ∃ F' ∈ Fs, η ∈ E.Sol V F'} =
        {η | η ∈ E.Sol V (U ++ F) ∧ ∃ F' ∈ Fs, η ∈ E.Sol V F'} := by
      ext η
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.flatten_cons, List.flatten_nil,
        List.append_nil, mem_sol_append]
      constructor
      · rintro ⟨⟨ha, hb⟩, -, hc⟩
        exact ⟨⟨ha, hb⟩, hc⟩
      · rintro ⟨⟨ha, hb⟩, hc⟩
        exact ⟨⟨ha, hb⟩, ha, hc⟩
    refine ((h1.add h2).sub h3).of_eq fun η => ?_
    have key := Set.indicator_union_add_inter_apply (1 : (V → E.Ground) → ℤ)
      (E.Sol V (U ++ [F].flatten)) {η | η ∈ E.Sol V U ∧ ∃ F' ∈ Fs, η ∈ E.Sol V F'} η
    rw [hunion, hinter] at key
    rw [Pi.sub_apply, Pi.add_apply, ← key, add_sub_cancel_right]

/-! ## Theorem 3.43 -/

/-- **Decomposable theories** (Paper II (Algebra) at main c21fa109, Theorem 3.43, ALG-200): if
`E` is regular and decomposable for a size `μ` of equations, Paper II's `eqnTupleSize` or any
other, then for every finite set `S` of equations between ranked terms with its variables in a
finite set `V`, the indicator function of `Sol^V(S)` is `χ_R` for a finite combination `R`, with
integer coefficients, of solved unifiers of `S` on `V`, up to renaming. -/
theorem exists_solvedCombination (hE : E.Regular) {μ : Equation Symbol → ℕ}
    (hD : E.Decomposable μ) (V : Finset ℕ)
    (S : List (Equation Symbol)) (hS : ∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2)
    (hV : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) :
    E.SolvedCombination V S ((E.Sol V S).indicator 1) := by
  suffices key : ∀ (n : ℕ) (V : Finset ℕ), V.card = n → ∀ (M : Multiset ℕ)
      (S : List (Equation Symbol)), ((S.map μ : List ℕ) : Multiset ℕ) = M →
      (∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2) →
      (∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) →
      E.SolvedCombination V S ((E.Sol V S).indicator 1) from
    key _ V rfl _ S rfl hS hV
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro V hVn M
  induction M using (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction with
  | _ M IHM =>
  intro S hM hS hV
  rcases S with _ | ⟨⟨s, t⟩, S'⟩
  · exact solvedCombination_nil hE V
  have hst := hS (s, t) List.mem_cons_self
  have hstV := hV (s, t) List.mem_cons_self
  have hS' : ∀ e ∈ S', RespectsArity ar e.1 ∧ RespectsArity ar e.2 :=
    fun e he => hS e (List.mem_cons_of_mem _ he)
  have hV' : ∀ e ∈ S', vars e.1 ⊆ V ∧ vars e.2 ⊆ V :=
    fun e he => hV e (List.mem_cons_of_mem _ he)
  -- the induction hypothesis on the lists with `s ≐ t` replaced by smaller equations
  have hsmaller : ∀ W : List (Equation Symbol), (∀ e ∈ W, μ e < μ (s, t)) →
      (∀ e ∈ W, RespectsArity ar e.1 ∧ RespectsArity ar e.2) →
      (∀ e ∈ W, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) →
      E.SolvedCombination V (S' ++ W) ((E.Sol V (S' ++ W)).indicator 1) := by
    intro W hW h1 h2
    refine IHM _ (hM ▸ isDershowitzMannaLT_append μ S' W (s, t) hW) (S' ++ W) rfl ?_ ?_
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hS' e he
      · exact h1 e he
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hV' e he
      · exact h2 e he
  -- eliminating a variable `x` by `{x ↦ u}`
  have helim : ∀ (x : ℕ) (u : RankedTerm Symbol), x ∈ V → RespectsArity ar u → x ∉ vars u →
      vars u ⊆ V →
      E.SolvedCombination V ((.var x, u) :: S') ((E.Sol V ((.var x, u) :: S')).indicator 1) := by
    intro x u hx hu hxu huV
    have huV' : vars u ⊆ V.erase x :=
      fun w hw => Finset.mem_erase.2 ⟨fun h => hxu (h ▸ hw), huV hw⟩
    refine SolvedCombination.elim hE hx hu hxu huV' hV'
      (IHn _ ?_ (V.erase x) rfl _ _ rfl ?_ ?_)
    · rw [← hVn]
      exact Finset.card_erase_lt_of_mem hx
    · intro e he
      rw [substEquations, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact ⟨respectsArity_subst ar (RankedSubst.single x u hu).respectsArity _ (hS' e₀ he₀).1,
        respectsArity_subst ar (RankedSubst.single x u hu).respectsArity _ (hS' e₀ he₀).2⟩
    · intro e he
      rw [substEquations, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact ⟨vars_subst_single_subset hu huV' (hV' e₀ he₀).1,
        vars_subst_single_subset hu huV' (hV' e₀ he₀).2⟩
  by_cases htriv : E.Eqv s t
  · -- a trivial equation
    have hiff : ∀ θ : RankedSubst ar, E.Unifies (S' ++ []) θ ↔ E.Unifies ((s, t) :: S') θ :=
      fun θ => by
        rw [List.append_nil, unifies_cons]
        exact ⟨fun h => ⟨eqv_subst htriv θ.respectsArity, h⟩, fun h => h.2⟩
    have h := hsmaller [] (by simp) (by simp) (by simp)
    rw [sol_eq_of_unifies_iff hiff] at h
    exact h.mono fun θ => (hiff θ).1
  by_cases hl : ∃ x, s = .var x ∧ x ∉ vars t
  · obtain ⟨x, rfl, hxt⟩ := hl
    exact helim x t (hstV.1 (by simp)) hst.2 hxt hstV.2
  by_cases hr : ∃ x, t = .var x ∧ x ∉ vars s
  · obtain ⟨x, rfl, hxs⟩ := hr
    have h := helim x s (hstV.2 (by simp)) hst.1 hxs hstV.1
    have hiff : ∀ θ : RankedSubst ar,
        E.Unifies ((.var x, s) :: S') θ ↔ E.Unifies ((s, .var x) :: S') θ := fun θ => by
      rw [unifies_cons, unifies_cons]
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    rw [sol_eq_of_unifies_iff hiff] at h
    exact h.mono fun θ => (hiff θ).1
  -- splitting `s ≐ t` by decomposability
  obtain ⟨Fs, hFs, hdec⟩ := hD s t hst.1 hst.2 htriv
    (fun x hx => by
      by_contra h
      exact hl ⟨x, hx, h⟩)
    (fun x hx => by
      by_contra h
      exact hr ⟨x, hx, h⟩)
  have hsol : E.Sol V ((s, t) :: S') = {η | η ∈ E.Sol V S' ∧ ∃ F ∈ Fs, η ∈ E.Sol V F} := by
    ext η
    show E.Unifies ((s, t) :: S') (E.rep η) ↔
      E.Unifies S' (E.rep η) ∧ ∃ F ∈ Fs, E.Unifies F (E.rep η)
    rw [unifies_cons, hdec]
    exact And.comm
  rw [hsol]
  refine solvedCombination_inclusion_exclusion Fs S' fun T hT hne => ?_
  have hW : ∀ e ∈ T.flatten, μ e < μ (s, t) ∧
      (RespectsArity ar e.1 ∧ RespectsArity ar e.2) ∧ (vars e.1 ⊆ V ∧ vars e.2 ⊆ V) := by
    intro e he
    obtain ⟨F, hF, heF⟩ := List.mem_flatten.1 he
    obtain ⟨h1, h2, h3, h4⟩ := hFs F (hT.subset hF) e heF
    have hsub : vars e.1 ∪ vars e.2 ⊆ V := fun w hw => by
      rcases Finset.mem_union.1 (h4 hw) with hw' | hw'
      · exact hstV.1 hw'
      · exact hstV.2 hw'
    exact ⟨h3, ⟨h1, h2⟩, fun w hw => hsub (Finset.mem_union_left _ hw),
      fun w hw => hsub (Finset.mem_union_right _ hw)⟩
  refine (hsmaller T.flatten (fun e he => (hW e he).1) (fun e he => (hW e he).2.1)
    (fun e he => (hW e he).2.2)).mono fun θ hθ => ?_
  rw [unifies_append] at hθ
  rw [unifies_cons, hdec]
  obtain ⟨F, hF⟩ := List.exists_mem_of_ne_nil T hne
  exact ⟨⟨F, hT.subset hF, fun e he => hθ.2 e (List.mem_flatten.2 ⟨F, hF, he⟩)⟩, hθ.1⟩

/-- **Decomposable theories**, the last claim (Paper II (Algebra) at main c21fa109,
Theorem 3.43, ALG-200): a regular theory decomposable for some size of equations has property
(F), with the integer coefficients of `exists_solvedCombination` in any ring. -/
theorem propertyF_of_decomposable (hE : E.Regular) {μ : Equation Symbol → ℕ}
    (hD : E.Decomposable μ) (K : Type*) [Ring K] : E.PropertyF K := by
  intro s t hs ht V hsV htV
  obtain ⟨R, hR, hχ⟩ := exists_solvedCombination hE hD V [(s, t)] (by simp [hs, ht])
    (by simp [hsV, htV])
  refine ⟨R.mapRange Int.cast Int.cast_zero, fun c hc => ?_, fun η => ?_⟩
  · obtain ⟨θ, hθ, -, hU⟩ := hR c (Finsupp.support_mapRange hc)
    exact ⟨θ, hθ, hU⟩
  · rw [chiComb_intCast, hχ]
    by_cases h : η ∈ E.Sol V [(s, t)]
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp

end EquationalTheory

end Contraction
