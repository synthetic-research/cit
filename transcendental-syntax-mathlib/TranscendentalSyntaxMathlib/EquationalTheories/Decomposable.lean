import TranscendentalSyntaxMathlib.EquationalTheories.Counts
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Decomposable theories

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), the paragraph before
Theorem 3.43 (ALG-200), and the proof of Theorem 3.43 in Appendix A:

* the size of an equation `s ≐ t`, the number of occurrences of symbols and variables in `s`
  and `t` (`eqnSize`);
* `E` is *decomposable* (`EquationalTheory.Decomposable`) when every equation `s ≐ t` with
  `s ≠_E t` that is not of the form `x ≐ u` or `u ≐ x`, for a variable `x` that does not occur
  in `u`, has finitely many finite sets `F₁, …, Fₘ` of smaller equations, with their variables
  among those of `s` and `t`, such that a substitution unifies `s ≐ t` exactly when it unifies
  all the equations of some `Fⱼ`;
* **Theorem 3.43** (*Decomposable theories*): if `E` is regular and decomposable, then for every
  finite set `S` of equations with its variables in a finite set `V`, the indicator function of
  `Sol^V(S)` is `χ_R` for a finite combination `R`, with integer coefficients, of solved
  unifiers of `S` on `V` (`EquationalTheory.exists_solvedCombination`); in particular, `E` has
  property (F) (`EquationalTheory.propertyF_of_decomposable`), over every ring.

The proof is the paper's: it removes a trivial equation, eliminates a variable `x` by the
substitution `{x ↦ t}` (`RankedSubst.single`), whose counts are those of the rest on
`V ∖ {x}` (`chi_single_andThen_of`), or splits an equation by inclusion–exclusion over the sets
`Fⱼ` (`solvedCombination_inclusion_exclusion`). The induction is on the number of variables of
`V`, and then on the multiset of the sizes of the equations of `S`, in the Dershowitz–Manna order
(`Multiset.IsDershowitzMannaLT`): each step removes an equation, or replaces one by finitely
many smaller ones. The paper's measure, the largest size and then the number of equations of
that size, also decreases when the equation split is a largest one; this order lets any equation
be split first. Finite sets of equations are lists.

From Mathlib: `Multiset.IsDershowitzMannaLT` and its well-foundedness, `Finsupp.mapDomain`,
`Quot.map`, and `Set.indicator` with `Set.indicator_union_add_inter_apply`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- The size of an equation `s ≐ t`: the number of occurrences of symbols and variables in `s`
and `t`. -/
def eqnSize (e : Equation Symbol) : ℕ :=
  size e.1 + size e.2

/-- The equations of `S` with the substitution `σ` applied to both sides. -/
def substEquations (σ : ℕ → RankedTerm Symbol) (S : List (Equation Symbol)) :
    List (Equation Symbol) :=
  S.map fun e => (subst σ e.1, subst σ e.2)

/-- Removing an equation, or replacing it by smaller ones, decreases the multiset of the sizes
in the Dershowitz–Manna order. -/
theorem isDershowitzMannaLT_append (S W : List (Equation Symbol)) (e : Equation Symbol)
    (hW : ∀ e' ∈ W, eqnSize e' < eqnSize e) :
    Multiset.IsDershowitzMannaLT (((S ++ W).map eqnSize : List ℕ) : Multiset ℕ)
      (((e :: S).map eqnSize : List ℕ) : Multiset ℕ) := by
  refine ⟨(S.map eqnSize : Multiset ℕ), (W.map eqnSize : Multiset ℕ), {eqnSize e}, by simp,
    ?_, ?_, ?_⟩
  · rw [List.map_append, ← Multiset.coe_add]
  · rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm]
  · intro y hy
    rw [Multiset.mem_coe, List.mem_map] at hy
    obtain ⟨e', he', rfl⟩ := hy
    exact ⟨eqnSize e, Multiset.mem_singleton_self _, hW e' he'⟩

namespace RankedSubst

/-- `{x ↦ t}`: the substitution of `t` for the variable `x`. -/
def single (x : ℕ) (t : RankedTerm Symbol) (ht : RespectsArity ar t) : RankedSubst ar where
  toFun y := if y = x then t else .var y
  respectsArity y := by
    split
    · exact ht
    · trivial

/-- `{x ↦ t}` sends `x` to `t`. -/
theorem single_apply_self (x : ℕ) {t : RankedTerm Symbol} (ht : RespectsArity ar t) :
    single x t ht x = t :=
  ite_eq_left rfl

/-- `{x ↦ t}` fixes the other variables. -/
theorem single_apply_of_ne {x y : ℕ} {t : RankedTerm Symbol} (ht : RespectsArity ar t)
    (h : y ≠ x) : single x t ht y = .var y :=
  ite_eq_right h

/-- `{x ↦ t}` fixes the terms without `x`. -/
theorem subst_single_of_notMem {x : ℕ} {t : RankedTerm Symbol} (ht : RespectsArity ar t)
    {u : RankedTerm Symbol} (hu : x ∉ vars u) : subst (single x t ht) u = u := by
  conv_rhs => rw [← subst_var_self u]
  exact subst_congr fun y hy => single_apply_of_ne ht fun h => hu (h ▸ hy)

/-- Substituting `θγ` is substituting `θ`, then `γ`. -/
theorem subst_andThen (θ γ : RankedSubst ar) (u : RankedTerm Symbol) :
    subst (θ.andThen γ) u = subst γ (subst θ u) :=
  (subst_subst _ _ u).symm

end RankedSubst

/-- The variables of `u{x ↦ t}` lie in `V ∖ {x}` when those of `u` lie in `V` and those of `t`
in `V ∖ {x}`. -/
theorem vars_subst_single_subset {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) {u : RankedTerm Symbol}
    (hu : vars u ⊆ V) : vars (subst (RankedSubst.single x t ht) u) ⊆ V.erase x := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_vars_subst.1 hz
  by_cases hyx : y = x
  · subst hyx
    rw [RankedSubst.single_apply_self] at hzy
    exact htV hzy
  · rw [RankedSubst.single_apply_of_ne ht hyx, vars_var, Finset.mem_singleton] at hzy
    subst hzy
    exact Finset.mem_erase.2 ⟨hyx, hu hy⟩

/-- The new variables of `{x ↦ t}ρ` on `V` are those of `ρ` on `V ∖ {x}`, when the variables
of `t` lie in `V ∖ {x}`. -/
theorem newVars_single_andThen {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) (ρ : RankedSubst ar) :
    newVars V ((RankedSubst.single x t ht).andThen ρ) = newVars (V.erase x) ρ := by
  ext z
  simp only [mem_newVars, RankedSubst.andThen_apply]
  constructor
  · rintro ⟨y, hy, hz⟩
    by_cases hyx : y = x
    · subst hyx
      rw [RankedSubst.single_apply_self] at hz
      obtain ⟨w, hw, hzw⟩ := mem_vars_subst.1 hz
      exact ⟨w, htV hw, hzw⟩
    · rw [RankedSubst.single_apply_of_ne ht hyx, subst_var] at hz
      exact ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, hz⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨hyx, hyV⟩ := Finset.mem_erase.1 hy
    refine ⟨y, hyV, ?_⟩
    rw [RankedSubst.single_apply_of_ne ht hyx, subst_var]
    exact hz

namespace EquationalTheory

variable (E : EquationalTheory Symbol ar)

/-- Decomposable theories (Paper II (Algebra) at main c21fa109, the paragraph before Theorem
3.43, ALG-200): every equation `s ≐ t` between ranked terms with `s ≠_E t` that is not of the
form `x ≐ u` or `u ≐ x`, for a variable `x` that does not occur in the term `u`, has finitely many
finite sets `F₁, …, Fₘ` of equations, `m ≥ 0`, each equation smaller than `s ≐ t` and with its
variables among those of `s` and `t`, such that a substitution unifies `s ≐ t` exactly when it
unifies all the equations of some `Fⱼ`. The sets are lists, of equations between ranked
terms. -/
def Decomposable : Prop :=
  ∀ s t : RankedTerm Symbol, RespectsArity ar s → RespectsArity ar t → ¬ E.Eqv s t →
    (∀ x, s = .var x → x ∈ vars t) → (∀ x, t = .var x → x ∈ vars s) →
    ∃ Fs : List (List (Equation Symbol)),
      (∀ F ∈ Fs, ∀ e ∈ F, RespectsArity ar e.1 ∧ RespectsArity ar e.2 ∧
        eqnSize e < eqnSize (s, t) ∧ vars e.1 ∪ vars e.2 ⊆ vars s ∪ vars t) ∧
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

/-! ## Unifiers of lists of equations -/

/-- A unifier of `s ≐ t` and `S`. -/
theorem unifies_cons {s t : RankedTerm Symbol} {S : List (Equation Symbol)}
    {θ : ℕ → RankedTerm Symbol} :
    E.Unifies ((s, t) :: S) θ ↔ E.Eqv (subst θ s) (subst θ t) ∧ E.Unifies S θ := by
  simp only [Unifies, List.mem_cons, forall_eq_or_imp]

/-- A unifier of `S ++ S'`. -/
theorem unifies_append {S S' : List (Equation Symbol)} {θ : ℕ → RankedTerm Symbol} :
    E.Unifies (S ++ S') θ ↔ E.Unifies S θ ∧ E.Unifies S' θ := by
  simp only [Unifies, List.mem_append, or_imp, forall_and]

/-- `Sol^V(S ++ S') = Sol^V(S) ∩ Sol^V(S')`. -/
theorem mem_sol_append {V : Finset ℕ} {S S' : List (Equation Symbol)} {η : V → E.Ground} :
    η ∈ E.Sol V (S ++ S') ↔ η ∈ E.Sol V S ∧ η ∈ E.Sol V S' :=
  unifies_append

/-- Lists of equations with the same unifiers have the same ground unifiers. -/
theorem sol_eq_of_unifies_iff {V : Finset ℕ} {S S' : List (Equation Symbol)}
    (h : ∀ θ : RankedSubst ar, E.Unifies S θ ↔ E.Unifies S' θ) : E.Sol V S = E.Sol V S' :=
  Set.ext fun η => h (E.rep η)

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

/-- The restriction of a ground substitution on `V` to `N ⊆ V`. -/
def restrict {V N : Finset ℕ} (hN : N ⊆ V) (η : V → E.Ground) : N → E.Ground :=
  fun y => η ⟨y.1, hN y.2⟩

/-- The restriction has the representatives of `η` on `N`. -/
theorem rep_restrict {V N : Finset ℕ} (hN : N ⊆ V) (η : V → E.Ground) {z : ℕ} (hz : z ∈ N) :
    E.rep (restrict hN η) z = E.rep η z := by
  rw [rep_of_mem _ hz, rep_of_mem _ (hN hz)]
  rfl

/-- The restriction substitutes as `η` on the terms with their variables in `N`. -/
theorem subst_rep_restrict {V N : Finset ℕ} (hN : N ⊆ V) (η : V → E.Ground)
    {u : RankedTerm Symbol} (hu : vars u ⊆ N) :
    subst (E.rep (restrict hN η)) u = subst (E.rep η) u :=
  subst_congr fun _ hz => rep_restrict hN η (hu hz)

/-- A ground substitution on `N` has one on `N'` with the same representatives, when `N` and
`N'` have the same members. -/
theorem exists_rep_eq {N N' : Finset ℕ} (hN : ∀ z, z ∈ N ↔ z ∈ N') (γ : N → E.Ground) :
    ∃ γ' : N' → E.Ground, ⇑(E.rep γ) = ⇑(E.rep γ') :=
  ⟨fun w => γ ⟨w.1, (hN w.1).2 w.2⟩, rep_eq_rep γ _ hN fun _ _ => rfl⟩

/-- The factorisations of `η` through `{x ↦ t}ρ` on `V` are those of the restriction of `η`
through `ρ` on `V ∖ {x}`, when `xη =_E tη`; there are none otherwise. -/
theorem factorises_single_andThen_iff {V : Finset ℕ} {x : ℕ} (hx : x ∈ V)
    {t : RankedTerm Symbol} (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x)
    (ρ : RankedSubst ar) (η : V → E.Ground)
    (γ : newVars V ((RankedSubst.single x t ht).andThen ρ) → E.Ground)
    (γ' : newVars (V.erase x) ρ → E.Ground) (hγ : ⇑(E.rep γ) = ⇑(E.rep γ')) :
    E.Factorises V ((RankedSubst.single x t ht).andThen ρ) η γ ↔
      E.Eqv (subst (E.rep η) t) (E.rep η x) ∧
        E.Factorises (V.erase x) ρ (restrict (Finset.erase_subset x V) η) γ' := by
  have hN := Finset.erase_subset x V
  have hne : ∀ y ∈ V.erase x,
      (E.Eqv (subst (E.rep γ) ((RankedSubst.single x t ht).andThen ρ y)) (E.rep η y) ↔
        E.Eqv (subst (E.rep γ') (ρ y)) (E.rep (restrict hN η) y)) := by
    intro y hy
    rw [RankedSubst.andThen_apply, RankedSubst.single_apply_of_ne ht (Finset.ne_of_mem_erase hy),
      subst_var, hγ, rep_restrict hN η hy]
  have hxt : (∀ y ∈ V.erase x, E.Eqv (subst (E.rep γ') (ρ y)) (E.rep (restrict hN η) y)) →
      E.Eqv (subst (E.rep γ) ((RankedSubst.single x t ht).andThen ρ x)) (subst (E.rep η) t) := by
    intro h
    rw [RankedSubst.andThen_apply, RankedSubst.single_apply_self, subst_subst, hγ]
    refine eqv_subst_of_vars t fun w hw => ?_
    rw [← rep_restrict hN η (htV hw)]
    exact h w (htV hw)
  constructor
  · intro h
    have h' : ∀ y ∈ V.erase x, E.Eqv (subst (E.rep γ') (ρ y)) (E.rep (restrict hN η) y) :=
      fun y hy => (hne y hy).1 (h y (hN hy))
    exact ⟨(hxt h').symm.trans (h x hx), h'⟩
  · rintro ⟨hc, h'⟩ y hy
    by_cases hyx : y = x
    · subst hyx
      exact (hxt h').trans hc
    · exact (hne y (Finset.mem_erase.2 ⟨hyx, hy⟩)).2 (h' y (Finset.mem_erase.2 ⟨hyx, hy⟩))

/-- When `xη =_E tη`, `η` has as many factorisations through `{x ↦ t}ρ` on `V` as its
restriction through `ρ` on `V ∖ {x}`. -/
theorem chi_single_andThen_of {V : Finset ℕ} {x : ℕ} (hx : x ∈ V) {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) (ρ : RankedSubst ar)
    (η : V → E.Ground) (hc : E.Eqv (subst (E.rep η) t) (E.rep η x)) :
    E.chi V ((RankedSubst.single x t ht).andThen ρ) η =
      E.chi (V.erase x) ρ (restrict (Finset.erase_subset x V) η) := by
  have hW := newVars_single_andThen ht htV ρ
  let e : newVars V ((RankedSubst.single x t ht).andThen ρ) ≃ newVars (V.erase x) ρ :=
    Equiv.subtypeEquivRight fun z => by rw [hW]
  have hN : ∀ z, z ∈ newVars V ((RankedSubst.single x t ht).andThen ρ) ↔
      z ∈ newVars (V.erase x) ρ := fun z => by rw [hW]
  have hrep1 : ∀ γ : newVars V ((RankedSubst.single x t ht).andThen ρ) → E.Ground,
      ⇑(E.rep γ) = ⇑(E.rep fun w => γ (e.symm w)) :=
    fun γ => rep_eq_rep γ _ hN fun _ _ => rfl
  have hrep2 : ∀ γ' : newVars (V.erase x) ρ → E.Ground,
      ⇑(E.rep fun z => γ' (e z)) = ⇑(E.rep γ') :=
    fun γ' => rep_eq_rep _ γ' hN fun _ _ => rfl
  unfold chi
  exact Nat.card_congr
    { toFun := fun γ => ⟨fun w => γ.1 (e.symm w),
        ((factorises_single_andThen_iff hx ht htV ρ η γ.1 _ (hrep1 γ.1)).1 γ.2).2⟩
      invFun := fun γ' => ⟨fun z => γ'.1 (e z),
        (factorises_single_andThen_iff hx ht htV ρ η _ γ'.1 (hrep2 γ'.1)).2 ⟨hc, γ'.2⟩⟩
      left_inv := fun γ => Subtype.ext (funext fun z => by simp)
      right_inv := fun γ' => Subtype.ext (funext fun w => by simp) }

/-- When `xη ≠_E tη`, `η` has no factorisation through `{x ↦ t}ρ` on `V`. -/
theorem chi_single_andThen_of_not {V : Finset ℕ} {x : ℕ} (hx : x ∈ V) {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) (ρ : RankedSubst ar)
    (η : V → E.Ground) (hc : ¬ E.Eqv (subst (E.rep η) t) (E.rep η x)) :
    E.chi V ((RankedSubst.single x t ht).andThen ρ) η = 0 := by
  have hW := newVars_single_andThen ht htV ρ
  refine chi_eq_zero fun γ hγ => ?_
  obtain ⟨γ', hγ'⟩ := exists_rep_eq (fun z => by rw [hW]) γ
  exact hc ((factorises_single_andThen_iff hx ht htV ρ η γ γ' hγ').1 hγ).1

/-- When `xη =_E tη`, the restriction of `η` substitutes on `u{x ↦ t}` as `η` on `u`, modulo
`E`, for `u` with its variables in `V`. -/
theorem eqv_subst_single_rep {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) (η : V → E.Ground)
    (hc : E.Eqv (subst (E.rep η) t) (E.rep η x)) {u : RankedTerm Symbol} (hu : vars u ⊆ V) :
    E.Eqv (subst (E.rep (restrict (Finset.erase_subset x V) η))
      (subst (RankedSubst.single x t ht) u)) (subst (E.rep η) u) := by
  rw [subst_subst]
  refine eqv_subst_of_vars u fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx
    rw [RankedSubst.single_apply_self, subst_rep_restrict _ η htV]
    exact hc
  · rw [RankedSubst.single_apply_of_ne ht hyx, subst_var,
      rep_restrict _ η (Finset.mem_erase.2 ⟨hyx, hu hy⟩)]
    exact Eqv.refl _

/-- When `xη =_E tη`, `η` solves `x ≐ t` and `S` exactly when its restriction solves
`S{x ↦ t}`. -/
theorem mem_sol_cons_var_iff {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) {S : List (Equation Symbol)}
    (hSV : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) (η : V → E.Ground)
    (hc : E.Eqv (subst (E.rep η) t) (E.rep η x)) :
    η ∈ E.Sol V ((.var x, t) :: S) ↔
      restrict (Finset.erase_subset x V) η ∈
        E.Sol (V.erase x) (substEquations (RankedSubst.single x t ht) S) := by
  show E.Unifies _ (E.rep η) ↔ E.Unifies _ (E.rep _)
  rw [unifies_cons, subst_var]
  simp only [substEquations, Unifies, List.forall_mem_map]
  constructor
  · rintro ⟨-, h⟩ e he
    exact (eqv_subst_single_rep ht htV η hc (hSV e he).1).trans
      ((h e he).trans (eqv_subst_single_rep ht htV η hc (hSV e he).2).symm)
  · intro h
    refine ⟨hc.symm, fun e he => ?_⟩
    exact (eqv_subst_single_rep ht htV η hc (hSV e he).1).symm.trans
      ((h e he).trans (eqv_subst_single_rep ht htV η hc (hSV e he).2))

/-- When `xη ≠_E tη`, `η` does not solve `x ≐ t`. -/
theorem notMem_sol_cons_var {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    {S : List (Equation Symbol)} (η : V → E.Ground)
    (hc : ¬ E.Eqv (subst (E.rep η) t) (E.rep η x)) : η ∉ E.Sol V ((.var x, t) :: S) := by
  intro h
  have h1 := (unifies_cons.1 h).1
  rw [subst_var] at h1
  exact hc h1.symm

/-- `{x ↦ t}ρ` is solved on `V` when `ρ` is solved on `V ∖ {x}`. -/
theorem solved_single_andThen {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) {ρ : RankedSubst ar}
    (hρ : E.Solved (V.erase x) ρ) : E.Solved V ((RankedSubst.single x t ht).andThen ρ) := by
  have key : ∀ w ∈ V.erase x, ∀ z ∈ vars (ρ w),
      z ∈ V ∧ E.Eqv ((RankedSubst.single x t ht).andThen ρ z) (.var z) := by
    intro w hw z hzw
    obtain ⟨hzN, hzρ⟩ := hρ w hw z hzw
    obtain ⟨hzx, hzV⟩ := Finset.mem_erase.1 hzN
    refine ⟨hzV, ?_⟩
    rw [RankedSubst.andThen_apply, RankedSubst.single_apply_of_ne ht hzx, subst_var]
    exact hzρ
  intro y hy z hz
  rw [RankedSubst.andThen_apply] at hz
  by_cases hyx : y = x
  · subst hyx
    rw [RankedSubst.single_apply_self] at hz
    obtain ⟨w, hw, hzw⟩ := mem_vars_subst.1 hz
    exact key w (htV hw) z hzw
  · rw [RankedSubst.single_apply_of_ne ht hyx, subst_var] at hz
    exact key y (Finset.mem_erase.2 ⟨hyx, hy⟩) z hz

/-- `{x ↦ t}ρ` unifies `x ≐ t` and `S` when `ρ` unifies `S{x ↦ t}`, for `x` not in `t`. -/
theorem unifies_single_andThen {x : ℕ} {t : RankedTerm Symbol} (ht : RespectsArity ar t)
    (hxt : x ∉ vars t) {S : List (Equation Symbol)} {ρ : RankedSubst ar}
    (hρ : E.Unifies (substEquations (RankedSubst.single x t ht) S) ρ) :
    E.Unifies ((.var x, t) :: S) ((RankedSubst.single x t ht).andThen ρ) := by
  rw [unifies_cons, RankedSubst.subst_andThen, RankedSubst.subst_andThen, subst_var,
    RankedSubst.single_apply_self, RankedSubst.subst_single_of_notMem ht hxt]
  refine ⟨Eqv.refl _, fun e he => ?_⟩
  rw [RankedSubst.subst_andThen, RankedSubst.subst_andThen]
  exact hρ _ (List.mem_map_of_mem he)

/-- `ρ ↦ {x ↦ t}ρ` keeps renamings, from `V ∖ {x}` to `V`. -/
theorem renaming_single_andThen {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) {ρ ρ' : RankedSubst ar}
    (h : E.Renaming (V.erase x) ρ ρ') :
    E.Renaming V ((RankedSubst.single x t ht).andThen ρ)
      ((RankedSubst.single x t ht).andThen ρ') := by
  obtain ⟨π, hπ, hρ'⟩ := h
  refine ⟨π, by rw [newVars_single_andThen ht htV]; exact hπ, fun y hy => ?_⟩
  simp only [RankedSubst.andThen_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [RankedSubst.single_apply_self, subst_subst]
    exact eqv_subst_of_vars t fun w hw => hρ' w (htV hw)
  · rw [RankedSubst.single_apply_of_ne ht hyx, subst_var, subst_var]
    exact hρ' y (Finset.mem_erase.2 ⟨hyx, hy⟩)

/-- `ρ ↦ {x ↦ t}ρ` on the classes up to renaming. -/
def singleAndThenClass {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) :
    E.RenamingClass (V.erase x) → E.RenamingClass V :=
  Quot.map (fun ρ => (RankedSubst.single x t ht).andThen ρ)
    fun _ _ h => renaming_single_andThen ht htV h

/-- The class of `{x ↦ t}ρ`, for the representative `ρ` of a class. -/
theorem singleAndThenClass_eq {V : Finset ℕ} {x : ℕ} {t : RankedTerm Symbol}
    (ht : RespectsArity ar t) (htV : vars t ⊆ V.erase x) (c : E.RenamingClass (V.erase x)) :
    singleAndThenClass ht htV c =
      Quot.mk _ ((RankedSubst.single x t ht).andThen (Quot.out c)) :=
  (congrArg (singleAndThenClass ht htV) (Quot.out_eq c)).symm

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
      by_cases hs : restrict (Finset.erase_subset x V) η ∈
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
`E` is regular and decomposable, then for every finite set `S` of equations between ranked terms
with its variables in a finite set `V`, the indicator function of `Sol^V(S)` is `χ_R` for a
finite combination `R`, with integer coefficients, of solved unifiers of `S` on `V`, up to
renaming. -/
theorem exists_solvedCombination (hE : E.Regular) (hD : E.Decomposable) (V : Finset ℕ)
    (S : List (Equation Symbol)) (hS : ∀ e ∈ S, RespectsArity ar e.1 ∧ RespectsArity ar e.2)
    (hV : ∀ e ∈ S, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) :
    E.SolvedCombination V S ((E.Sol V S).indicator 1) := by
  suffices key : ∀ (n : ℕ) (V : Finset ℕ), V.card = n → ∀ (M : Multiset ℕ)
      (S : List (Equation Symbol)), ((S.map eqnSize : List ℕ) : Multiset ℕ) = M →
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
  have hsmaller : ∀ W : List (Equation Symbol), (∀ e ∈ W, eqnSize e < eqnSize (s, t)) →
      (∀ e ∈ W, RespectsArity ar e.1 ∧ RespectsArity ar e.2) →
      (∀ e ∈ W, vars e.1 ⊆ V ∧ vars e.2 ⊆ V) →
      E.SolvedCombination V (S' ++ W) ((E.Sol V (S' ++ W)).indicator 1) := by
    intro W hW h1 h2
    refine IHM _ (hM ▸ isDershowitzMannaLT_append S' W (s, t) hW) (S' ++ W) rfl ?_ ?_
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
  have hW : ∀ e ∈ T.flatten, eqnSize e < eqnSize (s, t) ∧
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
Theorem 3.43, ALG-200): a regular decomposable theory has property (F), with the integer
coefficients of `exists_solvedCombination` in any ring. -/
theorem propertyF_of_decomposable (hE : E.Regular) (hD : E.Decomposable) (K : Type*) [Ring K] :
    E.PropertyF K := by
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
