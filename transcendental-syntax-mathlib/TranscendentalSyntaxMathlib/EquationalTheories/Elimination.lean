import TranscendentalSyntaxMathlib.EquationalTheories.Counts
import Mathlib.Data.Finset.Pi

/-!
# Eliminating a variable

Paper II (Algebra) at main c21fa109, Appendix A, the proof of Theorem 3.43 (ALG-200): the step
that eliminates a variable `x ∈ V` by an equation `x ≐ t` in which `x` does not occur in `t`.

* `{x ↦ t}`, the substitution of `t` for `x` (`RankedSubst.single`), and the equations
  `S{x ↦ t}` (`substEquations`); the unifiers of lists of equations (`unifies_cons`,
  `unifies_append`, `mem_sol_append`);
* the restriction of a ground substitution `η` on `V` to `V ∖ {x}`, Mathlib's `Finset.restrict₂`
  (`rep_restrict`). When `xη =_E tη`, `η` has as many factorisations through `{x ↦ t}ρ` on `V`
  as its restriction through `ρ` on `V ∖ {x}` (`chi_single_andThen_of`), and `η` solves `x ≐ t`
  and `S` exactly when its restriction solves `S{x ↦ t}` (`mem_sol_cons_var_iff`). Otherwise `η`
  has no such factorisation and solves no such list (`chi_single_andThen_of_not`,
  `notMem_sol_cons_var`);
* `ρ ↦ {x ↦ t}ρ` keeps solved substitutions (`solved_single_andThen`), unifiers
  (`unifies_single_andThen`) and renamings (`renaming_single_andThen`), so it acts on the classes
  up to renaming (`singleAndThenClass`).

`EquationalTheories/Decomposable.lean` makes these the elimination step of the proof
(`EquationalTheory.SolvedCombination.elim`).

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `Equation`, `subst`
with `subst_var`, and `RespectsArity`. From this package: from `Terms.lean`, `vars` with
`vars_var` and `mem_vars_subst`, `subst_subst`, `subst_congr` and `subst_var_self`; from
`Theories.lean`, `EquationalTheory`, `Eqv` with `Eqv.refl`, `Eqv.symm` and `Eqv.trans`, and
`eqv_subst_of_vars`; from `Substitutions.lean`, `RankedSubst` with `andThen`, `andThen_apply`,
`newVars` and `mem_newVars`, `GroundRankedTerm`, and, in `EquationalTheory`, `Ground` with
`groundSetoid`, `rep` with `rep_of_mem`, `Unifies`, `Sol`, `Solved`, `Renaming` and
`RenamingClass`; from `Counts.lean`, `Factorises`, `chi` with `chi_eq_zero`, and `rep_eq_rep`.

From Mathlib, the main notions only: `Finset.restrict₂`, `Nat.card_congr`,
`Equiv.subtypeEquivRight` and `Quot.map`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm
open RankedSubst (newVars mem_newVars)

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- The equations of `S` with the substitution `σ` applied to both sides. -/
def substEquations (σ : ℕ → RankedTerm Symbol) (S : List (Equation Symbol)) :
    List (Equation Symbol) :=
  S.map fun e => (subst σ e.1, subst σ e.2)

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

variable {E : EquationalTheory Symbol ar}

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

/-! ## Eliminating a variable -/

/-- The restriction of a ground substitution `η` on `V` to `N ⊆ V`, Mathlib's `Finset.restrict₂`,
has the representatives of `η` on `N`. -/
theorem rep_restrict {V N : Finset ℕ} (hN : N ⊆ V) (η : V → E.Ground) {z : ℕ} (hz : z ∈ N) :
    E.rep (Finset.restrict₂ (π := fun _ => E.Ground) hN η) z = E.rep η z := by
  rw [rep_of_mem _ hz, rep_of_mem _ (hN hz)]
  rfl

/-- The restriction substitutes as `η` on the terms with their variables in `N`. -/
theorem subst_rep_restrict {V N : Finset ℕ} (hN : N ⊆ V) (η : V → E.Ground)
    {u : RankedTerm Symbol} (hu : vars u ⊆ N) :
    subst (E.rep (Finset.restrict₂ (π := fun _ => E.Ground) hN η)) u = subst (E.rep η) u :=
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
      E.Eqv (subst (E.rep η) t) (E.rep η x) ∧ E.Factorises (V.erase x) ρ
        (Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η) γ' := by
  have hN := Finset.erase_subset x V
  have hne : ∀ y ∈ V.erase x,
      (E.Eqv (subst (E.rep γ) ((RankedSubst.single x t ht).andThen ρ y)) (E.rep η y) ↔
        E.Eqv (subst (E.rep γ') (ρ y))
          (E.rep (Finset.restrict₂ (π := fun _ => E.Ground) hN η) y)) := by
    intro y hy
    rw [RankedSubst.andThen_apply, RankedSubst.single_apply_of_ne ht (Finset.ne_of_mem_erase hy),
      subst_var, hγ, rep_restrict hN η hy]
  have hxt : (∀ y ∈ V.erase x, E.Eqv (subst (E.rep γ') (ρ y))
      (E.rep (Finset.restrict₂ (π := fun _ => E.Ground) hN η) y)) →
      E.Eqv (subst (E.rep γ) ((RankedSubst.single x t ht).andThen ρ x)) (subst (E.rep η) t) := by
    intro h
    rw [RankedSubst.andThen_apply, RankedSubst.single_apply_self, subst_subst, hγ]
    refine eqv_subst_of_vars t fun w hw => ?_
    rw [← rep_restrict hN η (htV hw)]
    exact h w (htV hw)
  constructor
  · intro h
    have h' : ∀ y ∈ V.erase x,
        E.Eqv (subst (E.rep γ') (ρ y)) (E.rep (Finset.restrict₂ (π := fun _ => E.Ground) hN η) y) :=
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
      E.chi (V.erase x) ρ
        (Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η) := by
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
    E.Eqv (subst (E.rep (Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η))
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
      Finset.restrict₂ (π := fun _ => E.Ground) (Finset.erase_subset x V) η ∈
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

end EquationalTheory

end Contraction
