import TranscendentalSyntax.Terms.Unification.PrincipalRenaming
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration

/-! # Principal unifiers on unused items

Generic preservation of configurations under unification when added items use no variable of the equations.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification

universe u
variable {Sym : Type u}

/-! ## Variables that the equations do not use -/

/-- The index of a variable; `0` for the other terms. -/
def Term.varIndex : Term Sym → ℕ
  | .var w => w
  | _ => 0

theorem Term.var_eq_of_subst_eq_self {θ : ℕ → Term Sym} :
    ∀ {t : Term Sym}, t.subst θ = t → ∀ w ∈ t.vars, θ w = .var w
  | .var x, h, w, hw => by
    simp only [Term.vars, List.mem_singleton] at hw
    subst hw
    simpa using h
  | .symbol _, _, w, hw => by simp [Term.vars] at hw
  | .pair a b, h, w, hw => by
    simp only [Term.subst_pair, Term.pair.injEq] at h
    simp only [Term.vars, List.mem_append] at hw
    rcases hw with hw | hw
    exacts [Term.var_eq_of_subst_eq_self h.1 w hw, Term.var_eq_of_subst_eq_self h.2 w hw]

theorem Term.absent_of_not_mem_vars {u : ℕ} : ∀ {t : Term Sym}, u ∉ t.vars → Term.Absent u t
  | .var x, h => by
    simp only [Term.vars, List.mem_singleton] at h
    exact fun hx => h hx.symm
  | .symbol _, _ => trivial
  | .pair a b, h => by
    simp only [Term.vars, List.mem_append, not_or] at h
    exact ⟨Term.absent_of_not_mem_vars h.1, Term.absent_of_not_mem_vars h.2⟩

/-- **A principal unifier keeps the unused variables apart**: if `μ` sends a variable `u` that
the equations do not use to the variable `w`, then `w` occurs in no `μ v` with `v ≠ u`. -/
theorem not_mem_vars_of_unused {eqs : List (Equation Sym)} {μ : ℕ → Term Sym}
    (hμ : Principal eqs μ) {u w : ℕ} (hu : Unused u eqs) (hw : μ u = .var w) {v : ℕ}
    (hv : v ≠ u) : w ∉ (μ v).vars := by
  classical
  intro hwv
  let ν : ℕ → Term Sym := fun z => if z = u then .var (w + 1) else μ z
  have hagree : ∀ t : Term Sym, Term.Absent u t → t.subst ν = t.subst μ := fun t ht =>
    Term.subst_congr_of_absent fun z hz => by
      have hzu : z ≠ u := by
        rintro rfl
        exact hz ht
      simp [ν, hzu]
  have hsol : Solves eqs ν := fun e he => by
    rw [hagree e.1 (hu e he).1, hagree e.2 (hu e he).2]
    exact hμ.1 e he
  obtain ⟨θ, hθ⟩ := hμ.2 ν hsol
  have h₁ : θ w = .var (w + 1) := by
    have := hθ u
    simp only [ν, ↓reduceIte, hw, Term.subst_var] at this
    exact this.symm
  have h₂ : (μ v).subst θ = μ v := by
    have := hθ v
    simp only [ν, hv, ↓reduceIte] at this
    exact this.symm
  have := Term.var_eq_of_subst_eq_self h₂ w hwv
  rw [h₁] at this
  simp at this

/-- Renaming by a map injective on the variables keeps the configuration of a list. -/
theorem mk_map_rename_of_injOn {f : ℕ → ℕ} {K : Clause Sym} (hf : Set.InjOn f {x | VarOf x K}) :
    Configuration.mk (K.map (Item.rename f)) = Configuration.mk K := by
  classical
  let S : Finset ℕ := (Clause.vars K).toFinset
  have hS : ∀ x ∈ S, VarOf x K := fun x hx => Clause.mem_vars.1 (List.mem_toFinset.1 hx)
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image f) (f := f)
    Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx))
    fun x hx y hy hxy => hf (hS x hx) (hS y hy) hxy
  rw [← Configuration.mk_map_rename σ K]
  congr 1
  refine List.map_congr_left fun x hx => Item.rename_congr fun y hy => (hσ y ?_).symm
  exact List.mem_toFinset.2 (Clause.mem_vars.2 ⟨x, hx, hy⟩)

/-- **Unused items keep their configuration under a principal unifier**: if the equations use no
variable of `U`, and `U` and `V` share no variable, then `μ` renames `U` apart from `μ(V)`. -/
theorem mk_append_subst_of_unused {eqs : List (Equation Sym)} {μ : ℕ → Term Sym}
    (hμ : Principal eqs μ) {U V : Clause Sym} (hU : ∀ u, VarOf u U → Unused u eqs)
    (hUV : Apart U V) :
    Configuration.mk (U.map (Item.subst μ) ++ V.map (Item.subst μ)) =
      Configuration.mk U * Configuration.mk (V.map (Item.subst μ)) := by
  classical
  obtain ⟨θ, hθ⟩ := hμ.var_of_unused
  let f : ℕ → ℕ := fun u => Term.varIndex (μ u)
  have hf : ∀ u, Unused u eqs → μ u = .var (f u) := by
    intro u hu
    obtain ⟨w, hw, -⟩ := hθ u hu
    simp only [f, hw, Term.varIndex]
  have hUf : U.map (Item.subst μ) = U.map (Item.rename f) :=
    List.map_congr_left fun x hx => Item.subst_congr fun y hy => hf y (hU y ⟨x, hx, hy⟩)
  have hinj : Set.InjOn f {x | VarOf x U} := fun x hx y hy hxy =>
    hμ.injective_unused (hU x hx) (hU y hy) (by rw [hf x (hU x hx), hf y (hU y hy), hxy])
  have hap : Apart (U.map (Item.rename f)) (V.map (Item.subst μ)) := by
    rintro z ⟨e, he, hz⟩ ⟨e', he', hz'⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨u, hu, rfl⟩ := Item.mem_vars_rename.1 hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    obtain ⟨v, hv, hzv⟩ := Item.mem_vars_subst.1 hz'
    have hUu : VarOf u U := ⟨x, hx, hu⟩
    refine not_mem_vars_of_unused hμ (hU u hUu) (hf u (hU u hUu)) ?_ hzv
    rintro rfl
    exact hUV v hUu ⟨y, hy, hv⟩
  rw [hUf, ← mk_map_rename_of_injOn hinj, Configuration.mk_mul_mk_of_apart hap]

theorem principal_of_mem_iff {eqs eqs' : List (Equation Sym)} (h : ∀ e, e ∈ eqs ↔ e ∈ eqs')
    {μ : ℕ → Term Sym} (hμ : Principal eqs μ) : Principal eqs' μ := by
  have hS : ∀ ρ, Solves eqs ρ ↔ Solves eqs' ρ := fun ρ =>
    ⟨fun h' e he => h' e ((h e).2 he), fun h' e he => h' e ((h e).1 he)⟩
  exact ⟨(hS μ).1 hμ.1, fun ρ hρ => hμ.2 ρ ((hS ρ).2 hρ)⟩

end Contraction.AtOne
