import TranscendentalSyntaxMathlib.EquationalTheories.Decomposable
import TranscendentalSyntaxMathlib.EquationalTheories.Permutations
import Mathlib.Data.Fintype.Perm

/-!
# Permutation theories are decomposable

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), Theorem 3.44 (*Lists
modulo a permutation theory*, ALG-193), its property (F), as the paragraph before the theorem
states it and its proof in Appendix A proves it. A permutation theory
(`EquationalTheory.permutationTheory`) is decomposable, in the sense of the paragraph before
Theorem 3.43 (*Decomposable theories*, ALG-200), so Theorem 3.43 gives it property (F):

* sizes for the occurs check: an argument of an application is smaller than the application
  (`RankedTerm.size_lt_size_app`), and the value of a variable of a term is at most as large as
  the instance of the term (`RankedTerm.size_apply_le_size_subst`), and smaller when the term
  is an application (`RankedTerm.size_lt_size_subst_app`);
* **permutation theories are decomposable**, for the size `eqnSize`
  (`EquationalTheory.permutationTheory_decomposable`): by the description of equality, a
  substitution unifies `f(s_1, …, s_k) ≐ f(t_1, …, t_k)` exactly when it unifies
  `S_π = {s_i ≐ t_{π(i)} : i ≤ k}` for some `π ∈ G_f` (`EquationalTheory.permutedEquations`),
  and these equations are smaller. No substitution unifies two applications of different
  symbols, nor `x ≐ u` for a variable `x` of an application `u`, as `u` is then larger than `x`
  under every substitution and sizes are kept modulo the theory: these equations split into no
  set;
* **property (F)**, over any ring (`EquationalTheory.permutationTheory_propertyF`), with
  combinations that have integer coefficients and unifiers on `V` whose new variables lie in `V`
  (`EquationalTheory.permutationTheory_solvedCombination`), by Theorem 3.43
  (`EquationalTheory.propertyF_of_decomposable` and `EquationalTheory.exists_solvedCombination`).

For the display of the theorem: at a commutative symbol, one with two places whose group `G f`
is all of `S_2`, two applications are equal exactly when their arguments are, in order or
crosswise (`EquationalTheory.permutationTheory_eqv_comm_iff`). For (U): under a substitution `θ`,
`f(x₁, …, x_k)θ` and `f(y₁, …, y_k)θ` are equal exactly when, for one `σ` in `G f`, every `x_iθ`
equals `y_{σ(i)}θ` (`EquationalTheory.permutationTheory_eqv_subst_ofFn_iff`).

Readings. The sets `S_π` are lists of the equations at the places `Fin (ar f)`, and the
permutations of `G f` are listed in any order.

Departure from the printed proof: decomposability is proved for the size `eqnSize`, in function
notation, where the proof reads Paper II's size `eqnTupleSize`; Theorem 3.43 holds for every size
of equations, so property (F) follows all the same.

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `app` and `app.inj`,
`Equation`, `subst` with `subst_app` and `subst_var`, and `RespectsArity` with
`respectsArity_subst`. From this package: from `Terms.lean`, `RankedTerm.induction`,
`respectsArity_app_iff`, `vars` with `vars_var` and `mem_vars_app`, and `size` with `size_app`; from
`Theories.lean`, `Eqv` and `Eqv.refl`; from `Substitutions.lean`, `RankedSubst` with
`respectsArity`, and `Sol`; from `Counts.lean`, `PropertyF`; from `Decomposable.lean`, `eqnSize`,
`Decomposable`, `SolvedCombination`, `propertyF_of_decomposable` and `exists_solvedCombination`;
from `Permutations.lean`, `permutationTheory`, `permutationTheory_eqv_app_iff`,
`eqv_of_permutedArgs`, `permutationTheory_eq_of_eqv_app`, `permutationTheory_size_eq` and
`permutationTheory_regular`.

From Mathlib, the main notions only: `Equiv.Perm`, `Subgroup`, `List.ofFn`, `List.le_sum_of_mem`
and `Finset.toList`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

namespace RankedTerm

/-- An argument of an application is smaller than the application. -/
theorem size_lt_size_app (f : Symbol) {ts : List (RankedTerm Symbol)} {t : RankedTerm Symbol}
    (ht : t ∈ ts) : size t < size (.app f ts) := by
  rw [size_app]
  have := List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩ : size t ∈ ts.map size)
  omega

/-- The value of a variable of a term is at most as large as the instance of the term. -/
theorem size_apply_le_size_subst (θ : ℕ → RankedTerm Symbol) {x : ℕ} (t : RankedTerm Symbol) :
    x ∈ vars t → size (θ x) ≤ size (subst θ t) := by
  induction t using TranscendentalSyntax.RankedTerm.induction with
  | var y =>
    intro hx
    rw [vars_var, Finset.mem_singleton] at hx
    rw [hx, subst_var]
  | app f ts ih =>
    intro hx
    obtain ⟨t, ht, hxt⟩ := mem_vars_app.1 hx
    rw [subst_app]
    exact (ih t ht hxt).trans (size_lt_size_app f (List.mem_map.2 ⟨t, ht, rfl⟩)).le

/-- The value of a variable of an application is smaller than the instance of the
application: the occurs check by sizes. -/
theorem size_lt_size_subst_app (θ : ℕ → RankedTerm Symbol) {x : ℕ} {f : Symbol}
    {ts : List (RankedTerm Symbol)} (hx : x ∈ vars (.app f ts)) :
    size (θ x) < size (subst θ (.app f ts)) := by
  obtain ⟨t, ht, hxt⟩ := mem_vars_app.1 hx
  rw [subst_app]
  exact (size_apply_le_size_subst θ t hxt).trans_lt
    (size_lt_size_app f (List.mem_map.2 ⟨t, ht, rfl⟩))

end RankedTerm

namespace EquationalTheory

variable (G : ∀ f : Symbol, Subgroup (Equiv.Perm (Fin (ar f))))

/-- The equations `s_i ≐ t_{π(i)}` at the places `i` of `f`, for argument lists `ss` and `ts`
of length `ar f`: the set `S_π` into which `f(s_1, …, s_k) ≐ f(t_1, …, t_k)` splits for a
permutation `π`. -/
def permutedEquations {f : Symbol} {ss ts : List (RankedTerm Symbol)} (hs : ss.length = ar f)
    (ht : ts.length = ar f) (π : Equiv.Perm (Fin (ar f))) : List (Equation Symbol) :=
  List.ofFn fun i : Fin (ar f) =>
    (ss[(i : ℕ)]'(by rw [hs]; exact i.isLt), ts[(π i : ℕ)]'(by rw [ht]; exact (π i).isLt))

/-- **Permutation theories are decomposable**, for the size `eqnSize`: an equation
`f(s_1, …, s_k) ≐ f(t_1, …, t_k)` splits into the sets `S_π` for `π ∈ G f`
(`permutedEquations`), by the description of equality; an equation between applications of
different symbols, or `x ≐ u` with the variable `x` in the application `u`, splits into no set,
since sizes are kept. -/
theorem permutationTheory_decomposable : (permutationTheory G).Decomposable eqnSize := by
  classical
  intro s t hs ht hst hsx htx
  cases s with
  | var x =>
    cases t with
    | var y =>
      have hxy := hsx x rfl
      rw [vars_var, Finset.mem_singleton] at hxy
      rw [hxy] at hst
      exact absurd (Eqv.refl _) hst
    | app g ts =>
      refine ⟨[], by simp, fun θ => ⟨fun h => ?_, by simp⟩⟩
      have h1 := permutationTheory_size_eq G h
      have h2 := RankedTerm.size_lt_size_subst_app θ (hsx x rfl)
      rw [subst_var] at h1
      omega
  | app f ss =>
    cases t with
    | var y =>
      refine ⟨[], by simp, fun θ => ⟨fun h => ?_, by simp⟩⟩
      have h1 := permutationTheory_size_eq G h
      have h2 := RankedTerm.size_lt_size_subst_app θ (htx y rfl)
      rw [subst_var] at h1
      omega
    | app g ts =>
      have hs' : ∀ θ : RankedSubst ar, RespectsArity ar (.app f (ss.map (subst θ))) :=
        fun θ => by
          have := respectsArity_subst ar θ.respectsArity _ hs
          rwa [subst_app] at this
      by_cases hfg : f = g
      · subst hfg
        obtain ⟨hsl, hss⟩ := respectsArity_app_iff.1 hs
        obtain ⟨htl, hts⟩ := respectsArity_app_iff.1 ht
        refine ⟨(Finset.univ.filter (· ∈ G f)).toList.map (permutedEquations hsl htl), ?_,
          fun θ => ⟨fun h => ?_, ?_⟩⟩
        · intro F hF e he
          obtain ⟨π, -, rfl⟩ := List.mem_map.1 hF
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
          have hsi := List.getElem_mem (l := ss) (by rw [hsl]; exact i.isLt)
          have hti := List.getElem_mem (l := ts) (by rw [htl]; exact (π i).isLt)
          refine ⟨hss _ hsi, hts _ hti, ?_, ?_⟩
          · have h1 := RankedTerm.size_lt_size_app f hsi
            have h2 := RankedTerm.size_lt_size_app f hti
            simp only [eqnSize]
            omega
          · exact Finset.union_subset_union (fun z hz => mem_vars_app.2 ⟨_, hsi, hz⟩)
              (fun z hz => mem_vars_app.2 ⟨_, hti, hz⟩)
        · rw [subst_app, subst_app] at h
          obtain ⟨ts', heq, hl1, hl2, π, hπ, hargs⟩ := (permutationTheory_eqv_app_iff G (hs' θ)).1 h
          obtain ⟨-, rfl⟩ := RankedTerm.app.inj heq
          refine ⟨permutedEquations hsl htl π, List.mem_map.2 ⟨π, by simpa using hπ, rfl⟩, ?_⟩
          intro e he
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
          simpa only [List.getElem_map] using hargs i
        · rintro ⟨F, hF, hU⟩
          obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hF
          rw [subst_app, subst_app]
          refine eqv_of_permutedArgs G ⟨by simp [hsl], by simp [htl], π, by simpa using hπ,
            fun i => ?_⟩ (respectsArity_app_iff.1 (hs' θ)).2
          simpa only [List.getElem_map] using hU _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      · refine ⟨[], by simp, fun θ => ⟨fun h => ?_, by simp⟩⟩
        rw [subst_app, subst_app] at h
        exact absurd (permutationTheory_eq_of_eqv_app G (hs' θ) h) hfg

/-- **Theorem 3.44**, property (F) (Paper II at main c21fa109, ALG-193), over any ring, by
Theorem 3.43 (`propertyF_of_decomposable`). -/
theorem permutationTheory_propertyF (K : Type*) [Ring K] : (permutationTheory G).PropertyF K :=
  propertyF_of_decomposable (permutationTheory_regular G) (permutationTheory_decomposable G) K

/-- **Theorem 3.44**, the combinations of property (F) (Paper II at main c21fa109, ALG-193): for
an equation `s ≐ t` between ranked terms and a finite set `V` that holds their variables, the
indicator function of `Sol^V(s ≐ t)` is `χ_R` for a combination `R` with integer coefficients of
solved unifiers of `s ≐ t` on `V`, so their new variables lie in `V` (`SolvedCombination`), by
Theorem 3.43 (`exists_solvedCombination`). -/
theorem permutationTheory_solvedCombination {s t : RankedTerm Symbol} (hs : RespectsArity ar s)
    (ht : RespectsArity ar t) {V : Finset ℕ} (hsV : vars s ⊆ V) (htV : vars t ⊆ V) :
    (permutationTheory G).SolvedCombination V [(s, t)]
      (((permutationTheory G).Sol V [(s, t)]).indicator 1) :=
  exists_solvedCombination (permutationTheory_regular G) (permutationTheory_decomposable G) V
    [(s, t)] (by simp [hs, ht]) (by simp [hsV, htV])

/-- Equality modulo a permutation theory at a commutative symbol, one with two places whose group
`G f` is all of `S_2`: `f(s₁, s₂)` and `f(t₁, t₂)` are equal exactly when their arguments are, in
order or crosswise (`permutationTheory_eqv_app_iff`). -/
theorem permutationTheory_eqv_comm_iff {f : Symbol} (hf : ar f = 2) (hG : G f = ⊤)
    {s₁ s₂ t₁ t₂ : RankedTerm Symbol} (hs : RespectsArity ar (.app f [s₁, s₂])) :
    (permutationTheory G).Eqv (.app f [s₁, s₂]) (.app f [t₁, t₂]) ↔
      ((permutationTheory G).Eqv s₁ t₁ ∧ (permutationTheory G).Eqv s₂ t₂) ∨
        ((permutationTheory G).Eqv s₁ t₂ ∧ (permutationTheory G).Eqv s₂ t₁) := by
  rw [permutationTheory_eqv_app_iff G hs]
  have h0 : 0 < ar f := by omega
  have h1 : 1 < ar f := by omega
  have key : ∀ (j : ℕ) (hj : j < [t₁, t₂].length),
      (j = 0 → [t₁, t₂][j] = t₁) ∧ (j = 1 → [t₁, t₂][j] = t₂) := by
    intro j hj
    exact ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
  constructor
  · rintro ⟨ts, hts, _, _, π, _, hπ⟩
    obtain ⟨-, rfl⟩ := RankedTerm.app.inj hts
    have e0 := hπ ⟨0, h0⟩
    have e1 := hπ ⟨1, h1⟩
    have hne : (π ⟨0, h0⟩ : ℕ) ≠ π ⟨1, h1⟩ := fun h => by
      have := π.injective (Fin.ext h)
      simp [Fin.ext_iff] at this
    have hlt0 : (π ⟨0, h0⟩ : ℕ) < 2 := by have := (π ⟨0, h0⟩).isLt; omega
    have hlt1 : (π ⟨1, h1⟩ : ℕ) < 2 := by have := (π ⟨1, h1⟩).isLt; omega
    obtain h | h : (π ⟨0, h0⟩ : ℕ) = 0 ∨ (π ⟨0, h0⟩ : ℕ) = 1 := by omega
    · have h' : (π ⟨1, h1⟩ : ℕ) = 1 := by omega
      rw [(key _ _).1 h] at e0
      rw [(key _ _).2 h'] at e1
      exact Or.inl ⟨e0, e1⟩
    · have h' : (π ⟨1, h1⟩ : ℕ) = 0 := by omega
      rw [(key _ _).2 h] at e0
      rw [(key _ _).1 h'] at e1
      exact Or.inr ⟨e0, e1⟩
  · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
    · refine ⟨[t₁, t₂], rfl, by simp [hf], by simp [hf], 1, Subgroup.one_mem _, fun i => ?_⟩
      obtain ⟨i, hi⟩ := i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa using e1
      · simpa using e2
    · refine ⟨[t₁, t₂], rfl, by simp [hf], by simp [hf], Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩,
        hG ▸ Subgroup.mem_top _, fun i => ?_⟩
      obtain ⟨i, hi⟩ := i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa [Equiv.swap_apply_left] using e1
      · simpa [Equiv.swap_apply_right] using e2

/-- Equality modulo a permutation theory of two applications of `f` to variables, under a
substitution `θ`: `f(x₁, …, x_k)θ` and `f(y₁, …, y_k)θ` are equal exactly when, for one `σ` in
`G f`, every `x_iθ` equals `y_{σ(i)}θ` (`permutationTheory_eqv_app_iff`). Only the values at the
`x_i` need respect arities. -/
theorem permutationTheory_eqv_subst_ofFn_iff {f : Symbol} (x y : Fin (ar f) → ℕ)
    {θ : ℕ → RankedTerm Symbol} (hθ : ∀ i, RespectsArity ar (θ (x i))) :
    (permutationTheory G).Eqv (subst θ (.app f (List.ofFn fun i => .var (x i))))
        (subst θ (.app f (List.ofFn fun i => .var (y i)))) ↔
      ∃ σ ∈ G f, ∀ i, (permutationTheory G).Eqv (θ (x i)) (θ (y (σ i))) := by
  rw [subst_app, subst_app, permutationTheory_eqv_app_iff G
    (respectsArity_app_iff.2 ⟨by simp, by simp [hθ]⟩)]
  constructor
  · rintro ⟨ts, hts, hs, ht, σ, hσ, h⟩
    obtain rfl := (RankedTerm.app.inj hts).2
    exact ⟨σ, hσ, fun i => by simpa using h i⟩
  · rintro ⟨σ, hσ, h⟩
    exact ⟨_, rfl, by simp, by simp, σ, hσ, fun i => by simpa using h i⟩

end EquationalTheory

end Contraction
