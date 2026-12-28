import TranscendentalSyntaxMathlib.EquationalTheories.Theories
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Permutation theories and their equality

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), fixes a *permutation
theory*: a ranked signature with a group `G_f` of permutations of the places `1, …, k_f` of each
symbol `f`, whose terms are the ranked terms modulo the equations that permute the arguments of
`f` by the elements of `G_f` (the second paragraph before Definition 3.22, ALG-125). As an
equational theory, its axioms are `f(x_1, …, x_k) = f(x_{π(1)}, …, x_{π(k)})` for `π ∈ G_f`
(the paragraphs before Definition 3.41, ALG-191). This module defines it and proves the
description of its equality that the paper states with it, which the proof of Theorem 3.44
(ALG-193) uses throughout:

* the axiom of a permutation `π` of the places of `f` (`EquationalTheory.permutationAxiom`), and
  the permutation theory of the groups `G f`, subgroups of `Equiv.Perm (Fin (ar f))`
  (`EquationalTheory.permutationTheory`);
* **the description of equality**: a ranked term is equal modulo the theory to a term `t` exactly
  when the two are the same variable, or applications of the same symbol `f` whose arguments are
  equal in an order that `G f` allows, `s_i =_E t_{π(i)}` at each place `i` for one `π ∈ G f`
  (`EquationalTheory.permutationTheory_eqv_iff`, with `EquationalTheory.PermutedTerms` and
  `EquationalTheory.PermutedArgs`). As the paper argues, this relation follows from the equations
  (`EquationalTheory.eqv_of_permutedTerms`), and it is a congruence that contains them, since
  `G f` is a group (`EquationalTheory.isCongruence_permutedTerms` and
  `EquationalTheory.permutedTerms_axiom`); so it contains `=_E`, the least such congruence;
* the first consequences: a variable is equal only to itself
  (`EquationalTheory.permutationTheory_eqv_var_iff`), an application only to applications of
  its symbol (`EquationalTheory.permutationTheory_eqv_app_iff` and
  `EquationalTheory.permutationTheory_eq_of_eqv_app`), and different constants are different
  (`EquationalTheory.permutationTheory_eq_of_eqv_const`).

Readings. The places `1, …, k` of a symbol are those of `Fin (ar f)`, and the variables
`x_1, …, x_k` of an axiom are the variables `0, …, k - 1`. The axioms are those of the
permutations other than the identity: the identity's, `f(x_1, …, x_k) = f(x_1, …, x_k)`, holds
by reflexivity, so leaving it out changes no equality. It also keeps every constant out of the
axioms, as the proof of Theorem 3.44 reads them for (A1) ("No constant occurs in an axiom,
which gives (A1)"): with the identity's axiom, each constant `c` would occur in `c = c`, and
(A1) would fail as stated. The description goes one level deep, with `=_E` on the arguments;
unfolding it at each level gives the paper's.

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `app` and
`app.inj`, `Equation`, `subst` with `subst_app` and `subst_var`, and `RespectsArity`. From this
package: from `Terms.lean`, `respectsArity_app_iff` and `respectsArity_var`; from
`Theories.lean`, `EquationalTheory` with `axioms` and `respectsArity_axioms`,
`RankedTerm.IsCongruence` with `app`, and `Eqv` with `of_axiom`, `refl`, `symm`, `trans`,
`respectsArity_iff`, `app_of_forall₂` and `le_of_isCongruence`.

From Mathlib, the main notions only: `Equiv.Perm` and `Subgroup`, with `List.ofFn` and
`List.forall₂_iff_get`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

namespace EquationalTheory

/-- The axiom that permutes the arguments of `f` by `π`, `f(x_1, …, x_k) = f(x_{π(1)}, …,
x_{π(k)})`, with `k = ar f` and the variables `0, …, k - 1` (Paper II at main c21fa109, the
paragraphs before Definition 3.41, ALG-191). -/
def permutationAxiom (f : Symbol) (π : Equiv.Perm (Fin (ar f))) : Equation Symbol :=
  (.app f (List.ofFn fun i : Fin (ar f) => .var (i : ℕ)),
    .app f (List.ofFn fun i : Fin (ar f) => .var (π i : ℕ)))

variable (G : ∀ f : Symbol, Subgroup (Equiv.Perm (Fin (ar f))))

/-- The permutation theory of the groups `G f`: its axioms permute the arguments of `f` by the
elements of `G f` other than the identity, whose axiom holds by reflexivity. -/
def permutationTheory : EquationalTheory Symbol ar where
  axioms := {e | ∃ f, ∃ π ∈ G f, π ≠ 1 ∧ e = permutationAxiom f π}
  respectsArity_axioms := by
    rintro _ ⟨f, π, -, -, rfl⟩
    simp [permutationAxiom, respectsArity_app_iff]

/-- The arguments `ss` and `ts` of `f` are `ar f` terms each, related by `r` in an order that
`G f` allows: `r` relates the argument of `ss` at each place `i` to the argument of `ts` at
`π i`, for one `π ∈ G f`. -/
def PermutedArgs (r : RankedTerm Symbol → RankedTerm Symbol → Prop) (f : Symbol)
    (ss ts : List (RankedTerm Symbol)) : Prop :=
  ∃ (hs : ss.length = ar f) (ht : ts.length = ar f), ∃ π ∈ G f,
    ∀ i : Fin (ar f), r (ss[(i : ℕ)]'(by rw [hs]; exact i.isLt))
      (ts[(π i : ℕ)]'(by rw [ht]; exact (π i).isLt))

/-- The description of equality modulo the permutation theory, one level deep: `s` and `t` are
the same variable, or applications of the same symbol `f` whose arguments `r` relates in an
order that `G f` allows. -/
def PermutedTerms (r : RankedTerm Symbol → RankedTerm Symbol → Prop) (s t : RankedTerm Symbol) :
    Prop :=
  (∃ x, s = .var x ∧ t = .var x) ∨
    ∃ f ss ts, s = .app f ss ∧ t = .app f ts ∧ PermutedArgs G r f ss ts

/-- Permuting the ranked arguments of `f` by an element `π` of `G f` gives an equal term: an
instance of the axiom of `π`, or, for the identity, the term itself. -/
theorem eqv_app_permute {f : Symbol} {π : Equiv.Perm (Fin (ar f))} (hπ : π ∈ G f)
    {ts : List (RankedTerm Symbol)} (ht : ts.length = ar f)
    (hts : ∀ t ∈ ts, RespectsArity ar t) :
    (permutationTheory G).Eqv (.app f ts)
      (.app f (List.ofFn fun i : Fin (ar f) =>
        ts[(π i : ℕ)]'(by rw [ht]; exact (π i).isLt))) := by
  by_cases h1 : π = 1
  · subst h1
    have : (List.ofFn fun i : Fin (ar f) =>
        ts[((1 : Equiv.Perm (Fin (ar f))) i : ℕ)]'(by rw [ht]; exact i.isLt)) = ts := by
      apply List.ext_getElem (by simp [ht])
      intro n h1 h2
      simp
    rw [this]
    exact Eqv.refl _
  · let σ : ℕ → RankedTerm Symbol := fun x => if hx : x < ts.length then ts[x] else .var x
    have hσ : ∀ x, RespectsArity ar (σ x) := by
      intro x
      by_cases hx : x < ts.length
      · simp only [σ, hx, ↓reduceDIte]
        exact hts _ (List.getElem_mem hx)
      · simp only [σ, hx, ↓reduceDIte]
        trivial
    have key := Eqv.of_axiom (E := permutationTheory G) (e := permutationAxiom f π)
      ⟨f, π, hπ, h1, rfl⟩ σ hσ
    have e1 : subst σ (permutationAxiom f π).1 = .app f ts := by
      simp only [permutationAxiom, subst_app, List.map_ofFn]
      congr 1
      apply List.ext_getElem (by simp [ht])
      intro n h1 h2
      simp [σ, h2]
    have e2 : subst σ (permutationAxiom f π).2 = .app f (List.ofFn fun i : Fin (ar f) =>
        ts[(π i : ℕ)]'(by rw [ht]; exact (π i).isLt)) := by
      simp only [permutationAxiom, subst_app, List.map_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp [σ, ht]
    rw [e1, e2] at key
    exact key

/-- Terms equal to ranked arguments in an order that `G f` allows are ranked. -/
theorem respectsArity_of_permutedArgs {f : Symbol} {ss ts : List (RankedTerm Symbol)}
    (h : PermutedArgs G (permutationTheory G).Eqv f ss ts)
    (hss : ∀ s ∈ ss, RespectsArity ar s) : ∀ t ∈ ts, RespectsArity ar t := by
  obtain ⟨hs, ht, π, hπ, h⟩ := h
  intro t htm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 htm
  have hj' : j < ar f := ht ▸ hj
  have := h (π⁻¹ ⟨j, hj'⟩)
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
  exact this.respectsArity_iff.1 (hss _ (List.getElem_mem _))

/-- Ranked arguments equal in an order that `G f` allows give equal applications of `f`: the
arguments of `ts`, permuted, are those of `ss` up to `=_E`, and permuting them back is an
instance of an axiom. -/
theorem eqv_of_permutedArgs {f : Symbol} {ss ts : List (RankedTerm Symbol)}
    (h : PermutedArgs G (permutationTheory G).Eqv f ss ts)
    (hss : ∀ s ∈ ss, RespectsArity ar s) :
    (permutationTheory G).Eqv (.app f ss) (.app f ts) := by
  have hts := respectsArity_of_permutedArgs G h hss
  obtain ⟨hs, ht, π, hπ, h⟩ := h
  refine Eqv.trans (Eqv.app_of_forall₂ f ?_) (eqv_app_permute G hπ ht hts).symm
  refine List.forall₂_iff_get.2 ⟨by simp [hs], fun n h1 h2 => ?_⟩
  have := h ⟨n, hs ▸ h1⟩
  simpa using this

/-- The description of equality follows from the equations: a ranked term is equal to every
term that it describes with `=_E` on the arguments. -/
theorem eqv_of_permutedTerms {s t : RankedTerm Symbol} (hs : RespectsArity ar s)
    (h : PermutedTerms G (permutationTheory G).Eqv s t) : (permutationTheory G).Eqv s t := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨f, ss, ts, rfl, rfl, h⟩
  · exact Eqv.refl _
  · exact eqv_of_permutedArgs G h (respectsArity_app_iff.1 hs).2

/-- The description of equality, with `=_E` on the arguments, is a congruence on ranked terms:
symmetric and transitive since `G f` is a group. -/
theorem isCongruence_permutedTerms :
    RankedTerm.IsCongruence ar (PermutedTerms G (permutationTheory G).Eqv) where
  refl t ht := by
    cases t with
    | var x => exact Or.inl ⟨x, rfl, rfl⟩
    | app f ts =>
      obtain ⟨hlen, -⟩ := respectsArity_app_iff.1 ht
      exact Or.inr ⟨f, ts, ts, rfl, rfl, hlen, hlen, 1, one_mem _, fun i => Eqv.refl _⟩
  symm := by
    rintro s t (⟨x, rfl, rfl⟩ | ⟨f, ss, ts, rfl, rfl, hs, ht, π, hπ, h⟩)
    · exact Or.inl ⟨x, rfl, rfl⟩
    · refine Or.inr ⟨f, ts, ss, rfl, rfl, ht, hs, π⁻¹, inv_mem hπ, fun i => ?_⟩
      have := (h (π⁻¹ i)).symm
      simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using this
  trans := by
    rintro s t u (⟨x, rfl, rfl⟩ | ⟨f, ss, ts, rfl, rfl, hs, ht, π, hπ, h⟩) h'
    · exact h'
    · rcases h' with ⟨y, hy, rfl⟩ | ⟨g, ts', us, hg, rfl, ht', hu, π', hπ', h'⟩
      · cases hy
      · obtain ⟨rfl, rfl⟩ := RankedTerm.app.inj hg
        refine Or.inr ⟨f, ss, us, rfl, rfl, hs, hu, π' * π, mul_mem hπ' hπ, fun i => ?_⟩
        exact (h i).trans (h' (π i))
  app f ss ts hs ht h := by
    obtain ⟨hsl, hsr⟩ := respectsArity_app_iff.1 hs
    obtain ⟨htl, -⟩ := respectsArity_app_iff.1 ht
    refine Or.inr ⟨f, ss, ts, rfl, rfl, hsl, htl, 1, one_mem _, fun i => ?_⟩
    have h2 := (List.forall₂_iff_get.1 h).2 i (by rw [hsl]; exact i.isLt)
      (by rw [htl]; exact i.isLt)
    simp only [List.get_eq_getElem] at h2
    exact eqv_of_permutedTerms G (hsr _ (List.getElem_mem _)) h2

/-- The description of equality contains the instances of the axioms: the axiom of `π` relates
the arguments in the order of `π⁻¹`. -/
theorem permutedTerms_axiom : ∀ e ∈ (permutationTheory G).axioms, ∀ σ : ℕ → RankedTerm Symbol,
    (∀ x, RespectsArity ar (σ x)) →
      PermutedTerms G (permutationTheory G).Eqv (subst σ e.1) (subst σ e.2) := by
  rintro _ ⟨f, π, hπ, -, rfl⟩ σ -
  simp only [permutationAxiom, subst_app, List.map_ofFn]
  refine Or.inr ⟨f, _, _, rfl, rfl, by simp, by simp, π⁻¹, inv_mem hπ, fun i => ?_⟩
  simp only [List.getElem_ofFn, Function.comp_apply, subst_var, Equiv.Perm.coe_inv, Fin.eta,
    Equiv.apply_symm_apply]
  exact Eqv.refl _

/-- **Equality modulo a permutation theory** (Paper II at main c21fa109, the second paragraph
before Definition 3.22, ALG-125): a ranked term `s` is equal to `t` exactly when the two are the
same variable, or applications of the same symbol `f` whose arguments are equal in an order that
`G f` allows. The description follows from the equations, and it is a congruence that contains
them, so it contains `=_E`. -/
theorem permutationTheory_eqv_iff {s t : RankedTerm Symbol} (hs : RespectsArity ar s) :
    (permutationTheory G).Eqv s t ↔ PermutedTerms G (permutationTheory G).Eqv s t :=
  ⟨fun h => Eqv.le_of_isCongruence (isCongruence_permutedTerms G) (permutedTerms_axiom G) h hs,
    eqv_of_permutedTerms G hs⟩

/-- Modulo a permutation theory, a variable is equal only to itself. -/
theorem permutationTheory_eqv_var_iff {x : ℕ} {t : RankedTerm Symbol} :
    (permutationTheory G).Eqv (.var x) t ↔ t = .var x := by
  rw [permutationTheory_eqv_iff G (respectsArity_var x)]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨f, ss, ts, h, -, -⟩)
    · cases hy
      rfl
    · cases h
  · rintro rfl
    exact Or.inl ⟨x, rfl, rfl⟩

/-- Modulo a permutation theory, a ranked application of `f` is equal exactly to the applications
of `f` to arguments equal to its own in an order that `G f` allows. -/
theorem permutationTheory_eqv_app_iff {f : Symbol} {ss : List (RankedTerm Symbol)}
    {t : RankedTerm Symbol} (hs : RespectsArity ar (.app f ss)) :
    (permutationTheory G).Eqv (.app f ss) t ↔
      ∃ ts, t = .app f ts ∧ PermutedArgs G (permutationTheory G).Eqv f ss ts := by
  rw [permutationTheory_eqv_iff G hs]
  constructor
  · rintro (⟨x, hx, -⟩ | ⟨g, ss', ts, h, rfl, hp⟩)
    · cases hx
    · obtain ⟨rfl, rfl⟩ := RankedTerm.app.inj h
      exact ⟨ts, rfl, hp⟩
  · rintro ⟨ts, rfl, hp⟩
    exact Or.inr ⟨f, ss, ts, rfl, rfl, hp⟩

/-- Modulo a permutation theory, ranked applications of different symbols are different. -/
theorem permutationTheory_eq_of_eqv_app {f g : Symbol} {ss ts : List (RankedTerm Symbol)}
    (hs : RespectsArity ar (.app f ss))
    (h : (permutationTheory G).Eqv (.app f ss) (.app g ts)) : f = g := by
  obtain ⟨_, h, -⟩ := (permutationTheory_eqv_app_iff G hs).1 h
  exact (RankedTerm.app.inj h).1.symm

/-- Modulo a permutation theory, different constants are different. -/
theorem permutationTheory_eq_of_eqv_const {c d : Symbol} (hc : ar c = 0)
    (h : (permutationTheory G).Eqv (.app c []) (.app d [])) : c = d :=
  permutationTheory_eq_of_eqv_app G (ss := []) (ts := []) ⟨hc.symm, trivial⟩ h

end EquationalTheory

end Contraction
