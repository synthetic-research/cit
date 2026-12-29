import TranscendentalSyntaxMathlib.EquationalTheories.Substitutions
import TranscendentalSyntaxMathlib.EquationalTheories.Theories
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# Permutation theories, their equality and (A1)–(A4)

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), fixes a *permutation
theory*: a ranked signature with a group `G_f` of permutations of the places `1, …, k_f` of each
symbol `f`, whose terms are the ranked terms modulo the equations that permute the arguments of
`f` by the elements of `G_f` (the second paragraph before Definition 3.22, ALG-125). As an
equational theory, its axioms are `f(x_1, …, x_k) = f(x_{π(1)}, …, x_{π(k)})` for `π ∈ G_f`
other than the identity (the paragraphs before Definition 3.41, ALG-191). This module defines
it, proves the description of its equality that the paper states with it, which the proof of
Theorem 3.44 (ALG-193) uses throughout, and proves the first claim of that theorem, that the
theory satisfies (A1)–(A4):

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
  `EquationalTheory.permutationTheory_eq_of_eqv_app`), different constants are different
  (`EquationalTheory.permutationTheory_eq_of_eqv_const`), and with trivial groups equality is
  syntactic (`EquationalTheory.permutationTheory_eqv_iff_eq`);
* sizes: substituting does not decrease the size of a term, and keeps it only when the value of
  each variable of the term has size `1` (`RankedTerm.size_le_size_subst`); modulo the theory, a
  term keeps its size, since the axioms only permute arguments
  (`EquationalTheory.permutationTheory_size_eq`);
* **(A1)–(A4)**, the first claim of Theorem 3.44
  (`EquationalTheory.permutationTheory_conditions`): (A1) over a signature with infinitely many
  constants, as no constant occurs in an axiom
  (`EquationalTheory.permutationTheory_freshConstants`); (A2), as both sides of an axiom have
  the variables `0, …, k - 1` (`EquationalTheory.permutationTheory_regular`); (A3), as the value
  of each variable is equal to a subterm of one of the ground terms
  (`EquationalTheory.exists_isSubterm_of_eqv_subst`, with `RankedTerm.IsSubterm`), and a term
  has finitely many subterms (`RankedTerm.finite_isSubterm`), so the values lie in finitely
  many classes (`EquationalTheory.permutationTheory_groundMatchingFinite`); and (A4)
  (`EquationalTheory.permutationTheory_renamingsOfEquivalent`).

Readings. The places `1, …, k` of a symbol are those of `Fin (ar f)`, and the variables
`x_1, …, x_k` of an axiom are the variables `0, …, k - 1`. The axioms are the paper's as
printed, those of the permutations other than the identity. The description goes one level
deep, with `=_E` on the arguments; unfolding it at each level gives the paper's.

Departure from the printed proof, in (A4): the paper compares sizes and the multisets of the
variables of the terms `xθ`; the Lean proof compares sizes and the sets of variables, with a
count. Let `θ' =_E θγ` and `θ =_E θ'γ'` on `V`, so that `θ =_E θρ` for `ρ = γγ'`. Sizes give
that `zρ` has size `1`, so is a variable or a constant, for each new variable `z` of `θ`, and
(A2) gives that `xθ` and `xθρ` have the same variables; so each new variable of `θ` is `zρ` for
a new variable `z`. Counting, `zρ` is a variable for every new variable `z`, and `z ↦ zρ` is
injective on them. Hence `zγ` is a variable for every new variable `z`, and `γ` is injective on
them: `θ'` is a renaming of `θ`.

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `app` and
`app.inj`, `Equation`, `subst` with `subst_app` and `subst_var`, and `RespectsArity` with
`respectsArity_subst`. From this package: from `Terms.lean`, `RankedTerm.induction`,
`respectsArity_app_iff` and `respectsArity_var`, `vars` with `vars_var`, `mem_vars_app` and
`mem_vars_subst`, `symbols` with `mem_symbols_app`, `size` with `size_var` and `size_app`, and
`subst_subst` and `subst_congr`; from `Theories.lean`, `EquationalTheory` with `axioms` and
`respectsArity_axioms`, `RankedTerm.IsCongruence` with `app`, `Eqv` with `of_axiom`, `refl`,
`symm`, `trans`, `arg`, `respectsArity_iff`, `app_of_forall₂`, `le_of_isCongruence` and
`vars_eq`, `eqv_subst` and `Regular`; from `Substitutions.lean`, `RankedSubst.respectsArity`,
`newVars`, `mem_newVars` and `RankedSubst.vars_subset_newVars`, `Ground`, `groundMk`, `rep` and
`eqv_rep_iff`, and the conditions `FreshConstants`, `GroundMatchingFinite` and
`RenamingsOfEquivalent`.

From Mathlib, the main notions only: `Equiv.Perm` and `Subgroup`, with `List.ofFn` and
`List.forall₂_iff_get`; `List.sum` with `List.sum_le_sum`; `Set.Finite` with `Set.Finite.pi'`;
and `Finset.card` with `Finset.card_image_iff`.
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

/-- With trivial groups, every permutation in every `G f` the identity, equality modulo a
permutation theory is syntactic: its axioms come from the permutations other than the
identity, so there are none. -/
theorem permutationTheory_eqv_iff_eq (hG : ∀ f, ∀ π ∈ G f, π = 1) {s t : RankedTerm Symbol} :
    (permutationTheory G).Eqv s t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ Eqv.refl _⟩
  induction h with
  | of_axiom he _ _ =>
    obtain ⟨f, π, hπ, h1, -⟩ := he
    exact absurd (hG f π hπ) h1
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | arg f pre post _ ih => rw [ih]

end EquationalTheory

open RankedSubst (newVars mem_newVars)

namespace RankedTerm

/-- `u` is a subterm of `t`. -/
inductive IsSubterm : RankedTerm Symbol → RankedTerm Symbol → Prop
  | refl (t : RankedTerm Symbol) : IsSubterm t t
  | arg {u t : RankedTerm Symbol} (f : Symbol) {ts : List (RankedTerm Symbol)} (ht : t ∈ ts) :
      IsSubterm u t → IsSubterm u (.app f ts)

/-- A term has finitely many subterms. -/
theorem finite_isSubterm (t : RankedTerm Symbol) : {u | IsSubterm u t}.Finite := by
  induction t using TranscendentalSyntax.RankedTerm.induction with
  | var x =>
    refine (Set.finite_singleton (RankedTerm.var x)).subset fun u hu => ?_
    cases hu
    exact Set.mem_singleton _
  | app f ts ih =>
    refine ((Set.finite_singleton (RankedTerm.app f ts)).union
      ((List.finite_toSet ts).biUnion fun t ht => ih t ht)).subset fun u hu => ?_
    cases hu with
    | refl => exact Set.mem_union_left _ (Set.mem_singleton _)
    | arg f ht hu => exact Set.mem_union_right _ (Set.mem_biUnion ht hu)

/-- A subterm of a ranked term is ranked. -/
theorem IsSubterm.respectsArity {u t : RankedTerm Symbol} (h : IsSubterm u t) :
    RespectsArity ar t → RespectsArity ar u := by
  induction h with
  | refl => exact id
  | arg f hmem _ ih => exact fun ht => ih ((respectsArity_app_iff.1 ht).2 _ hmem)

/-- The variables of a subterm are variables of the term. -/
theorem IsSubterm.vars_subset {u t : RankedTerm Symbol} (h : IsSubterm u t) :
    vars u ⊆ vars t := by
  induction h with
  | refl => exact subset_rfl
  | arg f hmem _ ih => exact fun x hx => mem_vars_app.2 ⟨_, hmem, ih hx⟩

/-- The variable of a term that is one, and `0` for an application. -/
def varOf : RankedTerm Symbol → ℕ
  | .var x => x
  | .app _ _ => 0

/-- Every term has size at least `1`. -/
theorem one_le_size (t : RankedTerm Symbol) : 1 ≤ size t := by
  cases t with
  | var x => simp
  | app f ts => rw [size_app]; omega

/-- A term of size `1` is a variable or a constant. -/
theorem eq_var_or_const_of_size_eq_one {u : RankedTerm Symbol} (h : size u = 1) :
    (∃ y, u = .var y) ∨ ∃ c, u = .app c [] := by
  cases u with
  | var y => exact Or.inl ⟨y, rfl⟩
  | app c ts =>
    right
    refine ⟨c, ?_⟩
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [size_app, List.map_cons, List.sum_cons] at h
      have := one_le_size t
      omega

/-- If `a ≤ b` on a list and the sums agree, then `a = b` on it. -/
private theorem eq_of_sum_map_le {α : Type*} {l : List α} {a b : α → ℕ} (h : ∀ x ∈ l, a x ≤ b x)
    (he : (l.map b).sum = (l.map a).sum) : ∀ x ∈ l, a x = b x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons] at he
    have hy := h y (by simp)
    have hl : (l.map a).sum ≤ (l.map b).sum := List.sum_le_sum fun x hx => h x (by simp [hx])
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact ih (fun x hx => h x (by simp [hx])) (by omega) x hx

/-- Substituting does not decrease the size, and keeps it only when the value of every variable
of the term has size `1`. -/
theorem size_le_size_subst (ρ : ℕ → RankedTerm Symbol) (t : RankedTerm Symbol) :
    size t ≤ size (subst ρ t) ∧
      (size (subst ρ t) = size t → ∀ z ∈ vars t, size (ρ z) = 1) := by
  induction t using TranscendentalSyntax.RankedTerm.induction with
  | var x =>
    simp only [subst_var, size_var, vars_var, Finset.mem_singleton]
    exact ⟨one_le_size _, fun h z hz => hz ▸ h⟩
  | app f ts ih =>
    simp only [subst_app, size_app, List.map_map]
    have hle : ∀ t ∈ ts, size t ≤ (size ∘ subst ρ) t := fun t ht => (ih t ht).1
    have hsum := List.sum_le_sum hle
    refine ⟨by omega, fun he z hz => ?_⟩
    obtain ⟨t, ht, hzt⟩ := mem_vars_app.1 hz
    have heq := eq_of_sum_map_le hle (by omega) t ht
    exact (ih t ht).2 heq.symm z hzt

end RankedTerm

open RankedTerm (IsSubterm varOf)

namespace EquationalTheory

variable (G : ∀ f : Symbol, Subgroup (Equiv.Perm (Fin (ar f))))

/-- The two sides of an instance of an axiom have the same size. -/
theorem size_subst_permutationAxiom (f : Symbol) (π : Equiv.Perm (Fin (ar f)))
    (σ : ℕ → RankedTerm Symbol) :
    size (subst σ (permutationAxiom f π).1) = size (subst σ (permutationAxiom f π).2) := by
  simp only [permutationAxiom, subst_app, List.map_ofFn, size_app, List.sum_ofFn,
    Function.comp_def, subst_var]
  congr 1
  exact (Equiv.sum_comp π fun i => size (σ (i : ℕ))).symm

/-- Modulo a permutation theory, a term keeps its size. -/
theorem permutationTheory_size_eq {s t : RankedTerm Symbol}
    (h : (permutationTheory G).Eqv s t) : size s = size t := by
  induction h with
  | of_axiom he σ _ =>
    obtain ⟨f, π, -, -, rfl⟩ := he
    exact size_subst_permutationAxiom f π σ
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | arg f pre post _ ih => simp [size_app, ih]

/-- (A2): a permutation theory is regular, as both sides of an axiom have the variables
`0, …, k - 1`. -/
theorem permutationTheory_regular : (permutationTheory G).Regular := by
  rintro _ ⟨f, π, -, -, rfl⟩
  ext x
  simp only [permutationAxiom, mem_vars_app, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    refine ⟨_, ⟨π⁻¹ i, rfl⟩, ?_⟩
    simpa using hx
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    exact ⟨_, ⟨π i, rfl⟩, hx⟩

/-- (A1) for a permutation theory over a signature with infinitely many constants: no constant
occurs in an axiom, since the only permutation of no places is the identity, which has no axiom. -/
theorem permutationTheory_freshConstants (hc : {c : Symbol | ar c = 0}.Infinite) :
    (permutationTheory G).FreshConstants := by
  refine Set.Infinite.mono (fun c hc0 => ⟨hc0, ?_⟩) hc
  have hc0' : ar c = 0 := hc0
  rintro _ ⟨f, π, -, hπ1, rfl⟩
  have hf : ∀ g : Fin (ar f) → ℕ,
      c ∈ symbols (.app f (List.ofFn fun i => (.var (g i) : RankedTerm Symbol))) → c = f := by
    intro g h
    simp only [mem_symbols_app, List.mem_ofFn] at h
    rcases h with h | ⟨_, ⟨i, rfl⟩, h⟩
    · exact h
    · simp at h
  have h1 : c ≠ f := by
    rintro rfl
    apply hπ1
    ext i
    exact absurd i.isLt (by omega)
  exact ⟨fun h => h1 (hf _ h), fun h => h1 (hf _ h)⟩

/-- If an instance of a ranked term `t` is equal to a term `g` modulo a permutation theory, the
value of each variable of `t` is equal to a subterm of `g`. -/
theorem exists_isSubterm_of_eqv_subst {ρ : ℕ → RankedTerm Symbol}
    (hρ : ∀ x, RespectsArity ar (ρ x)) (t : RankedTerm Symbol) :
    RespectsArity ar t → ∀ g, (permutationTheory G).Eqv (subst ρ t) g →
      ∀ z ∈ vars t, ∃ u, IsSubterm u g ∧ (permutationTheory G).Eqv (ρ z) u := by
  induction t using TranscendentalSyntax.RankedTerm.induction with
  | var x =>
    intro _ g h z hz
    simp only [vars_var, Finset.mem_singleton] at hz
    subst hz
    exact ⟨g, IsSubterm.refl g, h⟩
  | app f ts ih =>
    intro ht g h z hz
    obtain ⟨hlen, hts⟩ := respectsArity_app_iff.1 ht
    have hs : RespectsArity ar (subst ρ (.app f ts)) := respectsArity_subst ar hρ _ ht
    rw [subst_app] at h hs
    obtain ⟨gs, rfl, _, _, _, -, hargs⟩ := (permutationTheory_eqv_app_iff G hs).1 h
    obtain ⟨t, htm, hzt⟩ := mem_vars_app.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 htm
    have hj' : j < ar f := hlen ▸ hj
    have := hargs ⟨j, hj'⟩
    simp only [List.getElem_map] at this
    obtain ⟨u, hu, hρu⟩ := ih _ (List.getElem_mem _) (hts _ (List.getElem_mem _)) _ this z hzt
    exact ⟨u, IsSubterm.arg f (List.getElem_mem _) hu, hρu⟩

/-- (A3) for a permutation theory: ground matching is finite, as the value of each variable is
the class of a subterm of one of the ground terms, of which there are finitely many. -/
theorem permutationTheory_groundMatchingFinite :
    (permutationTheory G).GroundMatchingFinite := by
  intro n t g ht hg
  let E := permutationTheory G
  let S : Set E.Ground := ⋃ i, ⋃ u ∈ {u | IsSubterm u (g i)},
    {q | ∃ (hu : RespectsArity ar u) (hv : vars u = ∅), q = E.groundMk u hu hv}
  have hS : S.Finite := by
    refine Set.finite_iUnion fun i => (RankedTerm.finite_isSubterm (g i)).biUnion fun u _ => ?_
    refine Set.Subsingleton.finite fun q hq q' hq' => ?_
    obtain ⟨_, _, rfl⟩ := hq
    obtain ⟨_, _, rfl⟩ := hq'
    rfl
  have hmem : ∀ γ : (Finset.univ.biUnion fun i => vars (t i)) → E.Ground,
      (∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)) → ∀ z, γ z ∈ S := by
    rintro γ hγ ⟨z, hz⟩
    obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨u, hu, hρu⟩ := exists_isSubterm_of_eqv_subst G (E.rep γ).respectsArity (t i) (ht i)
      (g i) (hγ i) z hzi
    have hur := hu.respectsArity (hg i).1
    have huv : vars u = ∅ := Finset.subset_empty.1 ((hg i).2 ▸ hu.vars_subset)
    refine Set.mem_iUnion.2 ⟨i, Set.mem_biUnion hu ?_⟩
    exact ⟨hur, huv, (eqv_rep_iff γ hz hur huv).1 hρu⟩
  have hfin : {γ : (Finset.univ.biUnion fun i => vars (t i)) → E.Ground |
      ∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)}.Finite :=
    (Set.Finite.pi' fun _ => hS).subset fun γ hγ => hmem γ hγ
  exact hfin.to_subtype

/-- (A4) for a permutation theory: equivalent unifiers are renamings of each other. -/
theorem permutationTheory_renamingsOfEquivalent :
    (permutationTheory G).RenamingsOfEquivalent := by
  classical
  rintro V θ θ' ⟨⟨γ', hγ'⟩, ⟨γ, hγ⟩⟩
  let E := permutationTheory G
  let ρ : ℕ → RankedTerm Symbol := fun z => subst γ' (γ z)
  have hρ : ∀ x ∈ V, E.Eqv (θ x) (subst ρ (θ x)) := by
    intro x hx
    have h2 := eqv_subst (hγ x hx) γ'.respectsArity
    rw [subst_subst] at h2
    exact (hγ' x hx).trans h2
  have hsize : ∀ x ∈ V, ∀ z ∈ vars (θ x), size (ρ z) = 1 := fun x hx =>
    (RankedTerm.size_le_size_subst ρ (θ x)).2 (permutationTheory_size_eq G (hρ x hx)).symm
  have hvars : ∀ x ∈ V, vars (θ x) = vars (subst ρ (θ x)) := fun x hx =>
    Eqv.vars_eq (permutationTheory_regular G) (hρ x hx)
  let U := newVars V θ
  let r : ℕ → ℕ := fun z => varOf (ρ z)
  let D := U.filter fun z => ∃ y, ρ z = .var y
  have hUD : U ⊆ D.image r := by
    intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_newVars.1 hw
    rw [hvars x hx, mem_vars_subst] at hwx
    obtain ⟨z, hz, hwz⟩ := hwx
    rcases RankedTerm.eq_var_or_const_of_size_eq_one (hsize x hx z hz) with ⟨y, hy⟩ | ⟨c, hc⟩
    · rw [hy, vars_var, Finset.mem_singleton] at hwz
      refine Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨mem_newVars.2 ⟨x, hx, hz⟩, y, hy⟩, ?_⟩
      simp only [r, hy, varOf, hwz]
    · rw [hc] at hwz
      simp at hwz
  have h1 := Finset.card_le_card hUD
  have h2 : (D.image r).card ≤ D.card := Finset.card_image_le
  have h3 : D.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
  have hDU : D = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U) (by omega)
  have hinj : Set.InjOn r U := by
    have := Finset.card_image_iff.1 (show (D.image r).card = D.card by omega)
    rwa [hDU] at this
  have hvar : ∀ z ∈ U, γ z = .var (varOf (γ z)) := by
    intro z hz
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 (hDU ▸ hz : z ∈ D)).2
    cases hγz : γ z with
    | var w => rfl
    | app f ts => exact absurd hy (by simp [ρ, hγz])
  refine ⟨fun z => varOf (γ z), fun a ha b hb hab => hinj ha hb ?_, fun x hx => ?_⟩
  · have hab' : γ a = γ b := by rw [hvar a ha, hvar b hb]; exact congrArg _ hab
    simp only [r, ρ, hab']
  · refine (hγ x hx).trans ?_
    rw [subst_congr fun z hz => hvar z (RankedSubst.vars_subset_newVars hx hz)]
    exact Eqv.refl _

/-- **Theorem 3.44**, its first claim (Paper II at main c21fa109, ALG-193): a permutation theory
over a ranked signature with infinitely many constants satisfies (A1)–(A4). -/
theorem permutationTheory_conditions (hc : {c : Symbol | ar c = 0}.Infinite) :
    (permutationTheory G).FreshConstants ∧ (permutationTheory G).Regular ∧
      (permutationTheory G).GroundMatchingFinite ∧
        (permutationTheory G).RenamingsOfEquivalent :=
  ⟨permutationTheory_freshConstants G hc, permutationTheory_regular G,
    permutationTheory_groundMatchingFinite G, permutationTheory_renamingsOfEquivalent G⟩

end EquationalTheory

end Contraction
