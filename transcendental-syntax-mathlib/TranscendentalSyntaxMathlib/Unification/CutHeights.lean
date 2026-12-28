import TranscendentalSyntax.Terms.Unification.PrincipalRenaming
import TranscendentalSyntax.Terms.Unification.StagedUnification
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntaxMathlib.Unification.UnifierHeight

/-!
# Heights under staged unification

The proofs of Proposition 7.17 "Cycle rank one" (RES-120) of Paper IV (Resources), Section 7.8
("Reductions"), and of row 10 of Theorem 7.12 (RES-082), Appendix A.6 ("Cycle rank one"), solve a
matching part by part with three facts on heights, which hold for any finite system of equations:

* **Least heights** (`Principal.height_subst_le`): under a principal unifier `κ` of a system, every
  term has height at most its height under any unifier of the system, as every unifier is `κ`
  followed by a substitution, which lowers no height (`height_le_height_subst`).
* **Heights after one unification** (`Principal.value_height_le`,
  `Principal.height_subst_le_pairs`): under a principal unifier `σ` of a system, every value
  `y[σ]` has height at most the number of pairs of the system, counted at each of their places
  (`systemPairs`); so `hgt(t[σ]) ≤ hgt(t)` plus that number (`height_subst_le_add`). The paper
  bounds the values by the size `|Σ|` of the system, through the cells of Lemma 7.1; a term has
  fewer pairs than nodes (`nodes_eq_pairs`), so the bound here is at most the paper's.
* **Cutting links** (`Principal.exists_cut`): if `κ` is a principal unifier of a system `A` and
  `A ++ L` has a unifier, some unifier `θ` of `A ++ L` gives every term `t` height at most
  `hgt(t[κ])` plus the number of pairs of `L[κ]`. It is `κ` followed by a principal unifier of
  `L[κ]`, by staged unification (Paper I (Structure), Fact "Staged unification", STR-008;
  `Principal.compose_append`). The paper takes tidy principal unifiers of the parts, which leave
  the variables of the other parts alone; here the parts are glued first and solved by one
  principal unifier, so no tidy unifier is needed.

With them, a substitution that sends the variables of a term to variables keeps its number of
pairs (`length_pairNodes_subst_of_vars`), and the pairs of a system add up over its equations
(`length_systemPairs`). A solvable system has a principal unifier, the one that the core's total
unifier finds (`exists_principal_of_solvable`); the core's `ResourceClosure.principal_exists`
says the same, but package Unification reaches only core Terms/Unification.

The value of a variable of a term is no higher than the term under the substitution
(`height_value_le`), and a term gains at most `B` in height when the values of its own variables
have height at most `B` (`height_subst_le_of`). The slots of Theorem 7.33 and the contraction of
Proposition 7.15 use them.

Uses, from the core: `Term` with `subst`, `subst_var`, `subst_pair`, `subst_comp`, `Absent`;
`FiniteUnification.Solves`, `Principal`, `FactorsThrough.subst_eq`, `compose`, `transform`,
`Principal.compose_append`, `Principal.solvable_append_iff`, `Unused`, `Principal.var_of_unused`,
`Derivation.principal`; `TotalExecutableUnifier.solve`; `ProtectedFork.height`. From this
package: `Unification/UnifierHeight.lean` (`Subterm`, `Node`, `pairNodes`, `systemPairs`,
`height_pair`, `height_le_systemPairs`).
-/

namespace Contraction
namespace Unifiers

open TranscendentalSyntax FiniteUnification ProtectedFork ResourceOverlay

universe u
variable {Symbol : Type u}

/-! ## Heights under substitutions -/

/-- A substitution lowers no height: each pair of a term stays at its address. -/
theorem height_le_height_subst (ρ : Nat → Term Symbol) :
    ∀ t : Term Symbol, height t ≤ height (t.subst ρ)
  | .var _ => Nat.zero_le _
  | .symbol _ => Nat.le_refl _
  | .pair a b => by
    have ha := height_le_height_subst ρ a
    have hb := height_le_height_subst ρ b
    simp only [Term.subst_pair, height_pair]
    omega

/-- A term gains at most `B` in height under a substitution whose values have height at most
`B`. -/
theorem height_subst_le_add {σ : Nat → Term Symbol} {B : Nat} (h : ∀ y, height (σ y) ≤ B) :
    ∀ t : Term Symbol, height (t.subst σ) ≤ height t + B
  | .var y => Nat.le_trans (h y) (Nat.le_add_left B _)
  | .symbol _ => Nat.le_add_right _ _
  | .pair a b => by
    have ha := height_subst_le_add h a
    have hb := height_subst_le_add h b
    simp only [Term.subst_pair, height_pair]
    omega

/-- The value of a variable of a term is no higher than the term under the substitution. -/
theorem height_value_le {σ : Nat → Term Symbol} {y : Nat} :
    ∀ {t : Term Symbol}, ¬ Term.Absent y t → height (σ y) ≤ height (t.subst σ)
  | .var x, h => by
      have hx : x = y := by
        by_contra hne
        exact h hne
      subst hx
      exact Nat.le_refl _
  | .symbol _, h => absurd (show Term.Absent y (.symbol _) from trivial) h
  | .pair a b, h => by
      show height (σ y) ≤ 1 + max (height (a.subst σ)) (height (b.subst σ))
      by_cases ha : Term.Absent y a
      · have hb : ¬ Term.Absent y b := fun hb => h ⟨ha, hb⟩
        exact Nat.le_trans (height_value_le hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
      · exact Nat.le_trans (height_value_le ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))

/-- A term under a substitution whose values on its variables have height at most `B` has height
at most its own height plus `B`. -/
theorem height_subst_le_of {σ : Nat → Term Symbol} {B : Nat} :
    ∀ {t : Term Symbol}, (∀ y, ¬ Term.Absent y t → height (σ y) ≤ B) →
      height (t.subst σ) ≤ height t + B
  | .var x, h => by
      have := h x fun hx => hx rfl
      show height (σ x) ≤ 0 + B
      omega
  | .symbol _, _ => Nat.zero_le _
  | .pair a b, h => by
      have ha := height_subst_le_of (σ := σ) (t := a) fun y hy => h y fun hab => hy hab.1
      have hb := height_subst_le_of (σ := σ) (t := b) fun y hy => h y fun hab => hy hab.2
      show 1 + max (height (a.subst σ)) (height (b.subst σ)) ≤ 1 + max (height a) (height b) + B
      have hm : max (height (a.subst σ)) (height (b.subst σ)) ≤ max (height a) (height b) + B :=
        Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.add_le_add_right (Nat.le_max_left _ _) _),
          Nat.le_trans hb (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
      omega

/-- **Least heights**: under a principal unifier of a system, every term has height at most its
height under any unifier of the system. -/
theorem Principal.height_subst_le {E : List (Equation Symbol)} {κ σ : Nat → Term Symbol}
    (hκ : Principal E κ) (hσ : Solves E σ) (t : Term Symbol) :
    height (t.subst κ) ≤ height (t.subst σ) := by
  obtain ⟨θ, hθ⟩ := hκ.2 σ hσ
  rw [FactorsThrough.subst_eq hθ t]
  exact height_le_height_subst θ _

/-! ## Heights after one unification -/

/-- A variable that is not absent from a term is a subterm of it. -/
theorem subterm_var_of_not_absent {y : Nat} :
    ∀ {t : Term Symbol}, ¬ Term.Absent y t → Subterm (.var y) t
  | .var x, h => by
    have e : x = y := Classical.byContradiction h
    subst e
    rfl
  | .symbol _, h => absurd trivial h
  | .pair a b, h => by
    by_cases ha : Term.Absent y a
    · exact Or.inr (Or.inr (subterm_var_of_not_absent fun hb => h ⟨ha, hb⟩))
    · exact Or.inr (Or.inl (subterm_var_of_not_absent ha))

/-- **The values of a principal unifier**: every value has height at most the number of pairs of
the system. A variable of the system is a node, whose value `height_le_systemPairs` bounds; any
other variable is sent to a variable (`Principal.var_of_unused`). -/
theorem Principal.value_height_le {E : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal E μ) (y : Nat) : height (μ y) ≤ (systemPairs E).length := by
  by_cases hy : Unused y E
  · obtain ⟨θ, hθ⟩ := hμ.var_of_unused
    obtain ⟨w, hw, -⟩ := hθ y hy
    rw [hw]
    exact Nat.zero_le _
  · have hn : Node E (.var y) := by
      by_contra hc
      apply hy
      intro e he
      exact ⟨Classical.byContradiction fun h₁ =>
          hc ⟨e, he, Or.inl (subterm_var_of_not_absent h₁)⟩,
        Classical.byContradiction fun h₂ => hc ⟨e, he, Or.inr (subterm_var_of_not_absent h₂)⟩⟩
    exact height_le_systemPairs hμ hn

/-- **Heights after one unification**: under a principal unifier of a system, a term gains at most
the number of pairs of the system in height. -/
theorem Principal.height_subst_le_pairs {E : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal E μ) (t : Term Symbol) :
    height (t.subst μ) ≤ height t + (systemPairs E).length :=
  height_subst_le_add (Principal.value_height_le hμ) t

/-! ## Cutting links -/

/-- **A solvable system has a principal unifier**, the one that the core's total unifier finds. -/
theorem exists_principal_of_solvable {E : List (Equation Symbol)}
    (h : ∃ ρ, Solves E ρ) : ∃ μ, Principal E μ := by
  classical
  exact match TotalExecutableUnifier.solve E with
  | .solved μ d => ⟨μ, d.principal⟩
  | .impossible r =>
    let ⟨ρ, hρ⟩ := h
    absurd hρ (r ρ)

/-- **Cutting links**: if `κ` is a principal unifier of `A` and `A ++ L` has a unifier, some
unifier `θ` of `A ++ L` gives every term height at most its height under `κ` plus the number of
pairs of `L[κ]`. It is `κ` followed by a principal unifier of `L[κ]` (staged unification). -/
theorem Principal.exists_cut {A L : List (Equation Symbol)}
    {κ : Nat → Term Symbol} (hκ : Principal A κ) (h : ∃ ρ, Solves (A ++ L) ρ) :
    ∃ θ, Solves (A ++ L) θ ∧ ∀ t : Term Symbol,
      height (t.subst θ) ≤ height (t.subst κ) + (systemPairs (transform κ L)).length := by
  obtain ⟨σ, hσ⟩ :=
    exists_principal_of_solvable ((FiniteUnification.Principal.solvable_append_iff hκ).1 h)
  refine ⟨compose κ σ, (FiniteUnification.Principal.compose_append hκ hσ).1, fun t => ?_⟩
  have e : t.subst (compose κ σ) = (t.subst κ).subst σ := (Term.subst_comp κ σ t).symm
  rw [e]
  exact Principal.height_subst_le_pairs hσ _

/-! ## Counting pairs -/

/-- A substitution that sends each variable of a term to a variable keeps its number of pairs. -/
theorem length_pairNodes_subst_of_vars {κ : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, (∀ v, ¬ Term.Absent v t → ∃ w, κ v = .var w) →
      (pairNodes (t.subst κ)).length = (pairNodes t).length
  | .var x, h => by
    obtain ⟨w, hw⟩ := h x fun hx => hx rfl
    simp only [Term.subst_var, hw, pairNodes]
  | .symbol _, _ => rfl
  | .pair a b, h => by
    have ha := length_pairNodes_subst_of_vars (t := a) fun v hv => h v fun hab => hv hab.1
    have hb := length_pairNodes_subst_of_vars (t := b) fun v hv => h v fun hab => hv hab.2
    simp only [Term.subst_pair, pairNodes, List.length_cons, List.length_append, ha, hb]

/-- The pairs of a system add up over its equations. -/
theorem length_systemPairs (E : List (Equation Symbol)) :
    (systemPairs E).length =
      (E.map fun e => (pairNodes e.1).length + (pairNodes e.2).length).sum := by
  simp only [systemPairs, List.length_flatMap, List.length_append]

end Unifiers
end Contraction
