import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedContraction

/-!
# Locality

Paper I (Structure) at main 34894def, Lemma 2.8 (STR-012), *Locality*. Paper I's lists are read as
Paper II's lists on positions (`PlacedList`): the positions of a list are its finite set of
positions `positions`, all in one type `Pos`, and its expression at a position `r` is the item
`item r`; two lists are equal when they have the same positions and the same item at each. The
list `K ⊔ K'` of two lists on disjoint positions is `K.glue K'`, and "no variable in common" is
`K.Apart K'`. A matching of a list (Definition 2.7) is `PlacedList.IsMatching`, its equations
`E(N)` are `PlacedList.equations`, and `K/N` computed with a substitution `θ` is
`K.contractWith N θ`.

* `PlacedList.IsMatching.glue` and `PlacedList.equations_glue`: a matching `N` of `K` is a matching
  of `K ⊔ K'` with the same equations, so `(K ⊔ K')/N` is defined exactly when `K/N` is
  (`PlacedList.solvable_equations_glue_iff`).
* `PlacedList.contractWith_glue`: `(K ⊔ K')/N = (K/N) ⊔ K'[θ]`, both computed with `θ`. The
  equality holds for every substitution `θ`, not only for a principal unifier of `E(N)`, and needs
  only that no pair of `N` meets the positions of `K'`.
* `PlacedList.principal_renames_apart`: a principal unifier `θ` of `E(N)` maps the variables of
  `K'` injectively to variables that do not occur in `K/N`. The proof compares `θ` with a tidy
  principal unifier `τ` (`exists_tidy_principal`), which fixes every variable outside `E(N)`,
  those of `K'` among them, and maps each variable of `E(N)` to a term in variables of `E(N)`; by
  the first sentence of Lemma 2.3 (`principal_factor_renaming`), `θ x = (τ x)[μ]` for a
  substitution `μ` that maps the variables of the terms `τ x` injectively to variables.
* `PlacedList.locality`: the lemma as stated, from these.

The package declarations used are `pairSupport`, `mem_pairSupport`, `IsPairOf` and `IsMatchingOf`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the lists on positions,
`PlacedList` with the fields `positions` and `item`, and `subst`, `glue` and `Apart`, and their
variables, `PlacedList.itemVars` and `PlacedList.mem_itemVars`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`Complementary` and `mem_sym2_iff_out`, and `PlacedList.pairEquation`, `PlacedList.equations`,
`PlacedList.exists_of_usedIn` and `PlacedList.contractWith`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`); `Item.head` and
`Item.arg` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); and `UsedIn`,
`Tidy`, `exists_tidy_principal` and `principal_factor_renaming`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Unifier.lean`). The core declarations used
are `FiniteUnification.Equation`, `Solves`, `Principal` and `FactorsThrough`; `Item`, `Item.subst`,
`Item.vars` and `Item.mem_vars_subst`; `Term`, `Term.var`, `Term.subst`, `Term.vars` and
`Term.mem_vars_subst`; and `Sign`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

variable {Symbol : Type u} {Pos : Type v}

namespace PlacedList

variable [DecidableEq Pos]

/-- A *matching* of a list (Paper I, Definition 2.7): a set of pairwise disjoint pairs of two
positions of the list, each holding two literals with one symbol and opposite signs. It is a
matching of Paper II's Definition 3.1 for the types of the list model, the heads of the items, with
their complementarity (`IsMatchingOf`, `Complementary`). -/
def IsMatching (K : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) : Prop :=
  IsMatchingOf Complementary K.positions (fun p => Item.head (K.item p)) N

/-- A matching of `K` is a matching of `K ⊔ K'`: its pairs lie in the positions of `K`, where
`K ⊔ K'` has the items of `K`. -/
theorem IsMatching.glue {K K' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching N) : (K.glue K').IsMatching N := by
  refine ⟨fun P hP => ?_, hN.2⟩
  obtain ⟨hdiag, hmem, hcompl⟩ := hN.1 P hP
  have hitem : ∀ p ∈ P, (K.glue K').item p = K.item p := fun p hp => ite_eq_left (hmem p hp)
  refine ⟨hdiag, fun p hp => Finset.mem_union_left _ (hmem p hp), fun p hp q hq hpq => ?_⟩
  show Complementary (Item.head ((K.glue K').item p)) (Item.head ((K.glue K').item q))
  rw [hitem p hp, hitem q hq]
  exact hcompl p hp q hq hpq

/-- The pairs of a matching lie in the positions of the list. -/
theorem IsMatching.pairSupport_subset {K : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching N) : pairSupport N ⊆ K.positions := fun p hp => by
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (hN.1 P hP).2.1 p hpP

/-- A set of pairs in the positions of `K` has the same equations in `K ⊔ K'` as in `K`. -/
theorem equations_glue {K K' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ K.positions) : (K.glue K').equations N = K.equations N := by
  show N.toList.map (K.glue K').pairEquation = N.toList.map K.pairEquation
  refine List.map_congr_left fun P hP => ?_
  have hpos : ∀ p ∈ P, p ∈ K.positions := fun p hp =>
    hN (mem_pairSupport.2 ⟨P, Finset.mem_toList.1 hP, hp⟩)
  have h₁ : (K.glue K').item P.out.1 = K.item P.out.1 :=
    ite_eq_left (hpos _ (mem_sym2_iff_out.2 (Or.inl rfl)))
  have h₂ : (K.glue K').item P.out.2 = K.item P.out.2 :=
    ite_eq_left (hpos _ (mem_sym2_iff_out.2 (Or.inr rfl)))
  simp only [pairEquation, h₁, h₂]

/-- `(K ⊔ K')/N` is defined exactly when `K/N` is: the equations have the same solutions. -/
theorem solvable_equations_glue_iff {K K' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ K.positions) :
    (∃ ρ, Solves ((K.glue K').equations N) ρ) ↔ ∃ ρ, Solves (K.equations N) ρ := by
  rw [equations_glue hN]

/-- **The display of Lemma 2.8.** For lists `K` and `K'` and a set of pairs `N` none of which meets
the positions of `K'`, and for every substitution `θ`, `(K ⊔ K')/N = (K/N) ⊔ K'[θ]`, both computed
with `θ`: the two lists have the same positions and the same item at each. The hypothesis holds
when `K` and `K'` are on disjoint positions and the pairs of `N` lie in those of `K`. -/
theorem contractWith_glue {K K' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hK' : Disjoint K'.positions (pairSupport N)) (θ : ℕ → Term Symbol) :
    ((K.glue K').contractWith N θ).positions =
        ((K.contractWith N θ).glue (K'.subst θ)).positions ∧
      ∀ p ∈ ((K.glue K').contractWith N θ).positions,
        ((K.glue K').contractWith N θ).item p =
          ((K.contractWith N θ).glue (K'.subst θ)).item p := by
  refine ⟨?_, fun p hp => ?_⟩
  · show (K.positions ∪ K'.positions) \ pairSupport N = K.positions \ pairSupport N ∪ K'.positions
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hK']
  · have hp' : p ∉ pairSupport N := (Finset.mem_sdiff.1 hp).2
    show ((K.glue K').item p).subst θ =
      if p ∈ K.positions \ pairSupport N then (K.item p).subst θ else (K'.item p).subst θ
    by_cases hpK : p ∈ K.positions
    · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨hpK, hp'⟩)]
      have h : (K.glue K').item p = K.item p := ite_eq_left hpK
      rw [h]
    · rw [ite_eq_right fun h => hpK (Finset.mem_sdiff.1 h).1]
      have h : (K.glue K').item p = K'.item p := ite_eq_right hpK
      rw [h]

/-- **The last sentence of Lemma 2.8.** When `K` and `K'` have no variable in common and the pairs
of `N` lie in the positions of `K`, a principal unifier `θ` of `E(N)` maps the variables of `K'`
injectively to variables, `θ y = g y`, none of which occurs in `K/N` computed with `θ`. -/
theorem principal_renames_apart {K K' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hap : K.Apart K') (hN : pairSupport N ⊆ K.positions) {θ : ℕ → Term Symbol}
    (hθ : Principal (K.equations N) θ) :
    ∃ g : ℕ → ℕ, (∀ y ∈ K'.itemVars, θ y = .var (g y)) ∧ Set.InjOn g K'.itemVars ∧
      ∀ y ∈ K'.itemVars, g y ∉ (K.contractWith N θ).itemVars := by
  obtain ⟨τ, hτ, htidy⟩ := exists_tidy_principal ⟨θ, hθ.1⟩
  obtain ⟨μ, g, hμ, hg, hinj⟩ := principal_factor_renaming hτ hθ
  have hunused : ∀ y ∈ K'.itemVars, ¬ UsedIn y (K.equations N) := by
    intro y hy hused
    obtain ⟨q, hq, hyq⟩ := mem_itemVars.1 hy
    obtain ⟨P, hP, p, hp, hyp⟩ := exists_of_usedIn hused
    exact hap p (hN (mem_pairSupport.2 ⟨P, hP, hp⟩)) q hq y hyp hyq
  have hself : ∀ y ∈ K'.itemVars, y ∈ (τ y).vars := fun y hy => by
    rw [htidy.1 y (hunused y hy)]
    exact List.mem_singleton_self y
  refine ⟨g, fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ h =>
    hinj y₁ y₂ y₁ (hself y₁ hy₁) y₂ (hself y₂ hy₂) h, fun y hy hgy => ?_⟩
  · rw [hμ y, htidy.1 y (hunused y hy)]
    exact hg y y (hself y hy)
  · obtain ⟨p, hp, hgp⟩ := mem_itemVars.1 hgy
    have hpK : p ∈ K.positions := (Finset.mem_sdiff.1 hp).1
    obtain ⟨z, hz, hgz⟩ := Item.mem_vars_subst.1 hgp
    rw [hμ z] at hgz
    obtain ⟨u, hu, hgu⟩ := Term.mem_vars_subst.1 hgz
    rw [hg z u hu] at hgu
    have hyu : y = u := hinj y z y (hself y hy) u hu (List.mem_singleton.1 hgu)
    rw [← hyu] at hu
    by_cases hzu : UsedIn z (K.equations N)
    · exact hunused y hy (htidy.2 z hzu y hu)
    · rw [htidy.1 z hzu] at hu
      have hyz : y = z := List.mem_singleton.1 hu
      obtain ⟨q, hq, hyq⟩ := mem_itemVars.1 hy
      exact hap p hpK q hq z hz (hyz ▸ hyq)

/-- **Lemma 2.8** (Locality, Paper I). Let `K` and `K'` be lists on disjoint sets of positions
with no variable in common, and `N` a matching of `K`. Then `N` is a matching of `K ⊔ K'` with the
same equations, so `(K ⊔ K')/N` is defined exactly when `K/N` is. In that case, computing both
with one principal unifier `θ` of `E(N)`, `(K ⊔ K')/N = (K/N) ⊔ K'[θ]`, and `θ` maps the variables
of `K'` injectively to variables that do not occur in `K/N`. -/
theorem locality {K K' : PlacedList Symbol Pos} (hdisj : Disjoint K.positions K'.positions)
    (hap : K.Apart K') {N : Finset (Sym2 Pos)} (hN : K.IsMatching N) :
    (K.glue K').IsMatching N ∧ (K.glue K').equations N = K.equations N ∧
      ((∃ ρ, Solves ((K.glue K').equations N) ρ) ↔ ∃ ρ, Solves (K.equations N) ρ) ∧
      ∀ θ, Principal (K.equations N) θ →
        (((K.glue K').contractWith N θ).positions =
            ((K.contractWith N θ).glue (K'.subst θ)).positions ∧
          ∀ p ∈ ((K.glue K').contractWith N θ).positions,
            ((K.glue K').contractWith N θ).item p =
              ((K.contractWith N θ).glue (K'.subst θ)).item p) ∧
        ∃ g : ℕ → ℕ, (∀ y ∈ K'.itemVars, θ y = .var (g y)) ∧ Set.InjOn g K'.itemVars ∧
          ∀ y ∈ K'.itemVars, g y ∉ (K.contractWith N θ).itemVars :=
  ⟨hN.glue, equations_glue hN.pairSupport_subset,
    solvable_equations_glue_iff hN.pairSupport_subset, fun θ hθ =>
      ⟨contractWith_glue (Disjoint.mono_right hN.pairSupport_subset hdisj.symm) θ,
        principal_renames_apart hap hN.pairSupport_subset hθ⟩⟩

end PlacedList

end Contraction
