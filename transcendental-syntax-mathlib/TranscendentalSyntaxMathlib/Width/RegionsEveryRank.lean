import TranscendentalSyntaxMathlib.Width.Regions
import TranscendentalSyntaxMathlib.Width.BalancedProducts

/-!
# Regions at every rank

Lemma "Regions", being placed in Paper IV (Resources) Section 3.4 (appendix, "Products one flow
at a time") with Theorem "Largest residuals", after Theorem "Polynomial residuals" (RES-018), is
stated for balanced flows of any rank. `Width/Regions.lean` proves its count of part (4) for
flows of rank at most `2`, because the core proves that products stay balanced (Lemma 2.7,
RES-008) only at rank at most `2` (`principal_path_cap`). With Lemma 2.7 at every rank
(`GradedFlows.principal_path_balanced`, `Width/BalancedProducts.lean`), the same proof gives the
count at every rank:

* part (4), the count over a path, for the right argument of the residual
  (`rightRegions_tile_of_balanced`) and, as in the paper, for the left one
  (`leftRegions_tile_of_balanced`): `|t| = 1 + ∑ (|s| - 1)` over all the regions, the first one
  included, for balanced flows of any rank.

Parts (2) and (3) (`overlay_nodes_regions`, `step_regions`, `regions_bounds`) and the bounds
along a path (`leftRegions_bounds`, `rightRegions_bounds`) have no hypothesis on the rank in
`Width/Regions.lean`. The rank-two counts there, `rightRegions_tile` and `leftRegions_tile`, are
the special cases for the flows of `cappedRule 2`, which are balanced
(`GradedFlows.balanced_of_cappedRule`). Not formalised, as in `Width/Regions.lean`: part (1), the
description of the unifier in (2), and the tree of regions in (4).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules` and `allRules_mono`; `ResourceClosure.path_profile`, `principal_exists`,
`independent_head`, `independent_head_linear`, `independent_head_disjoint`, `Profile.symm`;
`FiniteUnification.Principal`, `Solves`, `solves_cons_iff`, `principal_empty`,
`principal_congr_mem`, `Principal.compose_append`, `FactorsThrough.subst_eq`, `compose`,
`transform`; `ResourceOverlay.nodes`. From this package: `Width/Regions.lean` (`regions`,
`regionNodes`, `regionNodes_append`, `step_regions`, `regions_subst_right`, `rightRegions`,
`leftRegions`), `Width/LargestResiduals.lean` (`principal_invariants`, `disjoint_symm`),
`Width/Potential.lean` (`renames_of_mutual`), `Width/PathReversal.lean` (`reversePath`,
`freshScopes_reverse`, `allRules_reverse`, `principal_reverse_iff`, `last_reverse`) and
`Width/BalancedProducts.lean` (`Balanced`, `principal_path_balanced`).
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath FiniteUnification
  GradedFlows

variable {Symbol : Type*}

/-- Lemma "Regions" (4), the count, for the right argument of the residual (the mirror image of
the paper's statement), at every rank: `|t| + #regions = 1 + ∑ |s|`, that is
`|t| = 1 + ∑ (|s| - 1)`, over the regions of all the steps, the first one included, for balanced
flows of any rank with fresh scopes. -/
theorem rightRegions_tile_of_balanced (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules Balanced) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.last.subst μ) + (rightRegions p).length = 1 + regionNodes (rightRegions p) := by
  induction p generalizing μ with
  | one a b =>
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    obtain ⟨n1, -⟩ := principal_invariants (m := 0) (h := 0) hm hi b
    change nodes (b.subst μ) + 1 = 1 + (nodes b + 0)
    rw [n1, Term.subst_id]
    omega
  | cons a b p ih =>
    obtain ⟨hd, hs'⟩ := hs
    obtain ⟨hab, hp'⟩ := hp
    obtain ⟨he, ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    have hex : ∃ ν, Principal p.equations ν := principal_exists ⟨μ, ht⟩
    rw [rightRegions, dite_eq_left hex]
    obtain ⟨ν, hn, hνe⟩ : ∃ ν, Principal p.equations ν ∧ hex.choose = ν :=
      ⟨_, hex.choose_spec, rfl⟩
    rw [hνe]
    have hL := ih hs' hp' hn
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x := fun x hx => hd x fun hh => hx hh.2
    have hbal := principal_path_balanced p hs' hp' hn
    have hprof := path_profile p (p.allRules_mono (fun _ _ hr => hr.2.2) hp') ν hn.1
    obtain ⟨hlb, -⟩ := independent_head_linear p b hdb hn hab.2.1
    have hdis := independent_head_disjoint p b hdb hn
    obtain ⟨θ₀, hθ₀, -⟩ := independent_head p b hdb hn Term.var
    rw [Term.subst_id] at hθ₀
    obtain ⟨hlen, hsum⟩ := regions_subst_right 0 (p.first.subst ν) b
      (renames_of_mutual rfl hθ₀)
    obtain ⟨θ, hθ⟩ := hn.2 μ ht
    have hlink : Solves [(b.subst ν, p.first.subst ν)] θ := by
      apply (solves_cons_iff _ _ [] θ).mpr
      constructor
      · rw [← FactorsThrough.subst_eq hθ b, ← FactorsThrough.subst_eq hθ p.first]
        exact he
      · intro e he
        cases he
    obtain ⟨τ, hτ⟩ := principal_exists ⟨θ, hlink⟩
    have hstep := step_regions hprof.symm hbal.1 hlb (disjoint_symm hdis) hτ
    have hstage : Principal (p.equations ++ [(b, p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b, p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b, p.first)] ↔ e ∈ (b, p.first) :: p.equations
      simp [List.mem_append, or_comm]
    obtain ⟨n1, -⟩ := principal_invariants (m := 0) (h := 0) hm hwhole p.last
    have e1 : p.last.subst (compose ν τ) = (p.last.subst ν).subst τ :=
      (Term.subst_comp ν τ _).symm
    change nodes (p.last.subst μ) + _ = _
    rw [n1, e1, List.length_append, regionNodes_append]
    omega

/-- **Lemma "Regions"** (4), the count, at every rank (being placed in Paper IV (Resources)
Section 3.4, appendix "Products one flow at a time", with Theorem "Largest residuals" after
Theorem "Polynomial residuals" (RES-018)): for balanced flows of any rank with fresh scopes, the
regions tile the left argument `t` of the residual, `|t| + #regions = 1 + ∑ |s|`, that is
`|t| = 1 + ∑ (|s| - 1)` over all the regions, the first one included. -/
theorem leftRegions_tile_of_balanced (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules Balanced) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.first.subst μ) + (leftRegions p).length = 1 + regionNodes (leftRegions p) := by
  have hsymm : ∀ a b : Term Symbol, Balanced a b → Balanced b a :=
    fun _ _ hr => ⟨hr.2.1, hr.1, hr.2.2.symm⟩
  have hL := rightRegions_tile_of_balanced (reversePath p) (freshScopes_reverse p hs)
    ((reversePath p).allRules_mono (fun a b hr => hsymm b a hr) (allRules_reverse p hp))
    ((principal_reverse_iff p μ).mpr hm)
  rw [last_reverse] at hL
  exact hL

end Residuals
end Contraction
