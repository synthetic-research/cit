import TranscendentalSyntaxMathlib.Width.LargestResiduals
import TranscendentalSyntaxMathlib.Width.BalancedProducts
import TranscendentalSyntax.Width.Chains.Composition

/-!
# Polynomial residuals

Theorem 3.11 (RES-018), "Polynomial residuals", of Paper IV (Resources): let `E_1, …, E_n` be a
path of balanced flows of rank at most `2` whose arguments have at most `m` nodes and height at
most `h` (`rankTwoFlow m h`), renamed apart, whose principal product (Definition 2.4, RES-005)
is defined. Its residual `[t, t']` is a balanced flow of rank at most `2`, with
`hgt(t), hgt(t') ≤ h` and `|t|, |t'| ≤ (1 + m) h(h + 1)/2 + m` (`polynomial_residuals`).

The declaration puts together what is proved elsewhere:

* balance and the rank, as the number of distinct variables, from the core's
  `ResourceClosure.principal_path_rank_cap` (Theorem 3.1(3), RES-011);
* the heights from `GradedFlows.balanced_products` (Lemma 2.7, RES-008): the product is no higher
  than the flows (`maxHeight_le_of_rankTwoFlow`);
* the sizes from `residual_nodes_le_polynomial` (`Width/LargestResiduals.lean`), which bounds
  them by the largest residual `M(m, h)` of Theorem 3.12 (RES-213) and then by the printed
  bound. The paper proves the size bound by pruning instead (Lemma 3.9, RES-016, and Lemma 3.10,
  RES-017).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules` and `allRules_mono`; `ResourceClosure.balancedFlow`, `distinctVars`, `cappedRule_iff`,
`principal_path_rank_cap`; `ResourceOverlay.nodes`; `ProtectedFork.height`;
`FiniteUnification.Principal`. From this package: `Width/LargestResiduals.lean` (`rankTwoFlow`,
`residual_nodes_le_polynomial`) and `Width/BalancedProducts.lean` (`balanced_of_cappedRule`,
`balanced_products`, with `flowHeight` and `maxHeight` of `Width/GradedFlows.lean`).
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath ProtectedFork
  FiniteUnification

variable {Symbol : Type*} {m h : ℕ}

/-- The flows of a path of `rankTwoFlow m h` are no higher than `h`. -/
theorem maxHeight_le_of_rankTwoFlow :
    ∀ {p : Path Symbol}, p.allRules (rankTwoFlow m h) → GradedFlows.maxHeight p ≤ h
  | .one _ _, hp => max_le hp.2.2.2.1 hp.2.2.2.2
  | .cons _ _ _, hp => max_le (max_le hp.1.2.2.2.1 hp.1.2.2.2.2) (maxHeight_le_of_rankTwoFlow hp.2)

/-- **Theorem 3.11 (RES-018), "Polynomial residuals", of Paper IV (Resources).** The principal
product `[t, t']` of a path of balanced flows of rank at most `2`, with arguments of at most `m`
nodes and height at most `h`, renamed apart, is a balanced flow of rank at most `2` (the number of
its distinct variables), with `hgt(t), hgt(t') ≤ h` and `|t|, |t'| ≤ (1 + m) h(h + 1)/2 + m`,
for every principal unifier of the links. -/
theorem polynomial_residuals (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (rankTwoFlow m h)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    balancedFlow (p.first.subst μ) (p.last.subst μ) ∧
      distinctVars (p.first.subst μ) (p.last.subst μ) ≤ 2 ∧
      height (p.first.subst μ) ≤ h ∧ height (p.last.subst μ) ≤ h ∧
      nodes (p.first.subst μ) ≤ (1 + m) * (h * (h + 1) / 2) + m ∧
      nodes (p.last.subst μ) ≤ (1 + m) * (h * (h + 1) / 2) + m := by
  have hr := principal_path_rank_cap (k := 2) le_rfl p hs
    (p.allRules_mono (fun _ _ hr => cappedRule_iff.mp hr.1) hp) hm
  have hb := (GradedFlows.balanced_products p hs
    (p.allRules_mono (fun _ _ hr => GradedFlows.balanced_of_cappedRule hr.1) hp) hm).2
  have hmax := maxHeight_le_of_rankTwoFlow hp
  have hsz := residual_nodes_le_polynomial p hs hp hm
  unfold GradedFlows.flowHeight at hb
  exact ⟨hr.1, hr.2, le_trans (le_max_left _ _) (hb.trans hmax),
    le_trans (le_max_right _ _) (hb.trans hmax), hsz.1, hsz.2⟩

end Residuals
end Contraction
