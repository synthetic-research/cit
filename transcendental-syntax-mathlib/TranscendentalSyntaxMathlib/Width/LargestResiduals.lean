import TranscendentalSyntaxMathlib.Width.Potential
import TranscendentalSyntaxMathlib.Width.PathReversal
import TranscendentalSyntaxMathlib.Width.ClosedForms
import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# The largest residuals at rank two: the upper bound

The first half of Theorem "Largest residuals", being placed in Paper IV (Resources) Section 3.4
after Theorem 3.8 (RES-018) at main 1bc4e5e9: if the flows of a path are balanced, of rank at
most `2`, with arguments of at most `m` nodes and height at most `h` (`rankTwoFlow m h`), no two
of them share a variable, and their principal product (Definition 2.4, RES-005) is defined, then
both arguments of the residual have at most

  `M(m, h) = 2h + 1 + ∑_{d=1}^{h-1} d · min(m_o - 1 - 2d, 2^(h-d))`

nodes, whatever the length of the path (`residual_nodes_le`).

The proof computes the product one flow at a time (Lemma 2.6, RES-007), as the paper does, but
counts with a potential instead of the tree of regions: along the path, the right argument `B` of
the residual and the room of its left argument `A` satisfy `|B| + room(A) ≤ 1 + f(0) = M(m, h)`
(`residual_last_room`), because each new flow adds to `B` what its regions add to `A`
(`Profile.nodes_subst`) and no more than the room it uses (`overlay_room_le`). The left argument
follows by reversing the path (`Width/PathReversal.lean`). The proof uses neither `h ≥ 1` nor
`m ≥ 2h + 1`: the bound holds for all `m` and `h`. The remark after the theorem sharpens it when
`m < 2h + 1`: an argument of height `k` has at least `2k + 1` nodes
(`two_mul_height_add_one_le`), so the arguments have height at most `⌊(m - 1)/2⌋`
(`rankTwoFlow_cap`), and both arguments of the residual have at most
`M(m, min(h, ⌊(m - 1)/2⌋))` nodes (`residual_nodes_le_cap`).

With `M(m, h) ≤ (1 + m) h(h + 1)/2 + m` (`largestResidual_le_polynomial`), the size bound of
Theorem 3.8 "Polynomial residuals" (RES-018) follows as printed, for balanced flows of rank at
most `2` (`residual_nodes_le_polynomial`); the core proves the weaker `(1 + 2m)(h + 1)² + m`, by
pruning, for flows that need not be linear.

Uses, from the core: `ResourcePath.Path`, `Path.allRules_mono`; `ResourceClosure.cappedRule`,
`principal_path_cap` (Theorem 3.1(3), RES-011, with Lemma 2.7, RES-008), `path_profile`,
`principal_exists`, `principal_mutual`, `independent_head`, `independent_head_linear`,
`independent_head_disjoint`, `Profile.symm`, `Profile.subst`; `FiniteUnification.Principal`,
`solves_cons_iff`, `principal_empty`, `principal_congr_mem`, `Principal.compose_append`,
`FactorsThrough.subst_eq`, `compose`, `transform`; `ResourceOverlay.nodes`, `Linear`, `Disjoint`;
`ProtectedFork.height`. From this package: `Width/ResidualCounts.lean`, `Width/Potential.lean`,
`Width/PathReversal.lean` and `Width/ClosedForms.lean`.
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath ProtectedFork
  FiniteUnification

variable {Symbol : Type*} {m h : ℕ}

/-- A flow `[a, b]` of Theorem "Largest residuals": balanced, of rank at most `2`
(`cappedRule 2`: both arguments linear, with the same variables at the same depths, and at most
two variables), with arguments of at most `m` nodes and height at most `h`. -/
def rankTwoFlow (m h : ℕ) (a b : Term Symbol) : Prop :=
  cappedRule 2 a b ∧ nodes a ≤ m ∧ nodes b ≤ m ∧ height a ≤ h ∧ height b ≤ h

theorem rankTwoFlow_symm {a b : Term Symbol} (hr : rankTwoFlow m h a b) : rankTwoFlow m h b a :=
  ⟨⟨hr.1.2.1, hr.1.1, hr.1.2.2.1.symm, hr.1.2.2.2.2, hr.1.2.2.2.1⟩, hr.2.2.1, hr.2.1, hr.2.2.2.2,
    hr.2.2.2.1⟩

/-- Every term has an odd number of nodes. -/
theorem nodes_odd (t : Term Symbol) : nodes t % 2 = 1 := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b iha ihb =>
    simp only [nodes]
    omega

theorem disjoint_symm {a b : Term Symbol} (hd : Disjoint a b) : Disjoint b a := fun x hx =>
  Classical.byContradiction fun hxa => hx (hd x hxa)

/-- Two principal unifiers of the same equations give each term the same nodes and room. -/
theorem principal_invariants {eqs : List (Equation Symbol)} {μ ν : ℕ → Term Symbol}
    (hm : Principal eqs μ) (hn : Principal eqs ν) (t : Term Symbol) :
    nodes (t.subst μ) = nodes (t.subst ν) ∧ room m h 0 (t.subst μ) = room m h 0 (t.subst ν) := by
  obtain ⟨θ, σ, h₁, h₂⟩ := principal_mutual hm hn t
  obtain ⟨n, -, -, r⟩ := mutual_invariants (m := m) (h := h) h₁ h₂
  exact ⟨n.symm, (r 0).symm⟩

/-- The invariant of the path induction: the right argument `B` of the residual and the room of
its left argument `A` satisfy `|B| + room(A) ≤ 1 + f(0)`. -/
theorem residual_last_room (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (rankTwoFlow m h)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.last.subst μ) + room m h 0 (p.first.subst μ) ≤ 1 + twoHoleBound m h 0 := by
  induction p generalizing μ with
  | one a b =>
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    obtain ⟨n1, -⟩ := principal_invariants (m := m) (h := h) hm hi b
    obtain ⟨-, r1⟩ := principal_invariants (m := m) (h := h) hm hi a
    change nodes (b.subst μ) + room m h 0 (a.subst μ) ≤ _
    rw [n1, r1, Term.subst_id, Term.subst_id, Profile.room_eq hp.1.2.2.1]
    have ho := le_largestOdd (nodes_odd b) hp.2.2.1
    have hh := hp.2.2.2.2
    exact nodes_add_room_le b 0 (by omega) (by omega) hp.1.2.2.2.2
  | cons a b p ih =>
    obtain ⟨hd, hs'⟩ := hs
    obtain ⟨hab, hp'⟩ := hp
    obtain ⟨he, ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    obtain ⟨ν, hn⟩ := principal_exists ⟨μ, ht⟩
    have htail := ih hs' hp' hn
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x := fun x hx => hd x fun hh => hx hh.2
    have hcap := principal_path_cap (k := 2) le_rfl p hs' (p.allRules_mono (fun _ _ hr => hr.1) hp')
      hn
    have hprof := path_profile p (p.allRules_mono (fun _ _ hr => hr.1.2.2.1) hp') ν hn.1
    obtain ⟨hlb, hcb⟩ := independent_head_linear p b hdb hn hab.1.2.1
    have hdis := independent_head_disjoint p b hdb hn
    obtain ⟨θ₀, hθ₀, -⟩ := independent_head p b hdb hn Term.var
    rw [Term.subst_id] at hθ₀
    obtain ⟨hnb, -, hhb, -⟩ := mutual_invariants (m := m) (h := h) hθ₀ rfl
    obtain ⟨θ, hθ⟩ := hn.2 μ ht
    have hlink : Solves [(b.subst ν, p.first.subst ν)] θ := by
      apply (solves_cons_iff _ _ [] θ).mpr
      constructor
      · rw [← FactorsThrough.subst_eq hθ b, ← FactorsThrough.subst_eq hθ p.first]
        exact he
      · intro e he
        cases he
    obtain ⟨τ, hτ⟩ := principal_exists ⟨θ, hlink⟩
    have ho := le_largestOdd (nodes_odd b) hab.2.2.1
    have hh := hab.2.2.2.2
    have hstep := step_room (m := m) (h := h) hprof.symm (hab.1.2.2.1.subst ν) hcap.1 hlb
      (disjoint_symm hdis) hτ (by omega) (by omega) (by rw [hcb]; exact hab.1.2.2.2.2)
    have hstage : Principal (p.equations ++ [(b, p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b, p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b, p.first)] ↔ e ∈ (b, p.first) :: p.equations
      simp [List.mem_append, or_comm]
    obtain ⟨n1, -⟩ := principal_invariants (m := m) (h := h) hm hwhole p.last
    obtain ⟨-, r1⟩ := principal_invariants (m := m) (h := h) hm hwhole a
    change nodes (p.last.subst μ) + room m h 0 (a.subst μ) ≤ _
    have e1 : p.last.subst (compose ν τ) = (p.last.subst ν).subst τ := (Term.subst_comp ν τ _).symm
    have e2 : a.subst (compose ν τ) = (a.subst ν).subst τ := (Term.subst_comp ν τ _).symm
    rw [n1, r1, e1, e2]
    omega

/-- **Theorem "Largest residuals"**, the upper bound (being placed in Paper IV (Resources)
Section 3.4 after Theorem 3.8 (RES-018) at main 1bc4e5e9): for a path of balanced flows of rank
at most `2` whose arguments have at most `m` nodes and height at most `h`, no two of which share
a variable, and a principal unifier `μ` of its equations (Definition 2.4, RES-005), both
arguments of the residual have at most `M(m, h)` nodes, whatever the length of the path. It
holds for all `m` and `h`; the paper assumes `h ≥ 1` and `m ≥ 2h + 1`. -/
theorem residual_nodes_le (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (rankTwoFlow m h)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.first.subst μ) ≤ largestResidual m h ∧ nodes (p.last.subst μ) ≤ largestResidual m h := by
  have hM := one_add_twoHoleBound_zero m h
  have hlast := residual_last_room p hs hp hm
  have hfirst := residual_last_room (reversePath p) (freshScopes_reverse p hs)
    ((reversePath p).allRules_mono (fun _ _ hr => rankTwoFlow_symm hr) (allRules_reverse p hp))
    ((principal_reverse_iff p μ).mpr hm)
  rw [last_reverse] at hfirst
  omega

/-- **Theorem 3.8** "Polynomial residuals" (Paper IV (Resources) at main 1bc4e5e9, RES-018), the
size bound as printed, for balanced flows of rank at most `2`: both arguments of the residual
have at most `(1 + m) h(h + 1)/2 + m` nodes. It follows from Theorem "Largest residuals" (being
placed in Paper IV Section 3.4) and `M(m, h) ≤ (1 + m) h(h + 1)/2 + m`. -/
theorem residual_nodes_le_polynomial (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (rankTwoFlow m h)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.first.subst μ) ≤ (1 + m) * (h * (h + 1) / 2) + m ∧
      nodes (p.last.subst μ) ≤ (1 + m) * (h * (h + 1) / 2) + m := by
  have h1 : 1 ≤ m := by
    cases p with
    | one a _ => exact (nodes_pos a).trans_le hp.2.1
    | cons a _ _ => exact (nodes_pos a).trans_le hp.1.2.1
  obtain ⟨b1, b2⟩ := residual_nodes_le p hs hp hm
  have hB := largestResidual_le_polynomial h1 h
  exact ⟨b1.trans hB, b2.trans hB⟩

/-- A term of height `k` has at least `2k + 1` nodes. -/
theorem two_mul_height_add_one_le : ∀ t : Term Symbol, 2 * height t + 1 ≤ nodes t
  | .var _ => by simp [height, nodes]
  | .symbol _ => by simp [height, nodes]
  | .pair a b => by
    have ha := two_mul_height_add_one_le a
    have hb := two_mul_height_add_one_le b
    simp only [height, nodes]
    omega

/-- Arguments of at most `m` nodes have height at most `⌊(m - 1)/2⌋`. -/
theorem rankTwoFlow_cap {a b : Term Symbol} (hr : rankTwoFlow m h a b) :
    rankTwoFlow m (min h ((m - 1) / 2)) a b := by
  have ha := two_mul_height_add_one_le a
  have hb := two_mul_height_add_one_le b
  obtain ⟨hc, hna, hnb, hha, hhb⟩ := hr
  refine ⟨hc, hna, hnb, ?_, ?_⟩ <;> omega

/-- The remark after Theorem "Largest residuals" (being placed in Paper IV (Resources) Section 3.4
after Theorem 3.8 (RES-018) at main 1bc4e5e9), the upper bound: as an argument of height `k` has
at least `2k + 1` nodes, both arguments of the residual have at most `M(m, min(h, ⌊(m - 1)/2⌋))`
nodes, for all `m` and `h`. -/
theorem residual_nodes_le_cap (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (rankTwoFlow m h)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.first.subst μ) ≤ largestResidual m (min h ((m - 1) / 2)) ∧
      nodes (p.last.subst μ) ≤ largestResidual m (min h ((m - 1) / 2)) :=
  residual_nodes_le p hs (p.allRules_mono (fun _ _ hr => rankTwoFlow_cap hr) hp) hm

end Residuals
end Contraction
