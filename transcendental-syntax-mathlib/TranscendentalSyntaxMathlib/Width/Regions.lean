import TranscendentalSyntaxMathlib.Width.LargestResiduals

/-!
# Regions

Lemma "Regions", being placed in Paper IV (Resources) Section 3.4 (appendix, "Products one flow
at a time") with Theorem "Largest residuals", after Theorem "Polynomial residuals" (RES-018), in
the form the counting needs:

* the regions of a step (`regions`): the subterms of the flow's term `t` at the variables of the
  product's term `E` where `t` has a pair or a symbol, with their depths;
* part (2), the count of a step: the overlay of `E` and `t` (Lemma 2.5, RES-006) has
  `|Ov| = |E| + ∑ (|s| - 1)` over the regions (`overlay_nodes_regions`), and so has the far
  argument of a balanced product (`step_regions`);
* part (3): a region `s` at the depth `d` is not a variable, and has `2d + |s| ≤ |t|` and
  `d + height(s) ≤ height(t)` (`regions_bounds`);
* part (4), the count over a path: the regions of all the steps, the first one included
  (`leftRegions`), tile the left argument `t` of the residual, `|t| = 1 + ∑ (|s| - 1)`
  (`leftRegions_tile`), and each obeys (3) for the flow it comes from (`leftRegions_bounds`);
  the right argument has the mirror regions (`rightRegions`, `rightRegions_tile`,
  `rightRegions_bounds`). The regions of a step are taken on one principal product of the
  earlier flows, chosen once.

Sums are written additively: `|Ov| + #regions = |E| + ∑ |s|`. Not formalised: part (1), the
description of the unifier in (2), and the tree of regions in (4), which the proof of Theorem
"Largest residuals" here does not need (it uses a potential, `Width/Potential.lean`). The count
over a path is proved for flows of rank at most `2`, because the core proves that products stay
balanced (Lemma 2.7, RES-008) at rank at most `2` (`principal_path_cap`).

Uses, from the core: `ResourceOverlay.Overlay`, `overlay_exists`, `Overlay.realize`,
`Overlay.agrees`, `nodes`, `nodes_pos`; `ProtectedFork.height`; `ResourceClosure.Profile`,
`cappedRule`, `principal_path_cap`, `path_profile`, `principal_exists`, `independent_head`,
`independent_head_linear`, `independent_head_disjoint`; `FiniteUnification.Principal`,
`Solves`, `solves_cons_iff`, `principal_empty`, `principal_congr_mem`,
`Principal.compose_append`, `FactorsThrough.subst_eq`. From this package:
`Width/Potential.lean` (`Renames`, `renames_invariants`, `renames_of_mutual`,
`mutual_invariants`, `Profile.nodes_subst`), `Width/PathReversal.lean` and
`Width/LargestResiduals.lean` (`principal_invariants`, `disjoint_symm`).
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath ProtectedFork
  FiniteUnification

variable {Symbol : Type*}

/-- The regions of a step, with their depths: the subterms of `t` at the variables of `E` where
`t` has a pair or a symbol, `E` sitting at the depth `d`. -/
def regions : ℕ → Term Symbol → Term Symbol → List (ℕ × Term Symbol)
  | _, .var _, .var _ => []
  | d, .var _, .symbol s => [(d, .symbol s)]
  | d, .var _, .pair a b => [(d, .pair a b)]
  | d, .pair a b, .pair c e => regions (d + 1) a c ++ regions (d + 1) b e
  | _, _, _ => []

/-- The total number of nodes of a list of regions. -/
def regionNodes (L : List (ℕ × Term Symbol)) : ℕ := (L.map fun r => nodes r.2).sum

theorem regionNodes_append (L L' : List (ℕ × Term Symbol)) :
    regionNodes (L ++ L') = regionNodes L + regionNodes L' := by
  simp [regionNodes]

theorem regions_var_right (d : ℕ) (a : Term Symbol) (y : ℕ) : regions d a (.var y) = [] := by
  cases a <;> rfl

/-- Lemma "Regions" (2), for one step: `|Ov| + #regions = |E| + ∑ |s|`. -/
theorem overlay_nodes_regions {E t Ov : Term Symbol} (hO : Overlay E t Ov) (d : ℕ) :
    nodes Ov + (regions d E t).length = nodes E + regionNodes (regions d E t) := by
  induction hO generalizing d with
  | left _ b =>
    cases b with
    | var _ => simp [regions, regionNodes, nodes]
    | symbol _ => simp [regions, regionNodes, nodes]
    | pair _ _ => simp [regions, regionNodes, nodes]; omega
  | right a y => simp [regions_var_right, regionNodes]
  | symbol _ => simp [regions, regionNodes]
  | pair _ _ ih₁ ih₂ =>
    have h1 := ih₁ (d + 1)
    have h2 := ih₂ (d + 1)
    simp only [regions, List.length_append, regionNodes_append, nodes]
    omega

/-- Lemma "Regions" (3): a region `s` at the depth `d'` of a step whose flow's term is `t`, at
the depth `d`, has `2(d' - d) + |s| ≤ |t|` and `(d' - d) + height(s) ≤ height(t)`; it is not a
variable. -/
theorem regions_bounds :
    ∀ (d : ℕ) (E t : Term Symbol) (r : ℕ × Term Symbol), r ∈ regions d E t →
      d ≤ r.1 ∧ 2 * (r.1 - d) + nodes r.2 ≤ nodes t ∧ (r.1 - d) + height r.2 ≤ height t ∧
        ∀ x, r.2 ≠ .var x
  | _, .var _, .var _, _, hr => by simp [regions] at hr
  | d, .var _, .symbol s, r, hr => by
    simp only [regions, List.mem_singleton] at hr
    subst hr
    exact ⟨le_rfl, by simp, by simp, fun _ h => by cases h⟩
  | d, .var _, .pair a b, r, hr => by
    simp only [regions, List.mem_singleton] at hr
    subst hr
    exact ⟨le_rfl, by simp, by simp, fun _ h => by cases h⟩
  | d, .pair a b, .pair c e, r, hr => by
    simp only [regions, List.mem_append] at hr
    have hc := nodes_pos c
    have he := nodes_pos e
    rcases hr with hr | hr
    · obtain ⟨h1, h2, h3, h4⟩ := regions_bounds (d + 1) a c r hr
      refine ⟨by omega, ?_, ?_, h4⟩ <;> simp only [nodes, height] <;> omega
    · obtain ⟨h1, h2, h3, h4⟩ := regions_bounds (d + 1) b e r hr
      refine ⟨by omega, ?_, ?_, h4⟩ <;> simp only [nodes, height] <;> omega
  | _, .pair _ _, .var _, _, hr => by simp [regions] at hr
  | _, .pair _ _, .symbol _, _, hr => by simp [regions] at hr
  | _, .symbol _, _, _, hr => by simp [regions] at hr

/-- Lemma "Regions" (2), for the far argument: in a balanced product `[O, E]` (or `[E, O]`), a
step that unifies `E` with the flow's term `G` adds to `O` what its regions add to `E`:
`|O[τ]| + #regions = |O| + ∑ |s|`, for the regions of `G` on `E`. -/
theorem step_regions {O E G : Term Symbol} {τ : ℕ → Term Symbol}
    (hOE : Profile O E) (hE : Linear E) (hG : Linear G) (hd : ResourceOverlay.Disjoint E G)
    (hτ : Principal [(G, E)] τ) :
    nodes (O.subst τ) + (regions 0 E G).length = nodes O + regionNodes (regions 0 E G) := by
  have he : E.subst τ = G.subst τ := (hτ.1 (G, E) (List.mem_singleton_self _)).symm
  obtain ⟨Ov, hOv⟩ := overlay_exists he
  obtain ⟨ρ, hρE, hρG⟩ := hOv.realize hE hG hd
  have hsol : Solves [(G, E)] ρ := by
    intro e he'
    rw [List.mem_singleton] at he'
    subst he'
    exact hρG.trans hρE.symm
  obtain ⟨θ, hθ⟩ := hτ.2 ρ hsol
  have h₁ : (E.subst τ).subst θ = Ov := by
    rw [← hρE]
    exact (FactorsThrough.subst_eq hθ E).symm
  obtain ⟨n, -⟩ := mutual_invariants (m := 0) (h := 0) h₁ (hOv.agrees τ he)
  have hgain := Profile.nodes_subst hOE τ
  have hcount := overlay_nodes_regions hOv 0
  omega

/-- The flows of a path, in order. -/
def flows : Path Symbol → List (Term Symbol × Term Symbol)
  | .one a b => [(a, b)]
  | .cons a b p => (a, b) :: flows p

theorem flows_addLast (p : Path Symbol) (c e : Term Symbol) :
    flows (addLast p c e) = flows p ++ [(c, e)] := by
  induction p with
  | one _ _ => rfl
  | cons a b p ih => simp only [addLast, flows, ih, List.cons_append]

theorem mem_flows_reverse (p : Path Symbol) (a b : Term Symbol) :
    (b, a) ∈ flows (reversePath p) ↔ (a, b) ∈ flows p := by
  induction p with
  | one a' b' => simp [reversePath, flows, and_comm]
  | cons a' b' p ih =>
    simp only [reversePath, flows_addLast, List.mem_append, ih, flows, List.mem_cons,
      Prod.mk.injEq]
    tauto

/-- Renaming the variables of the flow's term renames its regions: the regions keep their number
and their nodes. -/
theorem regions_subst_right {θ : ℕ → Term Symbol} :
    ∀ (d : ℕ) (E t : Term Symbol), Renames θ t →
      (regions d E (t.subst θ)).length = (regions d E t).length ∧
        regionNodes (regions d E (t.subst θ)) = regionNodes (regions d E t)
  | d, .var _, .var y, hr => by
    obtain ⟨z, hz⟩ := hr y (by simp [Term.Absent])
    simp [Term.subst, hz, regions]
  | d, .var _, .symbol _, _ => by simp [Term.subst, regions]
  | d, .var _, .pair a b, hr => by
    have hn := (renames_invariants (m := 0) (h := 0) hr).1
    simp only [Term.subst] at hn
    simp only [Term.subst, regions, regionNodes, List.length_singleton, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, hn, and_self]
  | d, .pair a b, .pair c e, hr => by
    have h₁ : Renames θ c := fun x hx => hr x fun hh => hx hh.1
    have h₂ : Renames θ e := fun x hx => hr x fun hh => hx hh.2
    obtain ⟨l₁, n₁⟩ := regions_subst_right (d + 1) a c h₁
    obtain ⟨l₂, n₂⟩ := regions_subst_right (d + 1) b e h₂
    simp only [Term.subst, regions, List.length_append, regionNodes_append] at l₁ l₂ n₁ n₂ ⊢
    exact ⟨by rw [l₁, l₂], by rw [n₁, n₂]⟩
  | d, .pair _ _, .var y, hr => by
    obtain ⟨z, hz⟩ := hr y (by simp [Term.Absent])
    simp [Term.subst, hz, regions]
  | d, .pair _ _, .symbol _, _ => by simp [Term.subst, regions]
  | d, .symbol _, _, _ => ⟨rfl, rfl⟩

open Classical in
/-- The regions of the steps of a path, for its right argument (the mirror image of the paper's
regions): the right argument of the last flow, at the depth `0`, and, for each flow `(a, b)`
put in front of a path `p`, the regions of `b` on the left argument of a principal product of
`p`, chosen once. -/
noncomputable def rightRegions : Path Symbol → List (ℕ × Term Symbol)
  | .one _ b => [(0, b)]
  | .cons _ b p => rightRegions p ++
      if h : ∃ ν, Principal p.equations ν then regions 0 (p.first.subst h.choose) b else []

/-- The regions of the steps of a path, as in the paper: they tile the left argument of the
residual (`leftRegions_tile`). -/
noncomputable def leftRegions (p : Path Symbol) : List (ℕ × Term Symbol) :=
  rightRegions (reversePath p)

/-- Lemma "Regions" (3) along a path, for the right argument: every region lies at a depth `d` in
the right argument `b` of one of the flows, with `2d + |s| ≤ |b|` and `d + height(s) ≤
height(b)`. -/
theorem rightRegions_bounds (p : Path Symbol) :
    ∀ r ∈ rightRegions p, ∃ a b, (a, b) ∈ flows p ∧ 2 * r.1 + nodes r.2 ≤ nodes b ∧
      r.1 + height r.2 ≤ height b := by
  induction p with
  | one a b =>
    intro r hr
    simp only [rightRegions, List.mem_singleton] at hr
    subst hr
    exact ⟨a, b, List.mem_singleton_self _, by simp, by simp⟩
  | cons a b p ih =>
    intro r hr
    simp only [rightRegions, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨a', b', hf, h1, h2⟩ := ih r hr
      exact ⟨a', b', List.mem_cons_of_mem _ hf, h1, h2⟩
    · split at hr
      · obtain ⟨-, h1, h2, -⟩ := regions_bounds 0 _ _ r hr
        refine ⟨a, b, List.mem_cons_self, ?_, ?_⟩ <;> omega
      · simp at hr

/-- Lemma "Regions" (4), the count, for the right argument of the residual (the mirror image of
the paper's statement): `|t| + #regions = 1 + ∑ |s|`, that is `|t| = 1 + ∑ (|s| - 1)`, over the
regions of all the steps, the first one included, for flows of rank at most `2`. -/
theorem rightRegions_tile (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (cappedRule 2)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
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
    have hcap := principal_path_cap (k := 2) le_rfl p hs' hp' hn
    have hprof := path_profile p (p.allRules_mono (fun _ _ hr => hr.2.2.1) hp') ν hn.1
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
    have hstep := step_regions hprof.symm hcap.1 hlb (disjoint_symm hdis) hτ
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

/-- Lemma "Regions" (3) along a path, as in the paper: every region lies at a depth `d` in the
left argument `a` of one of the flows, with `2d + |s| ≤ |a|` and `d + height(s) ≤ height(a)`. -/
theorem leftRegions_bounds (p : Path Symbol) :
    ∀ r ∈ leftRegions p, ∃ a b, (a, b) ∈ flows p ∧ 2 * r.1 + nodes r.2 ≤ nodes a ∧
      r.1 + height r.2 ≤ height a := by
  intro r hr
  obtain ⟨b, a, hf, h1, h2⟩ := rightRegions_bounds (reversePath p) r hr
  exact ⟨a, b, (mem_flows_reverse p a b).mp hf, h1, h2⟩

/-- **Lemma "Regions"** (4), the count (being placed in Paper IV (Resources) Section 3.4, appendix
"Products one flow at a time", with Theorem "Largest residuals" after Theorem "Polynomial
residuals" (RES-018)): the regions tile the left argument `t` of the residual, `|t| + #regions = 1 + ∑
|s|`, that is `|t| = 1 + ∑ (|s| - 1)` over all the regions, the first one included; here for
flows of rank at most `2`. -/
theorem leftRegions_tile (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (cappedRule 2)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    nodes (p.first.subst μ) + (leftRegions p).length = 1 + regionNodes (leftRegions p) := by
  have hsymm : ∀ a b : Term Symbol, cappedRule 2 a b → cappedRule 2 b a :=
    fun _ _ hr => ⟨hr.2.1, hr.1, hr.2.2.1.symm, hr.2.2.2.2, hr.2.2.2.1⟩
  have hL := rightRegions_tile (reversePath p) (freshScopes_reverse p hs)
    ((reversePath p).allRules_mono (fun a b hr => hsymm b a hr) (allRules_reverse p hp))
    ((principal_reverse_iff p μ).mpr hm)
  rw [last_reverse] at hL
  exact hL

end Residuals
end Contraction
