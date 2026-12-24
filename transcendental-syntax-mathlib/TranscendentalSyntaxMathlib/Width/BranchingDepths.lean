import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TranscendentalSyntax.Width.Chains.Composition
import TranscendentalSyntaxMathlib.Width.BalancedProducts
import TranscendentalSyntaxMathlib.Width.Regions

/-!
# Branching depths

Paper IV (Resources), Theorem 3.6 (RES-211), "Branching depths". A pair of a term is *branching*
when each of its two components contains a variable, and `br t` is the set of the depths of the
branching pairs of `t` (`br`).

* Part (1), `branching_depths`: let the flows of a path be balanced, of any rank (Definition 2.3,
  RES-004: `Balanced`), with no two of them sharing a variable, and let their principal product
  (Definition 2.4, RES-005) be defined. Then, for every principal unifier, the left argument `t`
  of the residual has `br t ⊆ br t₁ ∪ … ∪ br tₙ`, and the right argument `t'` has
  `br t' ⊆ br t'₁ ∪ … ∪ br t'ₙ`, over the left and the right arguments of the flows.
* Part (2), `holes_le_two_pow_card_br`: every term `s` has at most `2^|br s|` occurrences of
  variables.
* Part (3), `branching_rank_bound`: let the flows have rank at most `k` (`cappedRule k`), and let
  `L` and `L'` be the numbers of nodes of the left and of the right arguments of a list `F` of
  flows of the path of which every flow of the path is a renaming (`IsRenaming`): with one flow of
  each class of flows that differ only by a renaming, these are the `L` and `L'` of the paper.
  Then the rank `r` of the product is at most `2^b` for a number `b` with
  `b(b + 2) ≤ (k - 1) min(L, L')`, so `r ≤ 2^(√((k - 1) min(L, L') + 1) - 1)`
  (`branching_rank_bound_real`); for `k = 3`, `r ≤ 2^(√(N + 1) - 1)` with `N = L + L'`
  (`branching_rank_bound_three`). The rank is the number of distinct variables
  (`ResourceClosure.distinctVars`).

**Part (1).** The paper follows the regions of Lemma A.1 (RES-216). Here the product is computed
one flow at a time (Lemma 2.6, RES-007), as in `Width/RegionsEveryRank.lean`, and one step is
enough (`mem_br_step`): in a balanced product `[O, E]`, a step that unifies `E` with the term `G`
of the next flow, by a principal unifier `τ`, gives `br O[τ] ⊆ br O ∪ br G`. Indeed a branching
pair of `O[τ]` is either a pair of `O` whose components keep their variables, so a branching pair
of `O`, or a branching pair of `τ(x)` for a variable `x` at the depth `d` of `O`
(`mem_br_subst`); then `x` has the depth `d` in `E` too (`varAt_of_profile`), and up to a
renaming `τ(x)` is the subterm of the overlay of `E` and `G` (Lemma 2.5, RES-006) at the place
of `x` in `E`, a subterm of `G` at the depth `d` or a variable (`overlay_br`). The left argument
follows by reversing the path.

**Part (3).** As in the paper: each argument with at most `k` occurrences of variables has at
most `k - 1` branching depths (`card_br_le`), a branching pair at the depth `δ` needs `2δ + 3`
nodes (`two_mul_add_three_le_nodes`), and `b` distinct depths need `b(b + 2)` nodes in all
(`card_mul_le_sum`).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules` and `allRules_mono`; `ResourceClosure.Profile`, `measure`, `cappedRule`,
`distinctVars`, `distinctVars_balanced`, `Profile.holes_eq`, `path_profile`, `subst_eq_on_occ`,
`principal_exists`, `independent_head`, `independent_head_linear`, `independent_head_disjoint`;
`ResourceOverlay.Overlay`, `overlay_exists`, `Overlay.realize`, `Overlay.agrees`, `holes`,
`nodes`, `Linear`, `Disjoint`; `FiniteUnification.Principal`, `Solves`, `solves_cons_iff`,
`principal_empty`, `principal_congr_mem`, `Principal.compose_append`, `FactorsThrough.subst_eq`,
`compose`, `transform`; `principal_mutual`. From this package: `Width/Potential.lean`
(`Renames`, `renames_of_mutual`), `Width/PathReversal.lean` (`reversePath`,
`freshScopes_reverse`, `allRules_reverse`, `principal_reverse_iff`, `last_reverse`),
`Width/Regions.lean` (`flows`, `mem_flows_reverse`), `Width/LargestResiduals.lean`
(`disjoint_symm`) and `Width/BalancedProducts.lean` (`Balanced`, `balanced_of_cappedRule`,
`principal_path_balanced`).
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath FiniteUnification
  GradedFlows

variable {Symbol : Type*}

/-! ## Branching pairs -/

/-- A term *has a variable*. -/
def HasVar (t : Term Symbol) : Prop := ∃ x, ¬ Term.Absent x t

theorem hasVar_var (x : ℕ) : HasVar (.var x : Term Symbol) := ⟨x, fun h => h rfl⟩

theorem not_hasVar_symbol (s : Symbol) : ¬ HasVar (.symbol s : Term Symbol) :=
  fun ⟨_, hx⟩ => hx trivial

theorem hasVar_pair {a b : Term Symbol} : HasVar (.pair a b) ↔ HasVar a ∨ HasVar b := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases ha : Term.Absent x a
    · exact Or.inr ⟨x, fun hb => hx ⟨ha, hb⟩⟩
    · exact Or.inl ⟨x, ha⟩
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨x, fun h => hx h.1⟩
    · exact ⟨x, fun h => hx h.2⟩

theorem hasVar_iff_holes_pos (t : Term Symbol) : HasVar t ↔ 0 < holes t := by
  induction t with
  | var x => simp [hasVar_var, holes]
  | symbol s => simp [not_hasVar_symbol, holes]
  | pair a b ha hb =>
    rw [hasVar_pair, ha, hb]
    simp only [holes]
    omega

theorem hasVar_subst_iff {τ : ℕ → Term Symbol} {t : Term Symbol} :
    HasVar (t.subst τ) ↔ ∃ x, ¬ Term.Absent x t ∧ HasVar (τ x) := by
  induction t with
  | var y =>
    constructor
    · intro h
      exact ⟨y, fun hy => hy rfl, h⟩
    · rintro ⟨x, hx, h⟩
      have hxy : y = x := Classical.byContradiction hx
      subst hxy
      exact h
  | symbol s =>
    constructor
    · intro h
      exact (not_hasVar_symbol s h).elim
    · rintro ⟨x, hx, -⟩
      exact (hx trivial).elim
  | pair a b iha ihb =>
    change HasVar (.pair (a.subst τ) (b.subst τ)) ↔ _
    rw [hasVar_pair, iha, ihb]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, fun h' => hx h'.1, h⟩
      · exact ⟨x, fun h' => hx h'.2, h⟩
    · rintro ⟨x, hx, h⟩
      by_cases ha : Term.Absent x a
      · exact Or.inr ⟨x, fun hb => hx ⟨ha, hb⟩, h⟩
      · exact Or.inl ⟨x, ha, h⟩

/-- A renaming keeps the terms that have a variable. -/
theorem hasVar_subst_of_renames {θ : ℕ → Term Symbol} {t : Term Symbol} (hr : Renames θ t) :
    HasVar (t.subst θ) ↔ HasVar t := by
  rw [hasVar_subst_iff]
  constructor
  · rintro ⟨x, hx, -⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hr x hx
    exact ⟨x, hx, hy ▸ hasVar_var y⟩

open Classical in
/-- The depths of the **branching pairs** of a term, the pairs whose two components each contain
a variable: `br t` of Paper IV, Theorem 3.6. -/
noncomputable def br : Term Symbol → Finset ℕ
  | .var _ => ∅
  | .symbol _ => ∅
  | .pair a b => (if HasVar a ∧ HasVar b then {0} else ∅) ∪
      (br a ∪ br b).map ⟨Nat.succ, Nat.succ_injective⟩

@[simp] theorem br_var (x : ℕ) : br (.var x : Term Symbol) = ∅ := by simp [br]

@[simp] theorem br_symbol (s : Symbol) : br (.symbol s : Term Symbol) = ∅ := by simp [br]

theorem zero_mem_br_pair {a b : Term Symbol} : 0 ∈ br (.pair a b) ↔ HasVar a ∧ HasVar b := by
  simp only [br]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem succ_mem_br_pair {a b : Term Symbol} {e : ℕ} :
    e + 1 ∈ br (.pair a b) ↔ e ∈ br a ∨ e ∈ br b := by
  simp only [br]
  split_ifs <;> simp

theorem br_eq_empty_of_not_hasVar : ∀ {t : Term Symbol}, ¬ HasVar t → br t = ∅
  | .var x, h => (h (hasVar_var x)).elim
  | .symbol _, _ => br_symbol _
  | .pair a b, h => by
    have ha : ¬ HasVar a := fun ha => h (hasVar_pair.2 (Or.inl ha))
    have hb : ¬ HasVar b := fun hb => h (hasVar_pair.2 (Or.inr hb))
    simp only [br, br_eq_empty_of_not_hasVar ha, br_eq_empty_of_not_hasVar hb]
    simp [ha]

/-- A renaming keeps the branching depths. -/
theorem br_subst_of_renames {θ : ℕ → Term Symbol} : ∀ {t : Term Symbol}, Renames θ t →
    br (t.subst θ) = br t
  | .var x, hr => by
    obtain ⟨y, hy⟩ := hr x (fun h => h rfl)
    change br (θ x) = _
    rw [hy, br_var, br_var]
  | .symbol _, _ => rfl
  | .pair a b, hr => by
    have ha : Renames θ a := fun x hx => hr x fun h => hx h.1
    have hb : Renames θ b := fun x hx => hr x fun h => hx h.2
    change br (.pair (a.subst θ) (b.subst θ)) = _
    classical
    simp only [br, br_subst_of_renames ha, br_subst_of_renames hb, hasVar_subst_of_renames ha,
      hasVar_subst_of_renames hb]

/-! ## Variables and their depths -/

/-- `VarAt x d t`: the variable `x` occurs in `t` at the depth `d`. -/
def VarAt (x : ℕ) : ℕ → Term Symbol → Prop
  | d, .var y => d = 0 ∧ y = x
  | _, .symbol _ => False
  | d, .pair a b => ∃ d', d = d' + 1 ∧ (VarAt x d' a ∨ VarAt x d' b)

theorem not_absent_of_varAt {x : ℕ} : ∀ {d : ℕ} {t : Term Symbol}, VarAt x d t →
    ¬ Term.Absent x t
  | _, .var _, ⟨_, hy⟩, h => h hy
  | _, .symbol _, hx, _ => hx.elim
  | _, .pair _ _, ⟨_, _, Or.inl hx⟩, h => not_absent_of_varAt hx h.1
  | _, .pair _ _, ⟨_, _, Or.inr hx⟩, h => not_absent_of_varAt hx h.2

/-- What a variable of `t` at the depth `d` becomes is a subterm of `t[τ]`. -/
theorem not_absent_subst_of_varAt {τ : ℕ → Term Symbol} {x z : ℕ} :
    ∀ {d : ℕ} {t : Term Symbol}, VarAt x d t → ¬ Term.Absent z (τ x) →
      ¬ Term.Absent z (t.subst τ)
  | _, .var _, ⟨_, rfl⟩, h => h
  | _, .symbol _, hx, _ => hx.elim
  | _, .pair _ _, ⟨_, _, Or.inl hx⟩, h => fun ha => not_absent_subst_of_varAt hx h ha.1
  | _, .pair _ _, ⟨_, _, Or.inr hx⟩, h => fun ha => not_absent_subst_of_varAt hx h ha.2

/-- The measure that counts the occurrences of `x` at the depth `d`, read from the depth `c`. -/
theorem measure_indicator_pos (x d : ℕ) : ∀ (c : ℕ) (t : Term Symbol),
    0 < ResourceClosure.measure (fun y n => if y = x ∧ n = d then 1 else 0) c t ↔
      ∃ d', VarAt x d' t ∧ c + d' = d
  | c, .var y => by
    simp only [ResourceClosure.measure, VarAt]
    split_ifs with hh
    · constructor
      · intro _
        exact ⟨0, ⟨rfl, hh.1⟩, by omega⟩
      · intro _
        exact Nat.one_pos
    · constructor
      · intro h
        exact absurd h (lt_irrefl 0)
      · rintro ⟨d', ⟨rfl, rfl⟩, hc⟩
        exact (hh ⟨rfl, by omega⟩).elim
  | c, .symbol _ => by simp [ResourceClosure.measure, VarAt]
  | c, .pair a b => by
    simp only [ResourceClosure.measure, VarAt]
    rw [Nat.add_pos_iff_pos_or_pos, measure_indicator_pos x d (c + 1) a,
      measure_indicator_pos x d (c + 1) b]
    constructor
    · rintro (⟨d', h, hd⟩ | ⟨d', h, hd⟩)
      · exact ⟨d' + 1, ⟨d', rfl, Or.inl h⟩, by omega⟩
      · exact ⟨d' + 1, ⟨d', rfl, Or.inr h⟩, by omega⟩
    · rintro ⟨_, ⟨d', rfl, h | h⟩, hd⟩
      · exact Or.inl ⟨d', h, by omega⟩
      · exact Or.inr ⟨d', h, by omega⟩

/-- In a balanced flow, a variable has the same depth in both arguments. -/
theorem varAt_of_profile {a b : Term Symbol} (h : Profile a b) {x d : ℕ} (hx : VarAt x d a) :
    VarAt x d b := by
  have ha : 0 < ResourceClosure.measure (fun y n => if y = x ∧ n = d then 1 else 0) 0 a :=
    (measure_indicator_pos x d 0 a).2 ⟨d, hx, zero_add d⟩
  rw [h (fun y n => if y = x ∧ n = d then 1 else 0)] at ha
  obtain ⟨d', hd', hdd⟩ := (measure_indicator_pos x d 0 b).1 ha
  rw [zero_add] at hdd
  exact hdd ▸ hd'

/-! ## One step -/

/-- **Branching pairs under a substitution**: a branching pair of `t[τ]` is a branching pair of
`t`, or a branching pair of `τ(x)` for a variable `x` of `t`, at the depth of `x` plus its own. -/
theorem mem_br_subst {τ : ℕ → Term Symbol} : ∀ {t : Term Symbol} {e : ℕ}, e ∈ br (t.subst τ) →
    e ∈ br t ∨ ∃ x d e', VarAt x d t ∧ e' ∈ br (τ x) ∧ e = d + e'
  | .var x, e, h => Or.inr ⟨x, 0, e, ⟨rfl, rfl⟩, h, (zero_add e).symm⟩
  | .symbol _, _, h => by
    change _ ∈ br (.symbol _) at h
    simp at h
  | .pair a b, 0, h => by
    change 0 ∈ br (.pair (a.subst τ) (b.subst τ)) at h
    rw [zero_mem_br_pair, hasVar_subst_iff, hasVar_subst_iff] at h
    obtain ⟨⟨x, hx, -⟩, ⟨y, hy, -⟩⟩ := h
    exact Or.inl (zero_mem_br_pair.2 ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)
  | .pair a b, e + 1, h => by
    change e + 1 ∈ br (.pair (a.subst τ) (b.subst τ)) at h
    rw [succ_mem_br_pair] at h
    rcases h with h | h
    · rcases mem_br_subst h with h' | ⟨x, d, e', hx, he', rfl⟩
      · exact Or.inl (succ_mem_br_pair.2 (Or.inl h'))
      · exact Or.inr ⟨x, d + 1, e', ⟨d, rfl, Or.inl hx⟩, he', by omega⟩
    · rcases mem_br_subst h with h' | ⟨x, d, e', hx, he', rfl⟩
      · exact Or.inl (succ_mem_br_pair.2 (Or.inr h'))
      · exact Or.inr ⟨x, d + 1, e', ⟨d, rfl, Or.inr hx⟩, he', by omega⟩

/-- **Branching pairs of an overlay**: if `E[σ]` is the overlay of `E` and `G`, what `σ` puts in
place of a variable of `E` at the depth `d` has its branching pairs at depths `e` with `d + e` a
branching depth of `G`: it is the subterm of `G` at the place of the variable, or a variable. -/
theorem overlay_br {σ : ℕ → Term Symbol} {x : ℕ} {E G Ov : Term Symbol} (hO : Overlay E G Ov) :
    ∀ {d e : ℕ}, E.subst σ = Ov → VarAt x d E → e ∈ br (σ x) → d + e ∈ br G := by
  induction hO with
  | left y b =>
    intro d e hσ hx he
    obtain ⟨rfl, rfl⟩ := hx
    change σ y = b at hσ
    rw [hσ] at he
    simpa using he
  | right a y =>
    intro d e hσ hx he
    rw [subst_eq_on_occ hσ x (not_absent_of_varAt hx), br_var] at he
    simp at he
  | symbol s =>
    intro d e _ hx _
    exact hx.elim
  | pair _ _ ih₁ ih₂ =>
    intro d e hσ hx he
    change Term.pair _ _ = Term.pair _ _ at hσ
    obtain ⟨hσ₁, hσ₂⟩ := Term.pair.inj hσ
    obtain ⟨d', rfl, hx | hx⟩ := hx
    · rw [show d' + 1 + e = (d' + e) + 1 by omega]
      exact succ_mem_br_pair.2 (Or.inl (ih₁ hσ₁ hx he))
    · rw [show d' + 1 + e = (d' + e) + 1 by omega]
      exact succ_mem_br_pair.2 (Or.inr (ih₂ hσ₂ hx he))

/-- **One step of the product**: in a balanced product `[O, E]` (or `[E, O]`), a step that
unifies `E` with the term `G` of the next flow, by a principal unifier `τ`, adds to `O` no
branching depth that `G` does not have: `br O[τ] ⊆ br O ∪ br G`. -/
theorem mem_br_step {O E G : Term Symbol} {τ : ℕ → Term Symbol}
    (hOE : Profile O E) (hE : Linear E) (hG : Linear G) (hd : ResourceOverlay.Disjoint E G)
    (hτ : Principal [(G, E)] τ) {e : ℕ} (h : e ∈ br (O.subst τ)) : e ∈ br O ∨ e ∈ br G := by
  rcases mem_br_subst h with h | ⟨x, d, e', hx, he', rfl⟩
  · exact Or.inl h
  right
  have hxE : VarAt x d E := varAt_of_profile hOE hx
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
  have hren : Renames θ (E.subst τ) := renames_of_mutual h₁ (hOv.agrees τ he)
  have hrx : Renames θ (τ x) := fun z hz => hren z (not_absent_subst_of_varAt hxE hz)
  have he'' : e' ∈ br ((τ x).subst θ) := by
    rw [br_subst_of_renames hrx]
    exact he'
  have hσ : E.subst (fun y => (τ y).subst θ) = Ov := by
    rw [← Term.subst_comp]
    exact h₁
  exact overlay_br hOv hσ hxE he''

/-! ## Part (1): along a path -/

theorem allRules_of_mem_flows {P : Term Symbol → Term Symbol → Prop} :
    ∀ (p : Path Symbol), p.allRules P → ∀ ab ∈ flows p, P ab.1 ab.2
  | .one a b, h, ab, hab => by
    simp only [flows, List.mem_singleton] at hab
    subst hab
    exact h
  | .cons a b p, h, ab, hab => by
    simp only [flows, List.mem_cons] at hab
    rcases hab with rfl | hab
    · exact h.1
    · exact allRules_of_mem_flows p h.2 ab hab

/-- Two principal unifiers of the same equations give a term the same branching depths. -/
theorem br_principal_eq {eqs : List (Equation Symbol)} {μ ν : ℕ → Term Symbol}
    (hm : Principal eqs μ) (hn : Principal eqs ν) (t : Term Symbol) :
    br (t.subst μ) = br (t.subst ν) := by
  obtain ⟨θ, σ, h₁, h₂⟩ := principal_mutual hm hn t
  rw [← br_subst_of_renames (renames_of_mutual h₁ h₂), h₁]

/-- Part (1) for the right argument of the residual: its branching depths are among those of the
right arguments of the flows. -/
theorem br_last_subset (p : Path Symbol) (hs : p.freshScopes) (hp : p.allRules Balanced)
    {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    ∀ e ∈ br (p.last.subst μ), ∃ ab ∈ flows p, e ∈ br ab.2 := by
  induction p generalizing μ with
  | one a b =>
    intro e he
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    change e ∈ br (b.subst μ) at he
    rw [br_principal_eq hm hi b, Term.subst_id] at he
    exact ⟨(a, b), List.mem_singleton_self _, he⟩
  | cons a b p ih =>
    intro e he
    obtain ⟨hd, hs'⟩ := hs
    obtain ⟨hab, hp'⟩ := hp
    obtain ⟨-, ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    obtain ⟨ν, hn⟩ : ∃ ν, Principal p.equations ν := principal_exists ⟨μ, ht⟩
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x := fun x hx => hd x fun hh => hx hh.2
    have hbal := principal_path_balanced p hs' hp' hn
    have hprof := path_profile p (p.allRules_mono (fun _ _ hr => hr.2.2) hp') ν hn.1
    obtain ⟨hlb, -⟩ := independent_head_linear p b hdb hn hab.2.1
    have hdis := independent_head_disjoint p b hdb hn
    obtain ⟨θ₀, hθ₀, -⟩ := independent_head p b hdb hn Term.var
    rw [Term.subst_id] at hθ₀
    have hrb : Renames ν b := renames_of_mutual rfl hθ₀
    obtain ⟨θ, hθ⟩ := hn.2 μ ht
    have hlink : Solves [(b.subst ν, p.first.subst ν)] θ := by
      apply (solves_cons_iff _ _ [] θ).mpr
      constructor
      · rw [← FactorsThrough.subst_eq hθ b, ← FactorsThrough.subst_eq hθ p.first]
        exact ((solves_cons_iff b p.first p.equations μ).mp hm.1).1
      · intro e he
        cases he
    obtain ⟨τ, hτ⟩ := principal_exists ⟨θ, hlink⟩
    have hstage : Principal (p.equations ++ [(b, p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b, p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b, p.first)] ↔ e ∈ (b, p.first) :: p.equations
      simp [List.mem_append, or_comm]
    change e ∈ br (p.last.subst μ) at he
    rw [br_principal_eq hm hwhole p.last] at he
    have e1 : p.last.subst (compose ν τ) = (p.last.subst ν).subst τ :=
      (Term.subst_comp ν τ _).symm
    rw [e1] at he
    rcases mem_br_step hprof.symm hbal.1 hlb (disjoint_symm hdis) hτ he with h | h
    · obtain ⟨ab, hab', he'⟩ := ih hs' hp' hn e h
      exact ⟨ab, List.mem_cons_of_mem _ hab', he'⟩
    · rw [br_subst_of_renames hrb] at h
      exact ⟨(a, b), List.mem_cons_self .., h⟩

/-- **Theorem 3.6 (RES-211) of Paper IV, part (1), "Branching depths"**: for balanced flows of
any rank along a path, no two of which share a variable, and every principal unifier of the
equations of the path, every branching depth of the left argument `t` of the residual is one of
the left argument of a flow, and every branching depth of the right argument `t'` is one of the
right argument of a flow: `br t ⊆ br t₁ ∪ … ∪ br tₙ`, `br t' ⊆ br t'₁ ∪ … ∪ br t'ₙ`. -/
theorem branching_depths (p : Path Symbol) (hs : p.freshScopes) (hp : p.allRules Balanced)
    {μ : ℕ → Term Symbol} (hm : Principal p.equations μ) :
    (∀ e ∈ br (p.first.subst μ), ∃ ab ∈ flows p, e ∈ br ab.1) ∧
      ∀ e ∈ br (p.last.subst μ), ∃ ab ∈ flows p, e ∈ br ab.2 := by
  refine ⟨fun e he => ?_, br_last_subset p hs hp hm⟩
  have hsymm : ∀ a b : Term Symbol, Balanced a b → Balanced b a :=
    fun _ _ hr => ⟨hr.2.1, hr.1, hr.2.2.symm⟩
  have hL := br_last_subset (reversePath p) (freshScopes_reverse p hs)
    ((reversePath p).allRules_mono (fun a b hr => hsymm b a hr) (allRules_reverse p hp))
    ((principal_reverse_iff p μ).mpr hm)
  rw [last_reverse] at hL
  obtain ⟨⟨b, a⟩, hba, he'⟩ := hL e he
  exact ⟨(a, b), (mem_flows_reverse p a b).1 hba, he'⟩

/-! ## Part (2) -/

theorem card_br_pair_left (a b : Term Symbol) : (br a).card ≤ (br (.pair a b)).card := by
  have hsub : (br a).map ⟨Nat.succ, Nat.succ_injective⟩ ⊆ br (.pair a b) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact succ_mem_br_pair.2 (Or.inl he')
  simpa using Finset.card_le_card hsub

theorem card_br_pair_right (a b : Term Symbol) : (br b).card ≤ (br (.pair a b)).card := by
  have hsub : (br b).map ⟨Nat.succ, Nat.succ_injective⟩ ⊆ br (.pair a b) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact succ_mem_br_pair.2 (Or.inr he')
  simpa using Finset.card_le_card hsub

/-- With a branching root, the root adds one depth to those of each component. -/
theorem card_br_pair_both {a b : Term Symbol} (ha : HasVar a) (hb : HasVar b) :
    (br a).card + 1 ≤ (br (.pair a b)).card ∧ (br b).card + 1 ≤ (br (.pair a b)).card := by
  have key : ∀ s : Finset ℕ, (∀ e ∈ s, e + 1 ∈ br (.pair a b)) →
      s.card + 1 ≤ (br (.pair a b)).card := by
    intro s hs
    have hsub : insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩) ⊆ br (.pair a b) := by
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact zero_mem_br_pair.2 ⟨ha, hb⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
        exact hs e' he'
    have hnot : (0 : ℕ) ∉ s.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      simp
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot, Finset.card_map] at this
  exact ⟨key _ fun e he => succ_mem_br_pair.2 (Or.inl he),
    key _ fun e he => succ_mem_br_pair.2 (Or.inr he)⟩

theorem holes_eq_zero_of_not_hasVar {t : Term Symbol} (h : ¬ HasVar t) : holes t = 0 := by
  rw [hasVar_iff_holes_pos] at h
  omega

/-- **Theorem 3.6 (RES-211) of Paper IV, part (2)**: every term `s` has at most `2^|br s|`
occurrences of variables. -/
theorem holes_le_two_pow_card_br (s : Term Symbol) : holes s ≤ 2 ^ (br s).card := by
  induction s with
  | var x => simp [holes]
  | symbol _ => simp [holes]
  | pair a b iha ihb =>
    simp only [holes]
    by_cases ha : HasVar a
    · by_cases hb : HasVar b
      · obtain ⟨h₁, h₂⟩ := card_br_pair_both ha hb
        obtain ⟨n, hn⟩ : ∃ n, (br (.pair a b)).card = n + 1 :=
          ⟨(br (.pair a b)).card - 1, by omega⟩
        rw [hn, pow_succ]
        have e₁ : 2 ^ (br a).card ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e₂ : 2 ^ (br b).card ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [holes_eq_zero_of_not_hasVar hb, add_zero]
        exact iha.trans (Nat.pow_le_pow_right (by norm_num) (card_br_pair_left a b))
    · rw [holes_eq_zero_of_not_hasVar ha, zero_add]
      exact ihb.trans (Nat.pow_le_pow_right (by norm_num) (card_br_pair_right a b))

/-! ## Part (3) -/

theorem card_br_pair_le (a b : Term Symbol) :
    (br (.pair a b)).card ≤ 1 + ((br a).card + (br b).card) := by
  simp only [br]
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_map]
  have h₂ := Finset.card_union_le (br a) (br b)
  split_ifs <;> simp <;> omega

theorem card_br_pair_le_of_not {a b : Term Symbol} (h : ¬ (HasVar a ∧ HasVar b)) :
    (br (.pair a b)).card ≤ (br a).card + (br b).card := by
  simp only [br]
  rw [ite_eq_right h, Finset.empty_union, Finset.card_map]
  exact Finset.card_union_le _ _

/-- **A term with `v ≥ 1` occurrences of variables has at most `v - 1` branching depths.** -/
theorem card_br_le (t : Term Symbol) : (br t).card ≤ holes t - 1 := by
  induction t with
  | var x => simp
  | symbol _ => simp
  | pair a b iha ihb =>
    simp only [holes]
    by_cases ha : HasVar a
    · by_cases hb : HasVar b
      · have h := card_br_pair_le a b
        have h₁ := (hasVar_iff_holes_pos a).1 ha
        have h₂ := (hasVar_iff_holes_pos b).1 hb
        omega
      · have h := card_br_pair_le_of_not (a := a) (b := b) fun h' => hb h'.2
        rw [br_eq_empty_of_not_hasVar hb, Finset.card_empty] at h
        rw [holes_eq_zero_of_not_hasVar hb]
        omega
    · have h := card_br_pair_le_of_not (a := a) (b := b) fun h' => ha h'.1
      rw [br_eq_empty_of_not_hasVar ha, Finset.card_empty] at h
      rw [holes_eq_zero_of_not_hasVar ha]
      omega

/-- **A branching pair at the depth `δ` needs `2δ + 3` nodes.** -/
theorem two_mul_add_three_le_nodes : ∀ {t : Term Symbol} {e : ℕ}, e ∈ br t → 2 * e + 3 ≤ nodes t
  | .var _, _, h => by simp at h
  | .symbol _, _, h => by simp at h
  | .pair a b, 0, _ => by
    have := nodes_pos a
    have := nodes_pos b
    simp only [nodes]
    omega
  | .pair a b, e + 1, h => by
    have := nodes_pos a
    have := nodes_pos b
    simp only [nodes]
    rcases succ_mem_br_pair.1 h with h | h
    · have := two_mul_add_three_le_nodes h
      omega
    · have := two_mul_add_three_le_nodes h
      omega

/-- **`b` distinct depths need `b(b + 2)` nodes**: `∑_{δ ∈ S} (2δ + 3) ≥ |S|(|S| + 2)`. -/
theorem card_mul_le_sum (S : Finset ℕ) : S.card * (S.card + 2) ≤ ∑ e ∈ S, (2 * e + 3) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard : s.card ≤ a := by
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (hlt x hx)
      simpa using Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith

/-- The count of part (3) on one side: if the branching depths in `S` are covered by those of the
terms of a list `T`, each with at most `k` occurrences of variables, then
`∑_{δ ∈ S} (2δ + 3) ≤ (k - 1) ∑_{s ∈ T} |s|`. -/
theorem sum_le_of_cover (k : ℕ) : ∀ (T : List (Term Symbol)), (∀ s ∈ T, holes s ≤ k) →
    ∀ S : Finset ℕ, (∀ e ∈ S, ∃ s ∈ T, e ∈ br s) →
      ∑ e ∈ S, (2 * e + 3) ≤ (k - 1) * (T.map nodes).sum
  | [], _, S, hS => by
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      obtain ⟨s, hs, -⟩ := hS e he
      simp at hs
    simp [hS0]
  | s :: T, hT, S, hS => by
    classical
    have hs : holes s ≤ k := hT s List.mem_cons_self
    have hrest := sum_le_of_cover k T (fun s' hs' => hT s' (List.mem_cons_of_mem _ hs'))
      (S \ br s) (fun e he => by
        rw [Finset.mem_sdiff] at he
        obtain ⟨s', hs', he'⟩ := hS e he.1
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact absurd he' he.2
        · exact ⟨s', hs', he'⟩)
    have hhead : ∑ e ∈ S ∩ br s, (2 * e + 3) ≤ (k - 1) * nodes s :=
      calc ∑ e ∈ S ∩ br s, (2 * e + 3) ≤ ∑ e ∈ br s, (2 * e + 3) :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
        _ ≤ (br s).card • nodes s :=
            Finset.sum_le_card_nsmul _ _ _ fun e he => two_mul_add_three_le_nodes he
        _ = (br s).card * nodes s := smul_eq_mul _ _
        _ ≤ (k - 1) * nodes s := by
            have := card_br_le s
            exact Nat.mul_le_mul_right _ (by omega)
    rw [← Finset.sum_inter_add_sum_sdiff S (br s), List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add hhead hrest

/-- A flow `ab` *differs from `c` only by a renaming*: `ab = c[θ]` for a substitution `θ` that
maps the variables of `c` to variables. -/
def IsRenaming (ab c : Term Symbol × Term Symbol) : Prop :=
  ∃ θ : ℕ → Term Symbol, Renames θ c.1 ∧ Renames θ c.2 ∧ ab.1 = c.1.subst θ ∧ ab.2 = c.2.subst θ

/-- The number of nodes of the left arguments of a list of flows. -/
def leftNodes (F : List (Term Symbol × Term Symbol)) : ℕ := (F.map fun c => nodes c.1).sum

/-- The number of nodes of the right arguments of a list of flows. -/
def rightNodes (F : List (Term Symbol × Term Symbol)) : ℕ := (F.map fun c => nodes c.2).sum

/-- **Theorem 3.6 (RES-211) of Paper IV, part (3)**: let the flows of a path be balanced, of rank
at most `k`, with no two of them sharing a variable, and let `F` be a list of flows of the path of
which every flow of the path is a renaming, with `L` and `L'` the numbers of nodes of the left and
of the right arguments of `F` (with one flow of each class of flows that differ only by a renaming,
the `L` and `L'` of the paper). Then for every principal unifier the rank `r` of the product, its
number of distinct variables, is at most `2^b` for a number `b` with
`b(b + 2) ≤ (k - 1) min(L, L')`. -/
theorem branching_rank_bound (p : Path Symbol) (hs : p.freshScopes) {k : ℕ}
    (hp : p.allRules (cappedRule k)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ)
    (F : List (Term Symbol × Term Symbol)) (hF : ∀ c ∈ F, c ∈ flows p)
    (hcover : ∀ ab ∈ flows p, ∃ c ∈ F, IsRenaming ab c) :
    ∃ b, distinctVars (p.first.subst μ) (p.last.subst μ) ≤ 2 ^ b ∧
      b * (b + 2) ≤ (k - 1) * min (leftNodes F) (rightNodes F) := by
  have hbalp : p.allRules Balanced := p.allRules_mono (fun _ _ h => balanced_of_cappedRule h) hp
  have hbal := principal_path_balanced p hs hbalp hm
  obtain ⟨hl, hr⟩ := branching_depths p hs hbalp hm
  have hcap : ∀ c ∈ F, cappedRule k c.1 c.2 := fun c hc => allRules_of_mem_flows p hp c (hF c hc)
  have hrank : distinctVars (p.first.subst μ) (p.last.subst μ) = holes (p.first.subst μ) :=
    distinctVars_balanced hbal.1 hbal.2.2
  have hholes : holes (p.first.subst μ) = holes (p.last.subst μ) := hbal.2.2.holes_eq
  -- the left side
  have hL : (br (p.first.subst μ)).card * ((br (p.first.subst μ)).card + 2) ≤
      (k - 1) * leftNodes F := by
    have h := sum_le_of_cover k (F.map Prod.fst)
      (fun s hs => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
        exact (hcap c hc).2.2.2.1)
      (br (p.first.subst μ)) (fun e he => by
        obtain ⟨ab, hab, he'⟩ := hl e he
        obtain ⟨c, hc, θ, hθ₁, -, h₁, -⟩ := hcover ab hab
        rw [h₁, br_subst_of_renames hθ₁] at he'
        exact ⟨c.1, List.mem_map_of_mem hc, he'⟩)
    rw [List.map_map] at h
    exact (card_mul_le_sum _).trans h
  -- the right side
  have hR : (br (p.last.subst μ)).card * ((br (p.last.subst μ)).card + 2) ≤
      (k - 1) * rightNodes F := by
    have h := sum_le_of_cover k (F.map Prod.snd)
      (fun s hs => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
        exact (hcap c hc).2.2.2.2)
      (br (p.last.subst μ)) (fun e he => by
        obtain ⟨ab, hab, he'⟩ := hr e he
        obtain ⟨c, hc, θ, -, hθ₂, -, h₂⟩ := hcover ab hab
        rw [h₂, br_subst_of_renames hθ₂] at he'
        exact ⟨c.2, List.mem_map_of_mem hc, he'⟩)
    rw [List.map_map] at h
    exact (card_mul_le_sum _).trans h
  have h₁ := holes_le_two_pow_card_br (p.first.subst μ)
  have h₂ := holes_le_two_pow_card_br (p.last.subst μ)
  rcases le_total (leftNodes F) (rightNodes F) with hle | hle
  · refine ⟨(br (p.first.subst μ)).card, by rw [hrank]; exact h₁, ?_⟩
    rw [min_eq_left hle]
    exact hL
  · refine ⟨(br (p.last.subst μ)).card, by rw [hrank, hholes]; exact h₂, ?_⟩
    rw [min_eq_right hle]
    exact hR

/-- **Theorem 3.6 (RES-211) of Paper IV, part (3), the closed form**:
`r ≤ 2^(√((k - 1) min(L, L') + 1) - 1)`. -/
theorem branching_rank_bound_real (p : Path Symbol) (hs : p.freshScopes) {k : ℕ}
    (hp : p.allRules (cappedRule k)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ)
    (F : List (Term Symbol × Term Symbol)) (hF : ∀ c ∈ F, c ∈ flows p)
    (hcover : ∀ ab ∈ flows p, ∃ c ∈ F, IsRenaming ab c) :
    (distinctVars (p.first.subst μ) (p.last.subst μ) : ℝ) ≤
      (2 : ℝ) ^ (Real.sqrt (((k - 1) * min (leftNodes F) (rightNodes F) : ℕ) + 1) - 1) := by
  obtain ⟨b, hr, hb⟩ := branching_rank_bound p hs hp hm F hF hcover
  set X := (k - 1) * min (leftNodes F) (rightNodes F)
  have hsq : ((b : ℝ) + 1) ^ 2 ≤ (X : ℝ) + 1 := by
    have : (b + 1) ^ 2 ≤ X + 1 := by nlinarith
    exact_mod_cast this
  have hb' : (b : ℝ) ≤ Real.sqrt ((X : ℝ) + 1) - 1 := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h
    linarith
  calc (distinctVars (p.first.subst μ) (p.last.subst μ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
        exact_mod_cast hr
    _ = (2 : ℝ) ^ (b : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (Real.sqrt ((X : ℝ) + 1) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hb'

/-- **Theorem 3.6 (RES-211) of Paper IV, part (3), at rank three**: `r ≤ 2^(√(N + 1) - 1)`, where
`N = L + L'`. -/
theorem branching_rank_bound_three (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules (cappedRule 3)) {μ : ℕ → Term Symbol} (hm : Principal p.equations μ)
    (F : List (Term Symbol × Term Symbol)) (hF : ∀ c ∈ F, c ∈ flows p)
    (hcover : ∀ ab ∈ flows p, ∃ c ∈ F, IsRenaming ab c) :
    (distinctVars (p.first.subst μ) (p.last.subst μ) : ℝ) ≤
      (2 : ℝ) ^ (Real.sqrt ((leftNodes F + rightNodes F : ℕ) + 1) - 1) := by
  refine (branching_rank_bound_real p hs hp hm F hF hcover).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hle : (3 - 1) * min (leftNodes F) (rightNodes F) ≤ leftNodes F + rightNodes F := by
    have := min_le_left (leftNodes F) (rightNodes F)
    have := min_le_right (leftNodes F) (rightNodes F)
    omega
  have hle' : (((3 - 1) * min (leftNodes F) (rightNodes F) : ℕ) : ℝ) + 1 ≤
      ((leftNodes F + rightNodes F : ℕ) : ℝ) + 1 := by
    have : (((3 - 1) * min (leftNodes F) (rightNodes F) : ℕ) : ℝ) ≤
        ((leftNodes F + rightNodes F : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  linarith [Real.sqrt_le_sqrt hle']

end Residuals
end Contraction
