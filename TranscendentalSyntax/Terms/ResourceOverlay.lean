import TranscendentalSyntax.Terms.PrincipalRenaming
import Lean.Elab.Tactic.Omega

/-!
# The combinatorial resource inequality for tree overlays (CR1)

Research verification module. This uses the existing binary term syntax.
An overlay is a structural operation. The later section connects it to
the existing principal-unifier predicate on fresh linear middle terms.
Transfer to outer flow endpoints is separate. Counts are variable
*occurrence* counts.
-/

namespace TranscendentalSyntax
namespace ResourceOverlay

universe u

variable {Symbol : Type u}

/-- Count variable leaves, with multiplicity. -/
def holes : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 0
  | .pair a b => holes a + holes b

/-- Structural overlay of compatible patterns. If both roots are variables,
either variable can be chosen; the occurrence counts are the same. -/
inductive Overlay : Term Symbol → Term Symbol → Term Symbol → Prop where
  | left (x : Nat) (b : Term Symbol) : Overlay (.var x) b b
  | right (a : Term Symbol) (y : Nat) : Overlay a (.var y) a
  | symbol (s : Symbol) : Overlay (.symbol s) (.symbol s) (.symbol s)
  | pair {a₁ a₂ b₁ b₂ c₁ c₂ : Term Symbol} :
      Overlay a₁ b₁ c₁ → Overlay a₂ b₂ c₂ →
      Overlay (.pair a₁ a₂) (.pair b₁ b₂) (.pair c₁ c₂)

/-- Three simultaneous arithmetic invariants for the overlay induction.
The second invariant is necessary when both child overlays retain holes. -/
def Bounds (m n r : Nat) : Prop :=
  ((m = 0 ∨ n = 0) → r = 0) ∧
  (0 < r → r + 1 ≤ m + n) ∧
  (r ≤ m ∨ r ≤ n ∨ r + 2 ≤ m + n)

private theorem bounds_left (n : Nat) : Bounds 1 n n := by
  unfold Bounds
  refine ⟨?_, ?_, Or.inr (Or.inl (Nat.le_refl n))⟩
  · intro h
    rcases h with h | h <;> omega
  · intro _
    omega

private theorem bounds_right (m : Nat) : Bounds m 1 m := by
  unfold Bounds
  refine ⟨?_, ?_, Or.inl (Nat.le_refl m)⟩
  · intro h
    rcases h with h | h <;> omega
  · intro _
    omega

private theorem bounds_symbol : Bounds 0 0 0 := by
  unfold Bounds
  refine ⟨fun _ => rfl, ?_, Or.inl (Nat.le_refl 0)⟩
  intro h
  omega

private theorem bounds_pair {m₁ n₁ r₁ m₂ n₂ r₂ : Nat}
    (h₁ : Bounds m₁ n₁ r₁) (h₂ : Bounds m₂ n₂ r₂) :
    Bounds (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) := by
  unfold Bounds at h₁ h₂ ⊢
  obtain ⟨z₁, p₁, b₁⟩ := h₁
  obtain ⟨z₂, p₂, b₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h with hm | hn
    · have e₁ := z₁ (Or.inl (by omega))
      have e₂ := z₂ (Or.inl (by omega))
      omega
    · have e₁ := z₁ (Or.inr (by omega))
      have e₂ := z₂ (Or.inr (by omega))
      omega
  · intro hr
    by_cases h : r₁ = 0
    · have e := p₂ (by omega)
      omega
    · have e₁ := p₁ (by omega)
      by_cases h' : r₂ = 0
      · omega
      · have e₂ := p₂ (by omega)
        omega
  · by_cases h : r₁ = 0
    · rcases b₂ with e | e | e
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · by_cases h' : r₂ = 0
      · rcases b₁ with e | e | e
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      · have e₁ := p₁ (by omega)
        have e₂ := p₂ (by omega)
        exact Or.inr (Or.inr (by omega))

/-- The simultaneous invariants hold for every structural overlay. -/
theorem overlay_bounds {a b c : Term Symbol} (h : Overlay a b c) :
    Bounds (holes a) (holes b) (holes c) := by
  induction h with
  | left _ t => exact bounds_left (holes t)
  | right t _ => exact bounds_right (holes t)
  | symbol _ => exact bounds_symbol
  | pair _ _ ih₁ ih₂ => exact bounds_pair ih₁ ih₂

/-- CR1's piecewise upper bound. -/
def resourceBound (m n : Nat) : Nat :=
  if m = 0 ∨ n = 0 then 0 else max (max m n) (m + n - 2)

/-- The CR1 combinatorial upper bound (the unifier bridge is not asserted). -/
theorem holes_le_bound {a b c : Term Symbol} (h : Overlay a b c) :
    holes c ≤ resourceBound (holes a) (holes b) := by
  have hh := overlay_bounds h
  unfold Bounds at hh
  obtain ⟨hz, _, hb⟩ := hh
  unfold resourceBound
  split
  next hzero =>
    rw [hz hzero]
    exact Nat.le_refl 0
  next _ =>
    rcases hb with hm | hn | hs
    · exact Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans hn (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (by omega : holes c ≤ holes a + holes b - 2)
        (Nat.le_max_right _ _)

/-- Excess above two is subadditive at the overlay level. -/
theorem excess_subadditive {a b c : Term Symbol} (h : Overlay a b c) :
    holes c - 2 ≤ (holes a - 2) + (holes b - 2) := by
  have hh := overlay_bounds h
  unfold Bounds at hh
  rcases hh.2.2 with hm | hn | hs <;> omega

/-- The variable caps zero, one and two are preserved by structural overlays. -/
theorem cap_preserved {a b c : Term Symbol} (h : Overlay a b c)
    {k : Nat} (hk : k ≤ 2) (ha : holes a ≤ k) (hb : holes b ≤ k) :
    holes c ≤ k := by
  have hh := overlay_bounds h
  unfold Bounds at hh
  rcases hh.2.2 with hm | hn | hs <;> omega

/-- A fresh six-variable example witnesses failure of cap-three closure:
the overlay of two three-hole terms has four holes. -/
theorem cap_three_counterexample :
    ∃ a b c : Term Unit, Overlay a b c ∧
      holes a = 3 ∧ holes b = 3 ∧ holes c = 4 := by
  refine ⟨.pair (.var 0) (.pair (.var 1) (.var 2)),
    .pair (.pair (.var 3) (.var 4)) (.var 5),
    .pair (.pair (.var 3) (.var 4)) (.pair (.var 1) (.var 2)), ?_, rfl, rfl, rfl⟩
  exact Overlay.pair (Overlay.left 0 _) (Overlay.right _ 5)


/-! ## The bridge from structural overlays to principal unification -/

/-- No variable occurs in both arguments. -/
def Disjoint (a b : Term Symbol) : Prop :=
  ∀ x : Nat, ¬ Term.Absent x a → Term.Absent x b

/-- Each variable occurs at most once. -/
def Linear : Term Symbol → Prop
  | .var _ => True
  | .symbol _ => True
  | .pair a b => Linear a ∧ Linear b ∧ Disjoint a b

/-- Shape refinement: a variable can be replaced by any subtree.
For linear source terms the replacements can be realized by a single
substitution. -/
inductive Refines : Term Symbol → Term Symbol → Prop where
  | var (x : Nat) (t : Term Symbol) : Refines (.var x) t
  | symbol (s : Symbol) : Refines (.symbol s) (.symbol s)
  | pair {a b c d : Term Symbol} :
      Refines a c → Refines b d → Refines (.pair a b) (.pair c d)

theorem refines_refl (t : Term Symbol) : Refines t t := by
  induction t with
  | var x => exact Refines.var x (.var x)
  | symbol s => exact Refines.symbol s
  | pair _ _ ih₁ ih₂ => exact Refines.pair ih₁ ih₂

theorem Overlay.refines_left {a b c : Term Symbol} (h : Overlay a b c) :
    Refines a c := by
  induction h with
  | left x t => exact Refines.var x t
  | right t _ => exact refines_refl t
  | symbol s => exact Refines.symbol s
  | pair _ _ ih₁ ih₂ => exact Refines.pair ih₁ ih₂

theorem Overlay.refines_right {a b c : Term Symbol} (h : Overlay a b c) :
    Refines b c := by
  induction h with
  | left _ t => exact refines_refl t
  | right t y => exact Refines.var y t
  | symbol s => exact Refines.symbol s
  | pair _ _ ih₁ ih₂ => exact Refines.pair ih₁ ih₂

private theorem merge_substitutions {a b : Term Symbol} (h : Disjoint a b)
    (ρ σ : Nat → Term Symbol) :
    ∃ ν : Nat → Term Symbol,
      a.subst ν = a.subst ρ ∧ b.subst ν = b.subst σ := by
  classical
  let ν : Nat → Term Symbol := fun x => if Term.Absent x a then σ x else ρ x
  refine ⟨ν, ?_, ?_⟩
  · apply Term.subst_congr_of_absent
    intro x hx
    simp [ν, hx]
  · apply Term.subst_congr_of_absent
    intro x hx
    have ha : Term.Absent x a := Classical.byContradiction fun hn => hx (h x hn)
    simp [ν, ha]

/-- Refining a linear pattern is exactly a possible substitution instance
in the forward direction. -/
theorem Refines.realize {a b : Term Symbol} (h : Refines a b) (hl : Linear a) :
    ∃ ρ : Nat → Term Symbol, a.subst ρ = b := by
  induction h with
  | var _ t => exact ⟨fun _ => t, rfl⟩
  | symbol _ => exact ⟨Term.var, rfl⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨ha, hb, hd⟩ := hl
    obtain ⟨ρ, hρ⟩ := ih₁ ha
    obtain ⟨σ, hσ⟩ := ih₂ hb
    obtain ⟨ν, hνa, hνb⟩ := merge_substitutions hd ρ σ
    exact ⟨ν, by simp only [Term.subst_pair, hνa, hνb, hρ, hσ]⟩

/-- Fresh linear middle patterns have a joint substitution realizing
their structural overlay. No idempotence assumption is needed. -/
theorem Overlay.realize {a b c : Term Symbol} (h : Overlay a b c)
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b) :
    ∃ ρ : Nat → Term Symbol, a.subst ρ = c ∧ b.subst ρ = c := by
  obtain ⟨ρ, hρ⟩ := h.refines_left.realize ha
  obtain ⟨σ, hσ⟩ := h.refines_right.realize hb
  obtain ⟨ν, hνa, hνb⟩ := merge_substitutions hd ρ σ
  exact ⟨ν, hνa.trans hρ, hνb.trans hσ⟩

/-- Every successful unification of two terms supplies a structural
overlay, even before linearity is assumed. -/
theorem overlay_exists {a b : Term Symbol} {ρ : Nat → Term Symbol}
    (h : a.subst ρ = b.subst ρ) : ∃ c, Overlay a b c := by
  induction a generalizing b with
  | var x => exact ⟨b, Overlay.left x b⟩
  | symbol s =>
    cases b with
    | var y => exact ⟨.symbol s, Overlay.right (.symbol s) y⟩
    | symbol t =>
      have he : s = t := by simpa only [Term.subst_symbol, Term.symbol.injEq] using h
      subst t
      exact ⟨.symbol s, Overlay.symbol s⟩
    | pair _ _ => cases h
  | pair a₁ a₂ ih₁ ih₂ =>
    cases b with
    | var y => exact ⟨.pair a₁ a₂, Overlay.right (.pair a₁ a₂) y⟩
    | symbol _ => cases h
    | pair b₁ b₂ =>
      simp only [Term.subst_pair, Term.pair.injEq] at h
      obtain ⟨c₁, hc₁⟩ := ih₁ h.1
      obtain ⟨c₂, hc₂⟩ := ih₂ h.2
      exact ⟨.pair c₁ c₂, Overlay.pair hc₁ hc₂⟩

/-- Any common substitution instance of the two patterns is a
substitution instance of their overlay under the same substitution. -/
theorem Overlay.agrees {a b c : Term Symbol} (h : Overlay a b c)
    (ρ : Nat → Term Symbol) (he : a.subst ρ = b.subst ρ) :
    c.subst ρ = a.subst ρ := by
  induction h with
  | left _ _ => exact he.symm
  | right _ _ => rfl
  | symbol _ => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [Term.subst_pair, Term.pair.injEq] at he
    simp only [Term.subst_pair, ih₁ he.1, ih₂ he.2]

/-- Number of nodes, including constants and variables. -/
def nodes : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 1
  | .pair a b => 1 + nodes a + nodes b

theorem nodes_pos (t : Term Symbol) : 0 < nodes t := by
  cases t <;> simp [nodes] <;> omega

theorem nodes_le_subst (ρ : Nat → Term Symbol) (t : Term Symbol) :
    nodes t ≤ nodes (t.subst ρ) := by
  induction t with
  | var x => exact nodes_pos (ρ x)
  | symbol _ => exact Nat.le_refl 1
  | pair _ _ ih₁ ih₂ =>
    simp only [nodes, Term.subst_pair]
    omega

/-- If substitution does not increase size, it cannot increase the
number of variable occurrences. -/
theorem holes_le_of_nodes_eq (ρ : Nat → Term Symbol) (t : Term Symbol)
    (h : nodes t = nodes (t.subst ρ)) : holes (t.subst ρ) ≤ holes t := by
  induction t with
  | var x =>
    cases he : ρ x with
    | var _ => simp [holes, Term.subst_var, he]
    | symbol _ => simp [holes, Term.subst_var, he]
    | pair a b =>
      simp only [nodes, Term.subst_var, he] at h
      have ha := nodes_pos a
      have hb := nodes_pos b
      omega
  | symbol _ => exact Nat.le_refl 0
  | pair a b ih₁ ih₂ =>
    simp only [nodes, Term.subst_pair] at h
    have ha := nodes_le_subst ρ a
    have hb := nodes_le_subst ρ b
    have ea : nodes a = nodes (a.subst ρ) := by omega
    have eb : nodes b = nodes (b.subst ρ) := by omega
    exact Nat.add_le_add (ih₁ ea) (ih₂ eb)

/-- Mutual substitution instances have equal occurrence counts. -/
theorem holes_eq_of_instances {a b : Term Symbol} (ρ σ : Nat → Term Symbol)
    (hab : a.subst ρ = b) (hba : b.subst σ = a) : holes a = holes b := by
  have ha := nodes_le_subst ρ a
  have hb := nodes_le_subst σ b
  rw [hab] at ha
  rw [hba] at hb
  have hn := Nat.le_antisymm ha hb
  have h₁ := holes_le_of_nodes_eq ρ a (by rw [hab]; exact hn)
  have h₂ := holes_le_of_nodes_eq σ b (by rw [hba]; exact hn.symm)
  rw [hab] at h₁
  rw [hba] at h₂
  exact Nat.le_antisymm h₂ h₁

/-- The principal-unifier bridge: the middle term returned by any
certified principal substitution for fresh linear patterns obeys the
overlay resource bound. -/
theorem principal_middle_holes {a b : Term Symbol} {μ : Nat → Term Symbol}
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b)
    (hμ : FiniteUnification.Principal [(a, b)] μ) :
    holes (a.subst μ) ≤ resourceBound (holes a) (holes b) := by
  have he := ((FiniteUnification.solves_cons_iff a b [] μ).mp hμ.1).1
  obtain ⟨c, hc⟩ := overlay_exists he
  obtain ⟨ν, hνa, hνb⟩ := hc.realize ha hb hd
  have hν : FiniteUnification.Solves [(a, b)] ν :=
    (FiniteUnification.solves_cons_iff a b [] ν).mpr
      ⟨hνa.trans hνb.symm, by simp [FiniteUnification.Solves]⟩
  obtain ⟨θ, hθ⟩ := hμ.2 ν hν
  have hfactor : a.subst ν = (a.subst μ).subst θ := by
    rw [Term.subst_comp]
    apply Term.subst_congr_of_absent
    intro x _
    exact hθ x
  have hback : c.subst μ = a.subst μ := hc.agrees μ he
  have hforward : (a.subst μ).subst θ = c := hfactor.symm.trans hνa
  have hcounts := holes_eq_of_instances μ θ hback hforward
  rw [← hcounts]
  exact holes_le_bound hc


/-! ## Transfer to the two outer endpoints -/

/-- Variable occurrence list, in tree order. -/
def occurrences : Term Symbol → List Nat
  | .var x => [x]
  | .symbol _ => []
  | .pair a b => occurrences a ++ occurrences b

/-- After substitution, the occurrence count is the sum of the counts
of the images of the original variable occurrences. -/
theorem holes_subst_sum (ρ : Nat → Term Symbol) (t : Term Symbol) :
    holes (t.subst ρ) = ((occurrences t).map fun x => holes (ρ x)).sum := by
  induction t with
  | var x => simp [occurrences, Term.subst_var]
  | symbol s => simp [occurrences, Term.subst_symbol, holes]
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair, holes, occurrences, List.map_append,
      List.sum_append, ih₁, ih₂]

private theorem perm_sum_map (f : Nat → Nat) {xs ys : List Nat}
    (h : xs.Perm ys) : (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The same variable multiset has the same occurrence count under
every substitution, independent of the arrangement of the tree. -/
theorem holes_subst_eq_of_perm {a b : Term Symbol} (ρ : Nat → Term Symbol)
    (h : (occurrences a).Perm (occurrences b)) :
    holes (a.subst ρ) = holes (b.subst ρ) := by
  rw [holes_subst_sum, holes_subst_sum]
  exact perm_sum_map (fun x => holes (ρ x)) h

/-- Full binary-flow occurrence bound for a principal middle unifier.
The endpoint permutation conditions express preservation of each
variable's occurrence multiplicity within a source flow. Balance
(depth preservation) is not required for this numerical bound. -/
theorem principal_flow_holes {u v s t : Term Symbol} {μ : Nat → Term Symbol}
    (hleft : (occurrences u).Perm (occurrences v))
    (hright : (occurrences s).Perm (occurrences t))
    (hv : Linear v) (hs : Linear s) (hd : Disjoint v s)
    (hμ : FiniteUnification.Principal [(v, s)] μ) :
    holes (u.subst μ) ≤ resourceBound (holes u) (holes s) ∧
      holes (t.subst μ) = holes (u.subst μ) := by
  have hm := principal_middle_holes hv hs hd hμ
  have huv := holes_subst_eq_of_perm μ hleft
  have hst := holes_subst_eq_of_perm μ hright
  have he := ((FiniteUnification.solves_cons_iff v s [] μ).mp hμ.1).1
  have hraw : holes u = holes v := by
    simpa only [Term.subst_id] using holes_subst_eq_of_perm Term.var hleft
  constructor
  · rw [huv, hraw]
    exact hm
  · rw [← hst, ← he, huv]

end ResourceOverlay
end TranscendentalSyntax
