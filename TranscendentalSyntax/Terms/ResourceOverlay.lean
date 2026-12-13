import TranscendentalSyntax.Terms.Term
import Lean.Elab.Tactic.Omega

/-!
# The combinatorial resource inequality for tree overlays (CR1)

Research verification module. This uses the existing binary term syntax.
An overlay is a structural operation, not yet the certified principal
unifier. For fresh linear terms it represents the middle-pattern MGU;
the bridge to the unification library and to outer flow endpoints is a
separate obligation. All counts here are variable *occurrence* counts.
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

end ResourceOverlay
end TranscendentalSyntax
