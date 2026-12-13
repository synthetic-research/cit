import TranscendentalSyntax.Terms.ResourceClosure

/-!
# Parametric sharpness of the binary resource inequality

Explicit fresh linear witness trees attain the resource bound for
every pair of nonnegative occurrence counts. Taking each witness as
an identity flow gives balanced linear source flows.
-/

namespace TranscendentalSyntax
namespace ResourceClosure

open ResourceOverlay

/-- A comb with n variable leaves in the interval [s,s+n). -/
def comb : Nat → Nat → Term Unit
  | 0, _ => .symbol ()
  | n+1, s => .pair (.var s) (comb n (s+1))

theorem holes_comb (n s : Nat) : holes (comb n s) = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [comb, holes, ih]
    omega

theorem count_comb (n s x : Nat) :
    countVar x (comb n s) = if s ≤ x ∧ x < s+n then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [comb, countVar]
  | succ n ih =>
    simp only [comb, countVar, ih]
    by_cases he : x = s
    · subst x
      have h₁ : ¬ (s+1 ≤ s ∧ s < s+1+n) := by omega
      have h₂ : s ≤ s ∧ s < s+(n+1) := by omega
      simp [h₁,h₂]
    · by_cases hh : s+1 ≤ x ∧ x < s+1+n
      · have hh' : s ≤ x ∧ x < s+(n+1) := by omega
        simp [he,hh,hh']
      · have hh' : ¬ (s ≤ x ∧ x < s+(n+1)) := by omega
        simp [he,hh,hh']

theorem linear_comb (n s : Nat) : Linear (comb n s) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [count_comb]
  split <;> omega

private theorem overlay_ground (t : Term Unit) :
    Overlay t (t.subst fun _ => .symbol ()) (t.subst fun _ => .symbol ()) := by
  induction t with
  | var x => exact Overlay.left x _
  | symbol a => exact Overlay.symbol a
  | pair a b ih₁ ih₂ => exact Overlay.pair ih₁ ih₂

private theorem overlay_symm {a b c : Term Unit} (h : Overlay a b c) : Overlay b a c := by
  induction h with
  | left x t => exact Overlay.right t x
  | right t y => exact Overlay.left y t
  | symbol s => exact Overlay.symbol s
  | pair _ _ ih₁ ih₂ => exact Overlay.pair ih₁ ih₂

private theorem count_ground (x : Nat) (t : Term Unit) :
    countVar x (t.subst fun _ => .symbol ()) = 0 := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [Term.subst_pair, countVar, ih₁, ih₂, Nat.zero_add]

private theorem holes_ground (t : Term Unit) :
    holes (t.subst fun _ => .symbol ()) = 0 := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [Term.subst_pair, holes, ih₁, ih₂, Nat.zero_add]

private theorem linear_ground (t : Term Unit) : Linear (t.subst fun _ => .symbol ()) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [count_ground]
  omega

/-- Every bound is attained on fresh linear input trees. -/
theorem sharp_overlay (m n : Nat) :
    ∃ a b c : Term Unit, Linear a ∧ Linear b ∧ Disjoint a b ∧
      Overlay a b c ∧ holes a = m ∧ holes b = n ∧ holes c = resourceBound m n := by
  by_cases hm : m = 0
  · subst m
    let t := comb n 0
    let g := t.subst fun _ => .symbol ()
    refine ⟨g,t,g,linear_ground t,linear_comb n 0,?_,
      overlay_symm (overlay_ground t),holes_ground t,holes_comb n 0,?_⟩
    · intro x hx
      exact False.elim (hx ((absent_iff_count_zero x g).mpr (count_ground x t)))
    · rw [show holes g = 0 from holes_ground t]
      simp [resourceBound]
  · by_cases hn : n = 0
    · subst n
      let t := comb m 0
      let g := t.subst fun _ => .symbol ()
      refine ⟨t,g,g,linear_comb m 0,linear_ground t,?_,
        overlay_ground t,holes_comb m 0,holes_ground t,?_⟩
      · intro x _
        exact (absent_iff_count_zero x g).mpr (count_ground x t)
      · rw [show holes g = 0 from holes_ground t]
        simp [resourceBound]
    · by_cases hm1 : m = 1
      · subst m
        refine ⟨.var 0,comb n 1,comb n 1,trivial,linear_comb n 1,?_,
          Overlay.left 0 _,rfl,holes_comb n 1,?_⟩
        · intro x hx
          have h : x = 0 := (Classical.byContradiction fun h => hx (Ne.symm h))
          subst x
          apply (absent_iff_count_zero _ _).mpr
          rw [count_comb]
          simp
        · rw [holes_comb]
          unfold resourceBound
          split
          · omega
          · omega
      · by_cases hn1 : n = 1
        · subst n
          refine ⟨comb m 1,.var 0,comb m 1,linear_comb m 1,trivial,?_,
            Overlay.right _ 0,holes_comb m 1,rfl,?_⟩
          · intro x hx
            change 0 ≠ x
            intro he
            subst x
            apply hx
            apply (absent_iff_count_zero _ _).mpr
            rw [count_comb]
            simp
          · rw [holes_comb]
            unfold resourceBound
            split
            · omega
            · omega
        · let a : Term Unit := .pair (.var 0) (comb (m-1) 1)
          let b : Term Unit := .pair (comb (n-1) m) (.var (m+n-1))
          let c : Term Unit := .pair (comb (n-1) m) (comb (m-1) 1)
          have hca (x : Nat) : countVar x a = if x < m then 1 else 0 := by
            dsimp only [a, countVar]
            rw [count_comb]
            by_cases hx : x = 0
            · subst x
              simp
              omega
            · by_cases he : 1 ≤ x ∧ x < 1+(m-1)
              · have hlt : x < m := by omega
                simp [hx, he, hlt]
              · have hlt : ¬ x < m := by omega
                simp [hx, he, hlt]
          have hcb (x : Nat) : countVar x b = if m ≤ x ∧ x < m+n then 1 else 0 := by
            dsimp only [b, countVar]
            rw [count_comb]
            by_cases hx : x = m+n-1
            · subst x
              have h₁ : ¬ (m ≤ m+n-1 ∧ m+n-1 < m+(n-1)) := by omega
              have h₂ : m ≤ m+n-1 ∧ m+n-1 < m+n := by omega
              simp [h₁,h₂]
            · by_cases he : m ≤ x ∧ x < m+(n-1)
              · have hlt : m ≤ x ∧ x < m+n := by omega
                simp [hx,he,hlt]
              · have hlt : ¬ (m ≤ x ∧ x < m+n) := by omega
                simp [hx,he,hlt]
          refine ⟨a,b,c,?_,?_,?_,Overlay.pair (Overlay.left 0 _) (Overlay.right _ _),?_,?_,?_⟩
          · apply (linear_iff_count _).mpr
            intro x
            rw [hca]
            split <;> omega
          · apply (linear_iff_count _).mpr
            intro x
            rw [hcb]
            split <;> omega
          · intro x hx
            have hlt : x < m := by
              by_cases h : x < m
              · exact h
              · apply False.elim
                apply hx
                apply (absent_iff_count_zero _ _).mpr
                simp [hca,h]
            apply (absent_iff_count_zero _ _).mpr
            rw [hcb]
            have h : ¬ (m ≤ x ∧ x < m+n) := by omega
            simp [h]
          · simp only [a,holes,holes_comb]
            omega
          · simp only [b,holes,holes_comb]
            omega
          · simp only [c,holes,holes_comb]
            unfold resourceBound
            split <;> omega

end ResourceClosure
end TranscendentalSyntax
