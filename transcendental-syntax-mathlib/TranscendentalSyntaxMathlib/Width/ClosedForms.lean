import TranscendentalSyntaxMathlib.Width.ResidualCounts
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two closed forms of the largest residuals

Corollary "Two closed forms", being placed in Paper IV (Resources) Section 3.4 after Theorem
"Polynomial residuals" (RES-018), with Theorem "Largest residuals":

1. `3 M(2h + 1, h) = h³ + 5h + 3` (`largestResidual_two_mul_add_one`), for every `h`;
2. `M(m, h) ≤ 2^(h+1) - 1`, the number of nodes of the complete tree of height `h`, for all `m`
   and `h` (`largestResidual_le_pow`); and for `h ≥ 2` and `m ≥ 2h + 1`, `M(m, h) = 2^(h+1) - 1`
   exactly when `m ≥ 2^(h-1) + 3` (`largestResidual_eq_pow_iff`).

The proofs run on the recursions of `c` and `f` (`oneHoleBound`, `twoHoleBound`) and `1 + f(0) =
M(m, h)`, instead of the sums of the paper: at `m = 2h + 1`, `c(h - e) = e(e + 1)` and
`3 f(h - e) = e³ + 5e`; in general `c(d) + 2 ≤ 2^(h-d+1)` and `f(d) + 2 ≤ 2^(h-d+1)`, with
equality from the depth `1` on when `a(d) = 2^(h-d)` there. The convexity of the paper's
`φ(d) = 2^(h-d) + 2d + 1` becomes `2^(H-e) + 2e ≤ 2^H` for `e < H` (`pow_sub_add_two_mul_le`).

Uses no declaration of the core. From this package: `Width/ResidualCounts.lean`.
-/

namespace Contraction
namespace Residuals

theorem two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  rcases j with _ | i
  · simp
  · have := Nat.lt_two_pow_self (n := i)
    rw [pow_succ]
    omega

/-- At `m = 2h + 1`, `a(d) = 2(h - d)`. -/
theorem levelGain_two_mul_add_one {h d : ℕ} (hd : d < h) :
    levelGain (2 * h + 1) h d = 2 * (h - d) := by
  have ho : largestOdd (2 * h + 1) = 2 * h + 1 := by unfold largestOdd; split <;> omega
  have := two_mul_le_two_pow (h - d)
  unfold levelGain
  rw [ho]
  omega

theorem oneHoleBound_two_mul_add_one (h : ℕ) :
    ∀ e, e ≤ h → oneHoleBound (2 * h + 1) h (h - e) = e * (e + 1)
  | 0, _ => by rw [Nat.sub_zero, oneHoleBound_of_le le_rfl]
  | e + 1, he => by
    rw [oneHoleBound_of_lt (by omega), levelGain_two_mul_add_one (by omega),
      show h - (e + 1) + 1 = h - e by omega, oneHoleBound_two_mul_add_one h e (by omega),
      show h - (h - (e + 1)) = e + 1 by omega]
    ring

theorem twoHoleBound_two_mul_add_one (h : ℕ) :
    ∀ e, e ≤ h → 3 * twoHoleBound (2 * h + 1) h (h - e) = e ^ 3 + 5 * e
  | 0, _ => by rw [Nat.sub_zero, twoHoleBound_of_le le_rfl]; rfl
  | e + 1, he => by
    rw [twoHoleBound_of_lt (by omega), show h - (e + 1) + 1 = h - e by omega,
      oneHoleBound_two_mul_add_one h e (by omega), mul_add,
      twoHoleBound_two_mul_add_one h e (by omega)]
    ring

/-- **Corollary "Two closed forms"** (1) (being placed in Paper IV (Resources) Section 3.4 after
Theorem "Polynomial residuals" (RES-018)): `M(2h + 1, h) = (h³ + 5h + 3)/3`, for every `h`. -/
theorem largestResidual_two_mul_add_one (h : ℕ) :
    3 * largestResidual (2 * h + 1) h = h ^ 3 + 5 * h + 3 := by
  have h1 := twoHoleBound_two_mul_add_one h h le_rfl
  rw [Nat.sub_self] at h1
  rw [← one_add_twoHoleBound_zero]
  omega

theorem oneHoleBound_add_two_le (m h : ℕ) :
    ∀ n d, d + n = h → oneHoleBound m h d + 2 ≤ 2 ^ (h - d + 1)
  | 0, d, hn => by
    rw [oneHoleBound_of_le (by omega), show h - d + 1 = 1 by omega]
    norm_num
  | n + 1, d, hn => by
    have ih := oneHoleBound_add_two_le m h n (d + 1) (by omega)
    have hl : levelGain m h d ≤ 2 ^ (h - d) := min_le_right _ _
    rw [oneHoleBound_of_lt (by omega), show h - d + 1 = (h - (d + 1) + 1) + 1 by omega, pow_succ]
    rw [show h - (d + 1) + 1 = h - d by omega] at ih ⊢
    omega

theorem twoHoleBound_add_two_le (m h : ℕ) :
    ∀ n d, d + n = h → twoHoleBound m h d + 2 ≤ 2 ^ (h - d + 1)
  | 0, d, hn => by
    rw [twoHoleBound_of_le (by omega), show h - d + 1 = 1 by omega]
    norm_num
  | n + 1, d, hn => by
    have ih := twoHoleBound_add_two_le m h n (d + 1) (by omega)
    have hc := oneHoleBound_add_two_le m h n (d + 1) (by omega)
    rw [twoHoleBound_of_lt (by omega), show h - d + 1 = (h - (d + 1) + 1) + 1 by omega, pow_succ]
    omega

/-- `M(m, h) ≤ 2^(h+1) - 1`, the number of nodes of the complete tree of height `h`, for all `m`
and `h`. -/
theorem largestResidual_le_pow (m h : ℕ) : largestResidual m h + 1 ≤ 2 ^ (h + 1) := by
  have := twoHoleBound_add_two_le m h h 0 (by omega)
  rw [Nat.sub_zero] at this
  rw [← one_add_twoHoleBound_zero]
  omega

/-- The convexity step of the paper's proof: `2^(H-e) + 2e ≤ 2^H` for `e < H`. -/
theorem pow_sub_add_two_mul_le (H : ℕ) : ∀ e, e + 1 ≤ H → 2 ^ (H - e) + 2 * e ≤ 2 ^ H
  | 0, _ => by simp
  | e + 1, he => by
    have ih := pow_sub_add_two_mul_le H e (by omega)
    have hs : 2 ^ (H - e) = 2 ^ (H - (e + 1)) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have h2 : 2 ≤ 2 ^ (H - (e + 1)) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ H - (e + 1) by omega)
      simpa using this
    omega

/-- With `a(d) = 2^(h-d)` from the depth `1` on, `c` and `f` reach `2^(h-d+1) - 2` there. -/
theorem bounds_eq_of_levelGain {m h : ℕ}
    (ha : ∀ d, 1 ≤ d → d < h → levelGain m h d = 2 ^ (h - d)) :
    ∀ n d, d + n = h → 1 ≤ d →
      oneHoleBound m h d + 2 = 2 ^ (h - d + 1) ∧ twoHoleBound m h d + 2 = 2 ^ (h - d + 1)
  | 0, d, hn, _ => by
    rw [oneHoleBound_of_le (by omega), twoHoleBound_of_le (by omega),
      show h - d + 1 = 1 by omega]
    norm_num
  | n + 1, d, hn, hd => by
    obtain ⟨i1, i2⟩ := bounds_eq_of_levelGain ha n (d + 1) (by omega) (by omega)
    have hl := ha d hd (by omega)
    rw [oneHoleBound_of_lt (by omega), twoHoleBound_of_lt (by omega),
      show h - d + 1 = (h - (d + 1) + 1) + 1 by omega, pow_succ]
    rw [show h - (d + 1) + 1 = h - d by omega] at i1 i2 ⊢
    omega

/-- **Corollary "Two closed forms"** (2) (being placed in Paper IV (Resources) Section 3.4 after
Theorem "Polynomial residuals" (RES-018)): for `h ≥ 2` and `m ≥ 2h + 1`, `M(m, h) = 2^(h+1) - 1`,
the number of nodes of the complete tree of height `h`, exactly when `m ≥ 2^(h-1) + 3`. -/
theorem largestResidual_eq_pow_iff {m h : ℕ} (hh : 2 ≤ h) (hm : 2 * h + 1 ≤ m) :
    largestResidual m h = 2 ^ (h + 1) - 1 ↔ 2 ^ (h - 1) + 3 ≤ m := by
  have hM := one_add_twoHoleBound_zero m h
  have hP : 2 ^ (h + 1) = 2 ^ (h - 1 + 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hQ : 2 ^ (h - 1 + 1) = 2 ^ (h - 1) * 2 := pow_succ _ _
  have hE : 2 ≤ 2 ^ (h - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ h - 1 by omega)
    simpa using this
  have ho := le_largestOdd (show (2 * h + 1) % 2 = 1 by omega) hm
  have hle := largestOdd_le m
  constructor
  · intro heq
    have h0 : twoHoleBound m h 0 = 2 + oneHoleBound m h 1 + twoHoleBound m h 1 :=
      twoHoleBound_of_lt (by omega)
    have h1 : oneHoleBound m h 1 = levelGain m h 1 + oneHoleBound m h 2 :=
      oneHoleBound_of_lt (by omega)
    have c1 := oneHoleBound_add_two_le m h (h - 2) 2 (by omega)
    have f1 := twoHoleBound_add_two_le m h (h - 1) 1 (by omega)
    rw [show h - 2 + 1 = h - 1 by omega] at c1
    rw [show h - 1 + 1 = h by omega] at f1 hQ
    have hl : levelGain m h 1 = min (largestOdd m - 1 - 2 * 1) (2 ^ (h - 1)) := rfl
    omega
  · intro hge
    have hev : 2 ^ (h - 1) = 2 * 2 ^ (h - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have hodd : (2 ^ (h - 1) + 3) % 2 = 1 := by omega
    have hmo := le_largestOdd hodd hge
    have ha : ∀ d, 1 ≤ d → d < h → levelGain m h d = 2 ^ (h - d) := by
      intro d hd1 hdh
      have hc := pow_sub_add_two_mul_le (h - 1) (d - 1) (by omega)
      rw [show h - 1 - (d - 1) = h - d by omega] at hc
      have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
      omega
    obtain ⟨c1, f1⟩ := bounds_eq_of_levelGain ha (h - 1) 1 (by omega) le_rfl
    have h0 : twoHoleBound m h 0 = 2 + oneHoleBound m h 1 + twoHoleBound m h 1 :=
      twoHoleBound_of_lt (by omega)
    rw [show h - 1 + 1 = h by omega] at c1 f1 hQ
    omega

/-- `M(m, h) ≤ B = (1 + m) h(h + 1)/2 + m`, the bound of Theorem "Polynomial residuals"
(RES-018), for `m ≥ 1` and every `h`: `a(d) ≤ m - 1` gives
`2 M(m, h) ≤ 4h + 2 + (m - 1) h (h - 1) ≤ 2B`. -/
theorem largestResidual_le_polynomial {m : ℕ} (hm : 1 ≤ m) (h : ℕ) :
    largestResidual m h ≤ (1 + m) * (h * (h + 1) / 2) + m := by
  rcases h with _ | h'
  · simp [largestResidual]
    omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hle : ∑ d ∈ Finset.Ico 1 (h' + 1), d * levelGain (m' + 1) (h' + 1) d ≤
      ∑ d ∈ Finset.Ico 1 (h' + 1), d * m' := by
    apply Finset.sum_le_sum
    intro d _
    apply Nat.mul_le_mul_left
    have h1 : levelGain (m' + 1) (h' + 1) d ≤ largestOdd (m' + 1) - 1 - 2 * d := min_le_left _ _
    have h2 := largestOdd_le (m' + 1)
    omega
  have hS : (∑ d ∈ Finset.Ico 1 (h' + 1), d) * 2 = (h' + 1) * h' := by
    have hr := Finset.sum_range_id_mul_two (h' + 1)
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ h' + 1)]
      at hr
    simpa using hr
  have hT : (h' + 1) * (h' + 1 + 1) / 2 * 2 = (h' + 1) * (h' + 2) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self (h' + 1)).two_dvd
  rw [← Finset.sum_mul] at hle
  unfold largestResidual
  set S := ∑ d ∈ Finset.Ico 1 (h' + 1), d
  set T := (h' + 1) * (h' + 1 + 1) / 2
  have key : (2 * (h' + 1) + 1 + S * m') * 2 ≤ ((1 + (m' + 1)) * T + (m' + 1)) * 2 := by
    have e1 : (2 * (h' + 1) + 1 + S * m') * 2 = 4 * h' + 6 + (S * 2) * m' := by ring
    have e2 : ((1 + (m' + 1)) * T + (m' + 1)) * 2 = (m' + 2) * (T * 2) + 2 * m' + 2 := by ring
    rw [e1, e2, hS, hT]
    exact Nat.le.intro (k := 2 * m' * h' + 4 * m' + 2 * h' * h' + 2 * h') (by ring)
  have := Nat.le_of_mul_le_mul_right key (by norm_num : 0 < 2)
  omega

end Residuals
end Contraction
