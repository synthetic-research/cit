import Mathlib.Algebra.BigOperators.Intervals

/-!
# The numbers of Theorem "Largest residuals"

The numbers of Theorem "Largest residuals", being placed in Paper IV (Resources) Section 3.4 after
Theorem "Polynomial residuals" (RES-018), and of the appendix paragraph "Counting regions at rank
two" that proves it. For `m` and `h`:

* `largestOdd m` is `m_o`, the largest odd number at most `m` (and `0` for `m = 0`);
* `levelGain m h d` is `a(d) = min(m_o - 1 - 2d, 2^(h - d))`;
* `oneHoleBound m h d` is `c(d) = a(d) + ⋯ + a(h - 1)`, the most nodes that a region at the depth
  `d` adds, with the regions below it, when none of them has two holes;
* `twoHoleBound m h d` is `f(d)`, with `f(d) = 0` for `d ≥ h` and `f(d) = 2 + c(d + 1) + f(d + 1)`
  below (`twoHoleBound_of_lt`), the most nodes in general;
* `twoHoleExtra m h d` is `f(d) - c(d)`;
* `largestResidual m h` is `M(m, h) = 2h + 1 + ∑_{d=1}^{h-1} d a(d)`, and `1 + f(0) = M(m, h)`
  (`one_add_twoHoleBound_zero`).

The arithmetic is in `ℕ`, with subtraction truncated at `0`, for all `m` and `h`: the hypotheses
`h ≥ 1` and `m ≥ 2h + 1` of the theorem are not needed here.

Two lemmas of the appendix, being placed with the theorem:
* Lemma "A sum of minima", in the form `min_le_sum_levelGain`: for `d + e ≤ h`,
  `min(m_o - 1 - 2d, ∑_{d ≤ j < d + e} 2^(h - j)) ≤ a(d) + ⋯ + a(d + e - 1)`. It needs neither
  that `m_o - 2d` is odd nor that it is at least `2e + 1`, which the printed lemma assumes;
* Lemma "Comparing the two sums": `c(x) - c(y) ≤ f(x) - f(y)` for `x ≤ y`, in the form that
  `f - c` does not increase (`twoHoleExtra_antitone`) and `c ≤ f` (`oneHoleBound_le_twoHoleBound`),
  from `a(d) ≤ 2 + c(d + 1)` (`levelGain_le`).

No declaration of the core is used.
-/

namespace Contraction
namespace Residuals

open Finset

/-- `m_o`: the largest odd number at most `m`, and `0` when `m = 0`. -/
def largestOdd (m : ℕ) : ℕ := if m % 2 = 1 then m else m - 1

theorem largestOdd_le (m : ℕ) : largestOdd m ≤ m := by
  unfold largestOdd
  split <;> omega

/-- Every odd number at most `m` is at most `m_o`. -/
theorem le_largestOdd {m n : ℕ} (hn : n % 2 = 1) (h : n ≤ m) : n ≤ largestOdd m := by
  unfold largestOdd
  split <;> omega

/-- `a(d) = min(m_o - 1 - 2d, 2^(h - d))`. -/
def levelGain (m h d : ℕ) : ℕ := min (largestOdd m - 1 - 2 * d) (2 ^ (h - d))

/-- `c(d) = a(d) + ⋯ + a(h - 1)`, and `0` for `d ≥ h`. -/
def oneHoleBound (m h d : ℕ) : ℕ := ∑ j ∈ Ico d h, levelGain m h j

/-- `f(d) = 2(h - d) + c(d + 1) + ⋯ + c(h - 1)`: `0` for `d ≥ h`, and `2 + c(d + 1) + f(d + 1)`
for `d < h` (`twoHoleBound_of_lt`). -/
def twoHoleBound (m h d : ℕ) : ℕ := 2 * (h - d) + ∑ j ∈ Ico (d + 1) h, oneHoleBound m h j

/-- `f(d) - c(d)`. -/
def twoHoleExtra (m h d : ℕ) : ℕ := twoHoleBound m h d - oneHoleBound m h d

/-- `M(m, h) = 2h + 1 + ∑_{d=1}^{h-1} d a(d)`, the largest number of nodes of an argument of a
residual in Theorem "Largest residuals". -/
def largestResidual (m h : ℕ) : ℕ := 2 * h + 1 + ∑ d ∈ Ico 1 h, d * levelGain m h d

theorem oneHoleBound_of_le {m h d : ℕ} (hd : h ≤ d) : oneHoleBound m h d = 0 := by
  simp [oneHoleBound, Ico_eq_empty_of_le hd]

theorem oneHoleBound_of_lt {m h d : ℕ} (hd : d < h) :
    oneHoleBound m h d = levelGain m h d + oneHoleBound m h (d + 1) :=
  sum_eq_sum_Ico_succ_bot hd _

theorem twoHoleBound_of_le {m h d : ℕ} (hd : h ≤ d) : twoHoleBound m h d = 0 := by
  have he : Ico (d + 1) h = ∅ := Ico_eq_empty_of_le (by omega)
  simp [twoHoleBound, he, Nat.sub_eq_zero_of_le hd]

/-- The recursion `f(d) = 2 + c(d + 1) + f(d + 1)` for `d < h`. -/
theorem twoHoleBound_of_lt {m h d : ℕ} (hd : d < h) :
    twoHoleBound m h d = 2 + oneHoleBound m h (d + 1) + twoHoleBound m h (d + 1) := by
  unfold twoHoleBound
  rcases Nat.lt_or_ge (d + 1) h with h1 | h1
  · rw [sum_eq_sum_Ico_succ_bot h1]
    omega
  · have he : Ico (d + 1) h = ∅ := Ico_eq_empty_of_le h1
    have he' : Ico (d + 1 + 1) h = ∅ := Ico_eq_empty_of_le (by omega)
    rw [he, he', oneHoleBound_of_le h1]
    simp only [sum_empty]
    omega

theorem twoHoleExtra_of_le {m h d : ℕ} (hd : h ≤ d) : twoHoleExtra m h d = 0 := by
  simp [twoHoleExtra, twoHoleBound_of_le hd]

/-- `∑_{d ≤ j < d + e} 2^(h - j) + 2^(h - d - e + 1) = 2^(h - d + 1)` for `d + e ≤ h`. -/
theorem sum_pow_add (h d e : ℕ) (he : d + e ≤ h) :
    ∑ j ∈ Ico d (d + e), 2 ^ (h - j) + 2 ^ (h - (d + e) + 1) = 2 ^ (h - d + 1) := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega : d < d + (e + 1))]
    have hi := ih (d + 1) (by omega)
    rw [show d + 1 + e = d + (e + 1) by omega,
      show h - (d + 1) + 1 = h - d by omega] at hi
    rw [show h - d + 1 = (h - d) + 1 by omega, pow_succ]
    omega

/-- Lemma "A sum of minima", in additive form and without its hypotheses on `m_o`: for
`d + e ≤ h`, `min(m_o - 1 - 2d, ∑_{d ≤ j < d + e} 2^(h - j)) ≤ a(d) + ⋯ + a(d + e - 1)`. -/
theorem min_le_sum_levelGain (m h d e : ℕ) (he : d + e ≤ h) :
    min (largestOdd m - 1 - 2 * d) (∑ j ∈ Ico d (d + e), 2 ^ (h - j)) ≤
      ∑ j ∈ Ico d (d + e), levelGain m h j := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    have hd : d < d + (e + 1) := by omega
    rw [sum_eq_sum_Ico_succ_bot hd, sum_eq_sum_Ico_succ_bot hd]
    have hi := ih (d + 1) (by omega)
    rw [show d + 1 + e = d + (e + 1) by omega,
      show largestOdd m - 1 - 2 * (d + 1) = largestOdd m - 1 - 2 * d - 2 by omega] at hi
    have hp : 2 ≤ 2 ^ (h - d) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ h - d by omega)
      rwa [pow_one] at this
    have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
    rw [hl]
    omega

/-- `a(d) ≤ 2 + c(d + 1)` for `d < h`: the step of Lemma "Comparing the two sums". -/
theorem levelGain_le (m h d : ℕ) (hd : d < h) :
    levelGain m h d ≤ 2 + oneHoleBound m h (d + 1) := by
  have key := min_le_sum_levelGain m h (d + 1) (h - (d + 1)) (by omega)
  have g := sum_pow_add h (d + 1) (h - (d + 1)) (by omega)
  rw [show d + 1 + (h - (d + 1)) = h by omega] at key g
  rw [Nat.sub_self, zero_add, pow_one, show h - (d + 1) + 1 = h - d by omega] at g
  rw [show largestOdd m - 1 - 2 * (d + 1) = largestOdd m - 1 - 2 * d - 2 by omega] at key
  have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
  have hc : oneHoleBound m h (d + 1) = ∑ j ∈ Ico (d + 1) h, levelGain m h j := rfl
  rw [hl, hc]
  omega

/-- `c(d) ≤ f(d)`: Lemma "Comparing the two sums" with `y ≥ h`. -/
theorem oneHoleBound_le_twoHoleBound (m h d : ℕ) : oneHoleBound m h d ≤ twoHoleBound m h d := by
  induction hk : h - d generalizing d with
  | zero => rw [oneHoleBound_of_le (by omega)]; exact Nat.zero_le _
  | succ k ih =>
    have hd : d < h := by omega
    rw [oneHoleBound_of_lt hd, twoHoleBound_of_lt hd]
    have h1 := levelGain_le m h d hd
    have h2 := ih (d + 1) (by omega)
    omega

theorem oneHoleBound_add_twoHoleExtra (m h d : ℕ) :
    oneHoleBound m h d + twoHoleExtra m h d = twoHoleBound m h d := by
  have := oneHoleBound_le_twoHoleBound m h d
  unfold twoHoleExtra
  omega

/-- `f - c` does not increase from one depth to the next. -/
theorem twoHoleExtra_succ_le (m h d : ℕ) : twoHoleExtra m h (d + 1) ≤ twoHoleExtra m h d := by
  rcases Nat.lt_or_ge d h with hd | hd
  · have e0 := oneHoleBound_add_twoHoleExtra m h d
    have e1 := oneHoleBound_add_twoHoleExtra m h (d + 1)
    rw [twoHoleBound_of_lt hd, oneHoleBound_of_lt hd] at e0
    have := levelGain_le m h d hd
    omega
  · rw [twoHoleExtra_of_le (by omega : h ≤ d + 1)]
    exact Nat.zero_le _

/-- Lemma "Comparing the two sums": `f - c` does not increase with the depth, that is
`c(x) - c(y) ≤ f(x) - f(y)` for `x ≤ y`. -/
theorem twoHoleExtra_antitone (m h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    twoHoleExtra m h y ≤ twoHoleExtra m h x := by
  induction hxy with
  | refl => exact le_rfl
  | step _ ih => exact (twoHoleExtra_succ_le m h _).trans ih

/-- `∑_{1 ≤ j < n} ∑_{j ≤ i < n} F(i) = ∑_{1 ≤ i < n} i F(i)`. -/
theorem sum_Ico_sum_Ico (F : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Ico 1 n, ∑ i ∈ Ico j n, F i = ∑ i ∈ Ico 1 n, i * F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [sum_Ico_succ_top (by omega : 1 ≤ n), sum_Ico_succ_top (by omega : 1 ≤ n)]
    have hin : ∀ j ∈ Ico 1 n, ∑ i ∈ Ico j (n + 1), F i = ∑ i ∈ Ico j n, F i + F n := by
      intro j hj
      rw [sum_Ico_succ_top (by simp only [mem_Ico] at hj; omega)]
    rw [sum_congr rfl hin, sum_add_distrib, ih, sum_const_nat (fun _ _ => rfl), Nat.card_Ico,
      Nat.Ico_succ_singleton, sum_singleton]
    have hs := Nat.succ_mul (n - 1) (F n)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at hs
    omega

/-- `1 + f(0) = M(m, h)`: the unfolding `f(d) = 2(h - d) + ∑_{j > d} c(j)` at `d = 0`. -/
theorem one_add_twoHoleBound_zero (m h : ℕ) : 1 + twoHoleBound m h 0 = largestResidual m h := by
  unfold twoHoleBound largestResidual oneHoleBound
  rw [zero_add, sum_Ico_sum_Ico]
  omega

end Residuals
end Contraction
