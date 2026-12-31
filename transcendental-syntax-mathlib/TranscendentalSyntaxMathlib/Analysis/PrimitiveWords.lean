import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.List.Cycle
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive words up to rotation

The combinatorics of the circuits of Paper II (Algebra) at main c21fa109, Section 7.4, *Which
measurements merging keeps*:
- primitive words, the definition in Section 7.2 before Lemma 7.7 (ALG-100): a word is
  primitive when it is not `ν ^ d` for a word `ν` and some `d ≥ 2` (`Words.IsPrimitive`); for a
  nonempty word this says that its rotations by `0, …, n - 1` are distinct
  (`Words.isPrimitive_iff_rotate`);
- every nonempty word is `ν ^ d` for exactly one primitive word `ν`, as in the paragraph before
  Lemma 7.7 (`Words.exists_primitive_root`, `Words.eq_of_power_eq_power`);
- the numbers of the proof of Proposition 7.19 (ALG-111), *The determinant is forced*:
  `M_k(n)`, the primitive words of length `n` over `k` letters up to rotation
  (`Words.cycleCount`), with `k ^ n = ∑_{d ∣ n} d M_k(d)` and
  `k ^ n - n k ^ (n / 2) ≤ n M_k(n) ≤ k ^ n`; and `L(i, j)`, the primitive words with `i`
  letters `a` and `j` letters `b` up to rotation (`Words.binaryCycleCount`), with
  `(i + j) L(i, j) ≤ C(i + j, i)`, the binomial bound `C(n, i) ≤ n C(n - 2, i - 1)`, and the
  values on words of one letter, used for the defect in the second proof of Corollary 7.26
  (ALG-122), in Appendix A.5;
- maps of letters, for the proof of Theorem 7.14 (ALG-106) at main 2edd31c72 and, through
  `Words.IsPrimitive.of_map` in `MeasurementWords.lean`, for Lemma A.17 (ALG-188): they commute
  with powers (`Words.power_map`, `Words.prod_map_power`), a word whose image is primitive is
  primitive (`Words.IsPrimitive.of_map`), injective maps keep the words and the cycles primitive,
  and only them (`Words.isPrimitive_map`, `Words.isPrimitiveCycle_map`), and keep distinct cycles
  distinct (`Words.cycleMap_injective`), and the weight of the image of a cycle is the weight of
  the composite (`Words.weight_map`).

As a check of the definition, Möbius inversion of `k ^ n = ∑_{d ∣ n} d M_k(d)` gives Moreau's
formula `n M_k(n) = ∑_{d e = n} μ(d) k ^ e` (`Words.mul_cycleCount_eq_sum_moebius`), so
`M_k(n)` is the classical number of aperiodic necklaces; for instance `M_2(6) = 9`.

A word is a list, and a word up to rotation is an element of Mathlib's `Cycle`, the quotient of
lists by `List.IsRotated`. Primitivity does not depend on the rotation, so it descends to `Cycle`
(`Words.IsPrimitiveCycle`): a primitive cycle is not empty (`Words.IsPrimitiveCycle.length_pos`),
and every rotation of its chosen word is primitive (`Words.isPrimitive_out_rotate`). `M_k(n)` and
`L(i, j)` are cardinalities of sets of cycles, not formulas. Their counting identities come from
two bijections: a primitive word of length `d` has exactly `d` rotations
(`Words.card_primitive_words`), and the words of length `n` are the powers of the primitive words
of the lengths dividing `n` (`Words.card_words_eq_sum`).

Mathlib only: `List.rotate`, `List.IsRotated`, `Cycle`, `Cycle.map`, `Nat.divisors`, `card_vector`,
`Fintype.card_finset_len`, `List.count_ofFn`, `Nat.exists_mul_mod_eq_gcd` and
`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`. No declaration of
the core is used.
-/
namespace Contraction
namespace Words

variable {α : Type*}

/-- The power `ν ^ d` of a word: `d` copies of `ν`, concatenated. -/
def power (ν : List α) (d : ℕ) : List α := (List.replicate d ν).flatten

@[simp] theorem power_zero (ν : List α) : power ν 0 = [] := rfl

theorem power_succ (ν : List α) (d : ℕ) : power ν (d + 1) = ν ++ power ν d := by
  simp [power, List.replicate_succ]

theorem power_succ' (ν : List α) (d : ℕ) : power ν (d + 1) = power ν d ++ ν := by
  simp [power, List.replicate_succ']

@[simp] theorem power_one (ν : List α) : power ν 1 = ν := by simp [power]

@[simp] theorem nil_power (d : ℕ) : power ([] : List α) d = [] := by simp [power]

@[simp] theorem length_power (ν : List α) (d : ℕ) : (power ν d).length = d * ν.length := by
  induction d with
  | zero => simp
  | succ d ih => rw [power_succ, List.length_append, ih]; ring

theorem power_add (ν : List α) (a b : ℕ) : power ν (a + b) = power ν a ++ power ν b := by
  rw [power, power, power, List.replicate_add, List.flatten_append]

theorem power_mul (ν : List α) (a b : ℕ) : power (power ν a) b = power ν (a * b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [power_succ', ih, Nat.mul_succ, power_add]

theorem rotate_power (ν : List α) (d : ℕ) : (power ν d).rotate ν.length = power ν d := by
  cases d with
  | zero => simp
  | succ d =>
    calc (power ν (d + 1)).rotate ν.length = (ν ++ power ν d).rotate ν.length := by rw [power_succ]
      _ = power ν d ++ ν := List.rotate_append_length_eq _ _
      _ = power ν (d + 1) := (power_succ' ν d).symm

theorem take_power (u : List α) : ∀ (a b : ℕ), a ≤ b → (power u b).take (a * u.length) = power u a
  | 0, _, _ => by simp
  | a + 1, 0, h => absurd h (by omega)
  | a + 1, b + 1, h => by
    rw [power_succ, power_succ, Nat.succ_mul, Nat.add_comm, List.take_length_add_append,
      take_power u a b (by omega)]

theorem rotate_mul_of_rotate_eq {w : List α} {r : ℕ} (h : w.rotate r = w) (t : ℕ) :
    w.rotate (r * t) = w := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]

theorem rotate_gcd_of_rotate_eq {w : List α} {p q : ℕ} (hp : w.rotate p = w)
    (hq : w.rotate q = w) : w.rotate (Nat.gcd p q) = w := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simpa using hp
  by_cases hlt : Nat.gcd p q < q
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    have h1 : w.rotate (p * m) = w := rotate_mul_of_rotate_eq hp m
    have h2 : p * m = q * (p * m / q) + Nat.gcd p q := by
      rw [← hm]; exact (Nat.div_add_mod _ _).symm
    rw [h2, ← List.rotate_rotate, rotate_mul_of_rotate_eq hq] at h1
    exact h1
  · have : Nat.gcd p q = q := le_antisymm (Nat.gcd_le_right _ hq0) (not_lt.mp hlt)
    rw [this]; exact hq

/-- A word fixed by the rotation by `g`, where `g` divides its length,
is a power of its prefix of length `g`. -/
theorem eq_power_of_rotate_eq {g : ℕ} :
    ∀ (e : ℕ) (w : List α), w.length = g * e → w.rotate g = w → w = power (w.take g) e
  | 0, w, hl, _ => by simpa using hl
  | e + 1, w, hl, hr => by
    have hg : g ≤ w.length := by rw [hl]; exact Nat.le_mul_of_pos_right g (by omega)
    set u := w.take g with hu_def
    set v := w.drop g with hv_def
    have hw : w = u ++ v := (List.take_append_drop g w).symm
    have hu : u.length = g := by simp [u, hg]
    have hv : v.length = g * e := by simp [v, hl, Nat.mul_succ]
    have hvu : v ++ u = u ++ v := by
      rw [← hw, ← List.rotate_eq_drop_append_take hg]; exact hr
    have hvpow : v = power u e := by
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simpa using hv
      have hgv : g ≤ v.length := by rw [hv]; exact Nat.le_mul_of_pos_right g he
      have htake : v.take g = u := by
        have := congrArg (List.take g) hvu
        rwa [List.take_append_of_le_length hgv, List.take_left' hu] at this
      have hv' : v = u ++ v.drop g := by
        conv_lhs => rw [← List.take_append_drop g v]
        rw [htake]
      have hcomm : v.drop g ++ u = u ++ v.drop g := by
        have h := hvu
        rw [hv', List.append_assoc] at h
        exact (List.append_cancel_left h).symm ▸ rfl
      have hrot : v.rotate g = v := by
        rw [List.rotate_eq_drop_append_take hgv, htake, hcomm, ← hv']
      have ih := eq_power_of_rotate_eq e v hv hrot
      rw [htake] at ih
      exact ih
    rw [hw, hvpow, ← power_succ]

/-- A word is primitive when it is not `ν ^ d` for a word `ν` and some `d ≥ 2`
(Paper II, the definition before Lemma 7.7). The empty word is `[] ^ 2`. -/
def IsPrimitive (w : List α) : Prop :=
  ∀ (ν : List α) (d : ℕ), 2 ≤ d → power ν d ≠ w

theorem IsPrimitive.ne_nil {w : List α} (h : IsPrimitive w) : w ≠ [] := by
  rintro rfl
  exact h [] 2 le_rfl (by simp)

theorem isPrimitive_iff_rotate {w : List α} (hw : w ≠ []) :
    IsPrimitive w ↔ ∀ r, w.rotate r = w → w.length ∣ r := by
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  constructor
  · intro h r hr
    have hg : w.rotate (Nat.gcd r w.length) = w :=
      rotate_gcd_of_rotate_eq hr (List.rotate_length w)
    set g := Nat.gcd r w.length with hg_def
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hn
    have hgd : g ∣ w.length := Nat.gcd_dvd_right _ _
    have hpow := eq_power_of_rotate_eq (w.length / g) w (Nat.mul_div_cancel' hgd).symm hg
    have hlt : w.length / g < 2 := by
      by_contra hge
      exact h _ _ (not_lt.mp hge) hpow.symm
    have hge : 1 ≤ w.length / g := Nat.div_pos (Nat.le_of_dvd hn hgd) hg0
    have heq : g = w.length := by
      have := Nat.div_mul_cancel hgd
      have h1 : w.length / g = 1 := by omega
      rw [h1, one_mul] at this
      exact this
    rw [← heq]; exact Nat.gcd_dvd_left _ _
  · intro h ν d hd hpow
    have hr : w.rotate ν.length = w := by rw [← hpow]; exact rotate_power ν d
    have hdvd := h _ hr
    have hl : w.length = d * ν.length := by rw [← hpow, length_power]
    have hν : 0 < ν.length := by
      rcases Nat.eq_zero_or_pos ν.length with h0 | h0
      · rw [h0, mul_zero] at hl; omega
      · exact h0
    have := Nat.le_of_dvd hν hdvd
    rw [hl] at this
    nlinarith

theorem rotate_rotate_comm (w : List α) (r s : ℕ) :
    (w.rotate r).rotate s = (w.rotate s).rotate r := by
  rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

theorem isPrimitive_rotate_iff {w : List α} (r : ℕ) :
    IsPrimitive (w.rotate r) ↔ IsPrimitive w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  have hw' : w.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using hw
  rw [isPrimitive_iff_rotate hw, isPrimitive_iff_rotate hw', List.length_rotate]
  refine forall_congr' fun s => ?_
  rw [rotate_rotate_comm, List.rotate_eq_rotate]

theorem isPrimitive_iff_of_isRotated {w w' : List α} (h : w ~r w') :
    IsPrimitive w ↔ IsPrimitive w' := by
  obtain ⟨r, rfl⟩ := h
  exact (isPrimitive_rotate_iff r).symm

/-- Rotations of a primitive word by different amounts below its length differ. -/
theorem IsPrimitive.rotate_inj {w : List α} (h : IsPrimitive w) {r s : ℕ}
    (hr : r < w.length) (hs : s < w.length) (hrs : w.rotate r = w.rotate s) : r = s := by
  have key : ∀ r s, r ≤ s → s < w.length → w.rotate r = w.rotate s → r = s := by
    intro r s hle hs hrs
    have h1 : (w.rotate r).rotate (s - r) = w.rotate r := by
      rw [List.rotate_rotate, Nat.add_sub_cancel' hle, hrs]
    have hp : IsPrimitive (w.rotate r) := (isPrimitive_rotate_iff r).mpr h
    have hdvd := (isPrimitive_iff_rotate hp.ne_nil).mp hp _ h1
    rw [List.length_rotate] at hdvd
    have : s - r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total r s with hle | hle
  · exact key r s hle hs hrs
  · exact (key s r hle hr hrs.symm).symm

theorem exists_primitive_root {w : List α} (hw : w ≠ []) :
    ∃ (ν : List α) (e : ℕ), IsPrimitive ν ∧ power ν e = w := by
  classical
  have hP : ∃ d, ∃ (ν : List α) (e : ℕ), ν.length = d ∧ power ν e = w := ⟨_, w, 1, rfl, power_one w⟩
  obtain ⟨ν, e, hlen, hpow⟩ := Nat.find_spec hP
  refine ⟨ν, e, ?_, hpow⟩
  intro μ f hf hμ
  have hν : 0 < ν.length := by
    rcases Nat.eq_zero_or_pos ν.length with h0 | h0
    · exact absurd (by rw [← hpow, List.length_eq_zero_iff.mp h0, nil_power]) hw
    · exact h0
  have hlμ : ν.length = f * μ.length := by rw [← hμ, length_power]
  have hμlt : μ.length < Nat.find hP := by
    rw [← hlen, hlμ]
    have : 0 < μ.length := by
      rcases Nat.eq_zero_or_pos μ.length with h0 | h0
      · rw [h0, mul_zero] at hlμ; omega
      · exact h0
    nlinarith
  exact Nat.find_min hP hμlt ⟨μ, f * e, rfl, by rw [← power_mul, hμ, hpow]⟩

/-- Primitive roots are unique: equal powers of primitive words have equal bases. -/
theorem eq_of_power_eq_power {ν μ : List α} {e f : ℕ} (hν : IsPrimitive ν) (hμ : IsPrimitive μ)
    (he : 0 < e) (h : power ν e = power μ f) : ν = μ := by
  set w := power ν e with hw_def
  have hνpos : 0 < ν.length := List.length_pos_iff.mpr hν.ne_nil
  have hμpos : 0 < μ.length := List.length_pos_iff.mpr hμ.ne_nil
  have hwlen : w.length = e * ν.length := length_power ν e
  have hwpos : 0 < w.length := by rw [hwlen]; exact Nat.mul_pos he hνpos
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, power_zero] at h; rw [h] at hwpos; simp at hwpos
    · exact h0
  have hp : w.rotate ν.length = w := rotate_power ν e
  have hq : w.rotate μ.length = w := by rw [h]; exact rotate_power μ f
  have hgr := rotate_gcd_of_rotate_eq hp hq
  set g := Nat.gcd ν.length μ.length with hg_def
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hνpos
  have hgν : g ∣ ν.length := Nat.gcd_dvd_left _ _
  have hgμ : g ∣ μ.length := Nat.gcd_dvd_right _ _
  have hgw : g ∣ w.length := by rw [hwlen]; exact Dvd.dvd.mul_left hgν e
  have hwpow := eq_power_of_rotate_eq (w.length / g) w (Nat.mul_div_cancel' hgw).symm hgr
  set u := w.take g with hu_def
  have hglen : g ≤ w.length := Nat.le_of_dvd hwpos hgw
  have hulen : u.length = g := by simp [u, hglen]
  -- every primitive word whose power is `w` equals `u`
  have key : ∀ (ρ : List α) (t : ℕ), IsPrimitive ρ → 0 < t → power ρ t = w → g ∣ ρ.length →
      ρ = u := by
    intro ρ t hρ ht hρw hgρ
    have hρpos : 0 < ρ.length := List.length_pos_iff.mpr hρ.ne_nil
    have h1 : w.take ρ.length = ρ := by
      rw [← hρw]
      have := take_power ρ 1 t ht
      rwa [one_mul, power_one] at this
    have hρle : ρ.length / g ≤ w.length / g := by
      apply Nat.div_le_div_right
      rw [← hρw, length_power]; exact Nat.le_mul_of_pos_left _ ht
    have h2 : w.take ρ.length = power u (ρ.length / g) := by
      conv_lhs => rw [hwpow]
      have := take_power u (ρ.length / g) (w.length / g) hρle
      rw [hulen, Nat.div_mul_cancel hgρ] at this
      exact this
    have hρu : ρ = power u (ρ.length / g) := h1.symm.trans h2
    have hlt : ρ.length / g < 2 := by
      by_contra hge
      exact hρ u _ (not_lt.mp hge) hρu.symm
    have hge : 1 ≤ ρ.length / g := Nat.div_pos (Nat.le_of_dvd hρpos hgρ) hg0
    have h1' : ρ.length / g = 1 := by omega
    rw [h1', power_one] at hρu
    exact hρu
  rw [key ν e hν he rfl hgν, key μ f hμ hf h.symm hgμ]


theorem isPrimitive_singleton (a : α) : IsPrimitive [a] := by
  intro ν d hd h
  have := congrArg List.length h
  rw [length_power, List.length_singleton] at this
  rcases Nat.eq_zero_or_pos ν.length with h0 | h0
  · rw [h0, mul_zero] at this; omega
  · nlinarith

theorem replicate_eq_power (n : ℕ) (a : α) : List.replicate n a = power [a] n := by
  simp [power]

theorem isPrimitive_replicate_iff (n : ℕ) (a : α) : IsPrimitive (List.replicate n a) ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 0 := by omega
      subst this
      exact h.ne_nil rfl
    · exact h [a] n h2 (replicate_eq_power n a).symm
  · rintro rfl
    exact isPrimitive_singleton a

/-! ## Primitive words up to rotation -/

/-- A word up to rotation, an element of Mathlib's `Cycle`, is primitive when its
words are; primitivity does not depend on the rotation. -/
def IsPrimitiveCycle (c : Cycle α) : Prop :=
  Quotient.liftOn' c IsPrimitive fun _ _ h => propext (isPrimitive_iff_of_isRotated h)

@[simp] theorem isPrimitiveCycle_coe (w : List α) :
    IsPrimitiveCycle (w : Cycle α) ↔ IsPrimitive w := Iff.rfl

theorem coe_out (c : Cycle α) : ((Quotient.out c : List α) : Cycle α) = c :=
  Quotient.out_eq c

theorem exists_coe (c : Cycle α) : ∃ l : List α, (l : Cycle α) = c := ⟨_, coe_out c⟩

theorem coe_out_rotate (c : Cycle α) (r : ℕ) :
    (((Quotient.out c).rotate r : List α) : Cycle α) = c := by
  rw [Cycle.coe_eq_coe.mpr (List.IsRotated.forall _ r)]
  exact coe_out c

theorem isPrimitiveCycle_iff_out (c : Cycle α) :
    IsPrimitiveCycle c ↔ IsPrimitive (Quotient.out c : List α) := by
  conv_lhs => rw [← coe_out c]
  exact isPrimitiveCycle_coe _

theorem length_out (c : Cycle α) : (Quotient.out c : List α).length = c.length := by
  conv_rhs => rw [← coe_out c]
  rfl

/-- A primitive cycle is not empty. -/
theorem IsPrimitiveCycle.length_pos {c : Cycle α} (hc : IsPrimitiveCycle c) :
    0 < c.length := by
  rw [← length_out]
  exact List.length_pos_iff.mpr ((isPrimitiveCycle_iff_out c).mp hc).ne_nil

/-- The chosen word of a primitive cycle, rotated, is primitive. -/
theorem isPrimitive_out_rotate {c : Cycle α} (hc : IsPrimitiveCycle c) (r : ℕ) :
    IsPrimitive ((Quotient.out c : List α).rotate r) :=
  (isPrimitive_rotate_iff r).mpr ((isPrimitiveCycle_iff_out c).mp hc)

/-- Orbit counting: when a property `Q` of words up to rotation fixes their length to
`d > 0`, the primitive words with `Q` are `d` times as many as the primitive words up to
rotation with `Q`, since a primitive word of length `d` has `d` distinct rotations. -/
theorem card_primitive_words (Q : Cycle α → Prop) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ c, Q c → c.length = d) :
    Nat.card {w : List α // IsPrimitive w ∧ Q (w : Cycle α)} =
      Nat.card {c : Cycle α // IsPrimitiveCycle c ∧ Q c} * d := by
  have hmem : ∀ p : {c : Cycle α // IsPrimitiveCycle c ∧ Q c} × Fin d,
      IsPrimitive ((Quotient.out p.1.1 : List α).rotate p.2) ∧
        Q (((Quotient.out p.1.1 : List α).rotate p.2 : List α) : Cycle α) := by
    rintro ⟨⟨c, hc, hQc⟩, r⟩
    refine ⟨isPrimitive_out_rotate hc _, ?_⟩
    rw [coe_out_rotate]
    exact hQc
  let f : {c : Cycle α // IsPrimitiveCycle c ∧ Q c} × Fin d →
      {w : List α // IsPrimitive w ∧ Q (w : Cycle α)} := fun p => ⟨_, hmem p⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨c, hc, hQc⟩, r⟩ ⟨⟨c', hc', hQc'⟩, r'⟩ h
    have h' : (Quotient.out c : List α).rotate r = (Quotient.out c' : List α).rotate r' :=
      congrArg Subtype.val h
    have hcc : c = c' := by
      rw [← coe_out_rotate c r, ← coe_out_rotate c' r', h']
    subst hcc
    have hlen : (Quotient.out c : List α).length = d := by rw [length_out]; exact hQ c hQc
    have hrr : (r : ℕ) = r' :=
      ((isPrimitiveCycle_iff_out c).mp hc).rotate_inj (by rw [hlen]; exact r.2)
        (by rw [hlen]; exact r'.2) h'
    rw [Fin.ext hrr]
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw, hQw⟩
    set c : Cycle α := (w : Cycle α) with hc_def
    have hrot : (Quotient.out c : List α) ~r w := Cycle.coe_eq_coe.mp (coe_out c)
    obtain ⟨n, -, hn⟩ := List.isRotated_iff_mod.mp hrot
    have hlen : (Quotient.out c : List α).length = d := by rw [length_out]; exact hQ c hQw
    refine ⟨(⟨c, hw, hQw⟩, ⟨n % d, Nat.mod_lt _ hd⟩), ?_⟩
    apply Subtype.ext
    change (Quotient.out c : List α).rotate (n % d) = w
    rw [← hlen, List.rotate_mod, hn]
  rw [← Nat.card_fin d, ← Nat.card_prod]
  · exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

instance finite_words_length [Finite α] (P : List α → Prop) (d : ℕ) :
    Finite {w : List α // P w ∧ w.length = d} := by
  have hs : ({w : List α | P w ∧ w.length = d} : Set (List α)).Finite :=
    (List.finite_length_eq α d).subset fun _ hw => hw.2
  exact hs.to_subtype

/-- Every nonempty word is, in exactly one way, a power of a primitive word: the words of
length `n > 0` are in bijection with the primitive words of the lengths dividing `n`. -/
theorem card_words_eq_sum [Fintype α] {n : ℕ} (hn : 0 < n) :
    Fintype.card α ^ n =
      ∑ d ∈ n.divisors, Nat.card {ν : List α // IsPrimitive ν ∧ ν.length = d} := by
  classical
  have hlen : ∀ p : (Σ d : n.divisors, {ν : List α // IsPrimitive ν ∧ ν.length = d}),
      (power p.2.1 (n / p.1)).length = n := by
    intro p
    rw [length_power, p.2.2.2]
    exact Nat.div_mul_cancel (Nat.mem_divisors.mp p.1.2).1
  let g : (Σ d : n.divisors, {ν : List α // IsPrimitive ν ∧ ν.length = d}) →
      List.Vector α n := fun p => ⟨_, hlen p⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨d, hd⟩, ν, hν, hνd⟩ ⟨⟨d', hd'⟩, ν', hν', hνd'⟩ h
    have h' : power ν (n / d) = power ν' (n / d') := congrArg Subtype.val h
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) hdpos
    have hνν : ν = ν' := eq_of_power_eq_power hν hν' hnd h'
    subst hνν
    have hdd : d = d' := hνd.symm.trans hνd'
    subst hdd
    rfl
  have hsurj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    have hne : w ≠ [] := by rintro rfl; simp at hw; omega
    obtain ⟨ν, e, hν, hνw⟩ := exists_primitive_root hne
    have hn' : n = e * ν.length := by rw [← hw, ← hνw, length_power]
    have hνpos : 0 < ν.length := List.length_pos_iff.mpr hν.ne_nil
    have hdmem : ν.length ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨⟨e, by rw [hn', Nat.mul_comm]⟩, by omega⟩
    refine ⟨⟨⟨ν.length, hdmem⟩, ν, hν, rfl⟩, ?_⟩
    apply Subtype.ext
    change power ν (n / ν.length) = w
    rw [hn', Nat.mul_div_cancel _ hνpos, hνw]
  have h1 : Nat.card (List.Vector α n) = Fintype.card α ^ n := by
    rw [Nat.card_eq_fintype_card]
    exact card_vector n
  rw [← h1, ← Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩), Nat.card_sigma]
  exact Finset.sum_coe_sort n.divisors
    (fun d => Nat.card {ν : List α // IsPrimitive ν ∧ ν.length = d})

/-- `M_k(n)`: the number of primitive words of length `n` over `k` letters, up to rotation. -/
noncomputable def cycleCount (k n : ℕ) : ℕ :=
  Nat.card {c : Cycle (Fin k) // IsPrimitiveCycle c ∧ c.length = n}

theorem card_primitive_length (k : ℕ) {d : ℕ} (hd : 0 < d) :
    Nat.card {ν : List (Fin k) // IsPrimitive ν ∧ ν.length = d} = cycleCount k d * d :=
  card_primitive_words (fun c : Cycle (Fin k) => c.length = d) hd (fun _ h => h)

/-- `k ^ n = ∑_{d ∣ n} d M_k(d)`. -/
theorem sum_divisors_mul_cycleCount (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * cycleCount k d = k ^ n := by
  have h := card_words_eq_sum (α := Fin k) hn
  rw [Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [card_primitive_length k (Nat.pos_of_mem_divisors hd), Nat.mul_comm]

theorem cycleCount_zero (k : ℕ) : cycleCount k 0 = 0 := by
  rw [cycleCount, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨c, hc, hl⟩ => ?_⟩
  induction c using Quotient.inductionOn with
  | h w =>
    have hw : w = [] := List.length_eq_zero_iff.mp hl
    exact (isPrimitiveCycle_coe w).mp hc |>.ne_nil hw

theorem mul_cycleCount_le (k n : ℕ) : n * cycleCount k n ≤ k ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_divisors_mul_cycleCount k hn]
  exact Finset.single_le_sum (f := fun d => d * cycleCount k d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

/-- `k ^ n - n k ^ (n / 2) ≤ n M_k(n)`, in the form without subtraction. -/
theorem pow_le_mul_cycleCount_add (k : ℕ) {n : ℕ} (hn : 0 < n) :
    k ^ n ≤ n * cycleCount k n + n * k ^ (n / 2) := by
  classical
  rw [← sum_divisors_mul_cycleCount k hn, ← Nat.insert_self_properDivisors hn.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors]
  apply Nat.add_le_add_left
  calc ∑ d ∈ n.properDivisors, d * cycleCount k d
      ≤ ∑ _d ∈ n.properDivisors, k ^ (n / 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdn := Nat.mem_properDivisors.mp hd
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn.1 hn
        have hd2 : d ≤ n / 2 := by
          obtain ⟨e, he⟩ := hdn.1
          have he2 : 2 ≤ e := by
            by_contra h
            interval_cases e <;> simp_all
          rw [Nat.le_div_iff_mul_le (by norm_num), he]
          exact Nat.mul_le_mul_left d he2
        refine (mul_cycleCount_le k d).trans ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [zero_pow hd0.ne']; exact Nat.zero_le _
        · exact Nat.pow_le_pow_right hk hd2
    _ = n.properDivisors.card * k ^ (n / 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * k ^ (n / 2) := by
        apply Nat.mul_le_mul_right
        calc n.properDivisors.card ≤ (Finset.range n).card :=
              Finset.card_le_card fun d hd => Finset.mem_range.mpr (Nat.mem_properDivisors.mp hd).2
          _ = n := Finset.card_range n


theorem cycleCount_le_pow (k n : ℕ) : cycleCount k n ≤ k ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cycleCount_zero]; exact Nat.zero_le _
  · exact (Nat.le_mul_of_pos_left _ hn).trans (mul_cycleCount_le k n)

instance finite_cycles_length [Finite α] (P : Cycle α → Prop) (n : ℕ) :
    Finite {c : Cycle α // P c ∧ c.length = n} := by
  have : Finite {l : List α | l.length = n} := (List.finite_length_eq α n).to_subtype
  refine Finite.of_injective (fun c : {c : Cycle α // P c ∧ c.length = n} =>
    (⟨Quotient.out c.1, by rw [Set.mem_ofPred_eq, length_out]; exact c.2.2⟩ :
      {l : List α | l.length = n})) ?_
  intro c c' h
  exact Subtype.ext (Quotient.out_inj.mp (congrArg Subtype.val h))

/-! ## Two letters -/

theorem length_eq_count_add_count (l : List (Fin 2)) : l.length = l.count 0 + l.count 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    fin_cases a <;> simp [ih] <;> omega

theorem cycle_length_eq_count_add_count (c : Cycle (Fin 2)) :
    c.length = c.toMultiset.count 0 + c.toMultiset.count 1 := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.length_coe, Cycle.coe_toMultiset, Multiset.coe_count, Multiset.coe_count]
  exact length_eq_count_add_count l

/-- `L(i, j)`: the number of primitive words with `i` letters `0` and `j` letters `1`,
over the two letters of `Fin 2`, up to rotation. -/
noncomputable def binaryCycleCount (i j : ℕ) : ℕ :=
  Nat.card {c : Cycle (Fin 2) //
    IsPrimitiveCycle c ∧ (c.toMultiset.count 0 = i ∧ c.toMultiset.count 1 = j)}

instance finite_binary (P : Cycle (Fin 2) → Prop) (i j : ℕ) :
    Finite {c : Cycle (Fin 2) // P c ∧ (c.toMultiset.count 0 = i ∧ c.toMultiset.count 1 = j)} :=
  Finite.of_injective (fun c => (⟨c.1, c.2.1, by
      rw [cycle_length_eq_count_add_count, c.2.2.1, c.2.2.2]⟩ :
      {c : Cycle (Fin 2) // P c ∧ c.length = i + j}))
    (by intro a b h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)

theorem binaryCycleCount_le_cycleCount (i j : ℕ) :
    binaryCycleCount i j ≤ cycleCount 2 (i + j) :=
  Nat.card_le_card_of_injective (fun c => ⟨c.1, c.2.1, by
      rw [cycle_length_eq_count_add_count, c.2.2.1, c.2.2.2]⟩)
    (by intro a b h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)

theorem binaryCycleCount_le_pow (i j : ℕ) : binaryCycleCount i j ≤ 2 ^ (i + j) :=
  (binaryCycleCount_le_cycleCount i j).trans (cycleCount_le_pow 2 (i + j))

theorem binaryCycleCount_zero_zero : binaryCycleCount 0 0 = 0 :=
  Nat.eq_zero_of_le_zero ((binaryCycleCount_le_cycleCount 0 0).trans (by rw [cycleCount_zero]))

/-- The words of one letter: `L(i, 0)` is `1` for `i = 1` and `0` otherwise. -/
theorem binaryCycleCount_left (i : ℕ) : binaryCycleCount i 0 = if i = 1 then 1 else 0 := by
  have key : ∀ c : Cycle (Fin 2), c.toMultiset.count 1 = 0 →
      c = ((List.replicate c.length (0 : Fin 2) : List (Fin 2)) : Cycle (Fin 2)) := by
    intro c hc
    obtain ⟨l, rfl⟩ := exists_coe c
    rw [Cycle.coe_toMultiset, Multiset.coe_count] at hc
    rw [Cycle.length_coe]
    congr 1
    refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
    have h1 : b ≠ 1 := by
      rintro rfl
      exact (List.count_pos_iff.mpr hb).ne' hc
    fin_cases b
    · rfl
    · exact absurd rfl h1
  split_ifs with hi
  · subst hi
    rw [binaryCycleCount, Nat.card_eq_one_iff_exists]
    refine ⟨⟨(([0] : List (Fin 2)) : Cycle (Fin 2)),
      (isPrimitiveCycle_coe _).mpr (isPrimitive_singleton 0), rfl, rfl⟩, ?_⟩
    rintro ⟨c, hc, h0, h1⟩
    apply Subtype.ext
    change c = (([0] : List (Fin 2)) : Cycle (Fin 2))
    calc c = _ := key c h1
      _ = _ := by rw [cycle_length_eq_count_add_count, h0, h1]; rfl
  · rw [binaryCycleCount, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨c, hc, h0, h1⟩ => ?_⟩
    rw [key c h1, isPrimitiveCycle_coe, isPrimitive_replicate_iff,
      cycle_length_eq_count_add_count, h0, h1] at hc
    exact hi (by omega)

/-- `L(0, j)` is `1` for `j = 1` and `0` otherwise. -/
theorem binaryCycleCount_right (j : ℕ) : binaryCycleCount 0 j = if j = 1 then 1 else 0 := by
  have key : ∀ c : Cycle (Fin 2), c.toMultiset.count 0 = 0 →
      c = ((List.replicate c.length (1 : Fin 2) : List (Fin 2)) : Cycle (Fin 2)) := by
    intro c hc
    obtain ⟨l, rfl⟩ := exists_coe c
    rw [Cycle.coe_toMultiset, Multiset.coe_count] at hc
    rw [Cycle.length_coe]
    congr 1
    refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
    have h1 : b ≠ 0 := by
      rintro rfl
      exact (List.count_pos_iff.mpr hb).ne' hc
    fin_cases b
    · exact absurd rfl h1
    · rfl
  split_ifs with hj
  · subst hj
    rw [binaryCycleCount, Nat.card_eq_one_iff_exists]
    refine ⟨⟨(([1] : List (Fin 2)) : Cycle (Fin 2)),
      (isPrimitiveCycle_coe _).mpr (isPrimitive_singleton 1), rfl, rfl⟩, ?_⟩
    rintro ⟨c, hc, h0, h1⟩
    apply Subtype.ext
    change c = (([1] : List (Fin 2)) : Cycle (Fin 2))
    calc c = _ := key c h0
      _ = _ := by rw [cycle_length_eq_count_add_count, h0, h1]; rfl
  · rw [binaryCycleCount, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨c, hc, h0, h1⟩ => ?_⟩
    rw [key c h0, isPrimitiveCycle_coe, isPrimitive_replicate_iff,
      cycle_length_eq_count_add_count, h0, h1] at hc
    exact hj (by omega)

/-- At most `C(n, j)` words of length `n` over two letters have `j` letters `1`. -/
theorem card_binary_words_le (n j : ℕ) :
    Nat.card {w : List (Fin 2) // w.count 1 = j ∧ w.length = n} ≤ n.choose j := by
  classical
  have hcard : Nat.card {s : Finset (Fin n) // s.card = j} = n.choose j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  rw [← hcard]
  have hofFn : ∀ w : List (Fin 2), w.length = n →
      List.ofFn (fun t : Fin n => w.getD t 0) = w := by
    intro w hw
    apply List.ext_getElem (by simp [hw])
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  refine Nat.card_le_card_of_injective
    (fun w => ⟨Finset.univ.filter (fun t : Fin n => w.1.getD t 0 = 1), ?_⟩) ?_
  · have := List.count_ofFn (fun t : Fin n => w.1.getD t 0) 1
    rw [hofFn w.1 w.2.2, w.2.1] at this
    exact this.symm
  · rintro ⟨w, hc, hw⟩ ⟨w', hc', hw'⟩ h
    have h' := congrArg Subtype.val h
    simp only at h'
    apply Subtype.ext
    simp only
    rw [← hofFn w hw, ← hofFn w' hw']
    congr 1
    funext t
    have ht := congrArg (fun s : Finset (Fin n) => t ∈ s) h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at ht
    generalize w.getD t 0 = x at ht
    generalize w'.getD t 0 = y at ht
    fin_cases x <;> fin_cases y <;> simp_all

/-- `(i + j) L(i, j) ≤ C(i + j, i)`. -/
theorem mul_binaryCycleCount_le_choose (i j : ℕ) :
    (i + j) * binaryCycleCount i j ≤ (i + j).choose i := by
  rcases Nat.eq_zero_or_pos (i + j) with h0 | hpos
  · rw [h0, zero_mul]; exact Nat.zero_le _
  have horbit := card_primitive_words
    (fun c : Cycle (Fin 2) => c.toMultiset.count 0 = i ∧ c.toMultiset.count 1 = j) hpos
    (fun c hc => by rw [cycle_length_eq_count_add_count, hc.1, hc.2])
  rw [Nat.mul_comm, binaryCycleCount, ← horbit, Nat.choose_symm_add]
  have hmem : ∀ w : {w : List (Fin 2) // IsPrimitive w ∧
      ((w : Cycle (Fin 2)).toMultiset.count 0 = i ∧ (w : Cycle (Fin 2)).toMultiset.count 1 = j)},
      w.1.count 1 = j ∧ w.1.length = i + j := by
    intro w
    have h0 := w.2.2.1
    have h1 := w.2.2.2
    rw [Cycle.coe_toMultiset, Multiset.coe_count] at h0 h1
    exact ⟨h1, by rw [length_eq_count_add_count, h0, h1]⟩
  refine le_trans (Nat.card_le_card_of_injective (fun w => ⟨w.1, hmem w⟩) ?_)
    (card_binary_words_le (i + j) j)
  intro a b h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- `C(n, i) ≤ n C(n - 2, i - 1)` for `1 ≤ i ≤ n - 1`, since `i (n - i) ≥ n - 1`. -/
theorem choose_le_mul_choose (n i : ℕ) (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    n.choose i ≤ n * (n - 2).choose (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hl : l ≤ m := by omega
  have e1 := Nat.add_one_mul_choose_eq (m + 1) l
  have e2 := Nat.choose_mul_succ_eq m l
  -- e1 : (m + 1 + 1) * (m + 1).choose l = (m + 1 + 1).choose (l + 1) * (l + 1)
  -- e2 : m.choose l * (m + 1) = (m + 1).choose l * (m + 1 - l)
  have hkey : (m + 2).choose (l + 1) * ((l + 1) * (m + 1 - l)) =
      (m + 2) * m.choose l * (m + 1) := by
    calc (m + 2).choose (l + 1) * ((l + 1) * (m + 1 - l))
        = ((m + 2).choose (l + 1) * (l + 1)) * (m + 1 - l) := by ring
      _ = (m + 2) * ((m + 1).choose l * (m + 1 - l)) := by rw [← e1]; ring
      _ = (m + 2) * m.choose l * (m + 1) := by rw [← e2]; ring
  have hge : m + 1 ≤ (l + 1) * (m + 1 - l) := by
    obtain ⟨t, rfl⟩ : ∃ t, m = l + t := ⟨m - l, by omega⟩
    rw [show l + t + 1 - l = t + 1 by omega]
    nlinarith
  have : (m + 2).choose (l + 1) * (m + 1) ≤ (m + 2) * m.choose l * (m + 1) := by
    rw [← hkey]; exact Nat.mul_le_mul_left _ hge
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos m)

/-! ## Weights of words up to rotation -/

/-- The weight of a word up to rotation: the product of the weights of its letters. -/
def weight {R : Type*} [CommMonoid R] (w : α → R) (c : Cycle α) : R :=
  (c.toMultiset.map w).prod

theorem weight_coe {R : Type*} [CommMonoid R] (w : α → R) (l : List α) :
    weight w (l : Cycle α) = (l.map w).prod := by
  simp [weight]

theorem weight_const {R : Type*} [CommMonoid R] (t : R) (c : Cycle α) :
    weight (fun _ => t) c = t ^ c.length := by
  simp [weight, Multiset.map_const', Multiset.prod_replicate, Cycle.card_toMultiset]

theorem weight_binary {R : Type*} [CommMonoid R] (a b : R) (c : Cycle (Fin 2)) :
    weight ![a, b] c = a ^ c.toMultiset.count 0 * b ^ c.toMultiset.count 1 := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [weight_coe, Cycle.coe_toMultiset, Multiset.coe_count, Multiset.coe_count]
  induction l with
  | nil => simp
  | cons x l ih =>
    fin_cases x
    · simp [ih]
      rw [_root_.pow_succ', mul_assoc]
    · simp [ih]
      rw [_root_.pow_succ', mul_left_comm]

/-! ## Maps of letters

For the proof of Theorem 7.14 (ALG-106) and, through `IsPrimitive.of_map` in
`MeasurementWords.lean`, for Lemma A.17 (ALG-188). -/

/-- Mapping the letters of a word commutes with taking its powers. -/
theorem power_map {β : Type*} (f : α → β) (ν : List α) (d : ℕ) :
    power (ν.map f) d = (power ν d).map f := by
  simp [power, List.map_flatten, List.map_replicate]

/-- The product of the weights of the letters of `ν ^ d` is the power `d` of that of `ν`. -/
theorem prod_map_power {M : Type*} [Monoid M] (w : α → M) (ν : List α) (d : ℕ) :
    ((power ν d).map w).prod = (ν.map w).prod ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [power_succ, List.map_append, List.prod_append, ih, _root_.pow_succ']

/-- A word whose image under a map of its letters is primitive is primitive. -/
theorem IsPrimitive.of_map {β : Type*} (f : α → β) {l : List α} (h : IsPrimitive (l.map f)) :
    IsPrimitive l := fun ν d hd hν => h (ν.map f) d hd (by rw [power_map, hν])

/-- An injective map of letters keeps the words primitive, and only them. -/
theorem isPrimitive_map {β : Type*} {f : α → β} (hf : Function.Injective f) {l : List α} :
    IsPrimitive (l.map f) ↔ IsPrimitive l := by
  refine ⟨IsPrimitive.of_map f, fun h μ d hd hμd => ?_⟩
  have h1 : (power μ d).take (1 * μ.length) = power μ 1 := take_power μ 1 d (by omega)
  rw [hμd, one_mul, power_one, ← List.map_take] at h1
  refine h (l.take μ.length) d hd (List.map_injective_iff.mpr hf ?_)
  rw [← power_map, h1, hμd]

/-- An injective map of letters keeps the cycles primitive, and only them. -/
theorem isPrimitiveCycle_map {β : Type*} {f : α → β} (hf : Function.Injective f) (c : Cycle α) :
    IsPrimitiveCycle (c.map f) ↔ IsPrimitiveCycle c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.map_coe, isPrimitiveCycle_coe, isPrimitiveCycle_coe, isPrimitive_map hf]

/-- An injective map of letters sends distinct cycles to distinct cycles. -/
theorem cycleMap_injective {β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Cycle.map f) := by
  intro c c' h
  obtain ⟨l, rfl⟩ := exists_coe c
  obtain ⟨l', rfl⟩ := exists_coe c'
  rw [Cycle.map_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
  obtain ⟨r, hr⟩ := h
  rw [← List.map_rotate] at hr
  exact Cycle.coe_eq_coe.mpr ⟨r, List.map_injective_iff.mpr hf hr⟩

/-- The weight of the image of a cycle under a map of letters is the weight of the composite. -/
theorem weight_map {β M : Type*} [CommMonoid M] (f : α → β) (w : β → M) (c : Cycle α) :
    weight w (c.map f) = weight (w ∘ f) c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.map_coe, weight_coe, weight_coe, List.map_map]


/-! ## Primitive words up to rotation, by length and by letter counts -/

/-- The primitive words over `α` up to rotation. -/
abbrev PrimitiveCycle (α : Type*) := {c : Cycle α // IsPrimitiveCycle c}

/-- The primitive words up to rotation of length `n` over `k` letters are `M_k(n)` in number. -/
theorem natCard_length_fibre (k n : ℕ) :
    Nat.card ((fun c : PrimitiveCycle (Fin k) => c.1.length) ⁻¹' {n}) = cycleCount k n :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun c : Cycle (Fin k) => IsPrimitiveCycle c) (fun c => c.length = n))

instance finite_length_fibre (k n : ℕ) :
    Finite ((fun c : PrimitiveCycle (Fin k) => c.1.length) ⁻¹' {n}) :=
  Finite.of_equiv _ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun c : Cycle (Fin k) => IsPrimitiveCycle c) (fun c => c.length = n)).symm

/-- The numbers of letters `0` and `1` of a binary word up to rotation. -/
def letterCounts (c : Cycle (Fin 2)) : ℕ × ℕ := (c.toMultiset.count 0, c.toMultiset.count 1)

/-- The primitive binary words up to rotation with the letter counts `p`. -/
def letterCountsFibreEquiv (p : ℕ × ℕ) :
    ((fun c : PrimitiveCycle (Fin 2) => letterCounts c.1) ⁻¹' {p}) ≃
      {c : Cycle (Fin 2) // IsPrimitiveCycle c ∧
        (c.toMultiset.count 0 = p.1 ∧ c.toMultiset.count 1 = p.2)} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun c : Cycle (Fin 2) => IsPrimitiveCycle c)
    (fun c => letterCounts c = p)).trans
    (Equiv.subtypeEquivRight fun c => by simp [letterCounts, Prod.ext_iff])

/-- The primitive binary words up to rotation with `i` letters `0` and `j` letters `1` are
`L(i, j)` in number. -/
theorem natCard_letterCounts_fibre (p : ℕ × ℕ) :
    Nat.card ((fun c : PrimitiveCycle (Fin 2) => letterCounts c.1) ⁻¹' {p}) =
      binaryCycleCount p.1 p.2 :=
  Nat.card_congr (letterCountsFibreEquiv p)

instance finite_letterCounts_fibre (p : ℕ × ℕ) :
    Finite ((fun c : PrimitiveCycle (Fin 2) => letterCounts c.1) ⁻¹' {p}) :=
  Finite.of_equiv _ (letterCountsFibreEquiv p).symm

theorem weight_eq_letterCounts {R : Type*} [CommMonoid R] (a b : R) (c : Cycle (Fin 2)) :
    weight ![a, b] c = a ^ (letterCounts c).1 * b ^ (letterCounts c).2 :=
  weight_binary a b c

theorem primitiveCycle_singleton_ne :
    (⟨(([0] : List (Fin 2)) : Cycle (Fin 2)),
        (isPrimitiveCycle_coe _).mpr (isPrimitive_singleton 0)⟩ : PrimitiveCycle (Fin 2)) ≠
      ⟨(([1] : List (Fin 2)) : Cycle (Fin 2)),
        (isPrimitiveCycle_coe _).mpr (isPrimitive_singleton 1)⟩ := by
  intro h
  have h' := congrArg Subtype.val h
  simp only [Cycle.coe_eq_coe, List.isRotated_singleton_iff] at h'
  simp at h'


/-! ## Moreau's formula -/

section Moreau

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Moreau's necklace formula: `n M_k(n) = ∑_{d e = n} μ(d) k ^ e`, by Möbius inversion of
`k ^ n = ∑_{d ∣ n} d M_k(d)`. -/
theorem mul_cycleCount_eq_sum_moebius (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ((n * cycleCount k n : ℕ) : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * (k : ℤ) ^ x.2 :=
  ((sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => ((d * cycleCount k d : ℕ) : ℤ)) (g := fun n => (k : ℤ) ^ n)).mp
    (fun m hm => by exact_mod_cast sum_divisors_mul_cycleCount k hm) n hn).symm

/-- `M_2(6) = 9`: nine primitive binary words of length `6` up to rotation. -/
example : cycleCount 2 6 = 9 := by
  have h := mul_cycleCount_eq_sum_moebius 2 (n := 6) (by norm_num)
  have hd : Nat.divisorsAntidiagonal 6 = {(1, 6), (2, 3), (3, 2), (6, 1)} := by decide
  have h1 : μ 1 = 1 := moebius_apply_one
  have h2 : μ 2 = -1 := moebius_apply_prime Nat.prime_two
  have h3 : μ 3 = -1 := moebius_apply_prime Nat.prime_three
  have h6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, isMultiplicative_moebius.map_mul_of_coprime (by decide),
      h2, h3]
    norm_num
  rw [hd, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [h1, h2, h3, h6] at h
  push_cast at h
  omega

end Moreau

end Words
end Contraction
