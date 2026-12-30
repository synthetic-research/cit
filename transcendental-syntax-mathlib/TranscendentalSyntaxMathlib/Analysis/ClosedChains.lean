import TranscendentalSyntaxMathlib.Analysis.PrimitiveWords
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Algebra.Rat

/-!
# Closed chains as rotations of powers of primitive cycles

Paper II (Algebra) at main 2edd31c72, Section 7.3, for Theorem 7.14 (*Graph execution and
measurement*, ALG-106): the closed walks through a cut, grouped by the alternating 1-circuits they
wind around. For a relation `R` on letters, a closed chain of `R` of length `m`
(`Words.ClosedChain`) is a word of length `m` that is a chain of `R` around its cycle: each letter
is related to the next, and the last to the first.
- The chains of `R` around a word and around its powers are the same (`Words.chain_power`).
- A closed chain of length `m > 0` is, in exactly one way, the power `m / d` of the rotation by
  `r < d` of the chosen word of a primitive cycle of `R` of length `d` dividing `m`
  (`Words.ChainCycle`, `Words.closedChainOf`, `Words.bijective_closedChainOf`).
- So a sum over the closed chains of length `m` is a sum over these pairs of a cycle and a
  rotation (`Words.finsum_closedChain`), and for the products of the weights of the letters,
  `∑_l ω(l) = ∑_c |c| ω(c)^(m / |c|)` (`Words.finsum_closedChain_prod`), the weighted form of
  `Words.card_words_eq_sum`.
- An injective map of letters keeps primitivity (`Words.isPrimitive_map`,
  `Words.isPrimitiveCycle_map`) and distinct cycles distinct (`Words.cycleMap_injective`), and
  the weight of an image is the weight of the composite (`Words.weight_map`).
- For letters weighted by formal power series without constant coefficient, the weight of a
  cycle `c` is divisible by `X^|c|` (`Words.X_pow_length_dvd_weight`), so in degree `N` only the
  cycles of length at most `N` count, and the sum over `m < N` of the coefficients of degree `N`
  of the weights of the closed chains of length `m + 1`, divided by `m + 1`, is the sum over the
  primitive cycles `c` of `R` of the coefficients of degree `N` of
  `∑_{k < N} ω(c)^(k + 1)/(k + 1)` (`Words.sum_range_finsum_closedChain`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Analysis/PrimitiveWords.lean`:
`Words.power`, `Words.power_zero`, `Words.power_one`, `Words.power_succ`, `Words.length_power`,
`Words.take_power`, `Words.IsPrimitive`, `Words.IsPrimitive.ne_nil`,
`Words.isPrimitive_rotate_iff`, `Words.IsPrimitive.rotate_inj`, `Words.exists_primitive_root`,
`Words.eq_of_power_eq_power`, `Words.IsPrimitiveCycle`, `Words.isPrimitiveCycle_coe`,
`Words.coe_out`, `Words.exists_coe`, `Words.coe_out_rotate`, `Words.isPrimitiveCycle_iff_out`,
`Words.length_out`, `Words.weight` and `Words.weight_coe`. No declaration of the core is used.
-/

namespace Contraction
namespace Words

variable {α : Type*}

/-! ## Powers, maps and weights of words -/

/-- The powers of the empty word are empty. -/
theorem power_nil (d : ℕ) : power ([] : List α) d = [] := by
  simp [power]

/-- Mapping the letters of a power is taking the power of the mapped word. -/
theorem map_power {β : Type*} (f : α → β) (ν : List α) (d : ℕ) :
    (power ν d).map f = power (ν.map f) d := by
  simp [power, List.map_flatten, List.map_replicate]

/-- The product of the weights of the letters of `ν ^ d` is the power `d` of that of `ν`. -/
theorem prod_map_power {M : Type*} [CommMonoid M] (w : α → M) (ν : List α) (d : ℕ) :
    ((power ν d).map w).prod = (ν.map w).prod ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [power_succ, List.map_append, List.prod_append, ih, pow_succ']

/-- A rotation keeps the product of the weights of the letters. -/
theorem prod_map_rotate {M : Type*} [CommMonoid M] (w : α → M) (l : List α) (r : ℕ) :
    ((l.rotate r).map w).prod = (l.map w).prod :=
  ((List.rotate_perm l r).map w).prod_eq

/-- An injective map of letters keeps the words primitive, and only them. -/
theorem isPrimitive_map {β : Type*} {f : α → β} (hf : Function.Injective f) {l : List α} :
    IsPrimitive (l.map f) ↔ IsPrimitive l := by
  constructor
  · intro h ν d hd hνd
    exact h (ν.map f) d hd (by rw [← map_power, hνd])
  · intro h μ d hd hμd
    have h1 : (power μ d).take (1 * μ.length) = power μ 1 := take_power μ 1 d (by omega)
    rw [hμd, one_mul, power_one, ← List.map_take] at h1
    refine h (l.take μ.length) d hd (List.map_injective_iff.mpr hf ?_)
    rw [map_power, h1, hμd]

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

/-! ## Chains around powers -/

/-- Around a word beginning with `a`, the chain of `R` is the chain of the word followed by `a`. -/
private theorem chain_coe_cons_iff (R : α → α → Prop) (a : α) (l : List α) :
    Cycle.Chain R ((a :: l : List α) : Cycle α) ↔ List.IsChain R ((a :: l) ++ [a]) := by
  rw [Cycle.chain_coe_cons, List.cons_append]

/-- A power of a word beginning with `a`, followed by `a`, is a chain of `R` exactly when the word
followed by `a` is one. -/
private theorem isChain_power_append (R : α → α → Prop) (a : α) (t : List α) :
    ∀ d, List.IsChain R (power (a :: t) (d + 1) ++ [a]) ↔ List.IsChain R ((a :: t) ++ [a])
  | 0 => by rw [power_one]
  | d + 1 => by
    have hQ : (power (a :: t) (d + 1) ++ [a]).head? = some a := by simp [power_succ]
    rw [power_succ, List.append_assoc, List.isChain_append, isChain_power_append R a t d, hQ,
      List.isChain_append (l₂ := [a])]
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
      List.isChain_singleton, true_and]
    tauto

/-- **Chains around powers**: for `d ≠ 0`, a word and its power `d` are chains of the same
relations around their cycles. -/
theorem chain_power {R : α → α → Prop} {ν : List α} {d : ℕ} (hd : d ≠ 0) :
    Cycle.Chain R (power ν d : Cycle α) ↔ Cycle.Chain R (ν : Cycle α) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rcases ν with _ | ⟨a, t⟩
  · rw [power_nil]
  · have h1 : power (a :: t) (d + 1) = a :: (t ++ power (a :: t) d) := by
      rw [power_succ, List.cons_append]
    rw [h1, chain_coe_cons_iff, ← h1, chain_coe_cons_iff, isChain_power_append]

/-! ## Closed chains -/

/-- The closed chains of `R` of length `m`: the words of length `m` that are chains of `R` around
their cycles, each letter related to the next and the last letter to the first. -/
abbrev ClosedChain (R : α → α → Prop) (m : ℕ) : Type _ :=
  {l : List α // l.length = m ∧ Cycle.Chain R (l : Cycle α)}

/-- The primitive cycles that are chains of `R`, of length dividing `m`. -/
abbrev ChainCycle (R : α → α → Prop) (m : ℕ) : Type _ :=
  {c : Cycle α // IsPrimitiveCycle c ∧ c.Chain R ∧ c.length ∣ m}

/-- A primitive cycle is not empty. -/
theorem length_pos_of_isPrimitiveCycle {c : Cycle α} (hc : IsPrimitiveCycle c) :
    0 < c.length := by
  rw [← length_out]
  exact List.length_pos_iff.mpr ((isPrimitiveCycle_iff_out c).mp hc).ne_nil

/-- For `m > 0`, the length of a primitive cycle dividing `m` goes into it at least once. -/
theorem div_length_pos {R : α → α → Prop} {m : ℕ} (hm : 0 < m) (c : ChainCycle R m) :
    0 < m / c.1.length :=
  Nat.div_pos (Nat.le_of_dvd hm c.2.2.2) (length_pos_of_isPrimitiveCycle c.2.1)

/-- The chosen word of a primitive cycle, rotated, is primitive. -/
theorem isPrimitive_out_rotate {c : Cycle α} (hc : IsPrimitiveCycle c) (r : ℕ) :
    IsPrimitive ((Quotient.out c : List α).rotate r) :=
  (isPrimitive_rotate_iff r).mpr ((isPrimitiveCycle_iff_out c).mp hc)

/-- The closed chain `(ν_c.rotate r) ^ (m / |c|)` of length `m`, for a primitive cycle `c` of `R`
of length dividing `m > 0`, its chosen word `ν_c` and `r < |c|`. -/
noncomputable def closedChainOf (R : α → α → Prop) {m : ℕ} (hm : 0 < m)
    (p : Σ c : ChainCycle R m, Fin c.1.length) : ClosedChain R m :=
  ⟨power ((Quotient.out p.1.1 : List α).rotate p.2) (m / p.1.1.length),
    by rw [length_power, List.length_rotate, length_out, Nat.div_mul_cancel p.1.2.2.2],
    by rw [chain_power (div_length_pos hm p.1).ne', coe_out_rotate]; exact p.1.2.2.1⟩

/-- **Closed chains**: for `m > 0`, every closed chain of `R` of length `m` is, in exactly one way,
the power `m / |c|` of the rotation by `r < |c|` of the chosen word of a primitive cycle `c` of `R`
of length dividing `m`. -/
theorem bijective_closedChainOf (R : α → α → Prop) {m : ℕ} (hm : 0 < m) :
    Function.Bijective (closedChainOf R hm) := by
  constructor
  · rintro ⟨c, r⟩ ⟨c', r'⟩ h
    have h' : power ((Quotient.out c.1 : List α).rotate r) (m / c.1.length) =
        power ((Quotient.out c'.1 : List α).rotate r') (m / c'.1.length) :=
      congrArg Subtype.val h
    have hνν := eq_of_power_eq_power (isPrimitive_out_rotate c.2.1 r)
      (isPrimitive_out_rotate c'.2.1 r') (div_length_pos hm c) h'
    have hcc : c = c' := Subtype.ext (by rw [← coe_out_rotate c.1 r, hνν, coe_out_rotate])
    subst hcc
    have hrr : (r : ℕ) = r' :=
      IsPrimitive.rotate_inj ((isPrimitiveCycle_iff_out c.1).mp c.2.1)
        (by rw [length_out]; exact r.2) (by rw [length_out]; exact r'.2) hνν
    rw [Fin.ext hrr]
  · rintro ⟨l, hl, hch⟩
    have hne : l ≠ [] := by
      rintro rfl
      rw [List.length_nil] at hl
      omega
    obtain ⟨ν, e, hν, rfl⟩ := exists_primitive_root hne
    have he : e ≠ 0 := by
      rintro rfl
      exact hne (power_zero ν)
    have hlen : (ν : Cycle α).length = ν.length := Cycle.length_coe ν
    have hνpos : 0 < ν.length := List.length_pos_iff.mpr hν.ne_nil
    have hcd : (ν : Cycle α).length ∣ m := by
      rw [hlen, ← hl, length_power]
      exact Dvd.intro_left e rfl
    let c : ChainCycle R m := ⟨(ν : Cycle α), (isPrimitiveCycle_coe ν).mpr hν,
      (chain_power he).mp hch, hcd⟩
    obtain ⟨r, hr⟩ : (Quotient.out (ν : Cycle α) : List α) ~r ν :=
      Cycle.coe_eq_coe.mp (coe_out (ν : Cycle α))
    have hrlt : r % c.1.length < c.1.length := Nat.mod_lt _ (by rw [hlen]; exact hνpos)
    refine ⟨⟨c, ⟨r % c.1.length, hrlt⟩⟩, Subtype.ext ?_⟩
    change power ((Quotient.out (ν : Cycle α) : List α).rotate (r % (ν : Cycle α).length))
      (m / (ν : Cycle α).length) = power ν e
    rw [← length_out, List.rotate_mod, hr, length_out, hlen, ← hl, length_power,
      Nat.mul_div_cancel _ hνpos]

/-- The closed chains of `R` of length `m` over finitely many letters are finitely many. -/
instance finite_closedChain [Finite α] (R : α → α → Prop) (m : ℕ) :
    Finite (ClosedChain R m) := by
  have hs : ({l : List α | l.length = m ∧ Cycle.Chain R (l : Cycle α)} : Set (List α)).Finite :=
    (List.finite_length_eq α m).subset fun _ hl => hl.1
  exact hs.to_subtype

/-- The primitive cycles of `R` of length dividing `m > 0` over finitely many letters are finitely
many. -/
theorem finite_chainCycle [Finite α] (R : α → α → Prop) {m : ℕ} (hm : 0 < m) :
    Finite (ChainCycle R m) := by
  have hs : ({c : Cycle α | IsPrimitiveCycle c ∧ c.Chain R ∧ c.length ∣ m} : Set (Cycle α)).Finite
    := by
    refine ((List.finite_length_le α m).image fun l : List α => (l : Cycle α)).subset ?_
    intro c hc
    obtain ⟨l, rfl⟩ := exists_coe c
    have hl : l.length ≤ m := by
      rw [← Cycle.length_coe]
      exact Nat.le_of_dvd hm hc.2.2
    exact ⟨l, hl, rfl⟩
  exact hs.to_subtype

/-- **Sums over closed chains**: for `m > 0`, over finitely many letters, a sum over the closed
chains of `R` of length `m` is the sum over the primitive cycles `c` of `R` of length dividing `m`
and the rotations `r < |c|` of the term of `(ν_c.rotate r) ^ (m / |c|)`. -/
theorem finsum_closedChain [Finite α] (R : α → α → Prop) {m : ℕ} (hm : 0 < m) {M : Type*}
    [AddCommMonoid M] (f : List α → M) :
    ∑ᶠ l : ClosedChain R m, f l.1 =
      ∑ᶠ c : ChainCycle R m, ∑ r : Fin c.1.length,
        f (power ((Quotient.out c.1 : List α).rotate r) (m / c.1.length)) := by
  have := finite_chainCycle R hm
  have := Fintype.ofFinite (ChainCycle R m)
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (bijective_closedChainOf R hm)),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rfl

/-- **Weighted closed chains**: for `m > 0`, over finitely many letters with weights `w`, the sum
of the products of the weights of the letters of the closed chains of `R` of length `m` is
`∑_c |c| ω(c)^(m / |c|)` over the primitive cycles `c` of `R` of length dividing `m`. -/
theorem finsum_closedChain_prod [Finite α] (R : α → α → Prop) {m : ℕ} (hm : 0 < m) {S : Type*}
    [CommSemiring S] (w : α → S) :
    ∑ᶠ l : ClosedChain R m, (l.1.map w).prod =
      ∑ᶠ c : ChainCycle R m, c.1.length • weight w c.1 ^ (m / c.1.length) := by
  rw [finsum_closedChain R hm fun l => (l.map w).prod]
  refine finsum_congr fun c => ?_
  have hc : ∀ r : Fin c.1.length,
      ((power ((Quotient.out c.1 : List α).rotate r) (m / c.1.length)).map w).prod =
        weight w c.1 ^ (m / c.1.length) := fun r => by
    rw [prod_map_power, prod_map_rotate, ← weight_coe, coe_out]
  rw [Finset.sum_congr rfl fun r _ => hc r, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-! ## Regrouping by cycles in a given degree -/

section Regrouping

open PowerSeries

variable {S : Type*} [CommRing S]

/-- The weight of a cycle whose letters have weights without constant coefficient is divisible
by `X` to the power of the length of the cycle. -/
theorem X_pow_length_dvd_weight (w : α → PowerSeries S) (hw : ∀ a, constantCoeff (w a) = 0)
    (c : Cycle α) : (X : PowerSeries S) ^ c.length ∣ weight w c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [weight_coe, Cycle.length_coe]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact mul_dvd_mul (X_dvd_iff.mpr (hw a)) ih

/-- A coefficient of a sum over a finite type is the sum of the coefficients. -/
private theorem coeff_finsum_of_finite {ι : Type*} [Finite ι] (f : ι → PowerSeries S) (N : ℕ) :
    coeff N (∑ᶠ i, f i) = ∑ᶠ i, coeff N (f i) := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]

variable [Algebra ℚ S]

/-- Reindexing by `m + 1 = (k + 1) L`: the terms `L x((m + 1) / L)/(m + 1)` for the `m < N` with
`L` dividing `m + 1` are the terms `x(k + 1)/(k + 1)` for the `k < N`, when `x j` vanishes for
`j L > N`. -/
private theorem sum_range_dvd {L : ℕ} (hL : 0 < L) (N : ℕ) (x : ℕ → S)
    (hx : ∀ j, N < j * L → x j = 0) :
    ∑ m ∈ Finset.range N, algebraMap ℚ S ((m : ℚ) + 1)⁻¹ *
        (if L ∣ m + 1 then L • x ((m + 1) / L) else 0) =
      ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ * x (k + 1) := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ k m : ℕ, m + 1 = (k + 1) * L →
      algebraMap ℚ S ((k : ℚ) + 1)⁻¹ * x (k + 1) =
        algebraMap ℚ S ((m : ℚ) + 1)⁻¹ * (if L ∣ m + 1 then L • x ((m + 1) / L) else 0) := by
    intro k m hm
    have h2 : ((m : ℚ) + 1) = ((k : ℚ) + 1) * L := by exact_mod_cast hm
    rw [hm, ite_eq_left (dvd_mul_left L (k + 1)), Nat.mul_div_cancel _ hL, nsmul_eq_mul,
      ← mul_assoc, h2, ← map_natCast (algebraMap ℚ S) L, ← map_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ hL', mul_one]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => (k + 1) * L - 1) ?_ ?_ ?_ fun k _ _ =>
    key k ((k + 1) * L - 1) (by have := Nat.mul_pos (by omega : 0 < k + 1) hL; omega)
  · intro k _ hk
    have h0 : 0 < (k + 1) * L := Nat.mul_pos (by omega) hL
    have hle : (k + 1) * L ≤ N := by
      by_contra hlt
      exact hk (by rw [hx (k + 1) (by omega), mul_zero])
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ _ _ k₂ _ _ h
    replace h : (k₁ + 1) * L - 1 = (k₂ + 1) * L - 1 := h
    have h₁ : 0 < (k₁ + 1) * L := Nat.mul_pos (by omega) hL
    have h₂ : 0 < (k₂ + 1) * L := Nat.mul_pos (by omega) hL
    have h' : (k₁ + 1) * L = (k₂ + 1) * L := by omega
    have := Nat.eq_of_mul_eq_mul_right hL h'
    omega
  · intro m hm hg
    have hdvd : L ∣ m + 1 := by
      by_contra hnd
      exact hg (by rw [ite_eq_right hnd, mul_zero])
    obtain ⟨j, hj⟩ := hdvd
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hj
      omega
    have hjm : j ≤ m + 1 := by
      rw [hj]
      exact le_mul_of_one_le_left (Nat.zero_le j) (by omega)
    have hj1 : j - 1 + 1 = j := by omega
    have hjL : (j - 1 + 1) * L = m + 1 := by
      rw [hj1, hj]
      ring
    refine ⟨j - 1, Finset.mem_range.mpr ?_,
      fun (h0 : algebraMap ℚ S (((j - 1 : ℕ) : ℚ) + 1)⁻¹ * x (j - 1 + 1) = 0) => hg ?_, ?_⟩
    · have := Finset.mem_range.mp hm
      omega
    · rwa [key (j - 1) m hjL.symm] at h0
    · omega

/-- **Regrouping closed chains by their cycles**: for letters with weights `w` in formal power
series without constant coefficient, the sum over `m < N` of the coefficients of degree `N` of
the weights of the closed chains of `R` of length `m + 1`, divided by `m + 1`, is the sum over the
primitive cycles `c` of `R` of the coefficients of degree `N` of
`∑_{k < N} ω(c)^(k + 1)/(k + 1)`. -/
theorem sum_range_finsum_closedChain [Finite α] (R : α → α → Prop) (w : α → PowerSeries S)
    (hw : ∀ a, constantCoeff (w a) = 0) (N : ℕ) :
    ∑ m ∈ Finset.range N, algebraMap ℚ S ((m : ℚ) + 1)⁻¹ *
        ∑ᶠ l : ClosedChain R (m + 1), coeff N (l.1.map w).prod =
      ∑ᶠ c : {c : Cycle α // IsPrimitiveCycle c ∧ c.Chain R},
        ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ *
          coeff N (weight w c.1 ^ (k + 1)) := by
  classical
  have hT : {c : Cycle α | c.length ≤ N}.Finite :=
    ((List.finite_length_le α N).image fun l : List α => (l : Cycle α)).subset fun c hc => by
      obtain ⟨l, rfl⟩ := exists_coe c
      exact ⟨l, by simpa using hc, rfl⟩
  have hxc : ∀ c : Cycle α, ∀ j, N < j * c.length → coeff N (weight w c ^ j) = 0 :=
    fun c j hj => by
      have hd : (X : PowerSeries S) ^ (c.length * j) ∣ weight w c ^ j := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (X_pow_length_dvd_weight w hw c) j
      exact X_pow_dvd_iff.mp hd N (by rw [mul_comm]; exact hj)
  have hR : ∑ᶠ c : {c : Cycle α // IsPrimitiveCycle c ∧ c.Chain R},
      ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ *
        coeff N (weight w c.1 ^ (k + 1)) =
      ∑ c ∈ hT.toFinset, if IsPrimitiveCycle c ∧ c.Chain R then
        ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ *
          coeff N (weight w c ^ (k + 1)) else 0 := by
    have hsupp : Function.support (fun c : {c : Cycle α // IsPrimitiveCycle c ∧ c.Chain R} =>
        ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ *
          coeff N (weight w c.1 ^ (k + 1))) ⊆
        ↑(hT.toFinset.subtype fun c => IsPrimitiveCycle c ∧ c.Chain R) := by
      intro c hc
      rw [Function.mem_support] at hc
      rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
      change c.1.length ≤ N
      by_contra hlen
      refine hc (Finset.sum_eq_zero fun k _ => ?_)
      rw [hxc c.1 (k + 1) (lt_of_lt_of_le (not_le.mp hlen)
        (le_mul_of_one_le_left (Nat.zero_le _) (by omega))), mul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_subtype_eq_sum_filter
      (fun c : Cycle α => ∑ k ∈ Finset.range N, algebraMap ℚ S ((k : ℚ) + 1)⁻¹ *
        coeff N (weight w c ^ (k + 1))), Finset.sum_filter]
  have hL : ∀ m ∈ Finset.range N, algebraMap ℚ S ((m : ℚ) + 1)⁻¹ *
      ∑ᶠ l : ClosedChain R (m + 1), coeff N (l.1.map w).prod =
      ∑ c ∈ hT.toFinset, algebraMap ℚ S ((m : ℚ) + 1)⁻¹ *
        if IsPrimitiveCycle c ∧ c.Chain R ∧ c.length ∣ m + 1 then
          coeff N (c.length • weight w c ^ ((m + 1) / c.length)) else 0 := by
    intro m hm
    have hm1 : 0 < m + 1 := by omega
    have := finite_chainCycle R hm1
    have hsupp : Function.support (fun c : ChainCycle R (m + 1) =>
        coeff N (c.1.length • weight w c.1 ^ ((m + 1) / c.1.length))) ⊆
        ↑(hT.toFinset.subtype fun c => IsPrimitiveCycle c ∧ c.Chain R ∧ c.length ∣ m + 1) := by
      intro c _
      rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
      change c.1.length ≤ N
      have := Finset.mem_range.mp hm
      have := Nat.le_of_dvd hm1 c.2.2.2
      omega
    rw [← coeff_finsum_of_finite, finsum_closedChain_prod R hm1 w, coeff_finsum_of_finite,
      finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_subtype_eq_sum_filter
        (fun c : Cycle α => coeff N (c.length • weight w c ^ ((m + 1) / c.length))),
      Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm, hR]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hp : IsPrimitiveCycle c ∧ c.Chain R
  · rw [ite_eq_left hp]
    refine Eq.trans ?_ (sum_range_dvd (length_pos_of_isPrimitiveCycle hp.1) N
      (fun j => coeff N (weight w c ^ j)) (hxc c))
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact if_congr ⟨fun h => h.2.2, fun h => ⟨hp.1, hp.2, h⟩⟩ (map_nsmul _ _ _) rfl
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun m _ => by
      rw [ite_eq_right (fun h : IsPrimitiveCycle c ∧ c.Chain R ∧ c.length ∣ m + 1 =>
        hp ⟨h.1, h.2.1⟩), mul_zero]

end Regrouping

end Words
end Contraction
