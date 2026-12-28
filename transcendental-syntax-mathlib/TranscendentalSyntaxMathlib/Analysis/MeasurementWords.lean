import TranscendentalSyntaxMathlib.Analysis.SignedMeasurements

/-!
# Words over a finite family of weights, and the merging test

The test of Paper II (Algebra) at main c21fa109, Section 7.4, the paragraph *Any sign* before
Theorem 7.20 (ALG-180), which is the hypothesis of Corollary 7.26 (ALG-122) without its power
bound: merging `k ≥ 2` parallel edges of weights `w_i ∈ (0, 1)` with `∑ w_i < 1` into one
edge keeps the measurement, with absolute convergence over the primitive words up to rotation
(`Words.MergingKeeps`). This is, word for word, the hypothesis `h` of
`Words.measurements_any_sign_real` (`Words.MergingKeeps.eq_neg_log_of_bound`). Theorems 7.20,
7.24 and 7.25 (the general solution, the logarithmic law and regularity) classify the functions
that pass it; this module proves the summability steps of the proof of Theorem 7.20:
- the test holds for every finite family of positive weights with a sum less than `1`
  (`Words.MergingKeeps.summable_hasSum`);
- the regrouping of Appendix A.5: a nonempty word is a power of a primitive word, which is a
  rotation of one primitive word up to rotation (`Words.rotationEquiv`, `Words.powerEquiv`), so a
  series over words regroups into a series over primitive words up to rotation
  (`Words.hasSum_cycles_of_hasSum_words`);
- doubling, Lemma A.17 (ALG-188): a word with a primitive labelling by two letters is primitive
  (`Words.IsPrimitive.of_map`), so the words of length `n` on the doubled family carry at least
  `M_2(n)` primitive labellings each, and `∑_u M_2(|u|) |m(w_u)| < ∞` when `2 ∑ w_i < 1`
  (`Words.MergingKeeps.summable_cycleCount_mul`), with `n ≤ M_2(n)` for `n ≥ 16`
  (`Words.le_cycleCount_two`);
- blocks, as in the proof of Lemma A.18 (ALG-189): a word of length `d N + j` with `j ≤ N` is a
  word of `N` blocks of lengths `d` and `d + 1` (`Words.exists_glue`), which carries the bound
  from `2 ∑ w_i < 1` to `∑ w_i < 1`: `∑_u |u| |m(w_u)| < ∞`
  (`Words.MergingKeeps.summable_length_mul`) and `∑_N N |m(y ^ N)| < ∞` on `(0, 1)`
  (`Words.MergingKeeps.summable_pow`).

Lemma A.17 as stated has the weight `2 ^ (N - 1) / N`, from the at least `2 ^ (N - 1)` primitive
words above each word of length `N`. Counting only the words above it whose labelling is
primitive gives the weight `M_2(N)` instead, and needs no bound on the words above it that are
not primitive. The weight `|u|` replaces the exponential weight `ρ ^ M` of Lemma A.18: the
proofs of Theorems 7.20 and 7.24 in Appendix A.5 use Lemma A.19(2) only through the sums of
`|A_m(w_u)|` with the weight `1`.

The weight of a primitive word up to rotation lies in `(0, 1)` (`Words.weight_mem_Ioo`).

Uses `Words.IsPrimitive`, `Words.IsPrimitive.ne_nil`, `Words.power`, `Words.length_power`,
`Words.exists_primitive_root`, `Words.eq_of_power_eq_power`, `Words.PrimitiveCycle`,
`Words.isPrimitiveCycle_coe`,
`Words.isPrimitiveCycle_iff_out`, `Words.exists_coe`, `Words.coe_out_rotate`, `Words.length_out`,
`Words.weight`, `Words.cycleCount`, `Words.cycleCount_zero`, `Words.card_primitive_length` and
`Words.pow_le_mul_cycleCount_add` of `PrimitiveWords`, `Words.tsum_const_of_finite` of
`ForcedLogarithm`, and `Words.measurements_any_sign_real` of `SignedMeasurements`. No
declaration of the core is used.
-/
namespace Contraction
namespace Words

open Filter Topology

variable {ι : Type*}

/-! ## Relabelling letters -/

theorem power_map {β : Type*} (f : ι → β) (ν : List ι) (d : ℕ) :
    power (ν.map f) d = (power ν d).map f := by
  simp [power, List.map_flatten, List.map_replicate]

/-- A word whose image under a relabelling of its letters is primitive is primitive. -/
theorem IsPrimitive.of_map {β : Type*} (f : ι → β) {l : List ι} (h : IsPrimitive (l.map f)) :
    IsPrimitive l := fun ν d hd hν => h (ν.map f) d hd (by rw [power_map, hν])

theorem isPrimitive_map_equiv {β : Type*} (e : ι ≃ β) {l : List ι} :
    IsPrimitive (l.map e) ↔ IsPrimitive l := by
  refine ⟨IsPrimitive.of_map e, fun h => IsPrimitive.of_map e.symm ?_⟩
  rwa [List.map_map, Equiv.symm_comp_self, List.map_id]

theorem isPrimitiveCycle_map_equiv {β : Type*} (e : ι ≃ β) (c : Cycle ι) :
    IsPrimitiveCycle (c.map e) ↔ IsPrimitiveCycle c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.map_coe, isPrimitiveCycle_coe, isPrimitiveCycle_coe, isPrimitive_map_equiv]

theorem cycle_map_map_equiv {β : Type*} (e : ι ≃ β) (c : Cycle ι) :
    (c.map e).map e.symm = c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.map_coe, Cycle.map_coe, List.map_map, Equiv.symm_comp_self, List.map_id]

/-- Relabelling the letters by an equivalence maps the primitive words up to rotation
bijectively. -/
def primitiveCycleEquiv {β : Type*} (e : ι ≃ β) : PrimitiveCycle ι ≃ PrimitiveCycle β where
  toFun c := ⟨c.1.map e, (isPrimitiveCycle_map_equiv e c.1).mpr c.2⟩
  invFun c := ⟨c.1.map e.symm, (isPrimitiveCycle_map_equiv e.symm c.1).mpr c.2⟩
  left_inv c := Subtype.ext (cycle_map_map_equiv e c.1)
  right_inv c := Subtype.ext (by simpa using cycle_map_map_equiv e.symm c.1)

theorem weight_map_equiv {β : Type*} (e : ι ≃ β) (w : ι → ℝ) (c : Cycle ι) :
    weight (w ∘ e.symm) (c.map e) = weight w c := by
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.map_coe, weight_coe, weight_coe, List.map_map, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

/-! ## The merging test -/

/-- **The test** of Paper II (Algebra) at main c21fa109, the paragraph *Any sign* before
Theorem 7.20 (ALG-180), the hypothesis of Corollary 7.26 (ALG-122) without its power bound: for
every `k ≥ 2` and all weights `w₁, …, w_k` in `(0, 1)` with a sum less than `1`, the
sum of `m` over the primitive words up to rotation, at their weights, converges absolutely and
equals `m(w₁ + ⋯ + w_k)`. This is the hypothesis `h` of `Words.measurements_any_sign_real`. -/
def MergingKeeps (m : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    Summable (fun c : PrimitiveCycle (Fin k) => |m (weight w c.1)|) ∧
      ∑' c : PrimitiveCycle (Fin k), m (weight w c.1) = m (∑ i, w i)

/-- The merging test is the hypothesis `h` of `Words.measurements_any_sign_real`: with a power
bound near `0`, Paper II (Algebra) at main c21fa109, Corollary 7.26 (ALG-122). -/
theorem MergingKeeps.eq_neg_log_of_bound {m : ℝ → ℝ} (hm : MergingKeeps m) {C α x₀ : ℝ}
    (hα : 0 < α) (hx₀ : 0 < x₀) (hD : ∀ x, 0 < x → x ≤ x₀ → |m x| ≤ C * x ^ α) :
    ∃ c : ℝ, ∀ x, 0 < x → x < 1 → m x = -c * Real.log (1 - x) :=
  measurements_any_sign_real m hα hx₀ hD hm

theorem lt_one_of_sum_lt_one [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1)
    (i : ι) : w i < 1 :=
  lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)) hS

/-- The summability half of the merging test, for a real function `g`: for every `k ≥ 2` and all
weights `w₁, …, w_k` in `(0, 1)` with a sum less than `1`, the sum of `|g|` over the primitive
words up to rotation, at their weights, converges. -/
def CycleSummable (g : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 < w i ∧ w i < 1) → ∑ i, w i < 1 →
    Summable (fun c : PrimitiveCycle (Fin k) => |g (weight w c.1)|)

theorem MergingKeeps.cycleSummable {m : ℝ → ℝ} (hm : MergingKeeps m) : CycleSummable m :=
  fun k hk w hw hS => (hm k hk w hw hS).1

/-- The summability for a family indexed by any finite type with at least two elements. -/
theorem CycleSummable.summable_fintype {g : ℝ → ℝ} (hg : CycleSummable g) [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable (fun c : PrimitiveCycle ι => |g (weight w c.1)|) := by
  classical
  set e := Fintype.equivFin ι
  have hw' : ∀ i, 0 < (w ∘ e.symm) i ∧ (w ∘ e.symm) i < 1 := fun i =>
    ⟨hw _, lt_one_of_sum_lt_one hw hS _⟩
  have hS' : ∑ i, (w ∘ e.symm) i = ∑ i, w i := e.symm.sum_comp w
  have h1 := hg _ hι (w ∘ e.symm) hw' (by rwa [hS'])
  have hcomp : ∀ c : PrimitiveCycle ι,
      weight (w ∘ e.symm) (primitiveCycleEquiv e c).1 = weight w c.1 := fun c =>
    weight_map_equiv e w c.1
  have hf : (fun c : PrimitiveCycle (Fin (Fintype.card ι)) =>
      |g (weight (w ∘ e.symm) c.1)|) ∘ primitiveCycleEquiv e =
      fun c : PrimitiveCycle ι => |g (weight w c.1)| := funext fun c => by
    simp only [Function.comp_apply, hcomp]
  rw [← hf]
  exact (primitiveCycleEquiv e).summable_iff.mpr h1

/-- The merging test for a family indexed by any finite type with at least two elements. -/
theorem MergingKeeps.summable_hasSum {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable (fun c : PrimitiveCycle ι => |m (weight w c.1)|) ∧
      HasSum (fun c : PrimitiveCycle ι => m (weight w c.1)) (m (∑ i, w i)) := by
  classical
  set e := Fintype.equivFin ι
  have hw' : ∀ i, 0 < (w ∘ e.symm) i ∧ (w ∘ e.symm) i < 1 := fun i =>
    ⟨hw _, lt_one_of_sum_lt_one hw hS _⟩
  have hS' : ∑ i, (w ∘ e.symm) i = ∑ i, w i := e.symm.sum_comp w
  obtain ⟨h1, h2⟩ := hm _ hι (w ∘ e.symm) hw' (by rwa [hS'])
  have hcomp : ∀ c : PrimitiveCycle ι,
      weight (w ∘ e.symm) (primitiveCycleEquiv e c).1 = weight w c.1 := fun c =>
    weight_map_equiv e w c.1
  have hf : ∀ g : ℝ → ℝ, (fun c : PrimitiveCycle (Fin (Fintype.card ι)) =>
      g (weight (w ∘ e.symm) c.1)) ∘ primitiveCycleEquiv e =
      fun c : PrimitiveCycle ι => g (weight w c.1) := fun g => funext fun c => by
    simp only [Function.comp_apply, hcomp]
  have hs := hm.cycleSummable.summable_fintype hι w hw hS
  refine ⟨hs, ?_⟩
  have hh := (Summable.of_abs h1).hasSum
  rw [h2, hS'] at hh
  rw [← hf m]
  exact (primitiveCycleEquiv e).hasSum_iff.mpr hh

/-! ## Weights of words -/

/-- The weight of a word: the product of the weights of its letters. -/
def wordWeight (w : ι → ℝ) (u : List ι) : ℝ := (u.map w).prod

@[simp] theorem wordWeight_nil (w : ι → ℝ) : wordWeight w [] = 1 := rfl

theorem wordWeight_cons (w : ι → ℝ) (a : ι) (u : List ι) :
    wordWeight w (a :: u) = w a * wordWeight w u := by
  simp [wordWeight]

theorem wordWeight_append (w : ι → ℝ) (u v : List ι) :
    wordWeight w (u ++ v) = wordWeight w u * wordWeight w v := by
  simp [wordWeight]

theorem wordWeight_power (w : ι → ℝ) (ν : List ι) (d : ℕ) :
    wordWeight w (power ν d) = wordWeight w ν ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [power_succ, wordWeight_append, ih, pow_succ']

theorem wordWeight_rotate (w : ι → ℝ) (u : List ι) (r : ℕ) :
    wordWeight w (u.rotate r) = wordWeight w u := by
  rw [wordWeight, wordWeight, List.map_rotate, List.prod_rotate]

theorem weight_eq_wordWeight (w : ι → ℝ) (l : List ι) : weight w (l : Cycle ι) = wordWeight w l :=
  weight_coe w l

theorem wordWeight_ofFn (w : ι → ℝ) {N : ℕ} (u : Fin N → ι) :
    wordWeight w (List.ofFn u) = ∏ i, w (u i) := by
  rw [wordWeight, List.map_ofFn, List.prod_ofFn]; rfl

theorem wordWeight_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (u : List ι) : 0 < wordWeight w u := by
  induction u with
  | nil => simp
  | cons a u ih => rw [wordWeight_cons]; exact mul_pos (hw a) ih

theorem wordWeight_le_one {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1) (u : List ι) :
    wordWeight w u ≤ 1 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordWeight_cons]
    calc w a * wordWeight w u ≤ 1 * 1 := mul_le_mul (hw1 a) ih (wordWeight_pos hw u).le zero_le_one
      _ = 1 := one_mul 1

theorem wordWeight_lt_one {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i < 1) {u : List ι}
    (hu : u ≠ []) : wordWeight w u < 1 := by
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil hu
  rw [wordWeight_cons]
  calc w a * wordWeight w v < 1 * 1 :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hw1 a)
          (wordWeight_le_one hw (fun i => (hw1 i).le) v) (hw a).le one_pos
    _ = 1 := one_mul 1

/-- The weight of a primitive word up to rotation lies in `(0, 1)`. -/
theorem weight_mem_Ioo {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i ∧ w i < 1)
    (c : PrimitiveCycle ι) : 0 < weight w c.1 ∧ weight w c.1 < 1 := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨l, rfl⟩ := exists_coe c
  have hl : l ≠ [] := ((isPrimitiveCycle_coe l).mp hc).ne_nil
  rw [weight_eq_wordWeight]
  exact ⟨wordWeight_pos (fun i => (hw i).1) l,
    wordWeight_lt_one (fun i => (hw i).1) (fun i => (hw i).2) hl⟩

/-! ## Primitive words, by rotation and by powers -/

/-- The primitive words are the rotations of the representatives of the primitive words up to
rotation, each obtained once. -/
noncomputable def rotationEquiv (ι : Type*) :
    (Σ c : PrimitiveCycle ι, Fin c.1.length) ≃ {ν : List ι // IsPrimitive ν} :=
  Equiv.ofBijective
    (fun p => ⟨(Quotient.out p.1.1 : List ι).rotate p.2,
      (isPrimitive_rotate_iff _).mpr ((isPrimitiveCycle_iff_out p.1.1).mp p.1.2)⟩)
    (by
      constructor
      · rintro ⟨⟨c, hc⟩, r⟩ ⟨⟨c', hc'⟩, r'⟩ h
        have h' : (Quotient.out c : List ι).rotate r = (Quotient.out c' : List ι).rotate r' :=
          congrArg Subtype.val h
        have hcc : c = c' := by rw [← coe_out_rotate c r, ← coe_out_rotate c' r', h']
        subst hcc
        have hlen : (Quotient.out c : List ι).length = c.length := length_out c
        have hrr : (r : ℕ) = r' :=
          ((isPrimitiveCycle_iff_out c).mp hc).rotate_inj (by rw [hlen]; exact r.2)
            (by rw [hlen]; exact r'.2) h'
        have : r = r' := Fin.ext hrr
        subst this
        rfl
      · rintro ⟨ν, hν⟩
        set c : Cycle ι := (ν : Cycle ι) with hc_def
        have hrot : (Quotient.out c : List ι) ~r ν := Cycle.coe_eq_coe.mp (coe_out c)
        obtain ⟨n, -, hn⟩ := List.isRotated_iff_mod.mp hrot
        have hlen : (Quotient.out c : List ι).length = c.length := length_out c
        have hpos : 0 < c.length := by
          rw [← hlen]
          exact List.length_pos_iff.mpr (fun h => by
            rw [h] at hn
            exact hν.ne_nil (by simpa using hn.symm))
        refine ⟨⟨⟨c, hν⟩, ⟨n % c.length, Nat.mod_lt _ hpos⟩⟩, ?_⟩
        apply Subtype.ext
        change (Quotient.out c : List ι).rotate (n % c.length) = ν
        rw [← hlen, List.rotate_mod, hn])

theorem rotationEquiv_length (p : Σ c : PrimitiveCycle ι, Fin c.1.length) :
    (rotationEquiv ι p).1.length = p.1.1.length := by
  change ((Quotient.out p.1.1 : List ι).rotate p.2).length = _
  rw [List.length_rotate, length_out]

theorem wordWeight_rotationEquiv (w : ι → ℝ) (p : Σ c : PrimitiveCycle ι, Fin c.1.length) :
    wordWeight w (rotationEquiv ι p).1 = weight w p.1.1 := by
  change wordWeight w ((Quotient.out p.1.1 : List ι).rotate p.2) = _
  rw [wordWeight_rotate, ← weight_eq_wordWeight, coe_out]

theorem length_pos_of_primitiveCycle (c : PrimitiveCycle ι) : 0 < c.1.length := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨l, rfl⟩ := exists_coe c
  rw [Cycle.length_coe]
  exact List.length_pos_iff.mpr ((isPrimitiveCycle_coe l).mp hc).ne_nil

/-- Every nonempty word is, in exactly one way, a power `ν ^ (n + 1)` of a primitive word. -/
noncomputable def powerEquiv (ι : Type*) :
    ({ν : List ι // IsPrimitive ν} × ℕ) ≃ {u : List ι // u ≠ []} :=
  Equiv.ofBijective
    (fun p => ⟨power p.1.1 (p.2 + 1), by
      intro h
      have := congrArg List.length h
      rw [length_power, List.length_nil] at this
      have hpos : 0 < p.1.1.length := List.length_pos_iff.mpr p.1.2.ne_nil
      have : 0 < (p.2 + 1) * p.1.1.length := Nat.mul_pos (Nat.succ_pos _) hpos
      omega⟩)
    (by
      constructor
      · rintro ⟨⟨ν, hν⟩, n⟩ ⟨⟨ν', hν'⟩, n'⟩ h
        have h' : power ν (n + 1) = power ν' (n' + 1) := congrArg Subtype.val h
        have hνν : ν = ν' := eq_of_power_eq_power hν hν' (Nat.succ_pos n) h'
        subst hνν
        have hl := congrArg List.length h'
        rw [length_power, length_power] at hl
        have hpos : 0 < ν.length := List.length_pos_iff.mpr hν.ne_nil
        have : n + 1 = n' + 1 := Nat.eq_of_mul_eq_mul_right hpos hl
        have : n = n' := by omega
        subst this
        rfl
      · rintro ⟨u, hu⟩
        obtain ⟨ν, e, hν, hνu⟩ := exists_primitive_root hu
        have he : e ≠ 0 := by
          rintro rfl
          exact hu (by simpa using hνu.symm)
        refine ⟨(⟨ν, hν⟩, e - 1), Subtype.ext ?_⟩
        change power ν (e - 1 + 1) = u
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero he), hνu])

theorem powerEquiv_apply (p : {ν : List ι // IsPrimitive ν} × ℕ) :
    (powerEquiv ι p).1 = power p.1.1 (p.2 + 1) := rfl

/-! ## Regrouping sums over words -/

/-- Regrouping by rotation: a sum over the primitive words, each term divided by the length of
the word, is the sum over the primitive words up to rotation. -/
theorem hasSum_primitiveCycle_of_hasSum (w : ι → ℝ) (F : ℝ → ℝ) {X : ℝ}
    (h : HasSum (fun ν : {ν : List ι // IsPrimitive ν} => F (wordWeight w ν.1) / ν.1.length) X) :
    HasSum (fun c : PrimitiveCycle ι => F (weight w c.1)) X := by
  have h' := (rotationEquiv ι).hasSum_iff.mpr h
  refine h'.sigma (fun c => ?_)
  simp only [Function.comp_apply, wordWeight_rotationEquiv, rotationEquiv_length]
  convert hasSum_fintype (fun _ : Fin c.1.length => F (weight w c.1) / c.1.length) using 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (c.1.length : ℝ) ≠ 0 := by exact_mod_cast (length_pos_of_primitiveCycle c).ne'
  field_simp

/-- A sum over the primitive words up to rotation that converges absolutely gives an absolutely
convergent sum over the primitive words, each term divided by the length of the word. -/
theorem summable_primitiveWords_of_summable (w : ι → ℝ) (G : ℝ → ℝ)
    (h : Summable fun c : PrimitiveCycle ι => |G (weight w c.1)|) :
    Summable fun ν : {ν : List ι // IsPrimitive ν} => |G (wordWeight w ν.1)| / ν.1.length := by
  rw [← (rotationEquiv ι).summable_iff,
    summable_sigma_of_nonneg (fun p => by simp only [Function.comp_apply]; positivity)]
  refine ⟨fun c => (hasSum_fintype _).summable, ?_⟩
  convert h using 1
  funext c
  simp only [Function.comp_apply, wordWeight_rotationEquiv, rotationEquiv_length]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (c.1.length : ℝ) ≠ 0 := by exact_mod_cast (length_pos_of_primitiveCycle c).ne'
  field_simp

/-- Regrouping a sum over all words by their primitive roots: the word `ν ^ (n + 1)` has length
`(n + 1) |ν|`. -/
theorem hasSum_primitiveWords_of_hasSum (w : ι → ℝ) (f : ℝ → ℝ) {X : ℝ}
    (hs : Summable fun u : List ι => |f (wordWeight w u)| / u.length)
    (h : HasSum (fun u : List ι => f (wordWeight w u) / u.length) X) :
    HasSum (fun ν : {ν : List ι // IsPrimitive ν} =>
      (∑' n : ℕ, f (wordWeight w ν.1 ^ (n + 1)) / (n + 1)) / ν.1.length) X := by
  have hsupp : Function.support (fun u : List ι => f (wordWeight w u) / u.length) ⊆
      {u | u ≠ []} := by
    intro u hu
    simp only [Set.mem_ofPred_eq]
    rintro rfl
    simp at hu
  have h1 := (hasSum_subtype_iff_of_support_subset hsupp).mpr h
  have h2 : HasSum ((fun u : {u : List ι // u ≠ []} => f (wordWeight w u.1) / u.1.length) ∘
      powerEquiv ι) X := (powerEquiv ι).hasSum_iff.mpr h1
  have hterm : ∀ p : {ν : List ι // IsPrimitive ν} × ℕ,
      ((fun u : {u : List ι // u ≠ []} => f (wordWeight w u.1) / u.1.length) ∘ powerEquiv ι) p =
        f (wordWeight w p.1.1 ^ (p.2 + 1)) / (p.2 + 1) / p.1.1.length := by
    intro p
    simp only [Function.comp_apply, powerEquiv_apply, wordWeight_power, length_power]
    push_cast
    rw [div_div]
  have habs : Summable (fun u : {u : List ι // u ≠ []} => |f (wordWeight w u.1)| / u.1.length) :=
    hs.comp_injective Subtype.coe_injective
  have habs2 := (powerEquiv ι).summable_iff.mpr habs
  have hfib : ∀ ν : {ν : List ι // IsPrimitive ν}, Summable fun n : ℕ =>
      f (wordWeight w ν.1 ^ (n + 1)) / (n + 1) / ν.1.length := by
    intro ν
    have := habs2.comp_injective (Prod.mk_right_injective ν)
    refine Summable.of_abs ?_
    convert this using 1
    funext n
    simp only [Function.comp_apply, powerEquiv_apply, wordWeight_power, length_power]
    push_cast
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ν.1.length)]
  rw [show (fun u : {u : List ι // u ≠ []} => f (wordWeight w u.1) / u.1.length) ∘
      powerEquiv ι = fun p => f (wordWeight w p.1.1 ^ (p.2 + 1)) / (p.2 + 1) / p.1.1.length
      from funext hterm] at h2
  convert h2.prod_fiberwise (fun ν => (hfib ν).hasSum) using 1
  funext ν
  rw [tsum_div_const]

/-- **The regrouping** of Appendix A.5, before Lemma A.17 (ALG-188): a sum over all words, each
term divided by the length of the word, regrouped by primitive roots and by rotation, is a sum
over the primitive words up to rotation of the series `∑ f(w_ν ^ n) / n`. -/
theorem hasSum_cycles_of_hasSum_words (w : ι → ℝ) (f : ℝ → ℝ) {X : ℝ}
    (hs : Summable fun u : List ι => |f (wordWeight w u)| / u.length)
    (h : HasSum (fun u : List ι => f (wordWeight w u) / u.length) X) :
    HasSum (fun c : PrimitiveCycle ι => ∑' n : ℕ, f (weight w c.1 ^ (n + 1)) / (n + 1)) X :=
  hasSum_primitiveCycle_of_hasSum w (fun y => ∑' n : ℕ, f (y ^ (n + 1)) / (n + 1))
    (hasSum_primitiveWords_of_hasSum w f hs h)

/-! ## Doubling: Lemma A.17 -/

/-- `2 ^ t ≥ 4 t + 2` for `t ≥ 8`. -/
theorem four_mul_add_two_le_two_pow {t : ℕ} (ht : 8 ≤ t) : 4 * t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

/-- At least `n` primitive binary words of length `n ≥ 16` up to rotation. -/
theorem le_cycleCount_two {n : ℕ} (hn : 16 ≤ n) : n ≤ cycleCount 2 n := by
  have h := pow_le_mul_cycleCount_add 2 (n := n) (by omega)
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · have ht : 8 ≤ t := by omega
    have hx := four_mul_add_two_le_two_pow ht
    rw [show 2 * t / 2 = t by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
    have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    rw [h4] at h
    by_contra hlt
    push Not at hlt
    have : 2 * t * cycleCount 2 (2 * t) < 2 * t * (2 * t) :=
      (Nat.mul_lt_mul_left (by omega)).mpr hlt
    nlinarith
  · have ht : 8 ≤ t := by omega
    have hx := four_mul_add_two_le_two_pow ht
    rw [show (2 * t + 1) / 2 = t by omega, pow_succ, pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num] at h
    have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    rw [h4] at h
    by_contra hlt
    push Not at hlt
    have : (2 * t + 1) * cycleCount 2 (2 * t + 1) < (2 * t + 1) * (2 * t + 1) :=
      (Nat.mul_lt_mul_left (by omega)).mpr hlt
    nlinarith

instance finite_fibre_primitive_length (N : ℕ) :
    Finite {ℓ : {ℓ : List (Fin 2) // IsPrimitive ℓ} // N = ℓ.1.length} :=
  Finite.of_injective (fun ℓ => (⟨ℓ.1.1, ℓ.1.2, ℓ.2.symm⟩ :
      {ℓ : List (Fin 2) // IsPrimitive ℓ ∧ ℓ.length = N}))
    (fun a b h => by
      apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val h
      exact this)

theorem natCard_fibre_primitive_length (N : ℕ) :
    Nat.card {ℓ : {ℓ : List (Fin 2) // IsPrimitive ℓ} // N = ℓ.1.length} =
      cycleCount 2 N * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [cycleCount_zero, zero_mul, Nat.card_eq_zero]
    left
    exact ⟨fun ℓ => ℓ.1.2.ne_nil (List.length_eq_zero_iff.mp ℓ.2.symm)⟩
  · rw [← card_primitive_length 2 hN]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ℓ : List (Fin 2) => IsPrimitive ℓ) (fun ℓ => N = ℓ.length)).trans
      (Equiv.subtypeEquivRight fun ℓ => by rw [eq_comm]))

/-- **Doubling**, Lemma A.17 (ALG-188): when `2 (w₁ + ⋯ + w_k) < 1`, the test on the doubled
family, each letter with two labels, counts every word `u` once for each primitive binary
labelling of the same length, so `∑_u M_2(|u|) |m(w_u)| < ∞`. -/
theorem CycleSummable.summable_cycleCount_mul {g : ℝ → ℝ} (hg : CycleSummable g) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : 2 * ∑ i, w i < 1) :
    Summable fun u : List ι => (cycleCount 2 u.length : ℝ) * |g (wordWeight w u)| := by
  classical
  set w2 : ι × Fin 2 → ℝ := fun p => w p.1 with hw2
  have hcard : 2 ≤ Fintype.card (ι × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Fintype.card_pos (α := ι)
    omega
  have hS2 : ∑ p, w2 p = 2 * ∑ i, w i := by
    rw [Fintype.sum_prod_type]
    simp only [w2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    norm_num
  have h1 := hg.summable_fintype hcard w2 (fun p => hw p.1) (by rw [hS2]; exact hS)
  have hP := summable_primitiveWords_of_summable w2 g h1
  let D := {p : List ι × {ℓ : List (Fin 2) // IsPrimitive ℓ} // p.1.length = p.2.1.length}
  let j : D → {ν : List (ι × Fin 2) // IsPrimitive ν} := fun p =>
    ⟨p.1.1.zip p.1.2.1, IsPrimitive.of_map Prod.snd (by
      rw [List.map_snd_zip (le_of_eq p.2.symm)]; exact p.1.2.2)⟩
  have hj : Function.Injective j := by
    rintro ⟨⟨u, ℓ⟩, h⟩ ⟨⟨u', ℓ'⟩, h'⟩ hjj
    have hz : u.zip ℓ.1 = u'.zip ℓ'.1 := congrArg Subtype.val hjj
    have hu : u = u' := by
      have := congrArg (List.map Prod.fst) hz
      rwa [List.map_fst_zip (le_of_eq h), List.map_fst_zip (le_of_eq h')] at this
    have hℓ : ℓ = ℓ' := by
      apply Subtype.ext
      have := congrArg (List.map Prod.snd) hz
      rwa [List.map_snd_zip (le_of_eq h.symm), List.map_snd_zip (le_of_eq h'.symm)] at this
    subst hu; subst hℓ; rfl
  have hjw : ∀ p : D, wordWeight w2 (j p).1 = wordWeight w p.1.1 := by
    rintro ⟨⟨u, ℓ⟩, h⟩
    change ((u.zip ℓ.1).map w2).prod = (u.map w).prod
    have : (u.zip ℓ.1).map w2 = ((u.zip ℓ.1).map Prod.fst).map w := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (le_of_eq h)]
  have hjl : ∀ p : D, (j p).1.length = p.1.1.length := by
    rintro ⟨⟨u, ℓ⟩, h⟩
    change (u.zip ℓ.1).length = u.length
    rw [List.length_zip, h, min_self]
  have hD : Summable fun p : D => |g (wordWeight w p.1.1)| / p.1.1.length := by
    have := hP.comp_injective hj
    convert this using 1
    funext p
    simp only [Function.comp_apply, hjw, hjl]
  have hσ := (Equiv.subtypeProdEquivSigmaSubtype (fun (u : List ι)
    (ℓ : {ℓ : List (Fin 2) // IsPrimitive ℓ}) => u.length = ℓ.1.length)).symm.summable_iff.mpr hD
  rw [summable_sigma_of_nonneg (fun p => by simp only [Function.comp_apply]; positivity)] at hσ
  convert hσ.2 using 1
  funext u
  change (cycleCount 2 u.length : ℝ) * |g (wordWeight w u)| =
    ∑' (_ : {ℓ : {ℓ : List (Fin 2) // IsPrimitive ℓ} // u.length = ℓ.1.length}),
      |g (wordWeight w u)| / u.length
  rw [tsum_const_of_finite, natCard_fibre_primitive_length, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · rw [h0, cycleCount_zero]; simp
  · have : (u.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp

/-- Scalar merging supplies the cycle-summability hypothesis. -/
theorem MergingKeeps.summable_cycleCount_mul {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : 2 * ∑ i, w i < 1) :
    Summable fun u : List ι => (cycleCount 2 u.length : ℝ) * |m (wordWeight w u)| :=
  hm.cycleSummable.summable_cycleCount_mul w hw hS

/-- From doubling, a polynomial weight: when `2 (w₁ + ⋯ + w_k) < 1`,
`∑_u |u| |m(w_u)| < ∞`. -/
theorem CycleSummable.summable_length_mul_of_two_mul {g : ℝ → ℝ} (hg : CycleSummable g)
    [Fintype ι] [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : 2 * ∑ i, w i < 1) :
    Summable fun u : List ι => (u.length : ℝ) * |g (wordWeight w u)| := by
  refine Summable.of_norm_bounded_eventually (hg.summable_cycleCount_mul w hw hS) ?_
  have hfin : {u : List ι | u.length < 16}.Finite := List.finite_length_lt ι 16
  filter_upwards [hfin.compl_mem_cofinite] with u hu
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact_mod_cast le_cycleCount_two hu

/-- Scalar merging supplies the cycle-summability hypothesis. -/
theorem MergingKeeps.summable_length_mul_of_two_mul {m : ℝ → ℝ} (hm : MergingKeeps m)
    [Fintype ι] [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : 2 * ∑ i, w i < 1) :
    Summable fun u : List ι => (u.length : ℝ) * |m (wordWeight w u)| :=
  hm.cycleSummable.summable_length_mul_of_two_mul w hw hS

/-! ## Blocks: Lemma A.18 with a polynomial weight -/

/-- A block of a word: a word of length `d` or `d + 1`. -/
abbrev Block (ι : Type*) (d : ℕ) := List.Vector ι d ⊕ List.Vector ι (d + 1)

/-- The letters of a block. -/
def Block.toList {d : ℕ} : Block ι d → List ι := Sum.elim List.Vector.toList List.Vector.toList

/-- The word obtained by gluing a word of blocks. -/
def glue {d : ℕ} (β : List (Block ι d)) : List ι := (β.map Block.toList).flatten

@[simp] theorem glue_nil {d : ℕ} : glue ([] : List (Block ι d)) = [] := rfl

theorem glue_cons {d : ℕ} (b : Block ι d) (β : List (Block ι d)) :
    glue (b :: β) = b.toList ++ glue β := rfl

theorem wordWeight_glue (w : ι → ℝ) {d : ℕ} (β : List (Block ι d)) :
    wordWeight w (glue β) = wordWeight (fun b => wordWeight w b.toList) β := by
  induction β with
  | nil => simp
  | cons b β ih => rw [glue_cons, wordWeight_append, ih, wordWeight_cons]

/-- Every word of length `d N + j` with `j ≤ N` is glued from `N` blocks, `j` of length
`d + 1` and `N - j` of length `d`. -/
theorem exists_glue (d : ℕ) : ∀ N j, j ≤ N → ∀ u : List ι, u.length = d * N + j →
    ∃ β : List (Block ι d), β.length = N ∧ glue β = u := by
  intro N
  induction N with
  | zero =>
    intro j hj u hu
    refine ⟨[], rfl, ?_⟩
    have : u.length = 0 := by rw [hu]; omega
    rw [List.length_eq_zero_iff.mp this]; rfl
  | succ N ih =>
    intro j hj u hu
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hd : d ≤ u.length := by rw [hu]; nlinarith
      obtain ⟨β, hβ, hglue⟩ := ih 0 (Nat.zero_le _) (u.drop d) (by
        rw [List.length_drop, hu]; ring_nf; omega)
      refine ⟨Sum.inl ⟨u.take d, by rw [List.length_take]; omega⟩ :: β, by
        rw [List.length_cons, hβ], ?_⟩
      rw [glue_cons, hglue]
      exact List.take_append_drop d u
    · have hd : d + 1 ≤ u.length := by rw [hu]; nlinarith
      obtain ⟨β, hβ, hglue⟩ := ih (j - 1) (by omega) (u.drop (d + 1)) (by
        rw [List.length_drop, hu]; ring_nf; omega)
      refine ⟨Sum.inr ⟨u.take (d + 1), by rw [List.length_take]; omega⟩ :: β, by
        rw [List.length_cons, hβ], ?_⟩
      rw [glue_cons, hglue]
      exact List.take_append_drop (d + 1) u

theorem sum_vector_wordWeight [Fintype ι] (w : ι → ℝ) (n : ℕ) :
    ∑ v : List.Vector ι n, wordWeight w v.toList = (∑ i, w i) ^ n := by
  classical
  rw [← (Equiv.vectorEquivFin ι n).symm.sum_comp]
  have : ∀ f : Fin n → ι, wordWeight w ((Equiv.vectorEquivFin ι n).symm f).toList =
      ∏ i, w (f i) := by
    intro f
    change wordWeight w (List.Vector.ofFn f).toList = _
    rw [List.Vector.toList_ofFn, wordWeight_ofFn]
  simp_rw [this]
  rw [show (∑ i, w i) ^ n = ∏ _i : Fin n, ∑ j, w j by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], Finset.prod_univ_sum,
    Fintype.piFinset_univ]

/-- **Blocks**, Lemma A.18 (ALG-189) with the weight `|u|` in place of `ρ ^ M`: for every family
of positive weights with a sum less than `1`, `∑_u |u| |m(w_u)| < ∞`. Words of blocks of lengths
`d` and `d + 1` form a family with a sum `S ^ d + S ^ (d + 1) < 1 / 2`, to which doubling
applies. -/
theorem CycleSummable.summable_length_mul {g : ℝ → ℝ} (hg : CycleSummable g) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun u : List ι => (u.length : ℝ) * |g (wordWeight w u)| := by
  classical
  set S := ∑ i, w i with hSdef
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hS
  set d := n + 1 with hd
  have hd1 : 1 ≤ d := by omega
  have hSd : S ^ d < 1 / 4 := lt_of_le_of_lt (pow_le_pow_of_le_one hS0.le hS.le (by omega)) hn
  have hSd1 : S ^ (d + 1) < 1 / 4 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hS0.le hS.le (by omega)) hn
  set wB : Block ι d → ℝ := fun b => wordWeight w b.toList with hwB
  have hwB0 : ∀ b, 0 < wB b := fun b => wordWeight_pos hw _
  have hSB : ∑ b, wB b = S ^ d + S ^ (d + 1) := by
    rw [Fintype.sum_sum_type]
    simp only [wB, Block.toList, Sum.elim_inl, Sum.elim_inr]
    rw [sum_vector_wordWeight, sum_vector_wordWeight]
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have : Nonempty (Block ι d) := ⟨Sum.inl (List.Vector.replicate d i₀)⟩
  have hB := hg.summable_length_mul_of_two_mul wB hwB0 (by rw [hSB]; linarith)
  -- cutting long words into blocks
  set s : Set (List ι) := {u | u.length < d * d} with hs
  have hsfin : s.Finite := List.finite_length_lt ι (d * d)
  have hexists : ∀ u : (sᶜ : Set (List ι)), ∃ β : List (Block ι d),
      β.length = u.1.length / d ∧ glue β = u.1 := by
    rintro ⟨u, hu⟩
    simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hu
    have hN : d ≤ u.length / d := (Nat.le_div_iff_mul_le (by omega)).mpr hu
    have hj : u.length % d ≤ u.length / d := le_trans (Nat.mod_lt _ (by omega)).le hN
    obtain ⟨β, hβ, hglue⟩ := exists_glue d (u.length / d) (u.length % d) hj u
      (Nat.div_add_mod u.length d).symm
    exact ⟨β, hβ, hglue⟩
  choose blocks hblen hglue using hexists
  have hinj : Function.Injective blocks := fun u v h =>
    Subtype.ext (by rw [← hglue u, ← hglue v, h])
  have hlen : ∀ u : (sᶜ : Set (List ι)), (u.1.length : ℝ) ≤ (d + 1) * (blocks u).length := by
    intro u
    have hu := u.2
    simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hu
    have hN : d ≤ u.1.length / d := (Nat.le_div_iff_mul_le (by omega)).mpr hu
    have h1 : u.1.length = d * (u.1.length / d) + u.1.length % d := (Nat.div_add_mod _ _).symm
    have h2 : u.1.length % d < d := Nat.mod_lt _ (by omega)
    rw [hblen u]
    have : u.1.length ≤ (d + 1) * (u.1.length / d) := by nlinarith
    exact_mod_cast this
  rw [← hsfin.summable_compl_iff]
  refine Summable.of_nonneg_of_le (fun u => by simp only [Function.comp_apply]; positivity)
    (fun u => ?_)
    ((hB.comp_injective hinj).mul_left ((d : ℝ) + 1))
  simp only [Function.comp_apply]
  have hw' : wordWeight wB (blocks u) = wordWeight w u.1 := by
    rw [← wordWeight_glue, hglue u]
  rw [hw', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hlen u) (abs_nonneg _)

/-- Scalar merging supplies the cycle-summability hypothesis. -/
theorem MergingKeeps.summable_length_mul {m : ℝ → ℝ} (hm : MergingKeeps m) [Fintype ι]
    [Nonempty ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hS : ∑ i, w i < 1) :
    Summable fun u : List ι => (u.length : ℝ) * |m (wordWeight w u)| :=
  hm.cycleSummable.summable_length_mul w hw hS

/-- Lemma A.18 for one letter, with the weight `N`: for `0 < y < 1`, `∑_N N |m(y ^ N)| < ∞`. -/
theorem CycleSummable.summable_pow {g : ℝ → ℝ} (hg : CycleSummable g) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : Summable fun N : ℕ => (N : ℝ) * |g (y ^ N)| := by
  have h := hg.summable_length_mul (ι := Unit) (fun _ => y) (fun _ => hy0) (by simpa using hy1)
  have hinj : Function.Injective (fun N : ℕ => List.replicate N ()) := fun a b hab => by
    simpa using congrArg List.length hab
  convert h.comp_injective hinj using 1
  funext N
  simp [wordWeight, List.prod_replicate]

/-- Scalar merging supplies the cycle-summability hypothesis. -/
theorem MergingKeeps.summable_pow {m : ℝ → ℝ} (hm : MergingKeeps m) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) : Summable fun N : ℕ => (N : ℝ) * |m (y ^ N)| :=
  hm.cycleSummable.summable_pow hy0 hy1

end Words
end Contraction
