import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Injectivity
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Relabelling

/-!
# The part without literals, and the weights of the series of a linking

Paper III (Logic) at main 556a49f3, Section 8, for series under the product: the facts that the
proof of Theorem 8.29 (LOG-468), item (4), uses (`app-proofs-configurations.tex`).

* **The part without literals** (`CfgSeries.literalFree`, Paper III's `x₀`) is `Series.literalFree`
  read under the product. It is multiplicative (`CfgSeries.literalFree_mul`), and relabellings
  along bijections fix it (`CfgSeries.literalFree_relabel_equiv`). A product of series is `0` only
  when a factor is (`CfgSeries.instNoZeroDivisors`), as the weights are in `[0, ∞]`.
* **No complementary literals on `A`** (`expectCount_of_oneSignOn`): when the literals of a
  configuration have one sign at each symbol of `A`, its count on `A` is the configuration, once,
  when it has no literal on `A`, and nothing otherwise; `expectCount_of_oneSign` asks for one sign
  at every symbol.
* **The vacuum under the product** (`CfgSeries.expect_eq_literalFree`): when every literal of `x`
  has its symbol in `R` and the sign `t` of its symbol, `E_R[x] = x₀`. No two literals of a
  configuration of `x` are complementary, so a matching has no pair (`expectCount_of_oneSign`).
  This is Paper III's Lemma 2.14 (LOG-013), item 4, the vacuum, which
  `Series.execution_eq_literalFree` reads at 1, read under the product with the expectation.
* **Outcomes see the parts without literals**
  (`CfgSeries.literalFree_mul_literalFree_eq_zero`): Paper III's "`x ∘ u = x₀ · u₀ + x₊ ∘ u₊`", in
  the form used there: `E_A[σ · τ]` has at least the weights of `σ · τ` on the configurations
  without literals (`CfgSeries.le_expect_apply_of_free`), and these are the weights of `σ₀ · τ₀`;
  so `σ₀ · τ₀ = 0` when `E_A[σ · τ] = 0`.
* **The weights of `e^π`** (`CfgSeries.exp_sum_wire_apply_one`,
  `CfgSeries.exp_sum_wire_apply_wire`): for a linking `π`, the exponential of
  `∑_{p ∈ π} [p₁⁺(y), p₂⁻(y)]` has the weight `1` at `[ ]`,
  and at the configuration of the wire of a pair `p₀` the weight `1` if `p₀ ∈ π` and `0`
  otherwise. A wire is connected (`CfgWires.connected_wireConfiguration`), and on a connected
  configuration the exponential of a series without weight at `[ ]` is the series
  (`CfgSeries.exp_apply_of_connected`), as its powers `n ≥ 2` have at least two components. So
  `e^π + [ ]` is no multiple of the series of any linking, when `π` is not empty
  (`CfgSeries.exp_sum_wire_add_one_ne_smul`): Paper III's "by its weights at `[ ]` and at a wire".

Package declarations used: `Series.literalFree`, `CfgSeries.relabel`, `CfgSeries.relabel_of_equiv`,
`Series.relabel`, `Configuration.relabel_of_free`, `expectCount`,
`castCount_injective`, `castCount_expectCount`, `castCount_single`, `expectationMap_of_mem_free`,
`single_mem_freeSubmodule`, `solvableMatchings`, `mem_solvableMatchings`, `IsMatching.isPair`,
`IsClosed`, `mem_support`, `Configuration.family`, `Configuration.ofFamily_family`,
`Configuration.heads_ofFamily`, `Configuration.free_ofFamily`, `Configuration.free_iff_heads`,
`Configuration.free_mul`, `Configuration.Connected`, `Configuration.components_mk`,
`Configuration.familyComponents_of_forall_eqvGen`, `Configuration.ofFamily_fin`,
`Configuration.rank`, `CfgSeries.expect`, `CfgSeries.expect_apply`, `CfgSeries.ofCount_single`,
`CfgSeries.tsum_single`, `CfgSeries.exp_apply_of_ne_one`, `CfgSeries.exp_awayFromOne_apply_one`,
`CfgSeries.supportedOn_one_le_rank`, `CfgSeries.SupportedOn.pow_rank`,
`CfgWires.wireConfiguration`, `CfgWires.heads_wireConfiguration`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u

variable {S : Type u}

/-! ## Counts without complementary literals -/

/-- On a configuration without literals on `A`, the count on `A` is the configuration, once. -/
theorem expectCount_of_free {A : Set S} {C : Configuration S} (hC : C.Free A) :
    expectCount A C = Finsupp.single C 1 := by
  apply castCount_injective
  rw [castCount_expectCount, castCount_single, Nat.cast_one]
  exact expectationMap_of_mem_free (single_mem_freeSubmodule hC)

open Classical in
/-- **No complementary literals on `A`**: when the literals of a configuration have one sign at
each symbol of `A`, no matching on `A` has a pair, so the count on `A` is the configuration, once,
when it has no literal on `A`, and nothing otherwise. -/
theorem expectCount_of_oneSignOn {A : Set S} {C : Configuration S}
    (h : ∀ f ∈ A, ∀ s s', (s, f) ∈ C.heads → (s', f) ∈ C.heads → s = s') :
    expectCount A C = if C.Free A then Finsupp.single C 1 else 0 := by
  classical
  split_ifs with hC
  · exact expectCount_of_free hC
  · rw [expectCount]
    refine Finset.sum_eq_zero fun M hM => absurd ?_ hC
    obtain ⟨hM, hcl⟩ := Finset.mem_filter.1 hM
    have hheads : ∀ {i : Fin C.size} {p : Sign × S}, Item.head (C.family i) = some p →
        p ∈ C.heads := fun {i} {p} hi => by
      rw [← Configuration.ofFamily_family C, Configuration.heads_ofFamily]
      exact ⟨i, hi⟩
    have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨f, hf, h₁, h₂⟩ := (mem_solvableMatchings.1 hM).1.isPair P hP
      exact absurd (h f hf _ _ (hheads h₁) (hheads h₂)) (by decide)
    rw [← Configuration.ofFamily_family C, Configuration.free_ofFamily]
    intro i hi
    obtain ⟨P, hP, -⟩ := mem_support.1 (hcl i hi)
    rw [hM0] at hP
    simp at hP

open Classical in
/-- **No complementary literals**: when the literals of a configuration have one sign at each
symbol, no matching on `A` has a pair, so the count on `A` is the configuration, once, when it has
no literal on `A`, and nothing otherwise; the case of `expectCount_of_oneSignOn` for every
symbol. -/
theorem expectCount_of_oneSign {A : Set S} {C : Configuration S}
    (h : ∀ p ∈ C.heads, ∀ p' ∈ C.heads, p.2 = p'.2 → p.1 = p'.1) :
    expectCount A C = if C.Free A then Finsupp.single C 1 else 0 :=
  expectCount_of_oneSignOn fun _ _ _ _ hs hs' => h _ hs _ hs' rfl

namespace CfgSeries

/-! ## The part without literals -/

/-- **The part without literals** of a series under the product (Paper III's `x₀`, in the proof
of Theorem 8.29(4)): `Series.literalFree`, its configurations without literals, with their
weights. -/
noncomputable def literalFree (σ : CfgSeries S) : CfgSeries S :=
  ofSeries (Series.literalFree (toSeries σ))

open Classical in
theorem literalFree_apply (σ : CfgSeries S) (E : Configuration S) :
    literalFree σ E = if E.Free Set.univ then σ E else 0 :=
  rfl

/-- The part without literals has no literal. -/
theorem supportedOn_literalFree (σ : CfgSeries S) :
    (literalFree σ).SupportedOn (Configuration.Free Set.univ) := fun E hE => by
  classical
  by_contra h
  exact hE (by rw [literalFree_apply, ite_eq_right h])

/-- **The part without literals is multiplicative**: a product of configurations has no literal
exactly when both factors have none. -/
theorem literalFree_mul (σ τ : CfgSeries S) :
    literalFree (σ * τ) = literalFree σ * literalFree τ := by
  classical
  ext E
  rw [literalFree_apply, mul_apply, mul_apply]
  split_ifs with hE
  · refine tsum_congr fun p => ?_
    have hf : (p.1.1 * p.1.2).Free Set.univ := by
      rw [p.2]
      exact hE
    rw [literalFree_apply, literalFree_apply, ite_eq_left (Configuration.free_mul.1 hf).1,
      ite_eq_left (Configuration.free_mul.1 hf).2]
  · refine (tsum_eq_zero_iff.2 fun p => ?_).symm
    rw [literalFree_apply, literalFree_apply]
    by_cases h₁ : p.1.1.Free Set.univ
    · by_cases h₂ : p.1.2.Free Set.univ
      · refine absurd ?_ hE
        rw [← p.2]
        exact Configuration.free_mul.2 ⟨h₁, h₂⟩
      · rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

/-- **Relabellings along bijections fix the part without literals**: a configuration without
literals is its own relabelling. -/
theorem literalFree_relabel_equiv (e : S ≃ S) (σ : CfgSeries S) :
    literalFree (relabel e σ) = literalFree σ := by
  classical
  ext D
  rw [literalFree_apply, literalFree_apply, relabel_of_equiv]
  split_ifs with hD
  · show σ (D.relabel e.symm) = σ D
    rw [Configuration.relabel_of_free hD]
  · rfl

/-! ## No zero divisors -/

/-- **No zero divisors**: the weights are in `[0, ∞]`, so a product of series is `0` only when a
factor is. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {σ τ : CfgSeries S} (h : σ * τ = 0) :
    σ = 0 ∨ τ = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨K, hK⟩ : ∃ K, σ K ≠ 0 :=
    not_forall.1 fun h' => hne.1 (ext fun E => (h' E).trans (zero_apply E).symm)
  obtain ⟨K', hK'⟩ : ∃ K', τ K' ≠ 0 :=
    not_forall.1 fun h' => hne.2 (ext fun E => (h' E).trans (zero_apply E).symm)
  have h0 := congrFun h (K * K')
  rw [mul_apply, zero_apply] at h0
  exact mul_ne_zero hK hK' (tsum_eq_zero_iff.1 h0 ⟨(K, K'), rfl⟩)

instance instNoZeroDivisors : NoZeroDivisors (CfgSeries S) :=
  ⟨eq_zero_or_eq_zero_of_mul_eq_zero⟩

/-! ## The vacuum under the product -/

/-- **The vacuum under the product** (Paper III at main 556a49f3, Lemma 2.14 (LOG-013), item 4,
read with the expectation, as `Series.execution_eq_literalFree` reads it at 1): when every literal
of `x` has its symbol in `R` and the sign `t` of its symbol, `E_R[x]` is the part of `x` without
literals, as no two literals of a configuration of `x` are complementary. -/
theorem expect_eq_literalFree {x : CfgSeries S} {R : Set S} {t : S → Sign}
    (h : ∀ E, x E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ R ∧ p.1 = t p.2) :
    expect R x = literalFree x := by
  classical
  have key : ∀ K, x K • ofCount (expectCount R K) = literalFree x K • single K 1 := by
    intro K
    by_cases hK : x K = 0
    · rw [hK, zero_smul, literalFree_apply, hK, ite_self, zero_smul]
    · rw [expectCount_of_oneSign fun p hp p' hp' hpp' => by
          rw [(h K hK p hp).2, (h K hK p' hp').2, hpp'], literalFree_apply]
      have hiff : K.Free R ↔ K.Free Set.univ := by
        rw [Configuration.free_iff_heads, Configuration.free_iff_heads]
        exact ⟨fun hR p hp _ => hR p hp (h K hK p hp).1,
          fun hU p hp _ => hU p hp (Set.mem_univ _)⟩
      by_cases hf : K.Free Set.univ
      · rw [ite_eq_left (hiff.2 hf), ite_eq_left hf, ofCount_single, Nat.cast_one]
      · rw [ite_eq_right (mt hiff.1 hf), ite_eq_right hf, map_zero, smul_zero, zero_smul]
  show ∑' K, x K • ofCount (expectCount R K) = literalFree x
  rw [tsum_congr key]
  exact tsum_single (literalFree x)

/-- `E_A[ρ]` has at least the weights of `ρ` on the configurations without literals on `A`: each
of them is its own count on `A`, once. -/
theorem le_expect_apply_of_free {A : Set S} (ρ : CfgSeries S) {D : Configuration S}
    (hD : D.Free A) : ρ D ≤ expect A ρ D := by
  rw [expect_apply]
  calc ρ D = ρ D * (expectCount A D D : ℝ≥0∞) := by
        rw [expectCount_of_free hD, Finsupp.single_eq_same, Nat.cast_one, mul_one]
    _ ≤ ∑' K, ρ K * (expectCount A K D : ℝ≥0∞) :=
      le_tsum (fun K => ρ K * (expectCount A K D : ℝ≥0∞)) D

/-- **Outcomes see the parts without literals** (Paper III at main 556a49f3, the proof of Theorem
8.29 (LOG-468), item (4): "`x ∘ u = x₀ · u₀ + x₊ ∘ u₊`"): `E_A[σ · τ]` has at least the weights
of `σ · τ` on the configurations without literals, those of `σ₀ · τ₀`, so `σ₀ · τ₀ = 0` when
`E_A[σ · τ] = 0`. -/
theorem literalFree_mul_literalFree_eq_zero {A : Set S} {σ τ : CfgSeries S}
    (h : expect A (σ * τ) = 0) : literalFree σ * literalFree τ = 0 := by
  classical
  rw [← literalFree_mul]
  ext E
  rw [literalFree_apply, zero_apply]
  split_ifs with hE
  · refine nonpos_iff_eq_zero.1 ((le_expect_apply_of_free (A := A) (σ * τ)
      (Configuration.free_iff_heads.2 fun p hp _ =>
        Configuration.free_iff_heads.1 hE p hp (Set.mem_univ _))).trans_eq ?_)
    rw [h, zero_apply]
  · rfl

/-! ## The weights of the series of a linking -/

/-- The exponential of a series without weight at `[ ]` has the weight `1` at `[ ]`. -/
theorem exp_apply_one_of_apply_one {σ : CfgSeries S} (h1 : σ 1 = 0) : exp σ 1 = 1 := by
  classical
  have h : awayFromOne σ = σ := by
    ext E
    unfold awayFromOne
    split_ifs with hE
    · rw [hE, h1]
    · rfl
  rw [← h]
  exact exp_awayFromOne_apply_one σ

/-- **On a connected configuration the exponential is the series**, for a series without weight
at `[ ]`: its powers `n ≥ 2` have configurations of at least two components. -/
theorem exp_apply_of_connected {σ : CfgSeries S} (h1 : σ 1 = 0) {E : Configuration S}
    (hE : E.Connected) : exp σ E = σ E := by
  have hrank : E.rank = 1 := by
    rw [Configuration.rank, show Configuration.components E = {E} from hE,
      Multiset.card_singleton]
  rw [exp_apply_of_ne_one σ hE.ne_one, tsum_eq_zero_iff.2 fun n => ?_, add_zero]
  have hz : (σ ^ (n + 1 + 1)) E = 0 := by
    by_contra hne
    have := (supportedOn_one_le_rank h1).pow_rank (n + 1 + 1) E hne
    omega
  rw [hz, mul_zero]

end CfgSeries

namespace CfgWires

/-- **A wire is connected**: its two literals share the variable `y`. -/
theorem connected_wireConfiguration (s : Sign) (a b : S) :
    (wireConfiguration s a b).Connected := by
  rw [Configuration.Connected, wireConfiguration, Configuration.components_mk,
    Configuration.familyComponents_of_forall_eqvGen (⟨0, by simp⟩ : Fin 2) fun i =>
      Relation.EqvGen.rel _ _ ⟨0, by fin_cases i <;> simp [Item.vars, Term.vars],
        by simp [Item.vars, Term.vars]⟩,
    Configuration.ofFamily_fin]

theorem wireConfiguration_ne_one (s : Sign) (a b : S) : wireConfiguration s a b ≠ 1 :=
  (connected_wireConfiguration s a b).ne_one

/-- A wire of a given sign determines its two ends. -/
theorem eq_of_wireConfiguration_eq {s : Sign} {a b a' b' : S}
    (h : wireConfiguration s a b = wireConfiguration s a' b') : a = a' ∧ b = b' := by
  have h₁ : (s.flip, a) ∈ (wireConfiguration s a' b').heads := by
    rw [← h]
    exact heads_wireConfiguration.2 (Or.inl rfl)
  have h₂ : (s, b) ∈ (wireConfiguration s a' b').heads := by
    rw [← h]
    exact heads_wireConfiguration.2 (Or.inr rfl)
  rw [heads_wireConfiguration] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rcases h₁ with h₁ | h₁
    · exact (Prod.mk.inj h₁).2
    · exact absurd (Prod.mk.inj h₁).1 (by cases s <;> decide)
  · rcases h₂ with h₂ | h₂
    · exact absurd (Prod.mk.inj h₂).1 (by cases s <;> decide)
    · exact (Prod.mk.inj h₂).2

end CfgWires

namespace CfgSeries

/-- The series `∑_{p ∈ π} [p₁⁺(y), p₂⁻(y)]` of a linking has no weight at `[ ]`. -/
theorem sum_single_wire_apply_one (L : Finset (S × S)) :
    (∑ p ∈ L, single (CfgWires.wireConfiguration .neg p.1 p.2) 1) 1 = 0 := by
  rw [sum_apply]
  exact Finset.sum_eq_zero fun p _ =>
    single_apply_of_ne (CfgWires.wireConfiguration_ne_one _ _ _).symm 1

/-- **The weight of `e^π` at `[ ]` is `1`**, for every linking `π`. -/
theorem exp_sum_wire_apply_one (L : Finset (S × S)) :
    exp (∑ p ∈ L, single (CfgWires.wireConfiguration .neg p.1 p.2) 1) 1 = 1 :=
  exp_apply_one_of_apply_one (sum_single_wire_apply_one L)

/-- **The weight of `e^π` at a wire**: at the configuration `[p₀₁⁺(y), p₀₂⁻(y)]`, `1` if `p₀` is a
pair of `π`, and `0` otherwise. -/
theorem exp_sum_wire_apply_wire [DecidableEq S] (L : Finset (S × S)) (p₀ : S × S) :
    exp (∑ p ∈ L, single (CfgWires.wireConfiguration .neg p.1 p.2) 1)
        (CfgWires.wireConfiguration .neg p₀.1 p₀.2) = if p₀ ∈ L then 1 else 0 := by
  rw [exp_apply_of_connected (sum_single_wire_apply_one L)
    (CfgWires.connected_wireConfiguration _ _ _), sum_apply]
  have hne : ∀ p, p ≠ p₀ → CfgWires.wireConfiguration .neg p₀.1 p₀.2 ≠
      CfgWires.wireConfiguration .neg p.1 p.2 := fun p hp h =>
    hp (Prod.ext (CfgWires.eq_of_wireConfiguration_eq h).1.symm
      (CfgWires.eq_of_wireConfiguration_eq h).2.symm)
  split_ifs with hp₀
  · rw [Finset.sum_eq_single_of_mem p₀ hp₀ fun p _ hp => single_apply_of_ne (hne p hp) 1,
      single_apply_self]
  · exact Finset.sum_eq_zero fun p hp =>
      single_apply_of_ne (hne p fun h => hp₀ (h ▸ hp)) 1

/-- **`e^π + [ ]` is no multiple of the series of a linking**, for a linking `π` with a pair `p₀`
(Paper III at main 556a49f3, the proof of Theorem 8.29 (LOG-468), item (4): "no multiple of
`e^π`, by its weights at `[ ]` and at a wire"). Its weights are `2` at `[ ]` and `1` at the wire of
`p₀`; those of `c · e^{π'}` are `c` at `[ ]` and `0` or `c` at a wire. -/
theorem exp_sum_wire_add_one_ne_smul {L : Finset (S × S)} {p₀ : S × S} (hp₀ : p₀ ∈ L)
    (L' : Finset (S × S)) (c : ℝ≥0∞) :
    exp (∑ p ∈ L, single (CfgWires.wireConfiguration .neg p.1 p.2) 1) + 1 ≠
      c • exp (∑ p ∈ L', single (CfgWires.wireConfiguration .neg p.1 p.2) 1) := by
  classical
  intro h
  have h1 := congrFun h (1 : Configuration S)
  have hW := congrFun h (CfgWires.wireConfiguration .neg p₀.1 p₀.2)
  rw [add_apply, smul_apply, exp_sum_wire_apply_one, exp_sum_wire_apply_one, one_apply_one,
    mul_one] at h1
  rw [add_apply, smul_apply, exp_sum_wire_apply_wire, exp_sum_wire_apply_wire, ite_eq_left hp₀,
    one_apply_of_ne (CfgWires.wireConfiguration_ne_one _ _ _), add_zero, ← h1] at hW
  split_ifs at hW
  · rw [mul_one, one_add_one_eq_two] at hW
    exact ENNReal.one_lt_two.ne hW
  · rw [mul_zero] at hW
    exact one_ne_zero hW

end CfgSeries

end Contraction.AtOne
