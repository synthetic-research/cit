import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.WireLinkings
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.LeafLinks

/-!
# The series of a uniform point over `Kar(Cfg)`: step (S4) of the converse of Theorem 8.29(3)

Paper III (Logic) at main 56c3623e, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, in one set of symbols, in the model of `ProductModel.lean`: step
(S4), "Read every atom as `P_3`, fix a block `b`, test each positive leaf `q` outside `b` by
`[a^-(c_0)]^{k_q}` and each negative one by `e^{[a^+(c_0)]}`. The first needs exactly `k_q`
literals at `q` and gives `k_q!` bijections. By (B2) the result is a product of leaf points; at a
negative leaf `j ∈ b` it has a fixed number `k_{π^{-1}(j)}` of literals, so the leaf point there
is `[a^-(c_0)]^{k_{π^{-1}(j)}}`, and comparing weights gives `f(∏_l w_l^{m_l}) = ∏_l 1/m_l!` for
every `m`, as no link has both ends in `b`, by (S2), and every `m` arises. So `f = e^π`."

* **Literal counts** (`Configuration.literalCount_pow`, `Configuration.literalCount_ofMultiset`,
  `Configuration.literalCount_ofFamily_sum_elim`, `Configuration.literalCount_deleteOn_of_notMem`,
  `Configuration.literalCount_wireConfiguration`): the number of literals at a symbol of a power,
  of a family, after deleting the literals on other symbols, and of a wire.
* **The power test** (`CfgSeries.expect_single_mul_single_pow_literal`): a configuration whose
  literals on `a` have the sign `s`, beside the power `[a^{-s}(y)]^n`, has the count `n!` times the
  configuration without them when it has `n` literals on `a`, and none otherwise, by the count of
  `LiteralTests.lean` (`CfgSeries.expectCount_ofFamily_mul_pow_literal`).
* **The power type** (`powerType`, `powerInterpretation`, `powerInterpretation_mem`): on `o`, the
  point `e^{[o⁺(y)]}` and the tests `[o⁻(y)]^k`, `k ≥ 0`, which meet in `[ ]`
  (`expect_freeSeries_mul_single_pow`); the interpretation that reads every atom so is one of the
  interpretations of Definition 8.17 at every focus that accepts `[ ]`, so the uniformity
  hypothesis applies to it.
* **The tests** (`powerTest`, `powerWeight`, `expect_single_mul_powerTest`,
  `expect_single_mul_prod_powerTest`, `expect_mul_prod_powerTest_apply_one`): `[l⁻(y)]^{k l}` at a
  positive leaf, `e^{[l⁺(y)]}` at a negative one; executing the leaves of a configuration beside
  them deletes its literals there, with the weight `(k l)!` at a positive leaf with `k l` literals,
  `0` at one with another number, and `1` at a negative leaf.
* **The weights of `e^π`** (`literalCount_prod_wire`, `prod_wire_injective`, `prod_wire_apply`,
  `prod_wire_apply_ne_zero_iff`): for a linking `π`, `e^π` has the weight `∏_{l ∈ π} 1/m_l!` at
  `∏_{l ∈ π} w_l^{m_l}`, for every `m`, through the weights of a product of exponentials
  (`CfgSeries.prod_exp_single_apply_prod_pow`), and its configurations of nonzero weight are
  exactly these products.
* **Step (S4)** (`apply_prod_mul_prod_factorial`, `apply_prod_partnerLinking`,
  `eq_prod_wire_of_uniform`, `exists_eq_prod_wire_of_uniform`): for a uniform point `f` at a focus
  that accepts `[ ]`, of a sequent with distinct leaves, and the linking `π` of step (S3),
  `f(∏_{l ∈ π} w_l^{m_l}) = ∏_{l ∈ π} 1/m_l!` for every `m`, and so `f = e^π`.

Two differences from the paper's step (S4); the conclusion, the weight `∏_l 1/m_l!` and `f = e^π`,
is the paper's.

* **The reading of the atoms.** The paper reads every atom as `P_3`, with the points
  `e^{[a^+(c_0)]}` and the tests `e^{-1} e^{[a^-(c_0)]}` and `[a^-(c_0)]^k`. Here every atom is
  read as the power type: the lone literal `y` in place of the constant `c_0`, and without the
  test `e^{-1} e^{[a^-(c_0)]}`. The library has no lemma for matchings of ground literals against
  ground literals, which the constant would need; with `y`, the meets are those of the lone
  literals of `LiteralTests.lean`. The power type is proved to be one of the types of
  Definition 8.17 (`powerInterpretation_mem`), with no added hypothesis.
* **(B3) at every leaf in place of (B2) at a block.** The paper fixes a block `b`, tests the
  leaves outside `b`, and compares the weights of the leaf points at `b`, using that no link has
  both ends in `b`. Here every leaf is tested, `[l⁻(y)]^{k l}` at a positive leaf `l` and
  `e^{[l⁺(y)]}` at a negative one, and (B3) of the paper's Lemma BT for the sequent
  (`UniformPoints.SlackInterpretation.execute_add_sum_eq_zero_of_mem_seqPoints`) gives the
  composite `[ ]`: the configuration `∏_{l ∈ π} w_l^{k l}` alone contributes, with the weight
  `f(∏_l w_l^{k l}) ∏_l k_l!`. That no link has both ends in a block is not used here; it stays
  proved as `notMem_of_mem_partnerLinking`.

The composite is `[ ]` exactly at every focus, as each leaf test meets the points of its leaf in `[
]` by computation; so the theorems hold at every focus `q` that accepts `[ ]`, as step (S3) does,
the paper's `=[ ]` included. The declarations specific to the theorem are in the namespace
`CfgMixNets` of the converse of Theorem 8.29(3). This module imports
`Lists/AtOne/Logic/LeafLinks.lean` for `Configuration.literalCount`.

Package declarations used: `partnerLeaf`, `partnerLinking`, `mem_partnerLinking`,
`isLinking_partnerLinking`, `eq_prod_partnerLinking` (from
`Lists/AtOne/Cfg/Logic/WireLinkings.lean`); `freeSeries`, `freeWeight`, `hasLiteral_freeSeries`,
`relabel_swap_freeSeries` (from `Lists/AtOne/Cfg/Logic/FreeLiteralTypes.lean`);
`CfgSeries.AtomType`, `CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`,
`CfgSeries.slackInterpretations` (from `Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`);
`CfgSeries.wire`, `CfgSeries.HasLiteral`, `CfgSeries.execute_eq` (from
`Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`UniformPoints.SlackInterpretation.execute_add_sum_eq_zero_of_mem_seqPoints` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.slackUniformPoints` (from
`UniformPoints/Slack.lean`); `UniformPoints.OneSetExecution.execute` (from
`UniformPoints/Execution.lean`); `CfgSeries.expectCount_ofFamily_mul_pow_literal`,
`CfgSeries.expect_single_mul_exp_literal`, `CfgSeries.supportedOn_exp_literal`,
`CfgSeries.prod_exp_single_apply_prod_pow`, `CfgSeries.supportedOn_prod_exp_single`,
`CfgLiterals.literalConfiguration`, `CfgLiterals.mem_heads_literalConfiguration`,
`Configuration.deleteOn`, `Configuration.deleteOn_ofFamily_sum_elim`,
`Configuration.deleteOn_literalConfiguration_of_mem`, `Configuration.deleteOn_pow`,
`Configuration.deleteOn_prod`, `Configuration.deleteOn_deleteOn`, `Configuration.deleteOn_empty`,
`Configuration.mem_heads_deleteOn` (from `Lists/AtOne/Cfg/LiteralTests.lean`);
`CfgSeries.exists_literals_first`, `CfgWires.wireConfiguration`,
`Configuration.ofFamily_sum_elim_eq` (from `Lists/AtOne/Cfg/Wires.lean`);
`Configuration.literalCount`, `Configuration.literalCount_mk`, `Configuration.literalCount_one`,
`Configuration.literalCount_mul`, `Configuration.literalCount_prod`, `countAt`, `literalAt`,
`literalAt_eq_true` (from `Lists/AtOne/Logic/LeafLinks.lean`); `CfgSeries.single`,
`CfgSeries.single_apply_self`, `CfgSeries.single_apply_of_ne`, `CfgSeries.single_one_one`,
`CfgSeries.one_apply_one`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.mul_smul'`,
`CfgSeries.tsum_apply`, `CfgSeries.tsum_mul`, `CfgSeries.tsum_single`, `CfgSeries.exp`,
`CfgSeries.supportedOn_single`, `CfgSeries.SupportedOn.prod`, `CfgSeries.pushforward_single` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect`, `CfgSeries.expect_empty`,
`CfgSeries.expect_smul`, `CfgSeries.expect_tsum`, `CfgSeries.expect_expect`,
`CfgSeries.expect_mul_of_supportedOn`, `CfgSeries.expect_single`, `CfgSeries.ofCount_single` (from
`Lists/AtOne/Cfg/Expectation.lean`); `Configuration.free_iff_heads` (from
`Lists/AtOne/Series.lean`); `CfgSeries.relabel`, `Configuration.relabel_mul`,
`Configuration.relabel_mk` (from `Lists/AtOne/Cfg/Relabelling.lean` and
`Lists/AtOne/Relabelling.lean`); `Configuration.Free`, `Configuration.free_one`,
`Configuration.free_mul` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration.ind` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `IsLinking`, `Sequent.leaves`,
`Sequent.DistinctLeaves` (from `ProofNets/Linkings.lean`). Core declarations used: `Sign`,
`Sign.flip`, `Item`, `Term`.
-/

namespace Contraction

open TranscendentalSyntax

universe u w

namespace Configuration

variable {Sym : Type u}

/-- The heads of a power lie among those of the configuration. -/
theorem heads_pow_subset (K : Configuration Sym) (n : ℕ) : (K ^ n).heads ⊆ K.heads := by
  induction n with
  | zero =>
    rw [pow_zero, heads_one]
    exact Set.empty_subset _
  | succ n ih =>
    rw [pow_succ, heads_mul]
    exact Set.union_subset ih subset_rfl

/-- Deleting the literals on `A` from a wire with both ends on `A` leaves `[ ]`. -/
theorem deleteOn_wireConfiguration_of_mem {A : Set Sym} {t : Sign} {a b : Sym} (ha : a ∈ A)
    (hb : b ∈ A) : (AtOne.CfgWires.wireConfiguration t a b).deleteOn A = 1 := by
  classical
  rw [AtOne.CfgWires.wireConfiguration, deleteOn, filterItems_mk, one_def]
  congr 1
  simp [IsLiteralOn, ha, hb]

variable [DecidableEq Sym]

/-- The literals at `a` of a power: `n` times those of the configuration. -/
theorem literalCount_pow (a : Sym) (K : Configuration Sym) (n : ℕ) :
    (K ^ n).literalCount a = n * K.literalCount a := by
  induction n with
  | zero => rw [pow_zero, literalCount_one, zero_mul]
  | succ n ih => rw [pow_succ, literalCount_mul, ih, add_one_mul]

/-- The literals at `a` of the configuration of a multiset: those of the multiset. -/
theorem literalCount_ofMultiset (a : Sym) (m : Multiset (Item Sym)) :
    (ofMultiset m).literalCount a = m.countP fun x => literalAt a x = true := by
  refine Quotient.inductionOn m fun L => ?_
  simp [countAt]

/-- The literals at `a` of a family of `k` literals on `a` beside items with no literal on `a`:
`k`. -/
theorem literalCount_ofFamily_sum_elim {a : Sym} (s : Sign) {k p : ℕ} (t : Fin k → Term Sym)
    (g : Fin p → Item Sym) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    (ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)).literalCount a = k := by
  have h₁ : ∀ x ∈ Finset.univ.val.map fun i => Item.literal ⟨s, a, t i⟩,
      literalAt a x = true := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    simp
  have h₂ : ∀ x ∈ Finset.univ.val.map g, ¬literalAt a x = true := by
    intro x hx h
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y, hy, hya⟩ := literalAt_eq_true.1 h
    exact hg q (by rw [hy]; exact hya)
  rw [ofFamily_sum_elim_eq, literalCount_ofMultiset, Multiset.countP_add,
    Multiset.countP_eq_card.2 h₁, Multiset.countP_eq_zero.2 h₂, add_zero, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Deleting the literals on `A` keeps those at a symbol outside `A`. -/
theorem literalCount_deleteOn_of_notMem {A : Set Sym} {a : Sym} (ha : a ∉ A)
    (E : Configuration Sym) : (E.deleteOn A).literalCount a = E.literalCount a := by
  classical
  induction E using Configuration.ind with
  | h L =>
    rw [deleteOn, filterItems_mk, literalCount_mk, literalCount_mk, countAt, countAt,
      List.countP_filter]
    congr 1
    funext x
    cases x with
    | term t => simp
    | literal y => by_cases hy : y.symbol = a <;> simp [IsLiteralOn, hy, ha]

/-- The literals at `c` of a wire: one for each end at `c`. -/
theorem literalCount_wireConfiguration (t : Sign) (a b c : Sym) :
    (AtOne.CfgWires.wireConfiguration t a b).literalCount c =
      (if a = c then 1 else 0) + if b = c then 1 else 0 := by
  simp only [AtOne.CfgWires.wireConfiguration, literalCount_mk, countAt, List.countP_cons,
    List.countP_nil, literalAt_literal, decide_eq_true_eq]
  split_ifs <;> simp_all

end Configuration

namespace AtOne

open TranscendentalSyntax.ProofNets
open UniformPoints (SlackInterpretation slackUniformPoints)
open scoped ENNReal

namespace CfgSeries

variable {Sym : Type u} [DecidableEq Sym]

/-- **The power test**: executing `a` on a configuration whose literals on `a` have the sign `s`,
beside the power `[a^{-s}(y)]^n`, gives `n!` times the configuration without its literals on
`a` when it has `n` of them, one contraction for each bijection, and `0` otherwise. -/
theorem expect_single_mul_single_pow_literal {a : Sym} (s : Sign) (K : Configuration Sym)
    (hK : ∀ s', (s', a) ∈ K.heads → s' = s) (n : ℕ) :
    expect {a} (single K 1 * single (CfgLiterals.literalConfiguration s.flip a ^ n) 1) =
      (if K.literalCount a = n then (n.factorial : ℝ≥0∞) else 0) •
        single (K.deleteOn {a}) 1 := by
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  rw [← hKe, single_mul_single, mul_one, expect_single, one_smul,
    expectCount_ofFamily_mul_pow_literal s t g hg n, map_nsmul, ofCount_single, Nat.cast_one,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Configuration.deleteOn_ofFamily_sum_elim (e := fun i => Item.literal ⟨s, a, t i⟩)
      (fun _ => Set.mem_singleton a) hg,
    Configuration.literalCount_ofFamily_sum_elim s t g hg]
  by_cases h : k = n
  · subst h
    simp
  · simp [h]

end CfgSeries

namespace CfgMixNets

variable {Sym : Type u}

/-! ## The power type -/

/-- The literals of `[a^t(y)]^n` are `a^t`. -/
theorem hasLiteral_single_pow {t : Sign} {a b : Sym} {s' : Sign} {n : ℕ}
    (h : CfgSeries.HasLiteral
      (CfgSeries.single (CfgLiterals.literalConfiguration t a ^ n) 1) b s') :
    b = a ∧ s' = t := by
  obtain ⟨E, hE, hp⟩ := h
  obtain rfl : E = CfgLiterals.literalConfiguration t a ^ n := by
    by_contra hne
    exact hE (CfgSeries.single_apply_of_ne hne 1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (CfgLiterals.mem_heads_literalConfiguration.1
    (Configuration.heads_pow_subset _ n hp))
  exact ⟨rfl, rfl⟩

/-- **The power of the negative lone literal meets the free point in `[ ]`**:
`E_a[e^{[a⁺(y)]} · [a⁻(y)]^n] = [ ]`, through `n!` bijections of weight `1/n!`. -/
theorem expect_freeSeries_mul_single_pow (a : Sym) (n : ℕ) :
    CfgSeries.expect {a}
      (freeSeries a .pos * CfgSeries.single (CfgLiterals.literalConfiguration .neg a ^ n) 1) =
      1 := by
  have hK : ∀ s', (s', a) ∈ (CfgLiterals.literalConfiguration .neg a ^ n).heads → s' = .neg :=
    fun s' hs' => (Prod.mk.inj (CfgLiterals.mem_heads_literalConfiguration.1
      (Configuration.heads_pow_subset _ n hs'))).1
  have h := CfgSeries.expect_single_mul_exp_literal (a := a) .neg _ hK
  rw [Configuration.deleteOn_pow,
    Configuration.deleteOn_literalConfiguration_of_mem (Set.mem_singleton a), one_pow,
    CfgSeries.single_one_one] at h
  rw [mul_comm, freeSeries, CfgSeries.mul_smul', CfgSeries.expect_smul,
    show freeWeight Sign.pos = 1 from rfl, one_smul]
  exact h

/-- **The power type** on `o`, at a focus `q` that accepts `[ ]`: the point `e^{[o⁺(y)]}` and the
tests `[o⁻(y)]^k`, `k ≥ 0`, which meet in `[ ]`. The paper's `P_3` with the lone literal `y` in
place of the constant `c_0`, and without the test `e^{-1} e^{[a^-(c_0)]}`. -/
noncomputable def powerType (q : CfgSeries Sym → Prop) (hq : q 1) (o : Sym) :
    CfgSeries.AtomType q o where
  points := {freeSeries o .pos}
  tests := Set.range fun n : ℕ =>
    CfgSeries.single (CfgLiterals.literalConfiguration .neg o ^ n) 1
  hasLiteral_points u hu _ _ h := by
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact hasLiteral_freeSeries h
  hasLiteral_tests x hx _ _ h := by
    obtain ⟨n, rfl⟩ := hx
    exact hasLiteral_single_pow h
  meet u hu x hx := by
    rw [Set.mem_singleton_iff] at hu
    obtain ⟨n, rfl⟩ := hx
    subst hu
    rw [expect_freeSeries_mul_single_pow]
    exact hq

/-! ## The tests -/

/-- **The test of step (S4)** at a leaf `l` of the sign `t`: the power `[l⁻(y)]^k` at a positive
leaf, the free point `e^{[l⁺(y)]}` at a negative one. -/
noncomputable def powerTest (k : ℕ) (l : Sym) : Sign → CfgSeries Sym
  | .pos => CfgSeries.single (CfgLiterals.literalConfiguration .neg l ^ k) 1
  | .neg => freeSeries l .pos

/-- The literals of the test at `l` of the sign `t` are `l` with the other sign. -/
theorem supportedOn_powerTest (k : ℕ) (l : Sym) (t : Sign) :
    (powerTest k l t).SupportedOn fun E => E.heads ⊆ {(t.flip, l)} := by
  cases t with
  | pos =>
    exact CfgSeries.supportedOn_single (fun p hp => CfgLiterals.mem_heads_literalConfiguration.1
      (Configuration.heads_pow_subset _ k hp)) 1
  | neg => exact (CfgSeries.supportedOn_exp_literal .pos l).smul _

variable [DecidableEq Sym]

/-- Renaming `o ↦ l` takes a power of the lone literal at `o` to that at `l`. -/
theorem relabel_swap_single_pow (o l : Sym) (t : Sign) (n : ℕ) :
    CfgSeries.relabel (Equiv.swap o l)
        (CfgSeries.single (CfgLiterals.literalConfiguration t o ^ n) 1) =
      CfgSeries.single (CfgLiterals.literalConfiguration t l ^ n) 1 := by
  have hpow : ∀ (K : Configuration Sym) (n : ℕ),
      Configuration.relabel (Equiv.swap o l) (K ^ n) =
        Configuration.relabel (Equiv.swap o l) K ^ n := by
    intro K n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih => rw [pow_succ, Configuration.relabel_mul, ih, pow_succ]
  rw [CfgSeries.relabel, CfgSeries.pushforward_single, hpow, CfgLiterals.literalConfiguration,
    CfgLiterals.literalConfiguration, Configuration.relabel_mk]
  simp [GroundSemantics.relabelClause, GroundSemantics.relabelItem]


variable {Atom : Type w}

/-- **The interpretation by power types** at a focus `q` that accepts `[ ]`, for the signs `s` and
the atoms `atom` of the leaves: every atom read as the power type on `o`. -/
noncomputable def powerInterpretation (q : CfgSeries Sym → Prop) (hq : q 1) (s : Sym → Sign)
    (o : Sym) (atom : Sym → Atom) :
    SlackInterpretation (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s :=
  CfgSeries.slackInterpretation q s o atom fun _ => powerType q hq o

/-- **The weight of the test** at a leaf `l` of the sign `t`, for a configuration `K`: `k!` at a
positive leaf where `K` has `k` literals, `0` at a positive leaf where it has another number, and
`1` at a negative leaf. -/
noncomputable def powerWeight (k : ℕ) (K : Configuration Sym) (l : Sym) : Sign → ℝ≥0∞
  | .pos => if K.literalCount l = k then (k.factorial : ℝ≥0∞) else 0
  | .neg => 1

/-- Deleting the literals at another symbol keeps the weight of the test at `l`. -/
theorem powerWeight_deleteOn {k : ℕ} {K : Configuration Sym} {l a : Sym} (h : l ≠ a)
    (t : Sign) : powerWeight k (K.deleteOn {a}) l t = powerWeight k K l t := by
  cases t with
  | pos =>
    simp only [powerWeight, Configuration.literalCount_deleteOn_of_notMem
      (fun h' => h (Set.mem_singleton_iff.1 h'))]
  | neg => rfl

/-- **One leaf**: executing `l` on a configuration whose literals at `l` have the sign `t`,
beside the test at `l`, deletes them, with the weight of the test. -/
theorem expect_single_mul_powerTest (k : ℕ) (l : Sym) (t : Sign) (K : Configuration Sym)
    (hK : ∀ s', (s', l) ∈ K.heads → s' = t) :
    CfgSeries.expect {l} (CfgSeries.single K 1 * powerTest k l t) =
      powerWeight k K l t • CfgSeries.single (K.deleteOn {l}) 1 := by
  cases t with
  | pos => exact CfgSeries.expect_single_mul_single_pow_literal .pos K hK k
  | neg =>
    rw [show powerTest k l .neg = (1 : ℝ≥0∞) • CfgSeries.exp (CfgSeries.single
        (CfgLiterals.literalConfiguration Sign.neg.flip l) 1) from rfl,
      CfgSeries.mul_smul', CfgSeries.expect_smul,
      CfgSeries.expect_single_mul_exp_literal .neg K hK, show powerWeight k K l .neg = 1 from rfl]

/-- **Several leaves**: executing the leaves of `A` on a configuration whose literals at each
`l ∈ A` have the sign `s l`, beside the product of the tests, deletes them, with the product of
the weights of the tests; by (E1) and (E2), one leaf at a time. -/
theorem expect_single_mul_prod_powerTest (s : Sym → Sign) (k : Sym → ℕ) (A : Finset Sym) :
    ∀ K : Configuration Sym, (∀ l ∈ A, ∀ s', (s', l) ∈ K.heads → s' = s l) →
      CfgSeries.expect ↑A (CfgSeries.single K 1 * ∏ l ∈ A, powerTest (k l) l (s l)) =
        (∏ l ∈ A, powerWeight (k l) K l (s l)) • CfgSeries.single (K.deleteOn ↑A) 1 := by
  induction A using Finset.induction_on with
  | empty =>
    intro K _
    rw [Finset.coe_empty, Finset.prod_empty, Finset.prod_empty, mul_one, CfgSeries.expect_empty,
      Configuration.deleteOn_empty, one_smul]
  | insert a₀ A ha₀ ih =>
    intro K hK
    have hfree : ∀ K K' : Configuration Sym, K.Free {a₀} → K'.Free {a₀} → (K * K').Free {a₀} :=
      fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
    have hP : (∏ l ∈ A, powerTest (k l) l (s l)).SupportedOn (Configuration.Free {a₀}) := by
      refine CfgSeries.SupportedOn.prod hfree (Configuration.free_one _) A fun l hl => ?_
      refine (supportedOn_powerTest (k l) l (s l)).mono fun E hE => ?_
      rw [Configuration.free_iff_heads]
      intro p hp hpa
      rw [Set.mem_singleton_iff] at hpa
      rw [Set.mem_singleton_iff.1 (hE hp)] at hpa
      exact ha₀ (hpa ▸ hl)
    have hK₁ : ∀ l ∈ A, ∀ s', (s', l) ∈ (K.deleteOn {a₀}).heads → s' = s l :=
      fun l hl s' hs' =>
        hK l (Finset.mem_insert_of_mem hl) s' (Configuration.mem_heads_deleteOn.1 hs').1
    have hw : ∏ l ∈ A, powerWeight (k l) (K.deleteOn {a₀}) l (s l) =
        ∏ l ∈ A, powerWeight (k l) K l (s l) :=
      Finset.prod_congr rfl fun l hl =>
        powerWeight_deleteOn (fun h : l = a₀ => ha₀ (h ▸ hl)) (s l)
    rw [Finset.prod_insert ha₀, Finset.prod_insert ha₀, Finset.coe_insert, Set.insert_eq,
      ← CfgSeries.expect_expect,
      show CfgSeries.single K 1 * (powerTest (k a₀) a₀ (s a₀) *
          ∏ l ∈ A, powerTest (k l) l (s l)) =
        (∏ l ∈ A, powerTest (k l) l (s l)) *
          (CfgSeries.single K 1 * powerTest (k a₀) a₀ (s a₀)) by ring,
      CfgSeries.expect_mul_of_supportedOn hP,
      expect_single_mul_powerTest (k a₀) a₀ (s a₀) K (hK a₀ (Finset.mem_insert_self a₀ A)),
      CfgSeries.mul_smul', CfgSeries.expect_smul, mul_comm (∏ l ∈ A, powerTest (k l) l (s l)),
      ih _ hK₁, hw, smul_smul, Configuration.deleteOn_deleteOn]

/-- **The composite at `[ ]`**: for a series `g` whose configurations of nonzero weight have
literals at each leaf `l ∈ X` of the sign `s l` only, and none outside `X`, executing `X` beside
the product of the tests has at `[ ]` the weight `∑_K g(K) ∏_{l ∈ X} w_l(K)`, the weights of the
tests at the configurations of `g`; term by term. -/
theorem expect_mul_prod_powerTest_apply_one (s : Sym → Sign) (k : Sym → ℕ) (X : Finset Sym)
    (g : CfgSeries Sym) (hg : ∀ K, g K ≠ 0 → ∀ l ∈ X, ∀ s', (s', l) ∈ K.heads → s' = s l)
    (hdel : ∀ K, g K ≠ 0 → K.deleteOn ↑X = 1) :
    CfgSeries.expect ↑X (g * ∏ l ∈ X, powerTest (k l) l (s l)) 1 =
      ∑' K, g K * ∏ l ∈ X, powerWeight (k l) K l (s l) := by
  conv_lhs => rw [← CfgSeries.tsum_single g]
  rw [CfgSeries.tsum_mul, CfgSeries.expect_tsum, CfgSeries.tsum_apply]
  refine tsum_congr fun K => ?_
  rw [CfgSeries.smul_mul', CfgSeries.expect_smul, CfgSeries.smul_apply]
  by_cases hK : g K = 0
  · rw [hK, zero_mul, zero_mul]
  · rw [expect_single_mul_prod_powerTest s k X K (hg K hK), hdel K hK, CfgSeries.smul_apply,
      CfgSeries.single_apply_self, mul_one]

variable {q : CfgSeries Sym → Prop} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

section PowerInterpretation

variable {hq : q 1}

/-- The point of the power type at the positive leaf `l`: the free point `e^{[l⁺(y)]}`. -/
theorem mem_leaf_powerType_pos {l : Sym} {v : Additive (CfgSeries Sym)} :
    v ∈ (powerType q hq o).leaf l .pos ↔ v = Additive.ofMul (freeSeries l .pos) := by
  rw [CfgSeries.AtomType.leaf, show (powerType q hq o).side .pos = {freeSeries o .pos} from rfl,
    Set.image_singleton, relabel_swap_freeSeries, Set.mem_singleton_iff]

/-- The tests of the power type at the leaf `l`: the powers `[l⁻(y)]^n`. -/
theorem mem_leaf_powerType_neg {l : Sym} {v : Additive (CfgSeries Sym)} :
    v ∈ (powerType q hq o).leaf l .neg ↔ ∃ n : ℕ,
      Additive.ofMul (CfgSeries.single (CfgLiterals.literalConfiguration .neg l ^ n) 1) = v := by
  rw [CfgSeries.AtomType.leaf, show (powerType q hq o).side .neg = Set.range fun n : ℕ =>
      CfgSeries.single (CfgLiterals.literalConfiguration .neg o ^ n) 1 from rfl,
    ← Set.range_comp]
  simp only [Set.mem_range, Function.comp_apply, relabel_swap_single_pow]

/-- **The interpretation by power types is one of the interpretations of Definition 8.17**, at
every focus that accepts `[ ]`: the uniformity hypothesis applies to it. -/
theorem powerInterpretation_mem :
    powerInterpretation q hq s o atom ∈ CfgSeries.slackInterpretations q s o atom :=
  ⟨fun _ => powerType q hq o, rfl⟩

end PowerInterpretation

/-! ## The weights of `e^π` -/

/-- **The literals of a product of wires of a linking** at the positive end of a pair: the
exponent of its wire, as each leaf is in exactly one pair and the two ends of a pair differ. -/
theorem literalCount_prod_wire {X : Finset Sym} {L : Finset (Sym × Sym)}
    (hL : IsLinking atom s X L) (m : Sym × Sym → ℕ) {p : Sym × Sym} (hp : p ∈ L) :
    (∏ p' ∈ L, CfgWires.wireConfiguration .neg p'.1 p'.2 ^ m p').literalCount p.1 = m p := by
  have h21 : p.2 ≠ p.1 := fun h => by
    have h2 := hL.sign_snd p hp
    rw [h, hL.sign_fst p hp] at h2
    cases h2
  have huniq := hL.existsUnique p.1 (hL.fst_mem p hp)
  rw [Configuration.literalCount_prod, Finset.sum_eq_single p]
  · rw [Configuration.literalCount_pow, Configuration.literalCount_wireConfiguration,
      ite_eq_left rfl, ite_eq_right h21, add_zero, mul_one]
  · intro p' hp' hne
    rw [Configuration.literalCount_pow, Configuration.literalCount_wireConfiguration,
      ite_eq_right fun h => hne (huniq.unique ⟨hp', Or.inl h⟩ ⟨hp, Or.inl rfl⟩),
      ite_eq_right fun h => hne (huniq.unique ⟨hp', Or.inr h⟩ ⟨hp, Or.inl rfl⟩), add_zero,
      mul_zero]
  · exact fun h => absurd hp h

omit [DecidableEq Sym] in
/-- **The products of powers of the wires of a linking are distinct**: the exponents are the
numbers of literals at the positive ends. -/
theorem prod_wire_injective {X : Finset Sym} {L : Finset (Sym × Sym)}
    (hL : IsLinking atom s X L) (m m' : Sym × Sym → ℕ)
    (h : ∏ p ∈ L, CfgWires.wireConfiguration .neg p.1 p.2 ^ m p =
      ∏ p ∈ L, CfgWires.wireConfiguration .neg p.1 p.2 ^ m' p) :
    ∀ p ∈ L, m p = m' p := fun p hp => by
  classical
  have h' := congrArg (Configuration.literalCount p.1) h
  rwa [literalCount_prod_wire hL m hp, literalCount_prod_wire hL m' hp] at h'

omit [DecidableEq Sym] in
/-- **The weights of `e^π`**: for a linking `π`, `e^π = ∏_{l ∈ π} e^{w_l}` has at
`∏_{l ∈ π} w_l^{m_l}` the weight `∏_{l ∈ π} 1/m_l!`, for every `m`, zero exponents included,
which is never `0`; its configurations of nonzero weight are exactly these products
(`prod_wire_apply_ne_zero_iff`). -/
theorem prod_wire_apply {X : Finset Sym} {L : Finset (Sym × Sym)} (hL : IsLinking atom s X L)
    (m : Sym × Sym → ℕ) :
    (∏ p ∈ L, CfgSeries.wire p.1 p.2) (∏ p ∈ L, CfgWires.wireConfiguration .neg p.1 p.2 ^ m p) =
      ∏ p ∈ L, ((m p).factorial : ℝ≥0∞)⁻¹ :=
  CfgSeries.prod_exp_single_apply_prod_pow L (fun p => CfgWires.wireConfiguration .neg p.1 p.2)
    (fun m m' h => prod_wire_injective hL m m' h) m

omit [DecidableEq Sym] in
/-- **The configurations of `e^π`**: for a linking `π`, those of nonzero weight are exactly the
products `∏_{l ∈ π} w_l^{m_l}`. -/
theorem prod_wire_apply_ne_zero_iff {X : Finset Sym} {L : Finset (Sym × Sym)}
    (hL : IsLinking atom s X L) {E : Configuration Sym} :
    (∏ p ∈ L, CfgSeries.wire p.1 p.2) E ≠ 0 ↔
      ∃ m : Sym × Sym → ℕ, E = ∏ p ∈ L, CfgWires.wireConfiguration .neg p.1 p.2 ^ m p := by
  refine ⟨fun h => CfgSeries.supportedOn_prod_exp_single
    (fun p : Sym × Sym => CfgWires.wireConfiguration .neg p.1 p.2) L E h, ?_⟩
  rintro ⟨m, rfl⟩
  rw [prod_wire_apply hL m]
  exact Finset.prod_ne_zero_iff.2 fun p _ => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-! ## Step (S4) -/

/-- **Comparing weights** (the paper's step (S4)): for a uniform point `f` at a focus that
accepts `[ ]`, of `G, Γ` with distinct leaves, and the linking `π` of step (S3), testing every
leaf, by `[l⁻(y)]^{k l}` at a positive leaf `l` and by `e^{[l⁺(y)]}` at a negative one, in the
interpretation by power types gives `[ ]`, by (B3) of Lemma BT; the configuration
`∏_{l ∈ π} w_l^{m_l}`, with `m_{(l, π(l))} = k l`, alone contributes, with the weight
`f(∏_l w_l^{m_l}) ∏_l m_l!`. -/
theorem apply_prod_mul_prod_factorial (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (k : Sym → ℕ) (m : Sym × Sym → ℕ)
    (hk : ∀ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f, k p.1 = m p) :
    f (∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
        CfgWires.wireConfiguration .neg p.1 p.2 ^ m p) *
      ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f, ((m p).factorial : ℝ≥0∞) = 1 := by
  have hL := isLinking_partnerLinking hq hd hf
  have hT : Additive.ofMul f ∈ (powerInterpretation q hq s o atom).seqPoints (G :: Γ) :=
    hf _ powerInterpretation_mem
  have hcount : ∀ m' : Sym × Sym → ℕ, ∀ l ∈ Sequent.leaves (G :: Γ), s l = .pos →
      (∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
        CfgWires.wireConfiguration .neg p.1 p.2 ^ m' p).literalCount l =
        m' (l, partnerLeaf s (Sequent.leaves (G :: Γ)) f l) :=
    fun m' l hl hpos => literalCount_prod_wire hL m' (mem_partnerLinking.2 ⟨l, hl, hpos, rfl⟩)
  have hkl : ∀ l ∈ Sequent.leaves (G :: Γ), s l = .pos →
      k l = m (l, partnerLeaf s (Sequent.leaves (G :: Γ)) f l) :=
    fun l hl hpos => hk _ (mem_partnerLinking.2 ⟨l, hl, hpos, rfl⟩)
  -- The tests lie in the leaf tests, and meet the leaf points in `[ ]`.
  have hτ : ∀ l ∈ Sequent.leaves (G :: Γ), Additive.ofMul (powerTest (k l) l (s l)) ∈
      (powerInterpretation q hq s o atom).leafTests l := by
    intro l _
    show _ ∈ (powerType q hq o).leaf l (s l).flip
    cases s l with
    | pos => exact mem_leaf_powerType_neg.2 ⟨k l, rfl⟩
    | neg => exact mem_leaf_powerType_pos.2 rfl
  have h0 : ∀ l ∈ Sequent.leaves (G :: Γ), ∀ v ∈ (powerInterpretation q hq s o atom).leafPoints l,
      UniformPoints.OneSetExecution.execute {l}
        (v + Additive.ofMul (powerTest (k l) l (s l))) = 0 := by
    intro l _ v hv
    change v ∈ (powerType q hq o).leaf l (s l) at hv
    cases h : s l with
    | pos =>
      rw [h] at hv
      rw [mem_leaf_powerType_pos.1 hv]
      exact congrArg Additive.ofMul (expect_freeSeries_mul_single_pow l (k l))
    | neg =>
      rw [h] at hv
      obtain ⟨n, rfl⟩ := mem_leaf_powerType_neg.1 hv
      have h' : CfgSeries.expect {l} (CfgSeries.single
          (CfgLiterals.literalConfiguration .neg l ^ n) 1 * freeSeries l .pos) = 1 := by
        rw [mul_comm]
        exact expect_freeSeries_mul_single_pow l n
      exact congrArg Additive.ofMul h'
  -- (B3): the composite is `[ ]`.
  have h1 := congrArg (fun z : Additive (CfgSeries Sym) => Additive.toMul z 1)
    (UniformPoints.SlackInterpretation.execute_add_sum_eq_zero_of_mem_seqPoints hτ h0 hd hT)
  simp only [CfgSeries.execute_eq, toMul_ofMul, toMul_add, toMul_sum, toMul_zero,
    CfgSeries.one_apply_one] at h1
  have hσ : ∀ K, f K ≠ 0 → ∀ l ∈ Sequent.leaves (G :: Γ), ∀ s', (s', l) ∈ K.heads → s' = s l :=
    fun K hK l _ s' hs' => (hT.1 l s' ⟨K, hK, hs'⟩).2
  have hdel : ∀ K, f K ≠ 0 → K.deleteOn ↑(Sequent.leaves (G :: Γ)) = 1 := fun K hK => by
    obtain ⟨m', rfl⟩ := eq_prod_partnerLinking hq hd hf hK
    rw [Configuration.deleteOn_prod]
    exact Finset.prod_eq_one fun p hp => by
      rw [Configuration.deleteOn_pow, Configuration.deleteOn_wireConfiguration_of_mem
        (hL.fst_mem p hp) (hL.snd_mem p hp), one_pow]
  rw [expect_mul_prod_powerTest_apply_one s k _ f hσ hdel] at h1
  -- Only `∏_l w_l^{m_l}` contributes.
  have hvan : ∀ K, K ≠ ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
      CfgWires.wireConfiguration .neg p.1 p.2 ^ m p →
      f K * ∏ l ∈ Sequent.leaves (G :: Γ), powerWeight (k l) K l (s l) = 0 := by
    intro K hne
    by_contra h0
    obtain ⟨hfK, hw⟩ := mul_ne_zero_iff.1 h0
    obtain ⟨m', rfl⟩ := eq_prod_partnerLinking hq hd hf hfK
    refine hne (Finset.prod_congr rfl fun p hp => ?_)
    obtain ⟨l, hl, hpos, rfl⟩ := mem_partnerLinking.1 hp
    have hwl := Finset.prod_ne_zero_iff.1 hw l hl
    rw [hpos] at hwl
    have hc : (∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
        CfgWires.wireConfiguration .neg p.1 p.2 ^ m' p).literalCount l = k l := by
      by_contra hc
      exact hwl (ite_eq_right hc)
    rw [hcount m' l hl hpos, hkl l hl hpos] at hc
    rw [hc]
  -- Its weight: `m_l!` at the positive end of each pair, `1` at the negative one.
  have hw : ∏ l ∈ Sequent.leaves (G :: Γ), powerWeight (k l)
      (∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
        CfgWires.wireConfiguration .neg p.1 p.2 ^ m p) l (s l) =
      ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f, ((m p).factorial : ℝ≥0∞) := by
    have hL' : partnerLinking s (Sequent.leaves (G :: Γ)) f =
        ((Sequent.leaves (G :: Γ)).filter fun l => s l = .pos).image
          fun l => (l, partnerLeaf s (Sequent.leaves (G :: Γ)) f l) := rfl
    conv_rhs => rw [hL']
    rw [Finset.prod_image (by intro x _ y _ h; exact congrArg Prod.fst h), Finset.prod_filter]
    refine Finset.prod_congr rfl fun l hl => ?_
    cases h : s l with
    | pos =>
      rw [ite_eq_left rfl]
      simp only [powerWeight]
      rw [hcount m l hl h, hkl l hl h, ite_eq_left rfl]
    | neg =>
      rw [ite_eq_right fun h' => by cases h']
      rfl
  rwa [tsum_eq_single _ hvan, hw] at h1

/-- **Step (S4) of the converse of Theorem 8.29(3)**: for a uniform point `f` at a focus that
accepts `[ ]`, of `G, Γ` with distinct leaves, and the linking `π` of step (S3),
`f(∏_{l ∈ π} w_l^{m_l}) = ∏_{l ∈ π} 1/m_l!` for every `m`, zero exponents included. -/
theorem apply_prod_partnerLinking (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (m : Sym × Sym → ℕ) :
    f (∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
        CfgWires.wireConfiguration .neg p.1 p.2 ^ m p) =
      ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f, ((m p).factorial : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.eq_inv_of_mul_eq_one_left (apply_prod_mul_prod_factorial hq hd hf
      (fun l => m (l, partnerLeaf s (Sequent.leaves (G :: Γ)) f l)) m fun p hp => by
        obtain ⟨l, -, -, rfl⟩ := mem_partnerLinking.1 hp
        rfl),
    ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- **So `f = e^π`** (the paper's step (S4)): a uniform point at a focus that accepts `[ ]`, of
`G, Γ` with distinct leaves, is `e^π = ∏_{l ∈ π} e^{w_l}` for the linking `π` of step (S3), as
both have the weight `∏_l 1/m_l!` at `∏_l w_l^{m_l}` and no other configuration of nonzero
weight. -/
theorem eq_prod_wire_of_uniform (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    f = ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f, CfgSeries.wire p.1 p.2 := by
  have hL := isLinking_partnerLinking hq hd hf
  ext E
  by_cases hE : f E = 0
  · rw [hE]
    by_contra hne
    obtain ⟨m, rfl⟩ := (prod_wire_apply_ne_zero_iff hL).1 (Ne.symm hne)
    rw [apply_prod_partnerLinking hq hd hf m] at hE
    exact (Finset.prod_ne_zero_iff.2 fun p _ =>
      ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) hE
  · obtain ⟨m, rfl⟩ := eq_prod_partnerLinking hq hd hf hE
    rw [apply_prod_partnerLinking hq hd hf m, prod_wire_apply hL m]

/-- **Steps (S1) to (S4) of the converse of Theorem 8.29(3) at `=[ ]`**: a uniform point at a
focus that accepts `[ ]`, of `G, Γ` with distinct leaves, is `e^π` for a linking `π` of the
leaves. -/
theorem exists_eq_prod_wire_of_uniform (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s (Sequent.leaves (G :: Γ)) L ∧
      f = ∏ p ∈ L, CfgSeries.wire p.1 p.2 :=
  ⟨_, isLinking_partnerLinking hq hd hf, eq_prod_wire_of_uniform hq hd hf⟩

end CfgMixNets

end AtOne

end Contraction
