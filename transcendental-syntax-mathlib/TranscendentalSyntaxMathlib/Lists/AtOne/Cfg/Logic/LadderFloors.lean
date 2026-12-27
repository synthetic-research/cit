import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.Ladders

/-!
# The block tests with floors of the ladder

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (2),
`app-proofs-configurations.tex`: "For a block `b` and a floor `K_b`, let `τ^b` have the weight
`s^{1 - #{l ∈ b : P_l > T_l}}` at the tuples with `T_l = max(K_b, max_{l' ∈ b ∖ l} P_{l'})` for
all `l ∈ b`, and `0` elsewhere; there at most one leaf has `P > T`. As in Lemma BT,
`τ_S := ∏_b τ^b` is a test of each formula, and every point composed with `τ^{b'}` for `b' ≠ b`
fixes the `P_l` of the leaves of `b`: at the root block of `G ⊗ H`, composing `τ^b` with fixed
`P_l = k_l` on `b_G` gives the test of `b_H` with the floor `max(K_b, max_l k_l)`, and the
exponents add up." Here in one set of symbols, for the ladder of `Ladders.lean`, with the paper's
scalar `s`, any series `σ` without literals that the focus accepts.

* **The floors** (`CfgMixNets.ladderFloor`, `CfgMixNets.le_ladderFloor_left`,
  `CfgMixNets.le_ladderFloor`): the floor of a leaf `l` of a block `B` at a tuple `P` is
  `T_l := max(K, max_{l' ∈ B ∖ l} P_{l'})`, at least `K` and at least the indices at the other
  leaves. **At most one leaf has `P > T`** (`CfgMixNets.eq_of_ladderFloor_lt`,
  `CfgMixNets.card_filter_ladderFloor_lt_le_one`): if `T_l < P_l` and `T_{l'} < P_{l'}` at two
  different leaves, then `T_l < P_l ≤ T_{l'} < P_{l'} ≤ T_l`.
* **The block test with the floor `K`** (`CfgMixNets.floorWeight`, `CfgMixNets.floorLiteral`,
  `CfgMixNets.floorTest`): the sum over the tuples `P` of `B`, the functions on the symbols that
  vanish off `B`, of the weight `1` if some leaf has `P > T` and `σ` otherwise, times
  `∏_{l ∈ B} [l^{-t_l}(c(P_l, T_l))]`, with the codes of `Ladders.lean`. As at most one leaf has
  `P > T`, the weight is the paper's `s^{1 - #{l ∈ b : P_l > T_l}}`
  (`CfgMixNets.floorWeight_eq_pow`). The literals of the block test are those of the tests of
  the leaves of `B` (`CfgMixNets.hasLiteral_floorTest`), and at one leaf it is the leaf test
  `q_K`, as the floor of the one leaf is `K` (`CfgMixNets.ladderFloor_singleton`,
  `CfgMixNets.floorWeight_singleton`, `CfgMixNets.floorTest_singleton`).
* **The split at one leaf** (`CfgMixNets.expect_ladderPoint_mul_floorTest`): for `l ∈ B`, the
  leaf point `p_{P₀}` of `l` composed with the block test of `B` with the floor `K` is the block
  test of `B ∖ l` with the floor `max(K, P₀)`, the paper's "the floor `max(K_b, max_l k_l)`",
  one leaf at a time. The ground pair at `l` keeps the tuples with `P_l = P₀` and `T = T_l`, with
  the weight `σ^{[T_l < P₀]}` (`CfgMixNets.expect_ladderPoint_mul_single`); the tuples of `B`
  with `P_l = P₀` are those of `B ∖ l`, extended by `P₀` at `l` (`CfgMixNets.extendTuple`,
  `CfgMixNets.extendTuple_val`, `CfgMixNets.extendTuple_injective`,
  `CfgMixNets.exists_extendTuple_eq`); and the floors of the other leaves are their floors in
  `B ∖ l` at `max(K, P₀)` (`CfgMixNets.ladderFloor_erase`, `CfgMixNets.ladderFloor_congr`,
  `CfgMixNets.ladderFloor_update_erase`). **The exponents add up**
  (`CfgMixNets.floorWeight_mul_ite`), in two cases. If `T_l < P₀`, the leaf `l` has `P > T`: the
  point gives `σ` and the test of `B` the weight `1`, and no leaf `l'` of `B ∖ l` has `P > T`,
  as its floor in `B ∖ l` is at least `P₀ > T_l ≥ P_{l'}`; so the test of `B ∖ l` has the weight
  `σ`. If `T_l ≥ P₀`, the point gives `1`, and the leaves with `P > T` are the same in `B` and in
  `B ∖ l`.
* **Block tests of the ladder interpretation** (`CfgMixNets.ladderBlockTests`,
  `CfgMixNets.tests_ladderBlockTests`): the block tests with every floor, at every finite set of
  leaves, are block tests of `UniformPoints/SlackBlockTests.lean` for the ladder interpretation,
  by `UniformPoints.SlackInterpretation.BlockTests.ofErase` of
  `UniformPoints/LinkingComposites.lean`: they lie on their set with the signs of tests, at one
  leaf they are leaf tests, and the split at one leaf holds. So Lemma BT and the composite law
  apply to them.

The law holds at every block, so no atom component is needed. The comparison that follows the
composite law is made for products of leaf points over a block
(`CfgMixNets.eq_one_of_mul_prod_ladderPoint_eq` of `Ladders.lean`), not at a singleton block.

A general fact serves the literals: a literal of a finite product is a literal of a factor
(`CfgSeries.HasLiteral.of_prod`).

Package declarations used: `CfgLiterals.literalOf` (from `Lists/AtOne/Cfg/LiteralTests.lean`);
`CfgSeries`, `CfgSeries.single`, `CfgSeries.mul_tsum`, `CfgSeries.SupportedOn` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect`, `CfgSeries.expect_tsum`,
`CfgSeries.expect_mul_of_supportedOn` (from `Lists/AtOne/Cfg/Expectation.lean`); `Configuration`
(from `Lists/ConfigurationAlgebra/Configuration.lean`); `Configuration.Free` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `CfgSeries.HasLiteral`, `CfgSeries.HasLiteral.of_mul`,
`CfgSeries.not_hasLiteral_one`, `CfgSeries.supportedOn_free_of_not_hasLiteral`,
`CfgSeries.execute_eq` (from `Lists/AtOne/Cfg/Logic/ProductModel.lean`);
`CfgSeries.HasLiteral.of_tsum`, `CfgSeries.hasLiteral_single_literalOf`, `CfgMixNets.ladderCode`,
`CfgMixNets.ladderPoint`, `CfgMixNets.ladderTest`, `CfgMixNets.expect_ladderPoint_mul_single`,
`CfgMixNets.ladderInterpretation`, `CfgMixNets.leafPoints_ladderInterpretation`,
`CfgMixNets.leafTests_ladderInterpretation` (from `Lists/AtOne/Cfg/Logic/Ladders.lean`);
`UniformPoints.SlackInterpretation.BlockTests`, `UniformPoints.SlackInterpretation.BlockTests.tests`
(from `UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.BlockTests.ofErase`
(from `UniformPoints/LinkingComposites.lean`). Core declarations used: `Sign`, `Sign.flip`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open UniformPoints (SlackInterpretation)
open scoped ENNReal

universe u w

namespace CfgSeries

variable {Sym : Type u}

/-- A literal of a finite product is a literal of one of its factors. -/
theorem HasLiteral.of_prod {ι : Type*} {s : Finset ι} {f : ι → CfgSeries Sym} {a : Sym}
    {t : Sign} (h : HasLiteral (∏ i ∈ s, f i) a t) : ∃ i ∈ s, HasLiteral (f i) a t := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty] at h
    exact absurd h (not_hasLiteral_one a t)
  | insert i s hi ih =>
    intro h
    rw [Finset.prod_insert hi] at h
    rcases HasLiteral.of_mul h with h' | h'
    · exact ⟨i, Finset.mem_insert_self i s, h'⟩
    · obtain ⟨j, hj, h''⟩ := ih h'
      exact ⟨j, Finset.mem_insert_of_mem hj, h''⟩

end CfgSeries

namespace CfgMixNets

variable {Sym : Type u} [DecidableEq Sym]

/-! ## The floors -/

/-- **The floor of the leaf `l`** of a block `B` at a tuple `P`, with the floor `K` of the block
(Paper III at main 53df42cb, the proof of Theorem 8.29(2):
"`T_l = max(K_b, max_{l' ∈ b ∖ l} P_{l'})`"). -/
def ladderFloor (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) (l : Sym) : ℤ :=
  (B.erase l).fold max K P

/-- The floor of a leaf is at least the floor of the block. -/
theorem le_ladderFloor_left (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) (l : Sym) :
    K ≤ ladderFloor B K P l :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

/-- The floor of a leaf is at least the indices at the other leaves of the block. -/
theorem le_ladderFloor {B : Finset Sym} (K : ℤ) (P : Sym → ℤ) {l l' : Sym} (hl' : l' ∈ B)
    (hne : l' ≠ l) : P l' ≤ ladderFloor B K P l :=
  (Finset.le_fold_max _).2 (Or.inr ⟨l', Finset.mem_erase.2 ⟨hne, hl'⟩, le_rfl⟩)

/-- The floor of the one leaf of a block with one leaf is the floor of the block. -/
theorem ladderFloor_singleton (K : ℤ) (P : Sym → ℤ) (l : Sym) : ladderFloor {l} K P l = K := by
  rw [ladderFloor, Finset.erase_singleton, Finset.fold_empty]

/-- The floor of a leaf depends only on the indices at the other leaves of the block. -/
theorem ladderFloor_congr {B : Finset Sym} {K : ℤ} {P P' : Sym → ℤ} {l : Sym}
    (h : ∀ x ∈ B, x ≠ l → P x = P' x) : ladderFloor B K P l = ladderFloor B K P' l :=
  Finset.fold_congr fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)

/-- **At most one leaf has `P > T`** (Paper III at main 53df42cb, the proof of Theorem 8.29(2):
"there at most one leaf has `P > T`"): if `T_l < P_l` and `T_{l'} < P_{l'}` at two leaves of the
block, they are the same leaf, as `T_l < P_l ≤ T_{l'} < P_{l'} ≤ T_l` otherwise. -/
theorem eq_of_ladderFloor_lt {B : Finset Sym} {K : ℤ} {P : Sym → ℤ} {l l' : Sym} (hl : l ∈ B)
    (hl' : l' ∈ B) (h : ladderFloor B K P l < P l) (h' : ladderFloor B K P l' < P l') :
    l = l' := by
  by_contra hne
  exact lt_irrefl _ (((h.trans_le (le_ladderFloor K P hl hne)).trans h').trans_le
    (le_ladderFloor K P hl' (Ne.symm hne)))

/-- At most one leaf of a block has `P > T`. -/
theorem card_filter_ladderFloor_lt_le_one (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) :
    (B.filter fun l => ladderFloor B K P l < P l).card ≤ 1 :=
  Finset.card_le_one.2 fun _ hl _ hl' =>
    eq_of_ladderFloor_lt (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl').1
      (Finset.mem_filter.1 hl).2 (Finset.mem_filter.1 hl').2

/-- **The floors after the split**: for `l ∈ B` and another leaf `l'`, the floor of `l'` in `B`
with the floor `K` is its floor in `B ∖ l` with the floor `max(K, P_l)`. -/
theorem ladderFloor_erase {B : Finset Sym} {l l' : Sym} (hl : l ∈ B) (hne : l' ≠ l) (K : ℤ)
    (P : Sym → ℤ) : ladderFloor B K P l' = ladderFloor (B.erase l) (max K (P l)) P l' := by
  unfold ladderFloor
  apply le_antisymm
  · refine (Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl (le_max_left K (P l))),
      fun x hx => ?_⟩
    by_cases hxl : x = l
    · rw [hxl]
      exact (Finset.le_fold_max _).2 (Or.inl (le_max_right K (P l)))
    · exact (Finset.le_fold_max _).2 (Or.inr ⟨x, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1,
        Finset.mem_erase.2 ⟨hxl, (Finset.mem_erase.1 hx).2⟩⟩, le_rfl⟩)
  · refine (Finset.fold_max_le _).2 ⟨max_le ((Finset.le_fold_max _).2 (Or.inl le_rfl))
      ((Finset.le_fold_max _).2 (Or.inr ⟨l, Finset.mem_erase.2 ⟨Ne.symm hne, hl⟩, le_rfl⟩)),
      fun x hx => (Finset.le_fold_max _).2 (Or.inr ⟨x, Finset.mem_erase.2
        ⟨(Finset.mem_erase.1 hx).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2⟩, le_rfl⟩)⟩

/-- **The floors after the split, at a tuple with `P_l = P₀`**: for `l ∈ B` and another leaf
`l'`, the floor of `l'` in `B` at `P` updated to `P₀` at `l` is its floor in `B ∖ l` at `P` with
the floor `max(K, P₀)`. -/
theorem ladderFloor_update_erase {B : Finset Sym} {l l' : Sym} (hl : l ∈ B) (hne : l' ≠ l)
    (K P₀ : ℤ) (P : Sym → ℤ) :
    ladderFloor B K (Function.update P l P₀) l' = ladderFloor (B.erase l) (max K P₀) P l' := by
  rw [ladderFloor_erase hl hne, Function.update_self]
  exact ladderFloor_congr fun x hx _ => Function.update_of_ne (Finset.ne_of_mem_erase hx) P₀ P

/-! ## The block tests -/

/-- **The weight of a tuple** in a block test: `1` if some leaf of the block has `P > T`, and `σ`
otherwise. -/
noncomputable def floorWeight (σ : CfgSeries Sym) (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) :
    CfgSeries Sym :=
  if ∃ l ∈ B, ladderFloor B K P l < P l then 1 else σ

/-- **The weight is the paper's `s^{1 - #{l ∈ b : P_l > T_l}}`**, as at most one leaf has
`P > T`. -/
theorem floorWeight_eq_pow (σ : CfgSeries Sym) (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) :
    floorWeight σ B K P = σ ^ (1 - (B.filter fun l => ladderFloor B K P l < P l).card) := by
  unfold floorWeight
  by_cases h : ∃ l ∈ B, ladderFloor B K P l < P l
  · rw [ite_eq_left h]
    obtain ⟨l, hl, hlt⟩ := h
    have h1 := card_filter_ladderFloor_lt_le_one B K P
    have h2 : 0 < (B.filter fun l => ladderFloor B K P l < P l).card :=
      Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hlt⟩⟩
    have hcard : (B.filter fun l => ladderFloor B K P l < P l).card = 1 := by omega
    rw [hcard, Nat.sub_self, pow_zero]
  · have hcard : (B.filter fun l => ladderFloor B K P l < P l).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      intro l hl hlt
      exact h ⟨l, hl, hlt⟩
    rw [ite_eq_right h, hcard, Nat.sub_zero, pow_one]

/-- At a block with one leaf, the weight is that of the leaf test with the floor `K`:
`σ^{[P_l ≤ K]}`. -/
theorem floorWeight_singleton (σ : CfgSeries Sym) (l : Sym) (K : ℤ) (P : Sym → ℤ) :
    floorWeight σ {l} K P = if P l ≤ K then σ else 1 := by
  unfold floorWeight
  by_cases h : P l ≤ K
  · rw [ite_eq_left h, ite_eq_right]
    rintro ⟨x, hx, hlt⟩
    rw [Finset.mem_singleton.1 hx, ladderFloor_singleton] at hlt
    exact absurd hlt (not_lt.2 h)
  · have hex : ∃ x ∈ ({l} : Finset Sym), ladderFloor {l} K P x < P x :=
      ⟨l, Finset.mem_singleton_self l, by rw [ladderFloor_singleton]; exact not_le.1 h⟩
    rw [ite_eq_right h, ite_eq_left hex]

/-- **The exponents add up** (Paper III at main 53df42cb, the proof of Theorem 8.29(2)): for
`l ∈ B`, at `P` updated to `P₀` at `l`, the weight of the tuple in `B` with the floor `K`, times
the weight `σ^{[T_l < P₀]}` that the leaf point `p_{P₀}` gives at `l`, is the weight of `P` in
`B ∖ l` with the floor `max(K, P₀)`. -/
theorem floorWeight_mul_ite (σ : CfgSeries Sym) {B : Finset Sym} {l : Sym} (hl : l ∈ B)
    (K P₀ : ℤ) (P : Sym → ℤ) :
    floorWeight σ B K (Function.update P l P₀) *
        (if ladderFloor B K (Function.update P l P₀) l < P₀ then σ else 1) =
      floorWeight σ (B.erase l) (max K P₀) P := by
  have hUl : Function.update P l P₀ l = P₀ := Function.update_self l P₀ P
  have hfl : ∀ x ∈ B.erase l, ladderFloor B K (Function.update P l P₀) x =
      ladderFloor (B.erase l) (max K P₀) P x :=
    fun x hx => ladderFloor_update_erase hl (Finset.ne_of_mem_erase hx) K P₀ P
  unfold floorWeight
  by_cases hlt : ladderFloor B K (Function.update P l P₀) l < P₀
  · have hex : ∃ x ∈ B, ladderFloor B K (Function.update P l P₀) x < Function.update P l P₀ x :=
      ⟨l, hl, by rw [hUl]; exact hlt⟩
    rw [ite_eq_left hlt, ite_eq_left hex, one_mul, ite_eq_right]
    rintro ⟨x, hx, hxlt⟩
    have h1 := le_ladderFloor K (Function.update P l P₀) hl (Finset.ne_of_mem_erase hx).symm
    have h2 := le_ladderFloor K (Function.update P l P₀) (Finset.mem_of_mem_erase hx)
      (Finset.ne_of_mem_erase hx)
    rw [hfl x hx, hUl] at h1
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)] at h2
    exact lt_irrefl _ (((hxlt.trans_le h2).trans hlt).trans_le h1)
  · rw [ite_eq_right hlt, mul_one]
    have hiff : (∃ x ∈ B, ladderFloor B K (Function.update P l P₀) x <
        Function.update P l P₀ x) ↔
        ∃ x ∈ B.erase l, ladderFloor (B.erase l) (max K P₀) P x < P x := by
      constructor
      · rintro ⟨x, hx, hxlt⟩
        by_cases hxl : x = l
        · rw [hxl, hUl] at hxlt
          exact absurd hxlt hlt
        · refine ⟨x, Finset.mem_erase.2 ⟨hxl, hx⟩, ?_⟩
          rw [← hfl x (Finset.mem_erase.2 ⟨hxl, hx⟩), ← Function.update_of_ne hxl P₀ P]
          exact hxlt
      · rintro ⟨x, hx, hxlt⟩
        refine ⟨x, Finset.mem_of_mem_erase hx, ?_⟩
        rw [hfl x hx, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        exact hxlt
    by_cases hex : ∃ x ∈ B.erase l, ladderFloor (B.erase l) (max K P₀) P x < P x
    · rw [ite_eq_left hex, ite_eq_left (hiff.2 hex)]
    · rw [ite_eq_right hex, ite_eq_right (mt hiff.1 hex)]

/-- **The ground literal of the leaf `l`** in the block test of `B` with the floor `K`, at the
tuple `P`: `[l^{-t_l}(c(P_l, T_l))]`, with the codes of the sign `t_l`. -/
noncomputable def floorLiteral (o : Sym) (sg : Sym → Sign) (B : Finset Sym) (K : ℤ)
    (P : Sym → ℤ) (l : Sym) : CfgSeries Sym :=
  CfgSeries.single
    (CfgLiterals.literalOf (sg l).flip l (ladderCode o (sg l) (P l) (ladderFloor B K P l))) 1

/-- **The block test of `B` with the floor `K`** (Paper III at main 53df42cb, the proof of
Theorem 8.29(2): "`τ^b` have the weight `s^{1 - #{l ∈ b : P_l > T_l}}` at the tuples with
`T_l = max(K_b, max_{l' ∈ b ∖ l} P_{l'})` for all `l ∈ b`, and `0` elsewhere"), with the signs
`t` of the leaves: `∑_P w(P) ∏_{l ∈ B} [l^{-t_l}(c(P_l, T_l))]` over the tuples `P`, the
functions on the symbols that vanish off `B`. -/
noncomputable def floorTest (σ : CfgSeries Sym) (o : Sym) (sg : Sym → Sign) (B : Finset Sym)
    (K : ℤ) : CfgSeries Sym :=
  ∑' P : {P : Sym → ℤ // ∀ l ∉ B, P l = 0},
    floorWeight σ B K P.1 * ∏ l ∈ B, floorLiteral o sg B K P.1 l

/-- The tuples of a block with one leaf `l` are the integers, at `l`. -/
def singletonTupleEquiv (l : Sym) :
    ℤ ≃ {P : Sym → ℤ // ∀ l' ∉ ({l} : Finset Sym), P l' = 0} where
  toFun z := ⟨Function.update 0 l z, fun _ hl' => by
    rw [Function.update_of_ne (Finset.notMem_singleton.1 hl'), Pi.zero_apply]⟩
  invFun P := P.1 l
  left_inv z := by
    dsimp only
    rw [Function.update_self]
  right_inv P := by
    dsimp only
    refine Subtype.ext (funext fun l' => ?_)
    show Function.update (0 : Sym → ℤ) l (P.1 l) l' = P.1 l'
    by_cases h : l' = l
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h, P.2 l' (Finset.notMem_singleton.2 h), Pi.zero_apply]

/-- The tuple of the integer `z` at the one leaf `l` is `0` updated to `z` at `l`. -/
theorem singletonTupleEquiv_val (l : Sym) (z : ℤ) :
    (singletonTupleEquiv l z).1 = Function.update (0 : Sym → ℤ) l z :=
  rfl

/-- **At one leaf, the block test is the leaf test** `q_K` (Paper III at main 53df42cb, the proof
of Theorem 8.29(2)): the floor of the one leaf is `K`. -/
theorem floorTest_singleton (σ : CfgSeries Sym) (o : Sym) (sg : Sym → Sign) (l : Sym) (K : ℤ) :
    floorTest σ o sg {l} K = ladderTest σ o l (sg l) K := by
  rw [floorTest, ladderTest, ← (singletonTupleEquiv l).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [singletonTupleEquiv_val, Finset.prod_singleton, floorWeight_singleton, floorLiteral,
    ladderFloor_singleton, Function.update_self]

/-- The tuple `P'` of `B ∖ l`, extended by `P₀` at `l`, is a tuple of `B`. -/
def extendTuple {B : Finset Sym} {l : Sym} (hl : l ∈ B) (P₀ : ℤ)
    (P' : {P : Sym → ℤ // ∀ l' ∉ B.erase l, P l' = 0}) : {P : Sym → ℤ // ∀ l' ∉ B, P l' = 0} :=
  ⟨Function.update P'.1 l P₀, fun l' hl' => by
    rw [Function.update_of_ne fun h => hl' (by rw [h]; exact hl)]
    exact P'.2 l' fun h => hl' (Finset.mem_of_mem_erase h)⟩

/-- The extended tuple is `P'` updated to `P₀` at `l`. -/
theorem extendTuple_val {B : Finset Sym} {l : Sym} (hl : l ∈ B) (P₀ : ℤ)
    (P' : {P : Sym → ℤ // ∀ l' ∉ B.erase l, P l' = 0}) :
    (extendTuple hl P₀ P').1 = Function.update P'.1 l P₀ :=
  rfl

/-- Different tuples of `B ∖ l` extend to different tuples of `B`, as they vanish at `l`. -/
theorem extendTuple_injective {B : Finset Sym} {l : Sym} (hl : l ∈ B) (P₀ : ℤ) :
    Function.Injective (extendTuple hl P₀) := by
  intro P₁ P₂ h
  refine Subtype.ext (funext fun l' => ?_)
  by_cases hl' : l' = l
  · rw [hl', P₁.2 l (Finset.notMem_erase l B), P₂.2 l (Finset.notMem_erase l B)]
  · have h' := congrFun (congrArg Subtype.val h) l'
    rwa [extendTuple_val, extendTuple_val, Function.update_of_ne hl',
      Function.update_of_ne hl'] at h'

/-- Every tuple of `B` with `P_l = P₀` extends a tuple of `B ∖ l`. -/
theorem exists_extendTuple_eq {B : Finset Sym} {l : Sym} (hl : l ∈ B) {P₀ : ℤ}
    (P : {P : Sym → ℤ // ∀ l' ∉ B, P l' = 0}) (hP : P.1 l = P₀) :
    ∃ P', extendTuple hl P₀ P' = P := by
  refine ⟨⟨Function.update P.1 l 0, fun l' hl' => ?_⟩, Subtype.ext ?_⟩
  · by_cases h : l' = l
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact P.2 l' fun h' => hl' (Finset.mem_erase.2 ⟨h, h'⟩)
  · rw [extendTuple_val, Function.update_idem, ← hP, Function.update_eq_self]

section Scalar

variable {σ : CfgSeries Sym} (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t)
include hσ

/-- The weights have no literal. -/
theorem not_hasLiteral_floorWeight (B : Finset Sym) (K : ℤ) (P : Sym → ℤ) (a : Sym) (t : Sign) :
    ¬CfgSeries.HasLiteral (floorWeight σ B K P) a t := by
  unfold floorWeight
  split_ifs
  · exact CfgSeries.not_hasLiteral_one a t
  · exact hσ a t

/-- **The literals of a block test** are those of the tests of its leaves: `l^{-t_l}` for
`l ∈ B`. -/
theorem hasLiteral_floorTest {o : Sym} {sg : Sym → Sign} {B : Finset Sym} {K : ℤ} {a : Sym}
    {t : Sign} (h : CfgSeries.HasLiteral (floorTest σ o sg B K) a t) :
    a ∈ B ∧ t = (sg a).flip := by
  obtain ⟨P, hP⟩ := CfgSeries.HasLiteral.of_tsum h
  rcases CfgSeries.HasLiteral.of_mul hP with h' | h'
  · exact absurd h' (not_hasLiteral_floorWeight hσ B K P.1 a t)
  · obtain ⟨l, hl, h''⟩ := CfgSeries.HasLiteral.of_prod h'
    obtain ⟨rfl, rfl⟩ := CfgSeries.hasLiteral_single_literalOf h''
    exact ⟨hl, rfl⟩

/-- **The split at one leaf** (Paper III at main 53df42cb, the proof of Theorem 8.29(2): "composing
`τ^b` with fixed `P_l = k_l` on `b_G` gives the test of `b_H` with the floor
`max(K_b, max_l k_l)`, and the exponents add up"), one leaf at a time: for `l ∈ B`, the leaf point
`p_{P₀}` of `l` composed with the block test of `B` with the floor `K` is the block test of
`B ∖ l` with the floor `max(K, P₀)`. -/
theorem expect_ladderPoint_mul_floorTest (o : Sym) (sg : Sym → Sign) {B : Finset Sym} {l : Sym}
    (hl : l ∈ B) (K P₀ : ℤ) :
    CfgSeries.expect {l} (ladderPoint σ o l (sg l) P₀ * floorTest σ o sg B K) =
      floorTest σ o sg (B.erase l) (max K P₀) := by
  have key : ∀ p v x r : CfgSeries Sym, p * (v * (x * r)) = v * r * (p * x) := by
    intro p v x r
    ring
  have hfree : ∀ P : Sym → ℤ, (floorWeight σ B K P *
      ∏ l' ∈ B.erase l, floorLiteral o sg B K P l').SupportedOn (Configuration.Free {l}) := by
    intro P
    refine CfgSeries.supportedOn_free_of_not_hasLiteral fun a ha t h => ?_
    rw [Set.mem_singleton_iff] at ha
    rw [ha] at h
    rcases CfgSeries.HasLiteral.of_mul h with h' | h'
    · exact not_hasLiteral_floorWeight hσ B K P l t h'
    · obtain ⟨l', hl', h''⟩ := CfgSeries.HasLiteral.of_prod h'
      exact (Finset.mem_erase.1 hl').1 (CfgSeries.hasLiteral_single_literalOf h'').1.symm
  have hterm : ∀ P : {P : Sym → ℤ // ∀ l' ∉ B, P l' = 0},
      CfgSeries.expect {l} (ladderPoint σ o l (sg l) P₀ *
        (floorWeight σ B K P.1 * ∏ l' ∈ B, floorLiteral o sg B K P.1 l')) =
      floorWeight σ B K P.1 * (∏ l' ∈ B.erase l, floorLiteral o sg B K P.1 l') *
        (if P₀ = P.1 l then (if ladderFloor B K P.1 l < P₀ then σ else 1) else 0) := by
    intro P
    rw [← Finset.mul_prod_erase B _ hl, key, CfgSeries.expect_mul_of_supportedOn (hfree P.1)]
    exact congrArg (HMul.hMul _)
      (expect_ladderPoint_mul_single hσ o l (sg l) P₀ (P.1 l) (ladderFloor B K P.1 l))
  have hsupp : Function.support (fun P : {P : Sym → ℤ // ∀ l' ∉ B, P l' = 0} =>
      floorWeight σ B K P.1 * (∏ l' ∈ B.erase l, floorLiteral o sg B K P.1 l') *
        (if P₀ = P.1 l then (if ladderFloor B K P.1 l < P₀ then σ else 1) else 0)) ⊆
      Set.range (extendTuple hl P₀) := by
    intro P hP
    by_cases h : P₀ = P.1 l
    · exact exists_extendTuple_eq hl P h.symm
    · exact (Function.mem_support.1 hP (by simp only [ite_eq_right h, mul_zero])).elim
  unfold floorTest
  rw [CfgSeries.mul_tsum, CfgSeries.expect_tsum, tsum_congr hterm,
    ← (extendTuple_injective hl P₀).tsum_eq hsupp]
  refine tsum_congr fun P' => ?_
  rw [extendTuple_val, Function.update_self, ite_eq_left rfl, mul_right_comm,
    floorWeight_mul_ite σ hl K P₀ P'.1]
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun l' hl' => ?_)
  rw [floorLiteral, floorLiteral, ladderFloor_update_erase hl (Finset.ne_of_mem_erase hl'),
    Function.update_of_ne (Finset.ne_of_mem_erase hl')]

end Scalar

/-! ## Block tests of the ladder interpretation -/

variable {Atom : Type w} {σ : CfgSeries Sym} (hσ : ∀ a t, ¬CfgSeries.HasLiteral σ a t)

/-- **The block tests with floors of the ladder interpretation** (Paper III at main 53df42cb, the
proof of Theorem 8.29(2): "As in Lemma BT, `τ_S := ∏_b τ^b` is a test of each formula"): at each
finite set `B` of leaves, the block tests of `B` with every floor, block tests of
`UniformPoints/SlackBlockTests.lean` by the split at one leaf
(`UniformPoints.SlackInterpretation.BlockTests.ofErase`). -/
noncomputable def ladderBlockTests (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) : (ladderInterpretation hσ q s o atom hqσ).BlockTests :=
  SlackInterpretation.BlockTests.ofErase _
    (fun B => Set.range fun K => Additive.ofMul (floorTest σ o s B K))
    (by
      rintro B _ ⟨K, rfl⟩ a t h
      exact hasLiteral_floorTest hσ h)
    (by
      rintro l _ ⟨K, rfl⟩
      rw [leafTests_ladderInterpretation]
      exact ⟨K, congrArg Additive.ofMul (floorTest_singleton σ o s l K).symm⟩)
    (by
      intro B l hl _ v hv x hx
      rw [leafPoints_ladderInterpretation] at hv
      obtain ⟨P₀, rfl⟩ := hv
      obtain ⟨K, rfl⟩ := hx
      refine ⟨max K P₀, ?_⟩
      rw [CfgSeries.execute_eq]
      exact congrArg Additive.ofMul (expect_ladderPoint_mul_floorTest hσ o s hl K P₀).symm)

/-- The block tests of a set `B` of leaves in `ladderBlockTests` are its block tests with every
floor. -/
theorem tests_ladderBlockTests (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (hqσ : q σ) (B : Finset Sym) :
    (ladderBlockTests hσ q s o atom hqσ).tests B =
      Set.range fun K => Additive.ofMul (floorTest σ o s B K) :=
  rfl

end CfgMixNets

end Contraction.AtOne
